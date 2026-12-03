import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.Corners
import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.ThreeValued

/-!
# Lean proofs for "Two-Valued Extremality and Operator-Norm Dichotomy for the m-ary
# Symmetric Channel"

Kernel-checked statements of the manuscript `paper/qsc-two-valued-hypercontractivity/main.tex`
for the frozen channel `qarySC m _ α _ _` with uniform input (`qscJoint`), the forward
hypercontractivity ribbon in Nair's KL form (`inFullHypercontractivityRibbon`) and the
two-valued bilinear test (`passesTwoValuedHCTest`).

Notation (all from the formal solution of `hypercontractivity-ribbon-discrete`):
`λ = qscLam m α = 1 - m α/(m-1)`, `Tlam λ f = λ f + (1-λ) f̄`, `normR r f = ‖f‖_r`
(normalized), `Phi λ p q f = ‖T_λ f‖_q / ‖f‖_p`, `simplex m = S`, `conjExp r = r/(r-1)`,
`elH`/`elH'` = the Euler–Lagrange function `h` and `h'`, `Km`/`mixB`/`mixC`/`mixF` = the
finite relaxation of Lemma 4. Paper-specific notions: `topOne i t = (t, …, t, 1)` (partition
`k = m - 1`), `botOne i t = (t, 1, …, 1)` (partition `k = 1`), `TestTop`/`TestBot` (the
single-partition tests), `OpBound`, `OpBound2`, `Rw` (eq. (Rw)), `opNorm`, `twoValuedSup`.

| paper | Lean |
|---|---|
| Thm 1, main equivalence | `theorem1_main` |
| Thm 1, bullet 1 | `theorem1_bullet1` |
| Thm 1, bullet 2 (single partition `k = m-1`) | `theorem1_bullet2` |
| Thm 1, bullet 3 (single partition `k = 1`) | `theorem1_bullet3` |
| Prop 1(a), Prop 1(b) | `proposition1a`, `proposition1b` |
| Lemma 2 (positivity) | `lemma2_positivity` |
| Thm 2 (full form) | `theorem2` |
| Thm 3(a) | `theorem3a` |
| Thm 3(b), logical part (eq. (2val-reduction) and consequences) | `twoValued_reduction`, `theorem3b_of_bounds` |
| Thm 4 | `theorem4` |
| Lemma 3 | `lemma3` |
| Lemma 4 (finite form on `K_m`) | `lemma4` |
| Lemma 5(a), 5(b) | `lemma5` |
| Thm 5 | `theorem5` |
| Cor 1, parts 1–3 | `corollary1_part1`, `corollary1_part2`, `corollary1_part3` |

The numerical inequalities of Theorem 3(b) (`R_{k/3}(t) ≤ U` on `[0,1]` and `Φ(f*) ≥ L`) are
certified separately by outward-rounded interval arithmetic.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport (qscJoint)

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-! ### Section II: Proposition 1 -/

/-- **Proposition 1(a).** For `m ≥ 2`: the two-valued bilinear test (i) is equivalent to the
primal two-valued bound (ii) and to the dual two-valued bound (iii). -/
theorem proposition1a {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔ OpBound2 m (qscLam m α) p q) ∧
    (passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔
      OpBound2 m (qscLam m α) (conjExp q) (conjExp p)) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  refine ⟨twoValuedTest_iff_opBound2 hm h0 h1 hq, ?_⟩
  rw [InfoTheory.HypercontractivityRibbonDiscreteSupport.twoValuedTest_dual_iff hm h0 h1 hp hpq]
  exact twoValuedTest_iff_opBound2 hm h0 h1 (conjExp_gt_one hp)

/-- **Proposition 1(b).** The full operator bound implies Nair's KL inequality for every
`Q ≪ P` (including `α ∈ {0, 1}`). -/
theorem proposition1b {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hop : OpBound m (qscLam m α) p q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q :=
  (ribbon_iff_opBound hm h0 h1 hp hpq).mpr hop

/-! ### Theorem 1 -/

/-- **Theorem 1 (main equivalence).** `(p, q) ∈ R(P_XY)`, meaning both Nair's KL inequality
and the full bilinear inequality (1), holds iff (1) holds for all two-valued `f, g ≥ 0`. -/
theorem theorem1_main {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ∧
      ∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
        (∑ xy : Fin m × Fin m, (qscJoint (show 2 ≤ m by omega) h0 h1).pmf xy * f xy.1 * g xy.2) ≤
          (∑ x, (qscJoint (show 2 ≤ m by omega) h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
          (∑ y, (qscJoint (show 2 ≤ m by omega) h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
            (1 / (q / (q - 1)))) ↔
      passesTwoValuedHCTest (qscJoint (show 2 ≤ m by omega) h0 h1) p q := by
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  constructor
  · rintro ⟨hR, -⟩
    have hop := (ribbon_iff_opBound hm2 h0 h1 hp hpq).mp hR
    exact (twoValuedTest_iff_opBound2 hm2 h0 h1 hq).mpr fun f hf _ => hop f hf
  · intro htest
    have hR : inFullHypercontractivityRibbon (qscJoint hm2 h0 h1) p q :=
      proof m hm α h0 h1 p q hp hpq htest
    exact ⟨hR, (bilinear_iff_opBound hm2 h0 h1 hq).mpr ((ribbon_iff_opBound hm2 h0 h1 hp hpq).mp hR)⟩

/-- **Theorem 1, bullet 1.** For `λ = -μ < 0`, `1 + μ ≤ p < 2 < q ≤ 1 + 1/μ`, `(p, q) ∈ R`. -/
theorem theorem1_bullet1 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {μ : ℝ} (hμ : qscLam m α = -μ) (hμ0 : 0 < μ) {p q : ℝ}
    (hp : 1 + μ ≤ p) (hp2 : p < 2) (hq2 : 2 < q) (hq : q ≤ 1 + 1 / μ) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q := by
  have hm2 : 2 ≤ m := by omega
  have hμ1 : μ ≤ 1 / ((m : ℝ) - 1) := by have := (qscLam_bounds hm2 h0 h1).1; linarith
  apply (ribbon_iff_opBound hm2 h0 h1 (by linarith) (by linarith)).mpr
  rw [hμ]
  exact opnorm_selfdual_rect hm hμ0 hμ1 hp hq (by linarith)

/-- **Theorem 1, bullet 2.** For `λ = -μ < 0`, `1 < p < 1 + μ`, `q > 2`, the single partition
`k = m - 1` decides ribbon membership. -/
theorem theorem1_bullet2 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {μ : ℝ} (hμ : qscLam m α = -μ) (hμ0 : 0 < μ) {p q : ℝ}
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q) (i : Fin m) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      TestTop m (qscLam m α) p q i := by
  have hm2 : 2 ≤ m := by omega
  have hμ1 : μ ≤ 1 / ((m : ℝ) - 1) := by have := (qscLam_bounds hm2 h0 h1).1; linarith
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [ribbon_iff_opBound hm2 h0 h1 hp (by linarith)]
  constructor
  · intro hop t ht0 ht1
    exact hop _ (single_nonneg zero_le_one ht0)
  · intro htest
    rw [hμ] at htest ⊢
    exact lowerCorner_opBound hm hμ0 hμ1 hp hp_lt hq2 i htest

/-- **Theorem 1, bullet 3.** For `λ = -μ < 0`, `1 + μ ≤ p < 2`, `q > 1 + 1/μ`, the single
partition `k = 1` decides ribbon membership. -/
theorem theorem1_bullet3 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {μ : ℝ} (hμ : qscLam m α = -μ) (hμ0 : 0 < μ) {p q : ℝ}
    (hp : 1 + μ ≤ p) (hp2 : p < 2) (hq : 1 + 1 / μ < q) (i : Fin m) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      TestBot m (qscLam m α) p q i := by
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hμ1 : μ ≤ 1 / ((m : ℝ) - 1) := by have := (qscLam_bounds hm2 h0 h1).1; linarith
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have h2 : 2 ≤ 1 / μ := by rw [le_div_iff₀ hμ0]; linarith
  rw [ribbon_iff_opBound hm2 h0 h1 (by linarith) (by linarith)]
  constructor
  · intro hop t ht0 ht1
    exact hop _ (single_nonneg ht0 zero_le_one)
  · intro htest
    rw [hμ] at htest ⊢
    exact upperCorner_opBound hm hμ0 hμ1 hp hp2 hq i htest

/-! ### Section III: Lemma 2 and Theorem 2 -/

/-- **Lemma 2 (strict positivity of global maximizers).** -/
theorem lemma2_positivity {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hne : lam ≠ 0)
    (hp : 1 < p) (hpq : p < q) {f : Fin m → ℝ}
    (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    (∀ i, 0 < f i) ∧ (∀ i, 0 < Tlam lam f i) :=
  positivity_of_maximizer hm hlo hhi hne hp hpq hf hmax

/-- **Theorem 2 (operator-norm two-valued extremality).** -/
theorem theorem2 {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hcase : α ≤ ((m : ℝ) - 1) / (m : ℝ) ∨ (((m : ℝ) - 1) / (m : ℝ) < α ∧ 2 ≤ p) ∨
      (((m : ℝ) - 1) / (m : ℝ) < α ∧ q ≤ 2)) :
    opNorm m (qscLam m α) p q = twoValuedSup m (qscLam m α) p q ∧
      (∃ f, IsGlobalMax m (qscLam m α) p q f ∧ IsTwoValued f) ∧
      (α ≠ 0 → α ≠ ((m : ℝ) - 1) / (m : ℝ) → p < q →
        ∀ f, IsGlobalMax m (qscLam m α) p q f → (∀ i, 0 < f i) ∧ IsTwoValued f) :=
  thm2_opNorm_twoValued hm h0 h1 hp hpq hcase

/-! ### Section IV: Theorems 3 and 4 -/

/-- **Theorem 3(a).** -/
theorem theorem3a {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hneg : lam < 0) (hp : 1 < p) (hp2 : p < 2) (hq2 : 2 < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    (∀ i, 0 < f i ∧ f i < (1 - lam) / (-lam)) ∧
    (Finset.univ.image f).card ≤ 3 ∧
    (∀ i j k, f i < f j → f j < f k →
      0 < elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f i) ∧
      elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f j) < 0 ∧
      0 < elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f k)) ∧
    (∀ i j, i ≠ j → f i = f j → 0 ≤ elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f i)) ∧
    (∀ i j k j', f i < f j → f j < f k → f j' = f j → j' = j) :=
  thm3a_threeValued hm hlo hneg hp hp2 hq2 hf hmax

lemma twoValued_of_card_image_le_two {m : ℕ} {f : Fin m → ℝ}
    (h : (Finset.univ.image f).card ≤ 2) : IsTwoValued f := by
  set s := Finset.univ.image f with hs
  have hmem : ∀ i, f i ∈ s := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  rcases Nat.lt_or_ge s.card 2 with hlt | hge
  · rcases Nat.lt_or_ge s.card 1 with hlt1 | hge1
    · refine ⟨0, 0, fun i => ?_⟩
      have := Finset.card_pos.mpr ⟨f i, hmem i⟩
      omega
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      refine ⟨a, a, fun i => Or.inl ?_⟩
      have := hmem i
      rw [ha] at this
      exact Finset.mem_singleton.mp this
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    refine ⟨a, b, fun i => ?_⟩
    have := hmem i
    rw [hab] at this
    simpa using this

/-- **Theorem 3(b), logical part.** If the two-point functions satisfy `R_{k/m}(t) ≤ U` on
`[0, 1]` (`U ≥ 1`) and a witness has `Φ(f*) > U`, then `Φ(f*)` beats every two-valued
vector, and every maximizer of `Φ` on `S` is not two-valued and takes exactly three values.
(The numerical hypotheses are certified by interval arithmetic in the paper.) -/
theorem theorem3b_of_bounds {m : ℕ} (hm : 3 ≤ m) {lam p q U : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hneg : lam < 0) (hp : 1 < p) (hp2 : p < 2) (hq2 : 2 < q)
    (hU1 : 1 ≤ U)
    (hR : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Rw lam p q ((k : ℝ) / (m : ℝ)) t ≤ U)
    {fstar : Fin m → ℝ} (hfs : ∀ i, 0 ≤ fstar i) (hfs0 : fstar ≠ 0)
    (hgap : U < Phi lam p q fstar) :
    (∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → f ≠ 0 → IsTwoValued f → Phi lam p q f < Phi lam p q fstar) ∧
    ∀ f ∈ simplex m, IsMaxOn (Phi lam p q) (simplex m) f →
      ¬ IsTwoValued f ∧ (Finset.univ.image f).card = 3 := by
  have hm2 : 2 ≤ m := by omega
  have hhi : lam ≤ 1 := by linarith
  have hq : 1 < q := by linarith
  have hbeat : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → f ≠ 0 → IsTwoValued f →
      Phi lam p q f < Phi lam p q fstar := fun f hf hne h2 =>
    lt_of_le_of_lt (Phi_twoValued_le_of_Rw_le hm2 hlo hhi (by linarith) (by linarith) hU1 hR hf hne h2)
      hgap
  refine ⟨hbeat, fun f hf hmax => ?_⟩
  have hnot : ¬ IsTwoValued f := by
    intro h2
    have hle := Phi_le_of_max_on_simplex hm2 hlo hhi hp hq hmax hfs (avg_pos_of_ne_zero hfs hfs0)
    exact absurd (hbeat f hf.1 (simplex_ne_zero hf) h2) (not_lt.mpr hle)
  refine ⟨hnot, le_antisymm (theorem3a hm hlo hneg hp hp2 hq2 hf hmax).2.1 ?_⟩
  by_contra hlt
  push Not at hlt
  exact hnot (twoValued_of_card_image_le_two (by omega))

/-- **Theorem 4 (universal self-dual hypercontractivity)** and its rectangle consequence. -/
theorem theorem4 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) :
    (∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR (1 + 1 / μ) (Tlam (-μ) f) ≤ normR (1 + μ) f) ∧
    ∀ {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1), qscLam m α = -μ →
      ∀ {p q : ℝ}, 1 < p → p ≤ q → 1 + μ ≤ p → q ≤ 1 + 1 / μ →
        inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q := by
  refine ⟨opnorm_selfdual hm hμ0 hμ1, fun h0 h1 hμ p q hp hpq hp_ge hq_le => ?_⟩
  apply (ribbon_iff_opBound (by omega) h0 h1 hp hpq).mpr
  rw [hμ]
  exact opnorm_selfdual_rect hm hμ0 hμ1 hp_ge hq_le (by linarith)

/-! ### Section V: Lemmas 3–5, Theorem 5, Corollary 1 -/

/-- **Lemma 3 (spectral necessity from `k = m - 1`).** -/
theorem lemma3 {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 1 < p) (hpq : p ≤ q)
    (i : Fin m) (htest : TestTop m lam p q i) :
    (q - 1) * lam ^ 2 ≤ p - 1 :=
  lemma3_spectral hm hlo hhi hp hpq i htest

/-- **Lemma 4 (two-point support, finite form on `K_m`).** -/
theorem lemma4 {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (i : Fin m) (htest : TestTop m (-μ) p q i) :
    IsCompact (Km m) ∧ (∃ z ∈ Km m, IsMaxOn (mixF m μ p q) (Km m) z) ∧
    ∀ z ∈ Km m, IsMaxOn (mixF m μ p q) (Km m) z → 1 < mixF m μ p q z →
      ∃ y₁ wstar : ℝ, 0 ≤ y₁ ∧ y₁ < 1 ∧ 1 < z.1 ∧ z.1 < (m : ℝ) ∧
        0 < wstar ∧ wstar ≤ ((m : ℝ) - 1) / (m : ℝ) ∧
        wstar * y₁ + (1 - wstar) * z.1 = 1 ∧
        mixB m μ q z = wstar * (1 + μ - μ * y₁) ^ q + (1 - wstar) * (1 + μ - μ * z.1) ^ q ∧
        mixC m p z = wstar * y₁ ^ p + (1 - wstar) * z.1 ^ p ∧
        (∀ j : Fin 3, 0 < z.2.2 j → z.2.1 j = y₁ ∨ z.2.1 j = z.1) ∧
        wstar = ((m : ℝ) - 1) / (m : ℝ) *
          ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => z.2.1 j = y₁), z.2.2 j :=
  lemma4_twoPoint hm hμ0 hμ1 hp hp_lt hq2 i htest

/-- Every `f ∈ S` is dominated by the maximum of `F` on `K_m` (the embedding used with
Lemma 4). -/
theorem lemma4_embedding {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1)) (hp : 1 < p) (hq : 1 < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) :
    ∃ z ∈ Km m, Phi (-μ) p q f ≤ mixF m μ p q z :=
  embed_simplex_le_Km hm hμ0 hμ1 hp hq hf

/-- **Lemma 5 (weight transfer via `[0, 1]`-concavity), cases (a) and (b).** -/
theorem lemma5 {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hp : 1 < p) (hpq : p < q)
    (hspec : (q - 1) * lam ^ 2 ≤ p - 1)
    (hcase : (lam < 0 ∧ p < 1 - lam ∧ 2 < q) ∨ (0 < lam ∧ p ≤ 2 ∧ 2 ≤ q))
    (i : Fin m) (htest : TestTop m lam p q i)
    {y₁ b w : ℝ} (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ < 1) (hb1 : 1 < b)
    (hbu : 0 ≤ 1 - lam + lam * b)
    (hw0 : 0 < w) (hw_le : w ≤ ((m : ℝ) - 1) / (m : ℝ))
    (hmean : w * y₁ + (1 - w) * b = 1) :
    (w * (lam * y₁ + (1 - lam)) ^ q + (1 - w) * (lam * b + (1 - lam)) ^ q) ^ (1 / q) ≤
      (w * y₁ ^ p + (1 - w) * b ^ p) ^ (1 / p) :=
  lemma5_weight_transfer hm hlo hhi hp hpq hspec hcase i htest hy₁0 hy₁1 hb1 hbu hw0 hw_le hmean

/-- **Theorem 5 (single-partition sufficiency for `λ ∈ (0, 1)`, `1 < p ≤ 2 ≤ q`).** -/
theorem theorem5 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 < α)
    (h1 : α < ((m : ℝ) - 1) / (m : ℝ)) {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (i : Fin m) :
    inFullHypercontractivityRibbon
        (qscJoint (show 2 ≤ m by omega) h0.le (h1.le.trans (by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          rw [div_le_one this]; linarith))) p q ↔
      TestTop m (qscLam m α) p q i := by
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1' : α ≤ 1 := h1.le.trans (by rw [div_le_one hmpos]; linarith)
  have hlam0 : 0 < qscLam m α := by
    have h := (qscLam_nonneg_iff hm2 (α := α)).mpr h1.le
    rcases h.eq_or_lt with h' | h'
    · exact absurd ((qscLam_eq_zero_iff hm2).mp h'.symm) (ne_of_lt h1)
    · exact h'
  have hlam1 : qscLam m α < 1 := lt_of_le_of_ne (qscLam_bounds hm2 h0.le h1').2
    (fun h => absurd ((qscLam_eq_one_iff hm2).mp h) (ne_of_gt h0))
  rw [ribbon_iff_opBound hm2 h0.le h1' hp (by linarith)]
  constructor
  · intro hop t ht0 ht1
    exact hop _ (single_nonneg zero_le_one ht0)
  · intro htest
    exact posSingle_opBound hm h0.le h1' hlam0 hlam1 hp hp2 hq2 i htest

lemma testTop_iff_Rw {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ} (hp : 1 < p) (i : Fin m) :
    TestTop m lam p q i ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rw lam p q (((m : ℝ) - 1) / (m : ℝ)) t ≤ 1 := by
  have hm0 : 0 < m := by omega
  refine forall_congr' fun t => forall_congr' fun ht0 => forall_congr' fun _ => ?_
  have hnn : ∀ j, 0 ≤ topOne i t j := single_nonneg zero_le_one ht0
  have hav : 0 < avg (topOne i t) := avg_pos_of_ne_zero hnn (fun h => by
    have := congrFun h i; simp [topOne, single] at this)
  rw [bound_iff_Phi_le_one hm0 hp.le hnn hav, Phi_topOne (by omega)]

lemma testBot_iff_Rw {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ} (hp : 1 < p) (i : Fin m) :
    TestBot m lam p q i ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rw lam p q (1 / (m : ℝ)) t ≤ 1 := by
  have hm0 : 0 < m := by omega
  refine forall_congr' fun t => forall_congr' fun ht0 => forall_congr' fun _ => ?_
  have hnn : ∀ j, 0 ≤ botOne i t j := single_nonneg ht0 zero_le_one
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i = ⟨0, hm0⟩
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [h] at h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨0, hm0⟩, Ne.symm h⟩
  have hav : 0 < avg (botOne i t) := avg_pos_of_ne_zero hnn (fun h => by
    have := congrFun h j; simp [botOne, single, hj] at this)
  rw [bound_iff_Phi_le_one hm0 hp.le hnn hav, Phi_botOne (by omega)]

/-- **Corollary 1, part 1.** `(p, q) ∈ R` iff `max_k sup_t R_{k/m}(t) ≤ 1`. -/
theorem corollary1_part1 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Rw (qscLam m α) p q ((k : ℝ) / (m : ℝ)) t ≤ 1 := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  obtain ⟨hlo, hhi⟩ := qscLam_bounds hm2 h0 h1
  constructor
  · intro hR k hk1 hk2 t ht0 _
    have hop := (ribbon_iff_opBound hm2 h0 h1 hp hpq).mp hR
    obtain ⟨f, hf, -, -, hav, hPhi⟩ := Rw_eq_Phi (lam := qscLam m α) (p := p) (q := q) hk2 (by omega) t ht0
    rw [← hPhi]
    exact (bound_iff_Phi_le_one hm0 hp.le hf hav).mp (hop f hf)
  · intro hRw
    have h2 : OpBound2 m (qscLam m α) p q := by
      intro f hf h2f
      by_cases hz : f = 0
      · have hTz : Tlam (qscLam m α) f = fun _ => 0 := by
          funext y; simp [Tlam, avg, hz]
        rw [hTz, hz]
        exact le_of_eq ((normR_zero_fun (by linarith)).trans (normR_zero_fun (by linarith)).symm)
      · have hle := Phi_twoValued_le_of_Rw_le hm2 hlo hhi (by linarith) (by linarith) le_rfl hRw hf hz h2f
        exact (bound_iff_Phi_le_one hm0 hp.le hf (avg_pos_of_ne_zero hf hz)).mpr hle
    exact ((theorem1_main hm h0 h1 hp hpq).mpr
      ((twoValuedTest_iff_opBound2 hm2 h0 h1 hq).mpr h2)).1

/-- **Corollary 1, part 2.** In `{λ ∈ (0, 1), 1 < p ≤ 2 ≤ q}` and in
`{λ = -μ < 0, 1 < p < 1 + μ, q > 2}`, `(p, q) ∈ R` iff `sup_t R_{(m-1)/m}(t) ≤ 1`. -/
theorem corollary1_part2 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p)
    (hregime : (0 < α ∧ α < ((m : ℝ) - 1) / (m : ℝ) ∧ p ≤ 2 ∧ 2 ≤ q) ∨
      (∃ μ : ℝ, qscLam m α = -μ ∧ 0 < μ ∧ p < 1 + μ ∧ 2 < q)) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rw (qscLam m α) p q (((m : ℝ) - 1) / (m : ℝ)) t ≤ 1 := by
  have hm2 : 2 ≤ m := by omega
  let i : Fin m := ⟨0, by omega⟩
  rw [← testTop_iff_Rw hm2 hp i]
  rcases hregime with ⟨hα0, hαm, hp2, hq2⟩ | ⟨μ, hμ, hμ0, hp_lt, hq2⟩
  · exact theorem5 hm hα0 hαm hp hp2 hq2 i
  · exact theorem1_bullet2 hm h0 h1 hμ hμ0 hp hp_lt hq2 i

/-- **Corollary 1, part 3.** In `{λ = -μ < 0, 1 + μ ≤ p < 2, q > 1 + 1/μ}`, `(p, q) ∈ R` iff
`sup_t R_{1/m}(t) ≤ 1`. -/
theorem corollary1_part3 {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) {μ : ℝ} (hμ : qscLam m α = -μ) (hμ0 : 0 < μ) {p q : ℝ}
    (hp : 1 + μ ≤ p) (hp2 : p < 2) (hq : 1 + 1 / μ < q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rw (qscLam m α) p q (1 / (m : ℝ)) t ≤ 1 := by
  have hm2 : 2 ≤ m := by omega
  let i : Fin m := ⟨0, by omega⟩
  rw [← testBot_iff_Rw hm2 (by linarith) i]
  exact theorem1_bullet3 hm h0 h1 hμ hμ0 hp hp2 hq i

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.proposition1a,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.proposition1b,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem1_main,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem1_bullet1,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem1_bullet2,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem1_bullet3,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.lemma2_positivity,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem2,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem3a,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.twoValued_reduction,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.Rw_eq_Phi,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem3b_of_bounds,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem4,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.lemma3,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.lemma4,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.lemma4_embedding,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.lemma5,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.theorem5,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.corollary1_part1,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.corollary1_part2,
      ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.corollary1_part3] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
