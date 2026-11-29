import InfoTheory.Problems.CascadeRateDistortionSideInfo
import InfoTheory.Known.Certificates.CascadeRateDistortionSideInfo

/-!
# Finite-alphabet glue for a disproof of `CascadeRateDistortionSideInfo.Statement`

`not_statement_of_facts` proves `¬ Statement` from three explicit facts about one finite source
`P` on `Fin kX × Fin kY` with distortion `d`:

* **(W) an outer-bound witness of product form.** A test channel `W : X → ProbDist (Fin kU)`
  (the law of `U` given `X`) and a relay map `g : Fin kU → Y → X̂`. The witness law is
  `Q(x, y, u, x̂) = P(x, y) · W(x)(u) · 1[x̂ = g u y]` (`witnessDist`). The hypotheses are three
  numbers: expected distortion `≤ D`, `I(X; U | Y) ≤ R₁`, `I(X, Y; X̂) ≤ R₂`.
* **(C) a code-level converse.** `CascadeCodeConverse P d Φ`: every blocklength-`n` cascade code
  with `M₁ ≤ 2^{n r₁}` and `M₂ ≤ 2^{n r₂}` messages has expected per-letter distortion
  `≥ Φ r₁ r₂`.
* **(G) a numerical gap.** Some `ε > 0` with `D + ε < Φ (R₁ + ε) (R₂ + ε)`.

Everything else is proved here:

* both Markov chains of `cascadeOuterBound` hold for every product-form witness
  (`witness_markov_UXY`, `witness_markov_XUYXh`, via the factorization criterion
  `condMutualInfo_eq_zero_of_factor`), its `(X, Y)`-marginal is `P` (`witnessDist_map_XY`), and its
  distortion is the triple sum in (W) (`witnessDist_distortion`), so
  `(R₁, R₂) ∈ cascadeOuterBound P d D` (`mem_cascadeOuterBound_of_witness`);
* (C) and (G) refute `IsCascadeAchievable P d R₁ R₂ D` (`not_isCascadeAchievable_of_codeConverse`):
  the rate-`(Rᵢ + ε)` codebook sizes `max 1 ⌊2^{n(Rᵢ+ε)}⌋` are at most `2^{n(Rᵢ+ε)}`.

For the quadratic-Gaussian counterexample of `paper/cascade-rate-distortion/` (gemini Claim 3),
`P` is the law of the uniformly quantized pair `(Q_Δ(X_G), Q_Δ(X_G + N))` on a grid of
`K = 3601` points. (C) is then the pull-back of the Gaussian operational converse (gemini
Claim 2); see `Cascade/Pullback.lean` for the measure-theoretic reduction of (C) to a statement
about real-valued Gaussian codes, and the plan file
`attempts/cascade-rate-distortion-side-info/2026-11-28-claude-opus-5-5-lean-disproof-plan.md`.
-/

open scoped BigOperators

namespace InfoTheory.CascadeDisproof

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CascadeRateDistortionSideInfo

section PmfHelpers

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Value of a pushforward pmf. -/
theorem map_pmf_apply [DecidableEq β] (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  simp only
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

/-- Pushforward of a pmf along an injection, evaluated at an image point. -/
theorem map_pmf_apply_of_injective (P : ProbDist α) {f : α → β} (hf : Function.Injective f)
    (a : α) : (P.map f).pmf (f a) = P.pmf a := by
  classical
  rw [map_pmf_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    rw [ite_eq_right_iff]; intro h; exact absurd (hf h) hne
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `P(a, c) := ∑_b P(a, b, c)`. -/
theorem map_pmf_xz (P : ProbDist (α × β × γ)) (a : α) (c : γ) :
    (P.map (fun t => (t.1, t.2.2))).pmf (a, c) = ∑ b : β, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro a' _ hne
    refine Finset.sum_eq_zero fun bc _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `P(b, c) := ∑_a P(a, b, c)`. -/
theorem map_pmf_yz (P : ProbDist (α × β × γ)) (b : β) (c : γ) :
    (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) = ∑ a : α, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro b' _ hne
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `P(c) := ∑_a ∑_b P(a, b, c)`. -/
theorem map_pmf_z (P : ProbDist (α × β × γ)) (c : γ) :
    (P.map (fun t => t.2.2)).pmf c = ∑ a : α, ∑ b : β, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Factorization criterion for conditional independence** (Cover–Thomas §2.8): if
    `P(a, b, c) = F(a, c) · G(b, c)` for all `a, b, c`, then `I(A; B | C) = 0`. -/
theorem condMutualInfo_eq_zero_of_factor (P : ProbDist (α × β × γ)) (F : α → γ → ℝ)
    (G : β → γ → ℝ) (hP : ∀ a b c, P.pmf (a, b, c) = F a c * G b c) :
    condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  refine probDist_eq_of_pmf fun t => ?_
  obtain ⟨a, b, c⟩ := t
  change P.pmf (a, b, c) =
    if (P.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) /
        (P.map (fun t => t.2.2)).pmf c
  rw [map_pmf_z, map_pmf_xz, map_pmf_yz]
  have hz : ∑ a : α, ∑ b : β, P.pmf (a, b, c) = (∑ a : α, F a c) * ∑ b : β, G b c := by
    simp_rw [hP, Finset.sum_mul, Finset.mul_sum]
  have hxz : ∑ b : β, P.pmf (a, b, c) = F a c * ∑ b : β, G b c := by
    simp_rw [hP, Finset.mul_sum]
  have hyz : ∑ a : α, P.pmf (a, b, c) = (∑ a : α, F a c) * G b c := by
    simp_rw [hP, Finset.sum_mul]
  by_cases h0 : ∑ a : α, ∑ b : β, P.pmf (a, b, c) = 0
  · rw [if_pos h0]
    have hnn : ∀ a' ∈ Finset.univ, 0 ≤ ∑ b : β, P.pmf (a', b, c) :=
      fun a' _ => Finset.sum_nonneg fun b _ => P.nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => P.nonneg _)).mp h1 b (Finset.mem_univ b)
  · rw [if_neg h0, hxz, hyz, hP]
    rw [hz] at h0 ⊢
    rw [eq_div_iff h0]
    ring

end PmfHelpers

section Witness

variable {X Y Xh : Type*} [Fintype X] [Fintype Y] [Fintype Xh] [DecidableEq Xh]

/-- The product-form witness law `Q(x, y, u, x̂) = P(x, y) · W(x)(u) · 1[x̂ = g u y]`:
    `U` is drawn from the test channel `W` given `X` alone, and the relay reconstructs
    `X̂ = g(U, Y)` deterministically. -/
noncomputable def witnessDist (P : ProbDist (X × Y)) {kU : ℕ} (W : X → ProbDist (Fin kU))
    (g : Fin kU → Y → Xh) : ProbDist (X × Y × Fin kU × Xh) where
  pmf t := P.pmf (t.1, t.2.1) * (W t.1).pmf t.2.2.1 * (if t.2.2.2 = g t.2.2.1 t.2.1 then 1 else 0)
  nonneg t := mul_nonneg (mul_nonneg (P.nonneg _) ((W t.1).nonneg _)) (by split_ifs <;> norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h : ∀ (x : X) (y : Y), ∑ u : Fin kU, ∑ xh : Xh,
        P.pmf (x, y) * (W x).pmf u * (if xh = g u y then 1 else 0) = P.pmf (x, y) := by
      intro x y
      simp_rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true,
        mul_one, ← Finset.mul_sum, (W x).sum_one, mul_one]
    simp_rw [h]
    rw [← Fintype.sum_prod_type']
    exact P.sum_one

variable (P : ProbDist (X × Y)) {kU : ℕ} (W : X → ProbDist (Fin kU)) (g : Fin kU → Y → Xh)

theorem witnessDist_pmf (x : X) (y : Y) (u : Fin kU) (xh : Xh) :
    (witnessDist P W g).pmf (x, y, u, xh) =
      P.pmf (x, y) * (W x).pmf u * (if xh = g u y then 1 else 0) := rfl

/-- The `(X, Y)`-marginal of the witness is the source law. -/
theorem witnessDist_map_XY : (witnessDist P W g).map (fun t => (t.1, t.2.1)) = P := by
  classical
  refine probDist_eq_of_pmf fun ⟨x, y⟩ => ?_
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [ite_true]
      rw [Fintype.sum_prod_type]
      simp_rw [witnessDist_pmf, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
        ite_true, mul_one, ← Finset.mul_sum, (W x).sum_one, mul_one]
    · intro y' _ hne
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.snd h) hne
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hne
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Markov chain `U - X - Y`: `I(U; Y | X) = 0` for every product-form witness. -/
theorem witness_markov_UXY :
    condMutualInfo ((witnessDist P W g).map (fun t => (t.2.2.1, t.2.1, t.1))) = 0 := by
  classical
  refine condMutualInfo_eq_zero_of_factor _ (fun u x => (W x).pmf u) (fun y x => P.pmf (x, y))
    fun u y x => ?_
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp_rw [witnessDist_pmf]
        simp only [ite_true]
        rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ]
        simp [mul_comm]
      · intro u' _ hne
        refine Finset.sum_eq_zero fun _ _ => ?_
        rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro y' _ hne
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right_iff]; intro h; exact absurd (congrArg (fun t => t.2.1) h) hne
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hne
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg (fun t => t.2.2) h) hne
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Markov chain `X - (U, Y) - X̂`: `I(X; X̂ | U, Y) = 0` for every product-form witness
    (`X̂` is a deterministic function of `(U, Y)`). -/
theorem witness_markov_XUYXh :
    condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.2, (t.2.2.1, t.2.1)))) = 0 := by
  classical
  have hinj : Function.Injective
      (fun t : X × Y × Fin kU × Xh => (t.1, t.2.2.2, (t.2.2.1, t.2.1))) := by
    rintro ⟨x, y, u, xh⟩ ⟨x', y', u', xh'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4; rfl
  refine condMutualInfo_eq_zero_of_factor _ (fun x uy => P.pmf (x, uy.2) * (W x).pmf uy.1)
    (fun xh uy => if xh = g uy.1 uy.2 then 1 else 0) fun x xh uy => ?_
  obtain ⟨u, y⟩ := uy
  have := map_pmf_apply_of_injective (witnessDist P W g) hinj (x, y, u, xh)
  simp only at this
  rw [this, witnessDist_pmf]

/-- The witness distortion is the triple sum `∑ₓ ∑ᵧ ∑ᵤ P(x, y) W(x)(u) d(x, g u y)`. -/
theorem witnessDist_distortion (d : Distortion X Xh) :
    (∑ t : X × Y × Fin kU × Xh, (witnessDist P W g).pmf t * d.dist t.1 t.2.2.2) =
      ∑ x : X, ∑ y : Y, ∑ u : Fin kU, P.pmf (x, y) * (W x).pmf u * d.dist x (g u y) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [witnessDist_pmf, mul_assoc, ← Finset.mul_sum]
  congr 2
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]

/-- **Outer-bound membership of a product-form witness.** -/
theorem mem_cascadeOuterBound_of_witness (hkU : 0 < kU) (d : Distortion X Xh) {D R₁ R₂ : ℝ}
    (h_dist : ∑ x : X, ∑ y : Y, ∑ u : Fin kU, P.pmf (x, y) * (W x).pmf u * d.dist x (g u y) ≤ D)
    (h_R₁ : condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.1, t.2.1))) ≤ R₁)
    (h_R₂ : mutualInfo ((witnessDist P W g).map (fun t => ((t.1, t.2.1), t.2.2.2))) ≤ R₂) :
    (R₁, R₂) ∈ cascadeOuterBound P d D := by
  refine ⟨le_trans (condMutualInfo_nonneg _) h_R₁, le_trans (mutualInfo_nonneg _) h_R₂,
    kU, witnessDist P W g, hkU, witnessDist_map_XY P W g, witness_markov_UXY P W g,
    witness_markov_XUYXh P W g, ?_, h_R₁, h_R₂⟩
  rw [witnessDist_distortion P W g d]
  exact h_dist

end Witness

section Converse

variable {X Y Xh : Type*} [Fintype X] [Fintype Y] [Fintype Xh]

/-- Expected per-letter distortion of the blocklength-`n` cascade code `(enc₁, enc₂, dec)` on
    the i.i.d. source `P` (the quantity `avgD` of `IsCascadeAchievable`). -/
noncomputable def cascadeCodeDist (P : ProbDist (X × Y)) (d : Distortion X Xh) {n M₁ M₂ : ℕ}
    (enc₁ : (Fin n → X) → Fin M₁) (enc₂ : Fin M₁ → (Fin n → Y) → Fin M₂)
    (dec : Fin M₂ → (Fin n → Xh)) : ℝ :=
  ∑ xy : Fin n → X × Y, (∏ i : Fin n, P.pmf (xy i)) *
    ((1 / (n : ℝ)) * ∑ i : Fin n,
      d.dist (xy i).1 (dec (enc₂ (enc₁ (fun j => (xy j).1)) (fun j => (xy j).2)) i))

/-- **Code-level converse** with lower-bound function `Φ`: every blocklength-`n ≥ 1` cascade code
    with at most `2^{n r₁}` first-hop and `2^{n r₂}` second-hop messages has expected
    per-letter distortion at least `Φ r₁ r₂`. -/
def CascadeCodeConverse (P : ProbDist (X × Y)) (d : Distortion X Xh) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (M₁ M₂ : ℕ) (r₁ r₂ : ℝ),
    (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r₁) → (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r₂) →
    ∀ (enc₁ : (Fin n → X) → Fin M₁) (enc₂ : Fin M₁ → (Fin n → Y) → Fin M₂)
      (dec : Fin M₂ → (Fin n → Xh)),
      Φ r₁ r₂ ≤ cascadeCodeDist P d enc₁ enc₂ dec

/-- **Operational glue.** A code-level converse `Φ` with a gap `D + ε < Φ (R₁ + ε) (R₂ + ε)`
    refutes operational achievability of `(R₁, R₂)` at distortion `D`. -/
theorem not_isCascadeAchievable_of_codeConverse {P : ProbDist (X × Y)} {d : Distortion X Xh}
    {Φ : ℝ → ℝ → ℝ} (hconv : CascadeCodeConverse P d Φ) {R₁ R₂ D ε : ℝ} (hε : 0 < ε)
    (hgap : D + ε < Φ (R₁ + ε) (R₂ + ε)) : ¬ IsCascadeAchievable P d R₁ R₂ D := by
  rintro ⟨hR₁, hR₂, h⟩
  obtain ⟨N, hN, hcode⟩ := h ε hε
  obtain ⟨enc₁, enc₂, dec, hD⟩ := hcode N le_rfl
  have h1 := InfoTheory.Known.Certificates.CascadeRateDistortionSideInfo.natMaxFloor_rpow_le
    (n := N) (r := R₁ + ε) (by linarith)
  have h2 := InfoTheory.Known.Certificates.CascadeRateDistortionSideInfo.natMaxFloor_rpow_le
    (n := N) (r := R₂ + ε) (by linarith)
  have hc := hconv N hN _ _ _ _ h1 h2 enc₁ enc₂ dec
  unfold cascadeCodeDist at hc
  linarith

end Converse

/-- **Top of the chain.** A product-form outer-bound witness (W), a code-level converse (C) and a
    numerical gap (G) for one finite source refute the frozen statement. -/
theorem not_statement_of_facts {kX kY kXh kU : ℕ} (hkX : 0 < kX) (hkY : 0 < kY)
    (hkXh : 0 < kXh) (P : ProbDist (Fin kX × Fin kY)) (d : Distortion (Fin kX) (Fin kXh))
    (W : Fin kX → ProbDist (Fin kU)) (g : Fin kU → Fin kY → Fin kXh) (Φ : ℝ → ℝ → ℝ)
    {D R₁ R₂ ε : ℝ}
    (h_dist : ∑ x, ∑ y, ∑ u, P.pmf (x, y) * (W x).pmf u * d.dist x (g u y) ≤ D)
    (h_R₁ : condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.1, t.2.1))) ≤ R₁)
    (h_R₂ : mutualInfo ((witnessDist P W g).map (fun t => ((t.1, t.2.1), t.2.2.2))) ≤ R₂)
    (h_conv : CascadeCodeConverse P d Φ) (hε : 0 < ε)
    (h_gap : D + ε < Φ (R₁ + ε) (R₂ + ε)) :
    ¬ Statement := by
  intro hS
  have hkU : 0 < kU := by
    rcases Nat.eq_zero_or_pos kU with h0 | h0
    · subst h0
      have := (W ⟨0, hkX⟩).sum_one
      simp at this
    · exact h0
  have hmem := mem_cascadeOuterBound_of_witness P W g hkU d h_dist h_R₁ h_R₂
  exact not_isCascadeAchievable_of_codeConverse h_conv hε h_gap
    (hS kX kY kXh hkX hkY hkXh P d D R₁ R₂ hmem)

end InfoTheory.CascadeDisproof

#print axioms InfoTheory.CascadeDisproof.not_statement_of_facts
