import Mathlib

/-!
# Two convex-geometry lemmas behind "co-r.e. membership ⇒ co-r.e. closed" for `Γ̄*_n`

These are the two finite/geometric ingredients used to turn a semi-decision procedure for
*non-membership of rational points* in the almost-entropic cone into an enumeration of rational
open balls exhausting its complement.

* `shadow_disjoint` : if `K` is convex and contains the ball `B(u₀, ρ)`, and `y ∉ K`, then for
  every `s > 0` the ball `B(y + s • (y - u₀), s * ρ)` misses `K`.
* `rep` : (Möbius inversion) every set function `u` with `u ∅ = 0` on a finite ground set
  `α` equals `∑ S, lam u S • r S`, where `r S A = 1` if `A ∩ S ≠ ∅` and `0` otherwise
  (`r S` is the entropy vector, in bits, of one uniform bit shared by the variables in `S`).
* `lam_pos` : if `|u A - u₀ A| < 2^{-(|α|+1)}` for all `A`, where
  `u₀ A = 2^{|α|} - 2^{|α \ A|}`, then every coefficient `lam u S` with `S ≠ ∅` is positive.

Together, the sup-norm ball of radius `2^{-(n+1)}` around `u₀` lies in the open cone spanned by
the entropic vectors `r S`, hence in the almost-entropic cone `Γ̄*_n`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.NetworkCodingAlmostEntropicCoRE

/-! ## The shadow lemma -/

theorem shadow_disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {u₀ y : E} {ρ s : ℝ}
    (hball : Metric.ball u₀ ρ ⊆ K) (hy : y ∉ K) (hs : 0 < s) :
    ∀ z ∈ Metric.ball (y + s • (y - u₀)) (s * ρ), z ∉ K := by
  intro z hz hzK
  apply hy
  set w : E := z - (y + s • (y - u₀)) with hw
  have hwn : ‖w‖ < s * ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
  set b : E := u₀ - s⁻¹ • w with hb
  have hbK : b ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hb, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    rw [inv_mul_lt_iff₀ hs]; exact hwn
  have h1 : (0 : ℝ) ≤ (1 + s)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ s / (1 + s) := by positivity
  have h3 : (1 + s)⁻¹ + s / (1 + s) = 1 := by field_simp
  have hcomb := hK hzK hbK h1 h2 h3
  have hz' : z = y + s • (y - u₀) + w := by rw [hw]; abel
  have key : (1 + s)⁻¹ • z + (s / (1 + s)) • b = y := by
    have hne : (1 + s) ≠ 0 := by positivity
    have hsne : s ≠ 0 := hs.ne'
    apply smul_right_injective E hne
    simp only
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul,
      show (1 + s) * (s / (1 + s)) = s by field_simp, hb, smul_sub, smul_smul,
      mul_inv_cancel₀ hsne, one_smul, hz']
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [← key]; exact hcomb

/-! ## Möbius inversion for the "meets `S`" basis -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `r S A = 1` iff `A` meets `S`: the entropy vector (in bits) of a uniform bit shared by the
variables indexed by `S` (all others constant). -/
noncomputable def r (S A : Finset α) : ℝ := if (A ∩ S).Nonempty then 1 else 0

/-- `phi u B = u(univ) - u(univ \ B)`. -/
def phi (u : Finset α → ℝ) (B : Finset α) : ℝ := u univ - u (univ \ B)

/-- Möbius coefficients. -/
def lam (u : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * phi u B

omit [Fintype α] in
lemma alt_sum_powerset (X : Finset α) :
    ∑ C ∈ X.powerset, (-1 : ℝ) ^ C.card = if X = ∅ then 1 else 0 := by
  have := Finset.sum_powerset_neg_one_pow_card (x := X)
  have h := congrArg (fun z : ℤ => (z : ℝ)) this
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [h]; split_ifs <;> simp

lemma inner_sum {B T : Finset α} (h : B ⊆ T) :
    ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card =
      if B = T then 1 else 0 := by
  have hbij : ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card =
      ∑ C ∈ (T \ B).powerset, (-1 : ℝ) ^ C.card := by
    refine Finset.sum_nbij' (fun S => S \ B) (fun C => B ∪ C) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro C hC
      simp only [mem_filter, mem_powerset] at hC ⊢
      exact ⟨union_subset h (hC.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro C hC
      simp only [mem_powerset] at hC
      show (B ∪ C) \ B = C
      rw [union_sdiff_left]
      apply sdiff_eq_self_of_disjoint
      exact disjoint_of_subset_left (hC.trans subset_rfl) disjoint_sdiff_self_left
    · intro S _; rfl
  rw [hbij, alt_sum_powerset]
  have : (T \ B = ∅) ↔ B = T := by
    constructor
    · intro he; exact Subset.antisymm h (sdiff_eq_empty_iff_subset.mp he)
    · intro he; rw [he, sdiff_self]; rfl
  simp only [this]

theorem moebius (φ : Finset α → ℝ) (T : Finset α) :
    ∑ S ∈ T.powerset, ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * φ B = φ T := by
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun B => T.powerset.filter (fun S => B ⊆ S))]
  · have : ∀ B ∈ T.powerset,
        ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card * φ B =
          if B = T then φ T else 0 := by
      intro B hB
      rw [← Finset.sum_mul, inner_sum (mem_powerset.mp hB)]
      split_ifs with hBT
      · rw [hBT, one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' T.powerset T]
    simp
  · intro S B
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

lemma r_eq (S A : Finset α) : r S A = 1 - if S ⊆ univ \ A then 1 else 0 := by
  unfold r
  have : (A ∩ S).Nonempty ↔ ¬ S ⊆ univ \ A := by
    rw [← not_iff_not, not_nonempty_iff_eq_empty, not_not, subset_sdiff]
    simp [disjoint_iff_inter_eq_empty, inter_comm]
  by_cases h : S ⊆ univ \ A
  · have : ¬ (A ∩ S).Nonempty := by rw [this]; simpa using h
    simp [this, h]
  · have : (A ∩ S).Nonempty := by rw [this]; exact h
    simp [this, h]

/-- Möbius representation: `u = ∑_S lam u S • r S` whenever `u ∅ = 0`. -/
theorem rep (u : Finset α → ℝ) (h0 : u ∅ = 0) (A : Finset α) :
    ∑ S ∈ (univ : Finset α).powerset, lam u S * r S A = u A := by
  simp_rw [r_eq, mul_sub, mul_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hf : (univ : Finset α).powerset.filter (fun S => S ⊆ univ \ A) = (univ \ A).powerset := by
    ext S; simp
  rw [hf]
  unfold lam
  rw [moebius (phi u) univ, moebius (phi u) (univ \ A)]
  unfold phi
  simp [h0, sdiff_sdiff_right_self]

/-- The centre `u₀ A = 2^{|α|} - 2^{|α \ A|}` (equal to `∑_S r S A`). -/
def u₀ (A : Finset α) : ℝ := (2 : ℝ) ^ Fintype.card α - 2 ^ (univ \ A).card

lemma phi_u₀ (B : Finset α) : phi u₀ B = 2 ^ B.card - 1 := by
  unfold phi u₀
  simp [sdiff_sdiff_right_self]

lemma lam_u₀ {S : Finset α} (hS : S.Nonempty) : lam u₀ S = 1 := by
  unfold lam
  simp_rw [phi_u₀, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib]
  have hA : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * 2 ^ B.card = 1 := by
    have := Finset.prod_add (fun _ : α => (2 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const] at this
    rw [show (2 : ℝ) + -1 = 1 by norm_num, one_pow] at this
    exact (Finset.sum_congr rfl (fun B _ => mul_comm _ _)).trans this.symm
  have hB : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card = 0 := by
    have := Finset.prod_add (fun _ : α => (1 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const, one_pow, one_mul] at this
    rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_ne_zero.mpr hS)] at this
    rw [← this]
  rw [hA, hB, sub_zero]

/-- Interior ball: within sup-distance `< 2^{-(|α|+1)}` of `u₀`, every Möbius coefficient on a
nonempty set is positive, so `u` lies in the open cone spanned by the entropic vectors `r S`. -/
theorem lam_pos (u : Finset α → ℝ) {ε : ℝ}
    (hε : ε * 2 ^ (Fintype.card α + 1) < 1)
    (hu : ∀ A, |u A - u₀ A| ≤ ε) {S : Finset α} (hS : S.Nonempty) : 0 < lam u S := by
  have hdiff : |lam u S - lam u₀ S| ≤ 2 ^ (Fintype.card α + 1) * ε := by
    unfold lam
    rw [← Finset.sum_sub_distrib]
    calc |∑ B ∈ S.powerset, ((-1 : ℝ) ^ (S \ B).card * phi u B -
            (-1 : ℝ) ^ (S \ B).card * phi u₀ B)|
        ≤ ∑ B ∈ S.powerset, |(-1 : ℝ) ^ (S \ B).card * phi u B -
            (-1 : ℝ) ^ (S \ B).card * phi u₀ B| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B ∈ S.powerset, 2 * ε := by
          apply Finset.sum_le_sum; intro B _
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          unfold phi
          have h1 := hu univ
          have h2 := hu (univ \ B)
          calc |u univ - u (univ \ B) - (u₀ univ - u₀ (univ \ B))|
              = |(u univ - u₀ univ) - (u (univ \ B) - u₀ (univ \ B))| := by ring_nf
            _ ≤ |u univ - u₀ univ| + |u (univ \ B) - u₀ (univ \ B)| := abs_sub _ _
            _ ≤ 2 * ε := by linarith
      _ = 2 ^ S.card * (2 * ε) := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ Fintype.card α * (2 * ε) := by
          have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hu ∅)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact pow_le_pow_right₀ (by norm_num) (card_le_univ S)
      _ = 2 ^ (Fintype.card α + 1) * ε := by ring
  rw [lam_u₀ hS] at hdiff
  have := (abs_le.mp hdiff).1
  linarith [mul_comm ε (2 ^ (Fintype.card α + 1) : ℝ)]

run_cmd do
  for result in #[``shadow_disjoint, ``moebius, ``rep, ``lam_u₀, ``lam_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NetworkCodingAlmostEntropicCoRE
