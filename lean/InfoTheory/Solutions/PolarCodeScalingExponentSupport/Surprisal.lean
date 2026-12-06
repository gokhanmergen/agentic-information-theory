import InfoTheory.Core

/-!
# A uniform exponential moment for binary surprisal

Reliability labels may have arbitrarily small crossover probabilities.
Weighting the Taylor remainder by the probability of each binary outcome
gives one constant valid for every label distribution.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem exp_taylor_uniform (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  by_cases hsmall : |x| ≤ 1
  · have hremainder := (le_abs_self (Real.exp x - 1 - x)).trans
      (Real.abs_exp_sub_one_sub_id_le hsmall)
    have hgrowth : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
      le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
    linarith
  · by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hsmall ⊢
      have hsq : 1 ≤ x ^ 2 := by nlinarith
      have hgrowth : Real.exp x ≤ x ^ 2 * Real.exp x :=
        le_mul_of_one_le_left (Real.exp_nonneg x) hsq
      linarith
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [abs_of_neg hx'] at hsmall
      have hsq : -x ≤ x ^ 2 := by nlinarith
      have hgrowth : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
        le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
      have hexp := Real.exp_le_one_iff.mpr hx'.le
      linarith

private theorem square_mul_decay_le (s : ℝ) (hs : 0 ≤ s) :
    s ^ 2 * Real.exp (-s / 2) ≤ 16 := by
  have hquarter : s / 4 ≤ Real.exp (s / 4) := by
    linarith [Real.add_one_le_exp (s / 4)]
  have hsq := mul_le_mul hquarter hquarter (by positivity : 0 ≤ s / 4)
    (Real.exp_nonneg (s / 4))
  have heq : Real.exp (s / 4) * Real.exp (s / 4) = Real.exp (s / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at hsq
  have h := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-s / 2))
  rw [← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero] at h
  nlinarith

private theorem weighted_centered_surprisal_le {p μ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    p * (-Real.log p - μ) ^ 2 * Real.exp (|-Real.log p - μ| / 2) ≤
      34 * Real.exp (1 / 2) := by
  rcases hp₀.eq_or_lt with rfl | hp
  · simp only [zero_mul]
    positivity
  let s := -Real.log p
  have hs : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hp.le hp₁)
  have habs : |s - μ| ≤ s + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : (s - μ) ^ 2 ≤ 2 * (s ^ 2 + 1) := by
    nlinarith [sq_nonneg (s + μ), mul_nonneg hμ₀ (sub_nonneg.mpr hμ₁)]
  have heq : p * Real.exp ((s + 1) / 2) =
      Real.exp (-s / 2) * Real.exp (1 / 2) := by
    have hpExp : Real.exp (-s) = p := by simpa [s] using Real.exp_log hp
    rw [← hpExp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hdecay : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change p * (s - μ) ^ 2 * Real.exp (|s - μ| / 2) ≤ _
  calc
    _ ≤ p * (2 * (s ^ 2 + 1)) * Real.exp ((s + 1) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq hp.le)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
        (mul_nonneg hp.le (by positivity))
    _ = 2 * (s ^ 2 * Real.exp (-s / 2) + Real.exp (-s / 2)) * Real.exp (1 / 2) := by
      calc
        _ = 2 * (s ^ 2 + 1) * (p * Real.exp ((s + 1) / 2)) := by ring
        _ = _ := by rw [heq]; ring
    _ ≤ _ := by
      gcongr
      linarith [square_mul_decay_le s hs]

/-- A common moment bound, in natural-log units, for finite mixtures of
binary distributions. Zero-probability outcomes make zero contribution. -/
theorem binary_surprisal_mgf_card_two {L B : Type*} [Fintype L] [Fintype B]
    (hB : Fintype.card B = 2) (Q : ProbDist L)
    (P : L → ProbDist B) {μ t : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (ht : |t| ≤ 1 / 2) :
    (∑ l, Q.pmf l * ∑ b, (P l).pmf b * Real.exp (t * (-Real.log ((P l).pmf b) - μ))) ≤
      Real.exp ((68 * Real.exp (1 / 2)) * t ^ 2) := by
  let z (l : L) (b : B) := -Real.log ((P l).pmf b) - μ
  have hterm (l : L) (b : B) :
      (P l).pmf b * Real.exp (t * z l b) ≤
        (P l).pmf b * (1 + t * z l b) + (34 * Real.exp (1 / 2)) * t ^ 2 := by
    let p := (P l).pmf b
    have hp₀ : 0 ≤ p := (P l).nonneg b
    have hp₁ : p ≤ 1 := by
      rw [← (P l).sum_one]
      exact Finset.single_le_sum (fun b _ => (P l).nonneg b) (Finset.mem_univ b)
    have hrem := weighted_centered_surprisal_le hp₀ hp₁ hμ₀ hμ₁
    have habs : |t * z l b| ≤ |z l b| / 2 := by
      rw [abs_mul, div_eq_mul_inv, mul_comm |z l b|]
      exact mul_le_mul_of_nonneg_right (by simpa using ht) (abs_nonneg _)
    change p * Real.exp (t * z l b) ≤ _
    calc
      _ ≤ p * (1 + t * z l b + (t * z l b) ^ 2 * Real.exp |t * z l b|) :=
        mul_le_mul_of_nonneg_left (exp_taylor_uniform _) hp₀
      _ ≤ p * (1 + t * z l b + (t * z l b) ^ 2 * Real.exp (|z l b| / 2)) := by gcongr
      _ = p * (1 + t * z l b) +
          (p * z l b ^ 2 * Real.exp (|z l b| / 2)) * t ^ 2 := by ring
      _ ≤ _ := add_le_add (le_refl (p * (1 + t * z l b)))
        (mul_le_mul_of_nonneg_right hrem (sq_nonneg t))
  have hlinear (l : L) :
      (∑ b, (P l).pmf b * (1 + t * z l b)) =
        1 + t * ((∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) - μ) := by
    simp only [z, mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm ((P l).pmf _) t, ← Finset.mul_sum, ← Finset.sum_mul,
      (P l).sum_one, one_mul]
  have hsum (l : L) :
      (∑ b, (P l).pmf b * Real.exp (t * z l b)) ≤
        1 + t * ((∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) - μ) +
          (68 * Real.exp (1 / 2)) * t ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => hterm l b).trans_eq ?_
    rw [Finset.sum_add_distrib, hlinear]
    simp only [Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hsum l) (Q.nonneg l)).trans ?_
  simp only [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (Q.pmf _) t]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    Q.sum_one, hmean, one_mul, one_mul, sub_self, add_zero]
  simpa only [add_comm] using Real.add_one_le_exp ((68 * Real.exp (1 / 2)) * t ^ 2)

theorem binary_surprisal_mgf {L : Type*} [Fintype L] (Q : ProbDist L)
    (P : L → ProbDist Bool) {μ t : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (ht : |t| ≤ 1 / 2) :
    (∑ l, Q.pmf l * ∑ b, (P l).pmf b * Real.exp (t * (-Real.log ((P l).pmf b) - μ))) ≤
      Real.exp ((68 * Real.exp (1 / 2)) * t ^ 2) :=
  binary_surprisal_mgf_card_two Fintype.card_bool Q P hμ₀ hμ₁ hmean ht

run_cmd do
  for decl in [``binary_surprisal_mgf_card_two, ``binary_surprisal_mgf] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
