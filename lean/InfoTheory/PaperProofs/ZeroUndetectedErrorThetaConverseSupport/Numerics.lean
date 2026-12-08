import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact arithmetic certificates for the numerical separation margins. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private theorem log_two_lower : (6931471 / 10000000 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_five_fourths_upper : Real.log (5 / 4) < (2231436 / 10000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1 / 9 : ℝ)) (by norm_num) 6
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [h.2]

private theorem log_golden_lower : (4812115 / 10000000 : ℝ) < Real.log ((Real.sqrt 5 + 1) / 2) := by
  let x : ℝ := 2360679 / 10000000
  have hs : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hrat : (1 + x) / (1 - x) ≤ (Real.sqrt 5 + 1) / 2 := by
    have h₂ : (22360679 / 10000000 : ℝ) ≤ Real.sqrt 5 := by
      apply nonneg_le_nonneg_of_sq_le_sq hs
      nlinarith [hsq]
    dsimp [x]
    norm_num at *
    linarith
  have h := Real.sum_range_le_log_div (x := x) (by norm_num [x]) (by norm_num [x]) 7
  have hl := Real.log_le_log (by norm_num [x]) hrat
  norm_num [x, Finset.sum_range_succ] at h
  linarith

/-- The proposed closed-form pentagon value is strictly below 1.154022 bits.
All three logarithms are bounded with explicit rational Taylor estimates. -/
theorem pentagon_expression_lt :
    (1/2 : ℝ) * log2 5 - (1/100 : ℝ) * log2 ((Real.sqrt 5 + 1) / 2) <
      (1154022 / 1000000 : ℝ) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = 2^2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  unfold log2
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_lt_iff₀ h2, h5]
  linarith [log_two_lower, log_five_fourths_upper, log_golden_lower]

/-- Integer certificate used in the pentagon comparison with blocked rank flags. -/
theorem pentagon_rank_gap_integer :
    (5 : ℕ)^100 * 99^99 * 1000^100 > 2^108 * 100^99 * 150 * 2237^99 * 1382 := by
  norm_num

/-- Integer certificate used in the Schläfli complement comparison. -/
theorem schlafli_rank_gap_integer :
    (9 : ℕ)^199 * 199^199 > 2^58 * 7^199 * 200^200 * 27 := by
  norm_num


private theorem log_two_upper : Real.log 2 < (6931472 / 10000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1 / 3 : ℝ)) (by norm_num) 8
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [h.2]

private theorem log_five_fourths_lower : (2231435 / 10000000 : ℝ) < Real.log (5 / 4) := by
  have h := Real.sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_hundred_eq : Real.log 100 = 6 * Real.log 2 + 2 * Real.log (5 / 4) := by
  rw [show (100 : ℝ) = 2^6 * (5 / 4)^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  norm_num

private theorem binaryEntropy_small_upper (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    binaryEntropy p * Real.log 2 ≤ p * Real.log (1 / p) + p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  have h := Real.log_le_sub_one_of_pos (div_pos one_pos hq)
  have hm := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at hm
  rw [one_div, Real.log_inv] at hm ⊢
  simp only [binaryEntropy, negPLogP, if_neg hp.not_ge, if_neg hq.not_ge, log2]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  linarith

/-- The blocked-rank expression for the noisy pentagon exceeds the certified
theta ceiling by more than eight hundredths of a bit. -/
theorem pentagon_rank_expression_gt :
    (1154022 / 1000000 : ℝ) + 8/100 <
      log2 (5 / 2) - binaryEntropy (1/100) - (1/100 : ℝ) * log2 (3/2) := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : (1.3215 : ℝ) < log2 (5/2) := by
    unfold log2
    rw [lt_div_iff₀ h₂, show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_five_fourths_lower, log_two_upper]
  have hh : binaryEntropy (1/100) < (0.081 : ℝ) := by
    have h := binaryEntropy_small_upper (1/100) (by norm_num) (by norm_num)
    norm_num only [one_div_div] at h
    rw [log_hundred_eq] at h
    apply (lt_of_mul_lt_mul_right _ h₂.le)
    linarith [log_two_upper, log_two_lower, log_five_fourths_upper]
  have hr : log2 (3/2) < (0.6 : ℝ) := by
    have h := Real.log_lt_log
      (show (0 : ℝ) < (3 / 2)^5 by norm_num) (show (3 / 2 : ℝ)^5 < 2^3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    unfold log2
    rw [div_lt_iff₀ h₂]
    norm_num at h
    linarith
  linarith


private theorem log_three_bounds : (1.098612 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.098613 := by
  have h := Real.sum_range_sub_log_div_le (x := (1 / 2 : ℝ)) (by norm_num) 12
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

private theorem log_eight_sevenths_lower : (0.1335313 : ℝ) < Real.log (8 / 7) := by
  have h := Real.sum_range_le_log_div (x := (1 / 15 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The analytic lower theta expression for the Schläfli complement exceeds
the rank-flag upper expression by more than 0.29 bits. -/
theorem schlafli_expressions_separated :
    (199/200 : ℝ) * log2 7 + (1/200 : ℝ) * log2 27 + 29/100 <
      (199/200 : ℝ) * log2 9 - binaryEntropy (1/200) := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₃lo : (1.58495 : ℝ) < log2 3 := by
    unfold log2
    rw [lt_div_iff₀ h₂]
    linarith [log_three_bounds.1, log_two_upper]
  have h₃hi : log2 3 < (1.58497 : ℝ) := by
    unfold log2
    rw [div_lt_iff₀ h₂]
    linarith [log_three_bounds.2, log_two_lower]
  have h₇ : log2 7 < (2.808 : ℝ) := by
    have he : Real.log 7 = 3 * Real.log 2 - Real.log (8/7) := by
      rw [show (7 : ℝ) = 2^3 / (8/7) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    unfold log2
    rw [div_lt_iff₀ h₂, he]
    linarith [log_eight_sevenths_lower, log_two_upper]
  have hh : binaryEntropy (1/200) < (0.0455 : ℝ) := by
    have h := binaryEntropy_small_upper (1/200) (by norm_num) (by norm_num)
    have he : Real.log 200 = 7 * Real.log 2 + 2 * Real.log (5 / 4) := by
      rw [show (200 : ℝ) = 2 * 100 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_hundred_eq]
      ring
    norm_num only [one_div_div] at h
    rw [he] at h
    apply (lt_of_mul_lt_mul_right _ h₂.le)
    linarith [log_two_upper, log_two_lower, log_five_fourths_upper]
  have h₉ : log2 9 = 2 * log2 3 := by
    unfold log2
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
    ring
  have h₂₇ : log2 27 = 3 * log2 3 := by
    unfold log2
    rw [show (27 : ℝ) = 3^3 by norm_num, Real.log_pow]
    norm_num
    ring
  rw [h₉, h₂₇]
  linarith

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
