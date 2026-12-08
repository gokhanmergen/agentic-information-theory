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

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
