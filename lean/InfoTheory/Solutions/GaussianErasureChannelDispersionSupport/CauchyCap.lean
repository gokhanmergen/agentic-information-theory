import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real

namespace InfoTheory.Solutions.GaussianErasureChannelDispersion

open ProbabilityTheory

private theorem gaussian_weight_le (z : ℝ) :
    gaussianPDFReal 0 1 z * (1 + 2 * z ^ 2) ≤ 5 := by
  have hexp : 1 + z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    simpa only [add_comm] using Real.add_one_le_exp (z ^ 2 / 2)
  have hpoly : 1 + 2 * z ^ 2 ≤ 5 * Real.exp (z ^ 2 / 2) := by
    linarith [sq_nonneg z]
  have hnorm : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hdensity : gaussianPDFReal 0 1 z ≤ Real.exp (-(z ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [neg_div]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hnorm)
  calc
    _ ≤ Real.exp (-(z ^ 2 / 2)) * (1 + 2 * z ^ 2) :=
      mul_le_mul_of_nonneg_right hdensity (by positivity)
    _ ≤ Real.exp (-(z ^ 2 / 2)) * (5 * Real.exp (z ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = 5 := by rw [Real.exp_neg]; field_simp

/-- Taking the Cauchy scale to be `sqrt (1 + P*h^2)` controls the Gaussian
likelihood ratio with a bound independent of the gain `h`. -/
theorem gaussian_state_scaled_cauchy_factor_le (P h x z : ℝ) (hP : 0 < P) :
    gaussianPDFReal 0 1 z * (1 + ((h * x + z) / Real.sqrt (1 + P * h ^ 2)) ^ 2) ≤
      5 * (1 + 2 * x ^ 2 / P) := by
  let s := 1 + P * h ^ 2
  have hPs : 0 ≤ P * h ^ 2 := mul_nonneg hP.le (sq_nonneg h)
  have hs : 0 < s := by dsimp [s]; linarith
  have hx : (h * x) ^ 2 / s ≤ x ^ 2 / P := by
    rw [div_le_div_iff₀ hs hP]
    dsimp [s]
    nlinarith only [sq_nonneg x]
  have hz : z ^ 2 / s ≤ z ^ 2 := by
    rw [div_le_iff₀ hs]
    dsimp [s]
    nlinarith only [mul_nonneg (sq_nonneg z) hPs]
  have hsum : (h * x + z) ^ 2 ≤ 2 * (h * x) ^ 2 + 2 * z ^ 2 := by
    nlinarith only [sq_nonneg (h * x - z)]
  have hscaled : ((h * x + z) / Real.sqrt s) ^ 2 ≤ 2 * (x ^ 2 / P) + 2 * z ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    exact (div_le_div_of_nonneg_right hsum hs.le).trans (by rw [add_div, mul_div_assoc, mul_div_assoc]; linarith)
  have hprod : 0 ≤ (2 * (x ^ 2 / P)) * (2 * z ^ 2) := by positivity
  have hfactor : 1 + ((h * x + z) / Real.sqrt s) ^ 2 ≤
      (1 + 2 * (x ^ 2 / P)) * (1 + 2 * z ^ 2) := by
    nlinarith only [hscaled, hprod]
  change gaussianPDFReal 0 1 z * (1 + ((h * x + z) / Real.sqrt s) ^ 2) ≤ _
  calc
    _ ≤ gaussianPDFReal 0 1 z * ((1 + 2 * (x ^ 2 / P)) * (1 + 2 * z ^ 2)) :=
      mul_le_mul_of_nonneg_left hfactor (gaussianPDFReal_nonneg _ _ _)
    _ = gaussianPDFReal 0 1 z * (1 + 2 * z ^ 2) * (1 + 2 * (x ^ 2 / P)) := by ring
    _ ≤ 5 * (1 + 2 * x ^ 2 / P) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (gaussian_weight_le z) (by positivity)

end InfoTheory.Solutions.GaussianErasureChannelDispersion
