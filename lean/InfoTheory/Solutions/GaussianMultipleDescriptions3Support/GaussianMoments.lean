import InfoTheory.Core.GaussianOperational
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian linear and quadratic exponential moments, including the distortion test. -/

namespace InfoTheory.GaussianMD3Converse

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

lemma gaussian_linear_moment {n : ℕ} (v : Fin n → ℝ) :
    ∫ x, Real.exp (∑ j, v j * x j) ∂awgnNoise n 1 =
      Real.exp ((∑ j, v j ^ 2) / 2) := by
  unfold awgnNoise
  simp only [Real.toNNReal_one]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (j : Fin n) (z : ℝ) => Real.exp (v j * z))]
  rw [Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (v j)
  simpa [mgf] using h

lemma gaussian_square_moment (u : ℝ) (hu : u < 1) :
    ∫ x : ℝ, Real.exp (u * x ^ 2 / 2) ∂gaussianReal 0 1 =
      (Real.sqrt (1 - u))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have heq (x : ℝ) : ((Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-x ^ 2 / 2) *
      Real.exp (u * x ^ 2 / 2) =
      ((Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-((1 - u) / 2) * x ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < 1 - u := by linarith
  have hEq : Real.pi / ((1 - u) / 2) = (2 * Real.pi) / (1 - u) := by
    field_simp
  rw [hEq, Real.sqrt_div (by positivity)]
  have hn : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp


lemma gaussian_block_square_moment {n : ℕ} (u : ℝ) (hu : u < 1) :
    ∫ x, Real.exp (u * (∑ j, x j ^ 2) / 2) ∂awgnNoise n 1 =
      (Real.sqrt (1 - u))⁻¹ ^ n := by
  unfold awgnNoise
  simp only [Real.toNNReal_one]
  simp_rw [Finset.mul_sum, Finset.sum_div, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun z : ℝ => Real.exp (u * z ^ 2 / 2)),
    gaussian_square_moment u hu, Fintype.card_fin]

lemma gaussian_distortion_moment_scalar (a : ℝ) :
    ∫ x, Real.exp ((x ^ 2 - 16 * (x - a) ^ 2) / 2) ∂gaussianReal 0 1 = 1 / 4 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hs : Real.sqrt (2 * Real.pi) = 4 * Real.sqrt (2 * Real.pi * (1 / 16)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have heq (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp ((x ^ 2 - 16 * (x - a) ^ 2) / 2) =
      (1 / 4) * gaussianPDFReal a (1 / 16) x := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, NNReal.coe_div,
      NNReal.coe_ofNat]
    rw [mul_assoc, ← Real.exp_add, hs]
    have he : -(x ^ 2) / 2 + (x ^ 2 - 16 * (x - a) ^ 2) / 2 =
        -((x - a) ^ 2) / (2 * ((1 : ℝ) / 16)) := by ring
    rw [he, mul_inv_rev]
    ring
  simp_rw [smul_eq_mul, heq]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one a (by norm_num), mul_one]

lemma gaussian_distortion_moment {n : ℕ} (a : Fin n → ℝ) :
    ∫ x, Real.exp ((∑ j, (x j ^ 2 - 16 * (x j - a j) ^ 2) / 2)) ∂awgnNoise n 1 =
      (1 / 4) ^ n := by
  unfold awgnNoise
  simp only [Real.toNNReal_one]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun (j : Fin n) (z : ℝ) => Real.exp ((z ^ 2 - 16 * (z - a j) ^ 2) / 2))]
  simp [gaussian_distortion_moment_scalar]

end InfoTheory.GaussianMD3Converse
