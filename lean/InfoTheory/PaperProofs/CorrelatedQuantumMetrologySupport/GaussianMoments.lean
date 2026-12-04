import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianChannel
import Mathlib.MeasureTheory.Function.L2Space

/-! First and second moments of the exact product density in the Gaussian metrology dilation. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K]

private theorem integrable_standardGaussian_weighted_pow (n : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ n) volume := by
  have hLp := memLp_id_gaussianReal' (μ := 0) (v := 1) (p := (n : ℝ≥0∞)) (by simp)
  have hReal := MemLp.integrable_norm_pow' (p := n) hLp
  have hp : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
    hReal.mono' (by fun_prop) (ae_of_all _ fun x => by simp only [id_eq, norm_pow]; exact le_rfl)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hp
  have hw := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => gaussianPDF_lt_top)).mp hp
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hw

private theorem integral_standardGaussian_weighted_pow_one :
    (∫ x : ℝ, gaussianPDFReal 0 1 x * x) = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  exact h

private theorem integral_standardGaussian_weighted_pow_two :
    (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  exact h

private def gaussianCoordinateDegree [DecidableEq K] (i k : K) : ℕ :=
  if k = i then 1 else 0

private theorem gaussianCoordinateDegree_product [DecidableEq K] (i : K) (ξ : K → ℝ) :
    (∏ k, ξ k ^ gaussianCoordinateDegree i k) = ξ i := by
  calc
    _ = ∏ k, (if k = i then ξ k else 1) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i <;> simp [gaussianCoordinateDegree, hk]
    _ = _ := Fintype.prod_ite_eq' i ξ

theorem integrable_diagonalGaussian_coordinate (i : K) :
    Integrable (fun ξ : K → ℝ => diagonalGaussianDensity ξ * ξ i) volume := by
  classical
  have he (ξ : K → ℝ) : diagonalGaussianDensity ξ * ξ i =
      ∏ k, gaussianPDFReal 0 1 (ξ k) * ξ k ^ gaussianCoordinateDegree i k := by
    rw [Finset.prod_mul_distrib, gaussianCoordinateDegree_product]
    rfl
  simp_rw [he]
  exact Integrable.fintype_prod (μ := fun _ : K => (volume : Measure ℝ))
    (f := fun k x => gaussianPDFReal 0 1 x * x ^ gaussianCoordinateDegree i k)
    (fun k => integrable_standardGaussian_weighted_pow (gaussianCoordinateDegree i k))

/-- Every coordinate of the finite product Gaussian has mean zero. -/
theorem integral_diagonalGaussian_coordinate (i : K) :
    (∫ ξ : K → ℝ, diagonalGaussianDensity ξ * ξ i) = 0 := by
  classical
  have he (ξ : K → ℝ) : diagonalGaussianDensity ξ * ξ i =
      ∏ k, gaussianPDFReal 0 1 (ξ k) * ξ k ^ gaussianCoordinateDegree i k := by
    rw [Finset.prod_mul_distrib, gaussianCoordinateDegree_product]
    rfl
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun k (x : ℝ) =>
    gaussianPDFReal 0 1 x * x ^ gaussianCoordinateDegree i k)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa [gaussianCoordinateDegree] using
    integral_standardGaussian_weighted_pow_one

private theorem gaussianCoordinatePairProduct [DecidableEq K] (i j : K) (ξ : K → ℝ) :
    diagonalGaussianDensity ξ * (ξ i * ξ j) =
      ∏ k, gaussianPDFReal 0 1 (ξ k) *
        ξ k ^ (gaussianCoordinateDegree i k + gaussianCoordinateDegree j k) := by
  simp only [pow_add, Finset.prod_mul_distrib, gaussianCoordinateDegree_product,
    diagonalGaussianDensity]

theorem integrable_diagonalGaussian_coordinate_pair (i j : K) :
    Integrable (fun ξ : K → ℝ => diagonalGaussianDensity ξ * (ξ i * ξ j)) volume := by
  classical
  simp_rw [gaussianCoordinatePairProduct i j]
  exact Integrable.fintype_prod (μ := fun _ : K => (volume : Measure ℝ))
    (f := fun k x => gaussianPDFReal 0 1 x * x ^
      (gaussianCoordinateDegree i k + gaussianCoordinateDegree j k))
    (fun k => integrable_standardGaussian_weighted_pow
      (gaussianCoordinateDegree i k + gaussianCoordinateDegree j k))

/-- The second moments of the exact product Gaussian form the identity matrix. -/
theorem integral_diagonalGaussian_coordinate_pair [DecidableEq K] (i j : K) :
    (∫ ξ : K → ℝ, diagonalGaussianDensity ξ * (ξ i * ξ j)) = if i = j then 1 else 0 := by
  simp_rw [gaussianCoordinatePairProduct i j]
  rw [integral_fintype_prod_volume_eq_prod (fun k (x : ℝ) =>
    gaussianPDFReal 0 1 x * x ^ (gaussianCoordinateDegree i k + gaussianCoordinateDegree j k))]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, eq_self]
    refine Finset.prod_eq_one (fun k _ => ?_)
    by_cases hki : k = i
    · subst k
      simpa [gaussianCoordinateDegree] using
        integral_standardGaussian_weighted_pow_two
    · simpa [gaussianCoordinateDegree, hki] using
        (integral_gaussianPDFReal_eq_one (0 : ℝ) (v := 1) one_ne_zero)
  · rw [ite_eq_right hij]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa [gaussianCoordinateDegree, hij] using
      integral_standardGaussian_weighted_pow_one

theorem integrable_diagonalGaussian_linear (a : K → ℝ) :
    Integrable (fun ξ : K → ℝ => diagonalGaussianDensity ξ * ∑ i, a i * ξ i) volume := by
  simp only [Finset.mul_sum]
  have he (ξ : K → ℝ) (i : K) : diagonalGaussianDensity ξ * (a i * ξ i) =
      a i * (diagonalGaussianDensity ξ * ξ i) := by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => (integrable_diagonalGaussian_coordinate i).const_mul _

theorem integrable_diagonalGaussian_linear_sq (a : K → ℝ) :
    Integrable (fun ξ : K → ℝ => diagonalGaussianDensity ξ * (∑ i, a i * ξ i)^2) volume := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  have he (ξ : K → ℝ) (i j : K) :
      diagonalGaussianDensity ξ * (a i * ξ i * (a j * ξ j)) =
        (a i * a j) * (diagonalGaussianDensity ξ * (ξ i * ξ j)) := by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    (integrable_diagonalGaussian_coordinate_pair i j).const_mul _

/-- A real linear combination of coordinates has mean zero in the exact dilation density. -/
theorem integral_diagonalGaussian_linear (a : K → ℝ) :
    (∫ ξ : K → ℝ, diagonalGaussianDensity ξ * ∑ i, a i * ξ i) = 0 := by
  simp only [Finset.mul_sum]
  have he (ξ : K → ℝ) (i : K) : diagonalGaussianDensity ξ * (a i * ξ i) =
      a i * (diagonalGaussianDensity ξ * ξ i) := by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_diagonalGaussian_coordinate, mul_zero,
      Finset.sum_const_zero]
  · intro i _
    exact (integrable_diagonalGaussian_coordinate i).const_mul _

/-- A linear combination has second moment equal to the squared Euclidean norm of its coefficients. -/
theorem integral_diagonalGaussian_linear_sq (a : K → ℝ) :
    (∫ ξ : K → ℝ, diagonalGaussianDensity ξ * (∑ i, a i * ξ i)^2) = ∑ i, (a i)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  have he (ξ : K → ℝ) (i j : K) :
      diagonalGaussianDensity ξ * (a i * ξ i * (a j * ξ j)) =
        (a i * a j) * (diagonalGaussianDensity ξ * (ξ i * ξ j)) := by ring
  simp_rw [he]
  have hint (i j : K) : Integrable
      (fun ξ : K → ℝ => (a i * a j) * (diagonalGaussianDensity ξ * (ξ i * ξ j))) volume :=
    (integrable_diagonalGaussian_coordinate_pair i j).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint j i))]
  simp_rw [integral_finsetSum _ (fun j _ => hint j _), integral_const_mul,
    integral_diagonalGaussian_coordinate_pair, mul_ite, mul_zero, mul_one]
  simp


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
