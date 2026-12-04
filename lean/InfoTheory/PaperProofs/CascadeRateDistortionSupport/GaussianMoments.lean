import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds

/-!
# Gaussian block moments and entropy

Transport the independently Gaussian coordinate moments to Euclidean space.
The log density is an explicit affine function of the squared norm.
-/

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Every centered Gaussian block has a finite squared Euclidean norm. -/
theorem integrable_gaussianBlock_norm_sq (n : ℕ) (v : ℝ) :
    Integrable (fun x => ‖x‖ ^ 2) (gaussianBlock n v) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : Measurable e := e.measurable
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := by fun_prop
  change Integrable (fun x => ‖x‖ ^ 2) ((InfoTheory.awgnNoise n v).map e)
  apply (integrable_map_measure hg.aestronglyMeasurable he.aemeasurable).2
  change Integrable (fun x : Fin n → ℝ => ‖e x‖ ^ 2) (InfoTheory.awgnNoise n v)
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => InfoTheory.Bridge.integrable_sq_coord_awgnNoise v i)

/-- The expected squared Euclidean norm is the dimension times the variance. -/
theorem integral_gaussianBlock_norm_sq (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ x, ‖x‖ ^ 2 ∂(gaussianBlock n v) = (n : ℝ) * v := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := by fun_prop
  change (∫ x, ‖x‖ ^ 2 ∂((InfoTheory.awgnNoise n v).map e)) = _
  rw [integral_map e.measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [EuclideanSpace.real_norm_sq_eq]
  change (∫ x : Fin n → ℝ, ∑ i, (x i)^2 ∂(InfoTheory.awgnNoise n v)) = _
  rw [integral_finsetSum _ (fun i _ => InfoTheory.Bridge.integrable_sq_coord_awgnNoise v i)]
  simp only [InfoTheory.Bridge.integral_sq_coord_awgnNoise hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The centered Gaussian log-density is absolutely integrable. -/
theorem integrable_gaussianBlock_log_density (n : ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => Real.log (gaussianBlockDensity v x)) (gaussianBlock n v) := by
  simp_rw [cascade_gaussian_density_log hv]
  exact (integrable_const _).sub ((integrable_gaussianBlock_norm_sq n v).div_const _)

/-- The entropy of the block in nats uses the actual Euclidean measure. -/
theorem cascade_gaussianBlock_entropy (n : ℕ) {v : ℝ} (hv : 0 < v) :
    -(∫ x, Real.log (gaussianBlockDensity v x) ∂(gaussianBlock n v)) =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  have hL : Real.log (2 * Real.pi * Real.exp 1 * v) = Real.log (2 * Real.pi * v) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  simp_rw [cascade_gaussian_density_log hv]
  rw [integral_sub (integrable_const _) ((integrable_gaussianBlock_norm_sq n v).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_gaussianBlock_norm_sq n hv.le, hL]
  field_simp [hv.ne']
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
