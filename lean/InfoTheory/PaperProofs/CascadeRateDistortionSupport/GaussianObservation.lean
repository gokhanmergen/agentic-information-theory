import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianPosterior
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.PosteriorChangeOfVariables

/-!
# The observation-coordinate posterior and its output law

This module uses the same variance as the operational cascade. It relates
the Gaussian density of the side information, restricted by an encoder
cell, to the tilted posterior, and states the resulting entropy identity.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianObservationJacobian_pos (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (y : E) :
    0 < (fderiv ℝ (gaussianObservationMean A v) y).det := by
  rw [gaussianObservationMean_det A hv hA]
  exact mul_pos (pow_pos (inv_pos.mpr hv) _) (gaussianCellCovariance_det_pos A
    (by positivity : 0 < (1+v⁻¹)/2) hA (v⁻¹ • y))

/-- The exact conditioned mean is a global smooth diffeomorphism onto its open image. -/
theorem gaussianObservationMean_diffeomorphism (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) :
    IsOpen (range (gaussianObservationMean A v)) ∧
    ContDiffOn ℝ ∞ (gaussianObservationMean_embedding A hv hA).invFun
      (range (gaussianObservationMean A v)) := by
  have hc := gaussianObservationMean_contDiff A hv hA
  exact smooth_inverse_of_injective_derivative (gaussianObservationMean_embedding A hv hA) hc
    (fderiv ℝ (gaussianObservationMean A v)) (fun y => (hc.differentiable (by simp) y).hasFDerivAt)
    (fun y => (gaussianObservationJacobian_pos A hv hA y).ne')

/-- The entropy identity for the posterior map in observation coordinates.
Writing the Jacobian in terms of the covariance extracts the exact additive
term (-n\log(v)). The two integrability hypotheses are those needed for
the change of variables, separately from establishing them for the source. -/
theorem gaussianObservationMean_entropy (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (p : E → ℝ) (hp : ∀ x, 0 < p x) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
    let f := gaussianObservationMean A v
    let C := fun y : E => gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
    let q := posteriorPushDensity (gaussianObservationMean_embedding A hv hA) (fderiv ℝ f) p
    IsProbabilityMeasure μ →
    Integrable (fun x => Real.log (p x)) μ →
    Integrable (fun x => Real.log (C x).det) μ →
    μ.map f = volume.withDensity (fun x => ENNReal.ofReal (q x)) ∧
    Integrable (fun x => Real.log (q x)) (μ.map f) ∧
    -(∫ x, Real.log (q x) ∂(μ.map f)) =
      -(∫ x, Real.log (p x) ∂μ) + (∫ x, Real.log (C x).det ∂μ) -
        (Module.finrank ℝ E : ℝ) * Real.log v := by
  dsimp only
  intro hprob hlog hlogC
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  letI : IsProbabilityMeasure μ := hprob
  let f := gaussianObservationMean A v
  let C := fun y : E => gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
  let q := posteriorPushDensity (gaussianObservationMean_embedding A hv hA) (fderiv ℝ f) p
  have hc := gaussianObservationMean_contDiff A hv hA
  have hdet := gaussianObservationJacobian_pos A hv hA
  have hlogJ : (fun x => Real.log (fderiv ℝ f x).det) =
      fun x => Real.log (C x).det - (Module.finrank ℝ E : ℝ) * Real.log v := by
    funext x
    change Real.log (fderiv ℝ (gaussianObservationMean A v) x).det = _
    rw [gaussianObservationMean_det A hv hA,
      Real.log_mul (pow_ne_zero _ (inv_ne_zero hv.ne'))
        (gaussianCellCovariance_det_pos A (by positivity) hA (v⁻¹ • x)).ne',
      Real.log_pow, Real.log_inv]
    change (Module.finrank ℝ E : ℝ) * (-Real.log v) + Real.log (C x).det = _
    ring
  obtain ⟨hμ, hqi, he⟩ := entropy_map_of_injective_derivative volume
    (gaussianObservationMean_embedding A hv hA) (fderiv ℝ f)
    (fun x => (hc.differentiable (by simp) x).hasFDerivAt) hdet p hp hlog
    (by rw [hlogJ]; exact hlogC.sub (integrable_const _))
  refine ⟨hμ, hqi, ?_⟩
  change -(∫ x, Real.log (q x) ∂(μ.map f)) = _
  rw [he, hlogJ, integral_sub hlogC (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- The block law of i.i.d. zero-mean Gaussian coordinates in Euclidean norm. -/
noncomputable def gaussianBlock (n : ℕ) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (InfoTheory.awgnNoise n v).map
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- The Gaussian block density in Euclidean coordinates. -/
noncomputable def gaussianBlockDensity (v : ℝ) (x : E) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) ^ Module.finrank ℝ E *
    Real.exp (-‖x‖ ^ 2 / (2*v))

theorem continuous_gaussianBlockDensity (v : ℝ) :
    Continuous (gaussianBlockDensity (E := E) v) := by
  unfold gaussianBlockDensity
  fun_prop

/-- The Euclidean block and the product Gaussian use the same normalization. -/
theorem gaussianBlock_eq_density (n : ℕ) {v : ℝ} (hv : 0 < v) :
    gaussianBlock n v = volume.withDensity (fun x => ENNReal.ofReal (gaussianBlockDensity v x)) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  rw [gaussianBlock, InfoTheory.Bridge.awgnNoise_eq_withDensity_gaussianPdf1D hv,
    InfoTheory.Bridge.map_withDensity_of_measurePreserving e (PiLp.volume_preserving_toLp (Fin n))]
  · congr 1
    funext x
    congr 1
    simp only [InfoTheory.gaussianPdf1D, gaussianBlockDensity,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, finrank_euclideanSpace_fin, EuclideanSpace.real_norm_sq_eq]
    congr 2
    change (∑ i, -(x.ofLp i)^2 / (2*v)) = _
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  · have hc : Continuous (InfoTheory.gaussianPdf1D v) := by
      unfold InfoTheory.gaussianPdf1D
      fun_prop
    exact Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ =>
      hc.measurable.comp (measurable_pi_apply i))

end InfoTheory.PaperProofs.CascadeRateDistortion
