import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEncoderEntropy
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellDistortion
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellNonnegative

/-!
# Integrability of the actual Gaussian posterior log determinant

The conditional entropy and conditional squared residual bound the two
tails of the covariance log determinant. Both controls use the actual
cell law, so they supply the integrability hypothesis in the entropy
change-of-variables theorem.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For a jointly measurable real function the conditional posterior
integral is measurable on each positive Gaussian cell. -/
theorem measurable_cascade_gaussian_cell_integral {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v)
    (f : Block n × Block n → ℝ) (hf : Measurable f) :
    Measurable (fun y => ∫ x, f (x,y) ∂(gaussianCellPosterior A v y)) := by
  let p := cascadeGaussianCellDensity A v
  have hp := measurable_gaussian_cell_density_joint hA hAv hv
  have h₀ (y x : Block n) : 0 ≤ p y x := by
    have hZ := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv (v⁻¹ • y)
    by_cases hx : x ∈ A
    · rw [show p y x = cascadeGaussianCellTilt A v y x from indicator_of_mem hx _]
      exact div_nonneg (Real.exp_pos _).le hZ.le
    · simp [p, cascadeGaussianCellDensity, hx]
  have hEq (y : Block n) : (∫ x, f (x,y) ∂(gaussianCellPosterior A v y)) =
      ∫ x, p y x * f (x,y) := by
    have hSec : Measurable (fun x : Block n => (x,y)) := measurable_prodMk_right
    have hpy : Measurable (p y) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using (hp.comp
        (g := fun z : Block n × Block n => p z.2 z.1) (f := fun x : Block n => (x,y)) hSec)
    rw [gaussianCellPosterior_eq_cellDensity hA v y, cascade_integral_density_mul volume _ hpy (h₀ y)]
  simp_rw [hEq]
  exact (hp.mul hf).stronglyMeasurable.integral_prod_left'.measurable

/-- The posterior mean-square residual is integrable under the actual
observation marginal on a positive cell. -/
theorem cascade_gaussian_cell_conditional_residual_integrable {n : ℕ}
    (A : Set (Block n)) (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => ∫ x, ‖x-gaussianObservationMean A v y‖^2
      ∂(gaussianCellPosterior A v y)) (gaussianCellJointLaw n A v).snd := by
  let T := gaussianObservationMean A v
  let P := gaussianCellPosterior A v
  have hT : Measurable T := (gaussianObservationMean_contDiff A hv hAv).continuous.measurable
  have hR : Measurable (fun z : Block n × Block n => ‖z.1-T z.2‖^2) := by fun_prop
  have hMeas := measurable_cascade_gaussian_cell_integral hA hAv hv _ hR
  have hInt := (cascade_gaussian_cell_integral hA hAv hv
    (fun z => ‖z.1‖^2) (cascade_gaussian_cell_joint_source_moment A v)).1
  refine hInt.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  have ht : (∫ x, ‖x‖^2 ∂(P y)) =
      (∫ x, ‖x-T y‖^2 ∂(P y)) + ‖T y‖^2 := by
    simpa only [sub_zero] using cascade_gaussian_cell_pythagorean A hv hAv y 0
  change (∫ x, ‖x-T y‖^2 ∂(P y)) ≤ (∫ x, ‖x‖^2 ∂(P y))
  linarith only [ht, sq_nonneg ‖T y‖]

/-- The covariance determinant is continuous in the observation on each
positive-volume encoder cell. -/
theorem continuous_gaussian_cell_covariance_det {n : ℕ} (A : Set (Block n))
    (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    Continuous (fun y => (gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)).det) := by
  let S := fun y => gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
  have hS (y : Block n) : S y = v • fderiv ℝ (gaussianObservationMean A v) y := by
    rw [(hasFDerivAt_gaussianObservationMean A hv hAv y).fderiv, smul_smul,
      mul_inv_cancel₀ hv.ne', one_smul]
  change Continuous (fun y => (S y).det)
  simp_rw [hS]
  have hcont : Continuous (v • fderiv ℝ (gaussianObservationMean A v)) :=
    ((gaussianObservationMean_contDiff A hv hAv).continuous_fderiv (by simp)).const_smul v
  change Continuous (ContinuousLinearMap.det ∘ (v • fderiv ℝ (gaussianObservationMean A v)))
  exact ContinuousLinearMap.continuous_det.comp hcont

/-- The absolute covariance log determinant is integrable on the normalized
observation law of each positive encoder cell. -/
theorem cascade_gaussian_cell_logdet_integrable {n : ℕ} (A : Set (Block n))
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => Real.log (gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)).det)
      (gaussianCellObservationLaw n A v) := by
  let μ := (gaussianCellJointLaw n A v).snd
  let h := fun y => -(∫ x, Real.log (cascadeGaussianCellDensity A v y x)
    ∂(gaussianCellPosterior A v y))
  let t := fun y => ∫ x, ‖x-gaussianObservationMean A v y‖^2 ∂(gaussianCellPosterior A v y)
  let d := fun y => Real.log (gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)).det
  let b := (n : ℝ) * Real.log (2 * Real.pi * Real.exp 1)
  have hp (y : Block n) : 0 ≤ cascadeGaussianCellProbability A v y :=
    (cascadeGaussianCellProbability_pos A hv hAv y).le
  have hP (y : Block n) : cascadeGaussianCellProbability A v y ≤ 1 := by
    have hq := integrable_cascadeGaussianConditionalPdf hv y
    rw [cascadeGaussianCellProbability_eq_integral_all A hv hA, ← hq.2]
    refine setIntegral_le_integral hq.1 (Filter.Eventually.of_forall fun x => ?_)
    unfold cascadeGaussianConditionalPdf gaussianBlockDensity
    positivity
  have hMass : μ = (gaussianBlock n 1 A) • gaussianCellObservationLaw n A v :=
    cascade_gaussian_observation_mass hA hAv v
  letI := gaussianCellObservationLaw_isProbabilityMeasure n hA hAv v
  letI : IsFiniteMeasure μ := ⟨by
    rw [hMass, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top _ _⟩
  have hh : Integrable h μ := (cascade_gaussian_cell_entropy_identity hv A hA hp hP).1
  have ht : Integrable t μ := cascade_gaussian_cell_conditional_residual_integrable A hA hAv hv
  have hb : Integrable (fun y => 2*h y - b) μ := (hh.const_mul 2).sub (integrable_const b)
  have hab : Integrable (fun y => |2*h y - b|) μ := by simpa only [Real.norm_eq_abs] using hb.norm
  have hd : Measurable d := (continuous_gaussian_cell_covariance_det A hAv hv).measurable.log
  have hInt : Integrable d μ := by
    refine (hab.add ht).mono' hd.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    obtain ⟨hlo,hhi⟩ := cascade_gaussian_cell_logdet_bounds A hA hv hAv y
    change 2*h y - b ≤ d y at hlo
    change d y ≤ t y at hhi
    have ht₀ : 0 ≤ t y := integral_nonneg fun x => sq_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · change -(|2*h y-b| + t y) ≤ d y
      linarith only [hlo, neg_abs_le (2*h y-b), ht₀]
    · change d y ≤ |2*h y-b| + t y
      linarith only [hhi, abs_nonneg (2*h y-b)]
  have hm := gaussianBlock_cell_pos n hA hAv
  rw [hMass] at hInt
  exact (integrable_smul_measure hm.ne' (measure_ne_top _ _)).1 hInt


/-- The Gaussian posterior mean has the exact entropy transform on every
positive encoder cell, with absolute integrability supplied by the
Gaussian moment and log determinant bounds. -/
theorem cascade_gaussian_posterior_mean_entropy {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    let μ := gaussianCellObservationLaw n A v
    let p := fun y => gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal
    let T := gaussianObservationMean A v
    let S := fun y => gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
    let q := posteriorPushDensity (gaussianObservationMean_embedding A hv hAv) (fderiv ℝ T) p
    μ.map T = volume.withDensity (fun y => ENNReal.ofReal (q y)) ∧
    Integrable (fun y => Real.log (q y)) (μ.map T) ∧
    -(∫ y, Real.log (q y) ∂(μ.map T)) =
      -(∫ y, Real.log (p y) ∂μ) + (∫ y, Real.log (S y).det ∂μ) - (n : ℝ) * Real.log v :=
  gaussianCellMeanLaw_entropy n hA hAv hv
    (cascade_gaussian_observation_log_integrable hA hAv hv)
    (cascade_gaussian_cell_logdet_integrable A hA hAv hv)

end InfoTheory.PaperProofs.CascadeRateDistortion
