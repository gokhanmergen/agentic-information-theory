import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianDeterminantIntegrability

/-!
# Squared errors of the actual finite Gaussian decoder

The finite decoder codebook gives integrability and strict positivity of
the posterior-mean reconstruction error on every positive encoder cell.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unconditional Gaussian joint source and observation law has total mass one. -/
theorem cascade_gaussian_joint_probability (n : ℕ) (v : ℝ) :
    IsProbabilityMeasure (gaussianCellJointLaw n univ v) := by
  constructor
  calc
    _ = (gaussianCellJointLaw n univ v).fst univ := by
      rw [Measure.fst_apply MeasurableSet.univ, preimage_univ]
    _ = 1 := by rw [cascade_gaussian_cell_joint_fst, restrict_univ, measure_univ]

/-- A finite-range reconstruction has integrable squared error under the
actual Gaussian source and observation law on each encoder cell. -/
theorem cascade_gaussian_finite_reconstruction_integrable {n : ℕ}
    (A : Set (Block n)) (hA : MeasurableSet A) {v : ℝ} (hv : 0 < v)
    (g : Block n × Block n → Block n) (hg : Measurable g) (hFin : (range g).Finite) :
    Integrable (fun z : Block n × Block n => ‖z.1-g z‖^2) (gaussianCellJointLaw n A v) := by
  let μ := gaussianCellJointLaw n A v
  have hF : (range (fun z => ‖g z‖^2)).Finite := by
    simpa only [← range_comp, Function.comp_def] using hFin.image (fun x => ‖x‖^2)
  obtain ⟨B, hB⟩ := hF.bddAbove
  have hB' (z : Block n × Block n) : ‖g z‖^2 ≤ B := hB ⟨z,rfl⟩
  have hSrc : Integrable (fun z : Block n × Block n => ‖z.1‖^2) μ :=
    cascade_gaussian_cell_joint_source_moment A v
  have hμ : μ = (gaussianCellJointLaw n univ v).restrict (Prod.fst ⁻¹' A) :=
    cascade_gaussian_joint_restrict hA hv
  letI := cascade_gaussian_joint_probability n v
  letI : IsFiniteMeasure μ := hμ.symm ▸ inferInstance
  refine ((hSrc.const_mul 2).add (integrable_const (2*B))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri := norm_sub_le z.1 (g z)
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  change ‖z.1-g z‖^2 ≤ 2*‖z.1‖^2 + 2*B
  nlinarith only [hs, sq_nonneg (‖z.1‖-‖g z‖), hB' z]

/-- The conditional mean separates the source distortion into the
posterior residual and the positive finite-codebook error on the cell. -/
theorem cascade_gaussian_cell_operational_distortion {n : ℕ} (hn : 0 < n)
    (A : Set (Block n)) (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) (g : Block n → Block n) (hg : Measurable g)
    (hFin : (range g).Finite) :
    let μ := gaussianCellJointLaw n A v
    let μY := μ.snd
    let T := gaussianObservationMean A v
    let t := fun y => ∫ x, ‖x-T y‖^2 ∂(gaussianCellPosterior A v y)
    let r := fun y => ‖T y-g y‖^2
    Integrable r μY ∧ 0 < (∫ y, r y ∂μY) ∧
    (∫ z, ‖z.1-g z.2‖^2 ∂μ) = (∫ y, t y ∂μY) + (∫ y, r y ∂μY) := by
  intro μ μY T t r
  let H := fun y => ∫ x, ‖x-g y‖^2 ∂(gaussianCellPosterior A v y)
  have hPy (y : Block n) : H y = t y + r y := cascade_gaussian_cell_pythagorean A hv hAv y (g y)
  have hFin' : (range (g ∘ (Prod.snd : Block n × Block n → Block n))).Finite := by
    rw [range_comp]
    exact hFin.subset (image_subset_range _ _)
  have hInt := cascade_gaussian_finite_reconstruction_integrable A hA hv (g ∘ Prod.snd)
    (hg.comp measurable_snd) hFin'
  have hFubini : Integrable H μY ∧
      (∫ z : Block n × Block n, ‖z.1-g z.2‖^2 ∂μ) = ∫ y, H y ∂μY := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      cascade_gaussian_cell_integral hA hAv hv _ hInt
  have ht : Integrable t μY := cascade_gaussian_cell_conditional_residual_integrable A hA hAv hv
  have hr : Integrable r μY := (hFubini.1.sub ht).congr (Filter.Eventually.of_forall fun y => by
    change H y - t y = r y
    rw [hPy]
    ring)
  have hmass : 0 < gaussianBlock n 1 A := gaussianBlock_cell_pos n hA hAv
  have hμY : μY = (gaussianBlock n 1 A) • gaussianCellObservationLaw n A v :=
    cascade_gaussian_observation_mass hA hAv v
  have hr' : Integrable r (gaussianCellObservationLaw n A v) := by
    rw [hμY, integrable_smul_measure hmass.ne' (measure_ne_top _ _)] at hr
    exact hr
  refine ⟨hr, ?_, ?_⟩
  · rw [hμY, integral_smul_measure, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hmass.ne' (measure_ne_top _ _))
      (gaussianCellMean_finite_reconstruction_sq_pos n hn hA hAv hv g hFin hr')
  · rw [hFubini.2]
    change (∫ y, H y ∂μY) = _
    simp_rw [hPy]
    exact integral_add ht hr

end InfoTheory.PaperProofs.CascadeRateDistortion
