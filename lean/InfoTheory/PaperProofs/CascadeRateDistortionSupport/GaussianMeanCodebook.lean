import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianOperationalDistortion
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFiniteOutput

/-!
# The finite decoder codebook bound on each Gaussian encoder cell

The posterior mean is a continuous random vector on the cell, and the
second message picks a reconstruction from the shared finite codebook.
The entropy bound uses the actual conditional distortion.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 1200000 in
/-- The Gaussian posterior mean on each positive cell obeys the decoder
codebook entropy bound at its own normalized quantization error. -/
theorem cascade_gaussian_cell_codebook {n : ℕ} (hn : 0 < n)
    {A : Set (Block n)} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) {C : Type*} [Fintype C] [Nonempty C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (sel : Block n → C) (hsel : Measurable sel)
    (g : C → Block n) :
    let μ := gaussianCellObservationLaw n A v
    let T := gaussianObservationMean A v
    let p := fun y => gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal
    let D := fun y => Real.log (gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)).det
    let s := (∫ y, ‖T y-g (sel y)‖^2 ∂μ) / (n : ℝ)
    0 < s ∧
    -(∫ y, Real.log (p y) ∂μ) + (∫ y, D y ∂μ) - (n : ℝ)*Real.log v ≤
      Real.log (Fintype.card C) + (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * s) := by
  intro μ T p D s
  let r := fun y => g (sel y)
  let J := fderiv ℝ T
  let e := gaussianObservationMean_embedding A hv hAv
  let q := posteriorPushDensity e J p
  letI : IsProbabilityMeasure μ := gaussianCellObservationLaw_isProbabilityMeasure n hA hAv v
  have hT : Measurable T := e.measurable
  have hg : Measurable r := (measurable_of_finite g).comp hsel
  have hFin : (range r).Finite := by
    rw [show r = g ∘ sel by rfl, range_comp]
    exact (Set.toFinite (range sel)).image g
  have hd := cascade_gaussian_cell_operational_distortion hn A hA hAv hv r hg hFin
  have hMass := cascade_gaussian_observation_mass hA hAv v
  have hPA := gaussianBlock_cell_pos n hA hAv
  have hMom : Integrable (fun y => ‖T y-g (sel y)‖^2) μ := by
    have h := hd.1
    change Integrable (fun y => ‖T y-g (sel y)‖^2) (gaussianCellJointLaw n A v).snd at h
    rwa [hMass, integrable_smul_measure hPA.ne' (measure_ne_top _ _)] at h
  have hs' : 0 < ∫ y, ‖T y-g (sel y)‖^2 ∂μ :=
    gaussianCellMean_finite_reconstruction_sq_pos n hn hA hAv hv r hFin hMom
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := div_pos hs' hnR
  refine ⟨hs, ?_⟩
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
  have hp : Measurable p := by
    unfold p gaussianCellObservationDensity
    exact ((((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).div_const _).measurable
  have hp₀ (y : Block n) : 0 < p y := by
    have hZY := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv (v⁻¹ • y)
    have hA' := ENNReal.toReal_pos hPA.ne' (measure_ne_top (gaussianBlock n 1) A)
    unfold p gaussianCellObservationDensity gaussianBlockDensity
    positivity
  have hJ : Continuous J := (gaussianObservationMean_contDiff A hv hAv).continuous_fderiv (by simp)
  have hdet : Measurable (fun y => (J y).det) := (ContinuousLinearMap.continuous_det.comp hJ).measurable
  have hq : Measurable q :=
    ((hp.comp e.measurable_invFun).div (hdet.comp e.measurable_invFun)).indicator
      e.measurableSet_range
  have hq₀ (y : Block n) : 0 ≤ q y := by
    unfold q posteriorPushDensity
    by_cases hy : y ∈ range T
    · rw [indicator_of_mem hy]
      exact div_nonneg (hp₀ (e.invFun y)).le
        (gaussianObservationJacobian_pos A hv hAv (e.invFun y)).le
    · rw [indicator_of_notMem hy]
  have hVar : (∫ y, ‖T y-g (sel y)‖^2 ∂μ) ≤ (n : ℝ)*s := by
    change (∫ y, ‖T y-g (sel y)‖^2 ∂μ) ≤ (n : ℝ) *
      ((∫ y, ‖T y-g (sel y)‖^2 ∂μ)/(n : ℝ))
    rw [mul_div_cancel₀ _ hnR.ne']
  obtain ⟨hLaw,hLog,hForm⟩ := cascade_gaussian_posterior_mean_entropy hA hAv hv
  rw [← hForm]
  exact cascade_finite_output_entropy_bound μ T hT sel g hs q hq hq₀ hLaw hLog hMom hVar

end InfoTheory.PaperProofs.CascadeRateDistortion
