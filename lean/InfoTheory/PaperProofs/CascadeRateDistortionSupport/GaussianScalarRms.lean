import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarSourceLaw
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridMoments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Root mean squares on the measured Gaussian laws
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The root mean square of a real random variable under its measure. -/
noncomputable def cascadeRms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ z, (f z)^2 ∂μ)

theorem cascade_rms_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ cascadeRms μ f := Real.sqrt_nonneg _

/-- Minkowski's inequality for real root mean squares. -/
theorem cascade_rms_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cascadeRms μ (f+g) ≤ cascadeRms μ f + cascadeRms μ g := by
  have h := cascade_root_second_moment_add_le hf hg
  simpa only [cascadeRms,Real.norm_eq_abs,sq_abs,Pi.add_apply] using h

/-- A real scalar factors out of the root mean square by its magnitude. -/
theorem cascade_rms_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℝ) (f : Ω → ℝ) : cascadeRms μ (a • f) = |a| * cascadeRms μ f := by
  unfold cascadeRms
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq_eq_abs]

/-- A measured centered Gaussian random variable has its exact square
moment and belongs to L². -/
theorem cascade_rms_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (v : ℝ≥0) (hLaw : μ.map f = gaussianReal 0 v) :
    MemLp f 2 μ ∧ cascadeRms μ f = Real.sqrt (v : ℝ) := by
  have hI : Integrable (fun x : ℝ => x^2) (μ.map f) := by
    rw [hLaw]
    simpa only [sub_zero] using (cascade_gaussian_scalar_second_moment 0 0 v).1
  have hi : Integrable (fun z => (f z)^2) μ := hI.comp_measurable hf
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi,?_⟩
  unfold cascadeRms
  have hMap : (∫ x : ℝ, x^2 ∂(μ.map f)) = ∫ z, (f z)^2 ∂μ :=
    integral_map hf.aemeasurable ((continuous_id.pow 2).measurable.aestronglyMeasurable)
  have hMoment := (cascade_gaussian_scalar_second_moment 0 0 v).2
  rw [← hMap,hLaw]
  simpa using congrArg Real.sqrt hMoment

/-- The RMS error of a scalar quantizer under a Gaussian marginal. -/
theorem cascade_rms_gaussian_grid_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (v : ℝ≥0) (hLaw : μ.map f = gaussianReal 0 v)
    {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) :
    let E := fun z => f z-cascadeGridValue Δ M (cascadeClippedGrid Δ M (f z))
    MemLp E 2 μ ∧
      cascadeRms μ E ≤ Real.sqrt (Δ^2/4+cascadeGaussianTailMoment v ((M : ℝ)*Δ)) := by
  intro E
  let g := fun x => x-cascadeGridValue Δ M (cascadeClippedGrid Δ M x)
  have hv : Measurable (cascadeGridValue Δ M) := measurable_of_finite _
  have hg : Measurable g := measurable_id.sub
    (hv.comp (cascade_clipped_grid_measurable Δ M))
  obtain ⟨hi,h⟩ := cascade_gaussian_scalar_grid_error hΔ M v
  have hi' : Integrable (fun x => (g x)^2) (μ.map f) := hLaw.symm ▸ hi
  have hMem : MemLp E 2 μ :=
    (memLp_two_iff_integrable_sq (hg.comp hf).aestronglyMeasurable).2 (hi'.comp_measurable hf)
  have hMap : (∫ x, (g x)^2 ∂(μ.map f)) = ∫ z, (E z)^2 ∂μ :=
    integral_map hf.aemeasurable (hg.pow_const 2).aestronglyMeasurable
  refine ⟨hMem,Real.sqrt_le_sqrt ?_⟩
  rw [← hMap,hLaw]
  exact h

end InfoTheory.PaperProofs.CascadeRateDistortion
