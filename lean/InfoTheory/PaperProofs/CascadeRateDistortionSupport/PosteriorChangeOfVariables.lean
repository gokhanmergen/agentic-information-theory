import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Entropy change of variables for a posterior-mean map

An injective map with positive Jacobian preserves absolute continuity.
The inverse is used only on the image, which is measurable by the
injective change-of-variables theorem.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The output density after an injective change of variables is zero off the image. -/
noncomputable def posteriorPushDensity {f : E → E} (hf : MeasurableEmbedding f)
    (J : E → E →L[ℝ] E) (p : E → ℝ) : E → ℝ :=
  (range f).indicator (fun z => p (hf.invFun z) / (J (hf.invFun z)).det)

@[simp] theorem posteriorPushDensity_image {f : E → E} (hf : MeasurableEmbedding f)
    (J : E → E →L[ℝ] E) (p : E → ℝ) (x : E) :
    posteriorPushDensity hf J p (f x) = p x / (J x).det := by
  rw [posteriorPushDensity, indicator_of_mem (mem_range_self x), hf.leftInverse_invFun x]

/-- The transformed density gives the entire pushforward measure, including null sets. -/
theorem map_density_of_injective_derivative (ν : Measure E) [IsAddHaarMeasure ν] {f : E → E} (hf : MeasurableEmbedding f)
    (J : E → E →L[ℝ] E) (hJ : ∀ x, HasFDerivAt f (J x) x)
    (hdet : ∀ x, 0 < (J x).det) (p : E → ℝ) :
    (ν.withDensity (fun x => ENNReal.ofReal (p x))).map f =
      ν.withDensity (fun x => ENNReal.ofReal (posteriorPushDensity hf J p x)) := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  let q := fun x => ENNReal.ofReal (posteriorPushDensity hf J p x)
  have hind : (range f).indicator q = q := by
    funext x
    by_cases hx : x ∈ range f
    · exact indicator_of_mem hx _
    · simp [q, posteriorPushDensity, hx]
  have hrestrict : (∫⁻ x in f '' (f ⁻¹' s), q x ∂ν) = ∫⁻ x in s, q x ∂ν := by
    rw [image_preimage_eq_range_inter, ← setLIntegral_indicator hf.measurableSet_range q, hind]
  change (∫⁻ x in f ⁻¹' s, ENNReal.ofReal (p x) ∂ν) = ∫⁻ x in s, q x ∂ν
  rw [← hrestrict, lintegral_image_eq_lintegral_abs_det_fderiv_mul ν
    (hf.measurable hs) (fun x _ => (hJ x).hasFDerivWithinAt) hf.injective.injOn]
  congr with x
  rw [show q (f x) = ENNReal.ofReal (p x / (J x).det) by simp [q],
    abs_of_pos (hdet x), ← ENNReal.ofReal_mul (hdet x).le]
  congr 1
  exact (mul_div_cancel₀ (p x) (hdet x).ne').symm

/-- The log of the transformed density is integrable under the transformed law,
and its entropy changes by the integral of the log determinant. -/
theorem entropy_map_of_injective_derivative (ν : Measure E) [IsAddHaarMeasure ν] {f : E → E}
    (hf : MeasurableEmbedding f) (J : E → E →L[ℝ] E)
    (hJ : ∀ x, HasFDerivAt f (J x) x) (hdet : ∀ x, 0 < (J x).det)
    (p : E → ℝ) (hp : ∀ x, 0 < p x)
    (hlog : Integrable (fun x => Real.log (p x)) (ν.withDensity (fun x => ENNReal.ofReal (p x))))
    (hlogdet : Integrable (fun x => Real.log (J x).det)
      (ν.withDensity (fun x => ENNReal.ofReal (p x)))) :
    let μ := ν.withDensity (fun x => ENNReal.ofReal (p x))
    let q := posteriorPushDensity hf J p
    μ.map f = ν.withDensity (fun x => ENNReal.ofReal (q x)) ∧
    Integrable (fun x => Real.log (q x)) (μ.map f) ∧
    -(∫ x, Real.log (q x) ∂(μ.map f)) =
      -(∫ x, Real.log (p x) ∂μ) + ∫ x, Real.log (J x).det ∂μ := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (p x))
  let q := posteriorPushDensity hf J p
  have hcomp : ((fun x => Real.log (q x)) ∘ f) =
      fun x => Real.log (p x) - Real.log (J x).det := by
    funext x
    simp [q, Real.log_div (hp x).ne' (hdet x).ne']
  refine ⟨map_density_of_injective_derivative ν hf J hJ hdet p, ?_, ?_⟩
  · rw [hf.integrable_map_iff, hcomp]
    exact hlog.sub hlogdet
  · rw [hf.integral_map]
    change -(∫ x, ((fun x => Real.log (q x)) ∘ f) x ∂μ) = _
    rw [hcomp, integral_sub hlog hlogdet]
    ring

/-- An everywhere nonsingular smooth injective map has an open image and a smooth inverse on that image. -/
theorem smooth_inverse_of_injective_derivative [CompleteSpace E] {f : E → E}
    (hf : MeasurableEmbedding f) (hc : ContDiff ℝ ∞ f) (J : E → E →L[ℝ] E)
    (hJ : ∀ x, HasFDerivAt f (J x) x) (hdet : ∀ x, (J x).det ≠ 0) :
    IsOpen (range f) ∧ ContDiffOn ℝ ∞ hf.invFun (range f) := by
  let e x := (J x).toContinuousLinearEquivOfDetNeZero (hdet x)
  have hD (x : E) : HasFDerivAt f (e x : E →L[ℝ] E) x := by simpa [e] using hJ x
  have hstrict (x : E) : HasStrictFDerivAt f (e x : E →L[ℝ] E) x :=
    hc.contDiffAt.hasStrictFDerivAt (hD x) (by simp)
  have hopen := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  refine ⟨by simpa using hopen univ isOpen_univ, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hC : ContDiffAt ℝ ∞ f x := hc.contDiffAt
  have hinv := hC.to_localInverse (hD x) (by simp)
  have heq := (hstrict x).localInverse_unique
    (Filter.Eventually.of_forall hf.leftInverse_invFun)
  exact (hinv.congr_of_eventuallyEq heq).contDiffWithinAt

end InfoTheory.PaperProofs.CascadeRateDistortion
