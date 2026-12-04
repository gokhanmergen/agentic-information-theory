import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianClippedGrid
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL
import Mathlib.Probability.Moments.Basic

/-!
# Squared quantization errors and Gaussian tails

The tail functional is the actual second moment outside the clipping
range. Any higher Gaussian moment controls it by an inverse power
of the clipping radius.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The second moment outside the one-dimensional Gaussian clipping
radius. The variance parameter is the square of the manuscript's
standard deviation. -/
noncomputable def cascadeGaussianTailMoment (v : ℝ≥0) (L : ℝ) : ℝ :=
  ∫ x in {x : ℝ | L < |x|}, x^2 ∂(gaussianReal 0 v)

/-- All higher even moments are finite, so the second-moment tail is
bounded by an inverse power of arbitrary even order. -/
theorem cascade_gaussian_tail_moment_le (v : ℝ≥0) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 ≤ cascadeGaussianTailMoment v L ∧
    cascadeGaussianTailMoment v L ≤
      (∫ x : ℝ, x^(2+k*2) ∂(gaussianReal 0 v))/L^(k*2) := by
  let μ := gaussianReal 0 v
  let S : Set ℝ := {x | L < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hLp : MemLp (fun x : ℝ => x) ((2+k*2 : ℕ) : ℝ≥0∞) μ := by
    exact memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
  have hi : Integrable (fun x : ℝ => x^(2+k*2)) μ := by
    have h := hLp.integrable_norm_pow (by omega : (2+k*2 : ℕ) ≠ 0)
    have hEven : Even (2+k*2) := ⟨k+1,by omega⟩
    simpa only [Real.norm_eq_abs,hEven.pow_abs] using h
  have h₂ := (cascade_gaussian_scalar_second_moment 0 0 v).1
  simp only [sub_zero] at h₂
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  change (∫ x in S, x^2 ∂μ) ≤ _
  rw [← integral_indicator hS, ← integral_div]
  apply integral_mono (h₂.indicator hS) (hi.div_const _)
  intro x
  have hxPow : x^(2+k*2) = |x|^2*|x|^(k*2) := by
    rw [pow_add, sq_abs]
    have hEven : Even (k*2) := ⟨k,by omega⟩
    rw [hEven.pow_abs]
  change S.indicator (fun x => x^2) x ≤ x^(2+k*2)/L^(k*2)
  rw [hxPow]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,le_div_iff₀ (pow_pos hL _),← sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL.le (show L ≤ |x| from hx.le) _) (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    positivity

/-- The scalar quantization error is square integrable and obeys the
paper's explicit bound in terms of its measured tail moment. -/
theorem cascade_gaussian_scalar_grid_error {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) (v : ℝ≥0) :
    let q := cascadeClippedGrid Δ M
    let a := cascadeGridValue Δ M
    let L := (M : ℝ)*Δ
    let μ := gaussianReal 0 v
    Integrable (fun x : ℝ => (x-a (q x))^2) μ ∧
      (∫ x, (x-a (q x))^2 ∂μ) ≤ Δ^2/4+cascadeGaussianTailMoment v L := by
  intro q a L μ
  let S : Set ℝ := {x | L < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hx : Integrable (fun x : ℝ => x^2) μ := by
    simpa only [sub_zero] using (cascade_gaussian_scalar_second_moment 0 0 v).1
  have hI : Integrable (fun x => Δ^2/4 + S.indicator (fun x => x^2) x) μ :=
    (integrable_const _).add (hx.indicator hS)
  have hp (x : ℝ) : (x-a (q x))^2 ≤ Δ^2/4 + S.indicator (fun x => x^2) x := by
    obtain ⟨hNear,hFar⟩ := cascade_clipped_grid_error hΔ M x
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, ← sq_abs (x-a (q x)),hFar h]
      have hL : 0 ≤ L := by unfold L; positivity
      have hX : 0 ≤ |x|-L := sub_nonneg.mpr h.le
      have hle : |x|-L ≤ |x| := sub_le_self _ hL
      have hsq := pow_le_pow_left₀ hX hle 2
      rw [sq_abs] at hsq
      linarith only [hsq,sq_nonneg Δ]
    · rw [indicator_of_notMem h,add_zero, ← sq_abs (x-a (q x))]
      have hnear := hNear (not_lt.mp h)
      have hs := pow_le_pow_left₀ (abs_nonneg (x-a (q x))) hnear 2
      nlinarith only [hs]
  have hA : Measurable (fun x : ℝ => (x-a (q x))^2) :=
    (measurable_id.sub ((measurable_of_finite a).comp (cascade_clipped_grid_measurable Δ M))).pow_const _
  have hi : Integrable (fun x : ℝ => (x-a (q x))^2) μ :=
    hI.mono' hA.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp x)
  refine ⟨hi,(integral_mono hi hI hp).trans_eq ?_⟩
  rw [integral_add (integrable_const (μ := μ) (Δ^2/4)) (hx.indicator hS),
    integral_const,integral_indicator hS,probReal_univ,one_smul]
  rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
