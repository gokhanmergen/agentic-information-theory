import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Differential entropy comparison with a Gaussian reference

The entropy comparison is stated for measures with real densities and finite
log densities. In Euclidean coordinates an isotropic Gaussian centered at
the prescribed reconstruction point gives the normalized second-moment
entropy bound.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Integrating under a finite real density inserts the density in the integrand. -/
theorem cascade_integral_density_mul {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (p : E → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (f : E → ℝ) :
    (∫ x, f x ∂(ν.withDensity fun x => ENNReal.ofReal (p x))) =
      ∫ x, p x * f x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp₀ _), smul_eq_mul]

/-- Integrability under a finite real density is weighted integrability. -/
theorem cascade_integrable_density_mul {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (p : E → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    {f : E → ℝ} :
    Integrable f (ν.withDensity fun x => ENNReal.ofReal (p x)) ↔
      Integrable (fun x => p x * f x) ν := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp₀ _), smul_eq_mul]

/-- Differential entropy is bounded by cross entropy against any strictly
positive probability density for which both log integrals are finite. -/
theorem cascade_entropy_le_cross_entropy {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (p q : E → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 < q x)
    (hprobP : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (p x)))
    (hprobQ : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (q x)))
    (hLogP : Integrable (fun x => Real.log (p x)) (ν.withDensity fun x => ENNReal.ofReal (p x)))
    (hLogQ : Integrable (fun x => Real.log (q x)) (ν.withDensity fun x => ENNReal.ofReal (p x))) :
    -(∫ x, Real.log (p x) ∂(ν.withDensity fun x => ENNReal.ofReal (p x))) ≤
      -(∫ x, Real.log (q x) ∂(ν.withDensity fun x => ENNReal.ofReal (p x))) := by
  letI := hprobP
  letI := hprobQ
  have hq₀' : ∀ x, 0 ≤ q x := fun x => (hq₀ x).le
  have hpint : Integrable p ν := by
    have h := (cascade_integrable_density_mul ν p hp hp₀).1 (integrable_const (1 : ℝ))
    simpa only [mul_one] using h
  have hqint : Integrable q ν := by
    have h := (cascade_integrable_density_mul ν q hq hq₀').1 (integrable_const (1 : ℝ))
    simpa only [mul_one] using h
  have hp1 : ∫ x, p x ∂ν = 1 := by
    simpa using (cascade_integral_density_mul ν p hp hp₀ (fun _ => (1 : ℝ))).symm
  have hq1 : ∫ x, q x ∂ν = 1 := by
    simpa using (cascade_integral_density_mul ν q hq hq₀' (fun _ => (1 : ℝ))).symm
  have hplog := (cascade_integrable_density_mul ν p hp hp₀).1 hLogP
  have hqlog := (cascade_integrable_density_mul ν p hp hp₀).1 hLogQ
  have hpoint (x : E) :
      -(p x * Real.log (p x)) ≤ -(p x * Real.log (q x)) + q x - p x := by
    by_cases hx : p x = 0
    · simpa [hx] using hq₀' x
    · have hx' : 0 < p x := lt_of_le_of_ne (hp₀ x) (Ne.symm hx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq₀ x) hx')
      rw [Real.log_div (hq₀ x).ne' hx] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hp₀ x)
      have hdiv : p x * (q x / p x - 1) = q x - p x := by field_simp
      rw [mul_sub, hdiv] at hmul
      linarith
  have hbound := integral_mono hplog.neg ((hqlog.neg.add hqint).sub hpint) hpoint
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hbound
  have hnq : Integrable (fun x => -(p x * Real.log (q x))) ν := hqlog.neg
  have hr : Integrable (fun x => -(p x * Real.log (q x)) + q x) ν := hnq.add hqint
  rw [integral_neg, integral_sub hr hpint, integral_add hnq hqint,
    integral_neg, hq1, hp1, add_sub_cancel_right] at hbound
  rw [cascade_integral_density_mul ν p hp hp₀, cascade_integral_density_mul ν p hp hp₀]
  exact hbound

private theorem cascade_gaussian_density_pos {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianBlockDensity v x := by
  unfold gaussianBlockDensity
  positivity

/-- The Gaussian block log-density as a constant minus a quadratic. -/
theorem cascade_gaussian_density_log {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.log (gaussianBlockDensity v x) =
      -((n : ℝ) / 2 * Real.log (2 * Real.pi * v)) - ‖x‖ ^ 2 / (2 * v) := by
  have ha : 0 < 2 * Real.pi * v := by positivity
  unfold gaussianBlockDensity
  rw [finrank_euclideanSpace_fin, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_pow, one_div, Real.log_inv, Real.log_sqrt ha.le, Real.log_exp]
  ring

/-- A translated isotropic Gaussian density integrates to one. -/
theorem cascade_isotropic_reference_prob {n : ℕ} {v : ℝ} (hv : 0 < v)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (volume.withDensity fun x =>
      ENNReal.ofReal (gaussianBlockDensity v (x - c))) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => x + c, invFun := fun x => x - c
      left_inv := fun x => add_sub_cancel_right x c, right_inv := fun x => sub_add_cancel x c
      measurable_toFun := measurable_id.add_const c
      measurable_invFun := measurable_id.sub_const c }
  have hm : MeasurePreserving e volume volume := measurePreserving_add_right volume c
  have heq : (gaussianBlock n v).map e = volume.withDensity (fun x =>
      ENNReal.ofReal (gaussianBlockDensity v (x - c))) := by
    rw [gaussianBlock_eq_density n hv]
    exact InfoTheory.Bridge.map_withDensity_of_measurePreserving e hm
      (continuous_gaussianBlockDensity v).measurable.ennreal_ofReal
  rw [← heq]
  exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance

/-- Isotropic Gaussian entropy bound about any reconstruction point in
nats, with the second moment normalized per original coordinate. -/
theorem cascade_isotropic_entropy_bound {n : ℕ} {v : ℝ} (hv : 0 < v)
    (c : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hLog : Integrable (fun x => Real.log (p x)) (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hMom : Integrable (fun x => ‖x - c‖ ^ 2) (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hVar : (∫ x, ‖x - c‖ ^ 2 ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) ≤ (n : ℝ) * v) :
    -(∫ x, Real.log (p x) ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) ≤
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  let q := fun x => gaussianBlockDensity v (x - c)
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  letI : IsProbabilityMeasure μ := hprob
  have hq : Measurable q := (continuous_gaussianBlockDensity v).measurable.comp
    (measurable_id.sub_const c)
  have hlog (x : EuclideanSpace ℝ (Fin n)) :
      Real.log (q x) = -((n : ℝ) / 2 * Real.log (2 * Real.pi * v)) -
        ‖x - c‖ ^ 2 / (2 * v) := cascade_gaussian_density_log hv _
  have hqi : Integrable (fun x => Real.log (q x)) μ := by
    simp_rw [hlog]
    exact (integrable_const _).sub (hMom.div_const _)
  have h := cascade_entropy_le_cross_entropy volume p q hp hq hp₀
    (fun x => cascade_gaussian_density_pos hv (x - c)) hprob
    (cascade_isotropic_reference_prob hv c) hLog hqi
  have hMomentDiv : (∫ x, ‖x - c‖ ^ 2 ∂μ) / (2 * v) ≤ (n : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * v)]
    convert hVar using 1 <;> ring
  have hLogConst : Real.log (2 * Real.pi * Real.exp 1 * v) = Real.log (2 * Real.pi * v) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  refine h.trans ?_
  change -(∫ x, Real.log (q x) ∂μ) ≤ _
  simp_rw [hlog]
  rw [integral_sub (integrable_const _) (hMom.div_const _), integral_div, integral_const,
    probReal_univ, one_smul, hLogConst]
  linarith

/-- Exact completion of squares for the Gaussian source and independent
noise. The conditional residual has variance v/(1+v) in every coordinate. -/
theorem cascade_gaussian_joint_density_factor {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianBlockDensity 1 x * gaussianBlockDensity v (y - x) =
      gaussianBlockDensity (1 + v) y *
        gaussianBlockDensity (v / (1 + v)) (x - (1 + v)⁻¹ • y) := by
  have hsum : 0 < 1 + v := by positivity
  have hvar : 0 < v / (1 + v) := div_pos hv hsum
  have h1 := cascade_gaussian_density_pos (by norm_num : (0 : ℝ) < 1) x
  have h2 := cascade_gaussian_density_pos hv (y - x)
  have h3 := cascade_gaussian_density_pos hsum y
  have h4 := cascade_gaussian_density_pos hvar (x - (1 + v)⁻¹ • y)
  apply Real.log_injOn_pos (mul_pos h1 h2) (mul_pos h3 h4)
  change Real.log (gaussianBlockDensity 1 x * gaussianBlockDensity v (y - x)) =
    Real.log (gaussianBlockDensity (1 + v) y *
      gaussianBlockDensity (v / (1 + v)) (x - (1 + v)⁻¹ • y))
  rw [Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne',
    cascade_gaussian_density_log (by norm_num : (0 : ℝ) < 1),
    cascade_gaussian_density_log hv, cascade_gaussian_density_log hsum, cascade_gaussian_density_log hvar]
  have hlog : Real.log (2 * Real.pi * 1) + Real.log (2 * Real.pi * v) =
      Real.log (2 * Real.pi * (1 + v)) + Real.log (2 * Real.pi * (v / (1 + v))) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hnorm : ‖x‖ ^ 2 / (2 * 1) + ‖y - x‖ ^ 2 / (2 * v) =
      ‖y‖ ^ 2 / (2 * (1 + v)) +
        ‖x - (1 + v)⁻¹ • y‖ ^ 2 / (2 * (v / (1 + v))) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm x y, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  linarith only [hnorm, congrArg (fun r : ℝ => (n : ℝ) / 2 * r) hlog]

end InfoTheory.PaperProofs.CascadeRateDistortion
