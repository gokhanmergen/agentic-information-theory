import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridMoments
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Closed Gaussian tail moment

Integration by parts gives the exact expression evaluated by the
certified arithmetic. The survival term is the integral of the
Gaussian density over the positive tail.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

set_option maxHeartbeats 1100000 in
/-- The exact symmetric Gaussian second-moment tail formula. -/
theorem cascade_gaussian_tail_formula {v : ℝ≥0} (hv : 0 < v) {L : ℝ} (hL : 0 ≤ L) :
    cascadeGaussianTailMoment v L = 2*(v : ℝ)*
      (L*gaussianPDFReal 0 v L + ∫ x in Ioi L, gaussianPDFReal 0 v x) := by
  let p := gaussianPDFReal 0 v
  let μ := gaussianReal 0 v
  let S : Set ℝ := {x | L < |x|}
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hp : Measurable p := measurable_gaussianPDFReal _ _
  have hp₀ : ∀ x, 0 ≤ p x := gaussianPDFReal_nonneg _ _
  have hpAbs (x : ℝ) : p |x| = p x := by
    simp [p,gaussianPDFReal_def,sq_abs]
  have hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    exact gaussianReal_of_var_ne_zero 0 hv.ne'
  have hPi : Integrable p volume := integrable_gaussianPDFReal _ _
  have hInt₂ : Integrable (fun x : ℝ => x^2) μ := by
    simpa only [sub_zero] using (cascade_gaussian_scalar_second_moment 0 0 v).1
  have h₂ : Integrable (fun x : ℝ => p x*x^2) volume :=
    (cascade_integrable_density_mul volume p hp hp₀).1 (hμ ▸ hInt₂)
  have hSym : (∫ x in S, x^2 ∂μ) = 2*∫ x in Ioi L, p x*x^2 := by
    rw [← integral_indicator hS,hμ,cascade_integral_density_mul volume p hp hp₀]
    let f := (Ioi L).indicator (fun x : ℝ => p x*x^2)
    have hF (x : ℝ) : p x*S.indicator (fun y => y^2) x = f (|x|) := by
      by_cases hx : x ∈ S
      · have hxx : |x| ∈ Ioi L := hx
        rw [indicator_of_mem hx,show f (|x|) = p (|x|) * |x|^2 from indicator_of_mem hxx _,hpAbs,sq_abs]
      · have hxx : |x| ∉ Ioi L := hx
        rw [indicator_of_notMem hx,mul_zero,show f (|x|) = 0 from indicator_of_notMem hxx _]
    simp_rw [hF]
    rw [integral_comp_abs]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hL)]
  have hDeriv (x : ℝ) :
      HasDerivAt (fun y : ℝ => -(v : ℝ)*y*p y) (p x*x^2-(v : ℝ)*p x) x := by
    let c := (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
    have hc : ∀ y, p y = c*Real.exp (-(y^2)/(2*(v : ℝ))) := by
      intro y
      simp [p,c,gaussianPDFReal_def]
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hq : HasDerivAt (fun y : ℝ => -(y^2)/(2*(v : ℝ))) (-(2*x)/(2*(v : ℝ))) x := by
      convert ((hid.pow 2).neg.div_const (2*(v : ℝ))) using 1 <;> simp
    have hP : HasDerivAt p (-(x/(v : ℝ))*p x) x := by
      have he := hq.exp.const_mul c
      have hpf : p = (fun y : ℝ => c*Real.exp (-(y^2)/(2*(v : ℝ)))) := funext hc
      rw [hpf]
      convert he using 1
      dsimp
      ring
    have hM := (hid.const_mul (-(v : ℝ))).mul hP
    convert hM using 1
    field_simp
    ring
  have hEnd : Tendsto (fun x : ℝ => -(v : ℝ)*x*p x) atTop (𝓝 0) := by
    let c := (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
    let b := -(2*(v : ℝ))⁻¹
    have hb : b < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
    have e := rexp_neg_quadratic_isLittleO_rpow_atTop hb 0 (-1 : ℝ)
    have e₁ := e.const_mul_left (-(v : ℝ)*c)
    have e₂ := e₁.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ => x) atTop)
    have he : (fun x : ℝ => -(v : ℝ)*x*p x) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      refine e₂.congr' (Filter.Eventually.of_forall fun x => ?_) ?_
      · dsimp [b,c,p]
        simp only [gaussianPDFReal_def,sub_zero,zero_mul,add_zero]
        rw [show -(2*(v : ℝ))⁻¹*x^2 = -(x^2)/(2*(v : ℝ)) by ring]
        ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp [Real.rpow_neg_one,inv_mul_cancel₀ hx.ne']
    exact he.tendsto_zero_of_tendsto tendsto_const_nhds
  have hInt := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := L) (fun x _ => hDeriv x) (h₂.sub (hPi.const_mul _)).integrableOn hEnd
  rw [integral_sub h₂.integrableOn (hPi.const_mul _).integrableOn,integral_const_mul] at hInt
  unfold cascadeGaussianTailMoment
  change (∫ x in S, x^2 ∂μ) = _
  rw [hSym]
  change _ = 2*(v : ℝ)*(L*p L+∫ x in Ioi L, p x)
  linarith only [hInt]

/-- Standardized form of the exact tail formula. The survival term is
the standard normal upper tail, evaluated by the complementary error
function in the interval certificate. -/
theorem cascade_gaussian_tail_standardized {v : ℝ≥0} (hv : 0 < v) {L : ℝ} (hL : 0 ≤ L) :
    let t := L/Real.sqrt (v : ℝ)
    cascadeGaussianTailMoment v L =
      2*(v : ℝ)*(t*gaussianPDFReal 0 1 t + ∫ x in Ioi t, gaussianPDFReal 0 1 x) := by
  intro t
  let σ := Real.sqrt (v : ℝ)
  have hσ : 0 < σ := by unfold σ; positivity
  have hvEq : NNReal.mk (σ^2) (sq_nonneg σ) = v := by
    apply NNReal.eq
    change σ^2 = (v : ℝ)
    exact Real.sq_sqrt v.coe_nonneg
  have hp := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hσ.ne' L
  rw [mul_zero,mul_one,hvEq,abs_of_pos hσ] at hp
  have hP : gaussianPDFReal 0 1 t = σ*gaussianPDFReal 0 v L := by
    simpa only [t,div_eq_mul_inv,mul_comm L] using hp
  have hLaw : (gaussianReal 0 1).map (fun x : ℝ => σ*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,hvEq]
  have hPre : (fun x : ℝ => σ*x) ⁻¹' (Ioi L) = Ioi t := by
    ext x
    change L < σ*x ↔ L/σ < x
    rw [div_lt_iff₀ hσ,mul_comm]
  have hMu : gaussianReal 0 v (Ioi L) = gaussianReal 0 1 (Ioi t) := by
    rw [← hLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi,hPre]
  have hInt : (∫ x in Ioi L, gaussianPDFReal 0 v x) = ∫ x in Ioi t, gaussianPDFReal 0 1 x := by
    rw [gaussianReal_apply_eq_integral 0 hv.ne',gaussianReal_apply_eq_integral 0 one_ne_zero] at hMu
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (gaussianPDFReal_nonneg _ _))
      (integral_nonneg (gaussianPDFReal_nonneg _ _))).1 hMu
  rw [cascade_gaussian_tail_formula hv hL,hP,hInt]
  unfold t
  field_simp
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
