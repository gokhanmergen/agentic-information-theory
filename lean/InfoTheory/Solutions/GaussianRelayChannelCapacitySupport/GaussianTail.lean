import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.ThresholdGain
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

/-- The upper tail and the expected positive excess of a standard normal. -/
def normalTail (s : ℝ) : ℝ := ∫ z in Ioi s, gaussianPDFReal 0 1 z

def normalExcess (s : ℝ) : ℝ := ∫ z in Ioi s, (z - s) * gaussianPDFReal 0 1 z

private abbrev phi := gaussianPDFReal 0 1

theorem standard_pdf_eq_density (x : ℝ) : phi x = GaussianRelayThresholdGain.density x := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    GaussianRelayThresholdGain.density, div_eq_inv_mul]

private theorem phi_eq (x : ℝ) :
    phi x = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x^2) := by
  rw [standard_pdf_eq_density, GaussianRelayThresholdGain.density, div_eq_inv_mul]
  congr 2
  ring

private theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := gaussianPDFReal_nonneg _ _ _

private theorem phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have hd := (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) : ℝ)).exp.const_mul
    ((√(2 * Real.pi))⁻¹)
  convert hd using 1
  · funext y
    exact phi_eq y
  · rw [phi_eq]
    simp only [id_eq, Pi.pow_apply]
    ring

private theorem phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1 / 2 : ℝ)) (by norm_num) 0).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1 / 2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2 * Real.pi))⁻¹) using 1
  · funext x
    rw [phi_eq, Real.rpow_zero, one_mul]
  · simp

private theorem mul_phi_tendsto : Tendsto (fun x => x * phi x) atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1 / 2 : ℝ)) (by norm_num) 1).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1 / 2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2 * Real.pi))⁻¹) using 1
  · funext x
    rw [phi_eq, Real.rpow_one]
    ring
  · simp

private theorem phi_integrable : Integrable phi := integrable_gaussianPDFReal _ _

private theorem mul_phi_integrable : Integrable (fun x => x * phi x) := by
  convert (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
    ((√(2 * Real.pi))⁻¹) using 1
  funext x
  rw [phi_eq]
  ring

private theorem sq_phi_integrable : Integrable (fun x => x^2 * phi x) := by
  have hh := (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := 2)
    (by norm_num) (by norm_num)).const_mul ((√(2 * Real.pi))⁻¹)
  convert hh using 1
  funext x
  rw [phi_eq, Real.rpow_two]
  ring

private theorem tail_first (a : ℝ) : (∫ x in Ioi a, x * phi x) = phi a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -phi x) (f' := fun x => x * phi x) (m := 0)
    (fun x _ => by convert (phi_deriv x).neg using 1; ring)
    mul_phi_integrable.integrableOn (by convert phi_tendsto.neg using 1; simp)
  simpa using hh

private theorem tail_second (a : ℝ) : (∫ x in Ioi a, x^2 * phi x) = normalTail a + a * phi a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -(x * phi x)) (f' := fun x => x^2 * phi x - phi x) (m := 0)
    (fun x _ => by
      have hd := ((hasDerivAt_id x).mul (phi_deriv x)).neg
      change HasDerivAt (fun y => -(y * phi y)) _ x at hd
      convert hd using 1
      simp only [id_eq]
      ring)
    (sq_phi_integrable.sub phi_integrable).integrableOn
    (by convert mul_phi_tendsto.neg using 1; simp)
  rw [integral_sub sq_phi_integrable.integrableOn phi_integrable.integrableOn] at hh
  unfold normalTail
  linarith only [hh]

theorem normalTail_prob (s : ℝ) :
    gaussianReal 0 1 (Ioi s) = ENNReal.ofReal (normalTail s) :=
  gaussianReal_apply_eq_integral _ one_ne_zero _

theorem normalTail_nonneg (s : ℝ) : 0 ≤ normalTail s :=
  integral_nonneg phi_nonneg

theorem normalTail_le_one (s : ℝ) : normalTail s ≤ 1 := by
  have he : ENNReal.ofReal (normalTail s) ≤ ENNReal.ofReal 1 := by
    rw [← normalTail_prob, ENNReal.ofReal_one]
    exact prob_le_one
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp he

/-- A Chernoff bound for the relay's probability of a false threshold crossing. -/
theorem normalTail_le_exp {s : ℝ} (hs : 0 ≤ s) : normalTail s ≤ Real.exp (-s^2 / 2) := by
  have hm := measure_ge_le_exp_mul_mgf
    (μ := gaussianReal 0 1) (X := id) (t := s) s hs (integrable_exp_mul_gaussianReal s)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at hm
  have ht : normalTail s = (gaussianReal 0 1).real (Ioi s) := by
    rw [measureReal_def, normalTail_prob, ENNReal.toReal_ofReal (normalTail_nonneg s)]
  rw [ht]
  have hh : (gaussianReal 0 1).real (Ioi s) ≤ (gaussianReal 0 1).real {z | s ≤ id z} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Ioi_subset_Ici_self)
  refine hh.trans (hm.trans_eq ?_)
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  congr 1
  ring

/-- Mills' lower bound, via the first two tail moments and the square
`(z - s)^2` integrated on the positive tail. -/
theorem normalTail_mills (s : ℝ) :
    GaussianRelayThresholdGain.density s * (s / (1 + s^2)) ≤ normalTail s := by
  have h := setIntegral_mono_on
    (s := Ioi s) ((mul_phi_integrable.const_mul (2 * s)).integrableOn)
    ((sq_phi_integrable.add (phi_integrable.const_mul (s^2))).integrableOn)
    measurableSet_Ioi (fun x _ => by
      dsimp
      nlinarith only [mul_nonneg (sq_nonneg (x - s)) (phi_nonneg x)])
  change (∫ x in Ioi s, (2 * s) * (x * phi x)) ≤
    (∫ x in Ioi s, x^2 * phi x + s^2 * phi x) at h
  rw [integral_const_mul, tail_first, integral_add sq_phi_integrable.integrableOn
    (phi_integrable.const_mul (s^2)).integrableOn, tail_second, integral_const_mul] at h
  change 2 * s * phi s ≤ normalTail s + s * phi s + s^2 * normalTail s at h
  rw [← standard_pdf_eq_density, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- The expected excess at the two clipping thresholds. -/
theorem normalExcess_le {s : ℝ} (hs : 0 < s) :
    normalExcess s ≤ GaussianRelayThresholdGain.density s / s^2 := by
  have hE : normalExcess s = phi s - s * normalTail s := by
    unfold normalExcess normalTail
    simp_rw [sub_mul]
    rw [integral_sub mul_phi_integrable.integrableOn (phi_integrable.const_mul s).integrableOn,
      tail_first, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (normalTail_mills s) hs.le
  rw [← standard_pdf_eq_density] at h
  have he : phi s - s * (phi s * (s / (1 + s^2))) = phi s / (1 + s^2) := by
    field_simp
    ring
  rw [hE, ← standard_pdf_eq_density]
  exact (sub_le_sub_left h _).trans (he.le.trans
    (div_le_div_of_nonneg_left (phi_nonneg _) (sq_pos_of_pos hs) (by linarith)))

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
