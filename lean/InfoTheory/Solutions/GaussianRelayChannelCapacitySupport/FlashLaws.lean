import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashParameters
import InfoTheory.Bridge.GaussianConverse

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

def normalPair (x : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal x.1 1).prod (gaussianReal x.2 1)

instance (x : ℝ × ℝ) : IsProbabilityMeasure (normalPair x) := by
  unfold normalPair
  infer_instance

def shiftedRatio (x y : ℝ × ℝ) : ℝ :=
  Real.exp (x.1 * y.1 + x.2 * y.2 - (x.1^2 + x.2^2) / 2)

theorem shiftedRatio_pos (x y : ℝ × ℝ) : 0 < shiftedRatio x y := Real.exp_pos _

private theorem normal_pdf_ratio (m y : ℝ) :
    gaussianPDF m 1 y = gaussianPDF 0 1 y * ENNReal.ofReal (Real.exp (m*y - m^2/2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, ← mul_assoc]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem normal_shift_density (m : ℝ) :
    gaussianReal m 1 = (gaussianReal 0 1).withDensity
      (fun y => ENNReal.ofReal (Real.exp (m*y - m^2/2))) := by
  rw [gaussianReal_of_var_ne_zero m one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext y
  exact normal_pdf_ratio m y

theorem normal_pair_shift_density (x : ℝ × ℝ) :
    normalPair x = (normalPair 0).withDensity (fun y => ENNReal.ofReal (shiftedRatio x y)) := by
  unfold normalPair
  haveI (m : ℝ) : IsProbabilityMeasure ((gaussianReal 0 1).withDensity
      (fun y => ENNReal.ofReal (Real.exp (m*y - m^2/2)))) :=
    normal_shift_density m ▸ inferInstance
  rw [normal_shift_density x.1, normal_shift_density x.2,
    Bridge.prod_withDensity_eq _ _ (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold shiftedRatio
  congr 2
  ring

def flashMean (active relayOn : Bool) : ℝ × ℝ :=
  (if active then flashAmplitude else 0,
    (if active then Real.sqrt flashAmplitude / 2 else 0) +
      (if relayOn then (3 / 2) * Real.sqrt flashAmplitude else 0))

def relayProb (active : Bool) : ℝ := if active then activeRelayProb else idleRelayProb

theorem relayProb_nonneg (active : Bool) : 0 ≤ relayProb active := by
  cases active
  · exact idleRelayProb_pos.le
  · exact activeRelayProb_pos.le

theorem relayProb_le_one (active : Bool) : relayProb active ≤ 1 := by
  cases active <;> exact normalTail_le_one _

def flashOutput (active : Bool) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - relayProb active) • normalPair (flashMean active false) +
    ENNReal.ofReal (relayProb active) • normalPair (flashMean active true)

instance (active : Bool) : IsProbabilityMeasure (flashOutput active) where
  measure_univ := by
    simp only [flashOutput, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (relayProb_le_one active)) (relayProb_nonneg active)]
    simp

def flashRatio (active : Bool) (y : ℝ × ℝ) : ℝ :=
  (1 - relayProb active) * shiftedRatio (flashMean active false) y +
    relayProb active * shiftedRatio (flashMean active true) y

theorem flashRatio_pos (active : Bool) (y : ℝ × ℝ) : 0 < flashRatio active y := by
  have h : 0 < relayProb active := by
    cases active
    · exact idleRelayProb_pos
    · exact activeRelayProb_pos
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (relayProb_le_one active)) (shiftedRatio_pos _ _).le)
    (mul_pos h (shiftedRatio_pos _ _))

theorem continuous_flashRatio (active : Bool) : Continuous (flashRatio active) := by
  unfold flashRatio shiftedRatio
  fun_prop

theorem flashOutput_density (active : Bool) :
    flashOutput active = (normalPair 0).withDensity (fun y => ENNReal.ofReal (flashRatio active y)) := by
  unfold flashOutput
  rw [normal_pair_shift_density (flashMean active false),
    normal_pair_shift_density (flashMean active true),
    ← withDensity_smul _ (by unfold shiftedRatio; fun_prop),
    ← withDensity_smul _ (by unfold shiftedRatio; fun_prop),
    ← withDensity_add_left (by unfold shiftedRatio; fun_prop)]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, flashRatio]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (relayProb_le_one active)),
    ← ENNReal.ofReal_mul (relayProb_nonneg active), ← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr (relayProb_le_one active)) (shiftedRatio_pos _ _).le)
      (mul_nonneg (relayProb_nonneg active) (shiftedRatio_pos _ _).le)]

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
