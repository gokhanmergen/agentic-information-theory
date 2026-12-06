import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashLaws

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

def mixtureRatio (y : ℝ × ℝ) : ℝ :=
  (1 - flashPrior) * flashRatio false y + flashPrior * flashRatio true y

def flashTest (y : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (mixtureRatio y / flashRatio true y))

def switchWeight (b : Bool) : ℝ := if b then activeRelayProb else 1 - activeRelayProb

def idleCharge (y : ℝ × ℝ) : ℝ :=
  idleRelayProb * shiftedRatio (flashMean false true) y

private theorem mixtureRatio_pos (y : ℝ × ℝ) : 0 < mixtureRatio y := by
  unfold mixtureRatio
  positivity [flashPrior_pos, flashPrior_lt_one, flashRatio_pos false y, flashRatio_pos true y]

theorem continuous_flashTest : Continuous flashTest := by
  have h : Continuous mixtureRatio := by
    unfold mixtureRatio
    exact (continuous_const.mul (continuous_flashRatio false)).add
      (continuous_const.mul (continuous_flashRatio true))
  exact continuous_const.max
    ((h.div (continuous_flashRatio true) (fun y => (flashRatio_pos true y).ne')).log
      (fun y => (div_pos (mixtureRatio_pos y) (flashRatio_pos true y)).ne')).neg

theorem flashTest_bounds (y : ℝ × ℝ) : 0 ≤ flashTest y ∧ flashTest y ≤ -Real.log flashPrior := by
  refine ⟨le_max_left _ _, max_le (neg_nonneg.mpr (Real.log_nonpos flashPrior_pos.le flashPrior_lt_one.le)) ?_⟩
  apply neg_le_neg
  apply Real.log_le_log flashPrior_pos
  apply (le_div_iff₀ (flashRatio_pos true y)).2
  unfold mixtureRatio
  linarith only [mul_nonneg (sub_nonneg.mpr flashPrior_lt_one.le) (flashRatio_pos false y).le]

private theorem switchWeight_le_one (b : Bool) : switchWeight b ≤ 1 := by
  cases b
  · exact sub_le_self _ activeRelayProb_pos.le
  · exact normalTail_le_one _

theorem switchWeight_pos (b : Bool) : 0 < switchWeight b := by
  cases b
  · change 0 < 1 - activeRelayProb
    apply sub_pos.mpr
    unfold activeRelayProb
    apply (normalTail_le_exp (by norm_num [GaussianRelayThresholdGain.threshold])).trans_lt
    apply Real.exp_lt_one_iff.mpr
    norm_num [GaussianRelayThresholdGain.threshold]
  · exact activeRelayProb_pos

private theorem branch_ratio_le (b : Bool) (y : ℝ × ℝ) :
    switchWeight b * shiftedRatio (flashMean true b) y ≤ flashRatio true y := by
  cases b
  · exact le_add_of_nonneg_right (mul_nonneg activeRelayProb_pos.le (shiftedRatio_pos _ _).le)
  · exact le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr (normalTail_le_one _)) (shiftedRatio_pos _ _).le)

theorem idleCharge_nonneg (y : ℝ × ℝ) : 0 ≤ idleCharge y :=
  mul_nonneg idleRelayProb_pos.le (shiftedRatio_pos _ _).le

private theorem log_idle_le (y : ℝ × ℝ) : Real.log (flashRatio false y) ≤ idleCharge y := by
  have h0 : shiftedRatio (flashMean false false) y = 1 := by
    simp [shiftedRatio, flashMean]
  have hb : flashRatio false y = 1 - idleRelayProb + idleCharge y := by
    unfold flashRatio idleCharge
    rw [h0]
    simp [relayProb]
  exact (Real.log_le_sub_one_of_pos (flashRatio_pos false y)).trans
    (by rw [hb]; linarith only [idleRelayProb_pos])

/-- The variational test preserves the saturation threshold and pays only
the log branch weight and the idle-tail correction. -/
theorem flashTest_branch_lower (b : Bool) (y : ℝ × ℝ) :
    min (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y)) +
      Real.log (switchWeight b) - idleCharge y - Real.log 2 ≤ flashTest y := by
  have hab : 0 < flashRatio false y / flashRatio true y :=
    div_pos (flashRatio_pos false y) (flashRatio_pos true y)
  have hmix : mixtureRatio y / flashRatio true y =
      flashPrior + (1 - flashPrior) * (flashRatio false y / flashRatio true y) := by
    unfold mixtureRatio
    field_simp [(flashRatio_pos true y).ne']
    ring
  have h := GaussianRelayThresholdGain.mixture_log_bound flashPrior_pos flashPrior_lt_one.le hab
  have hl := Real.log_le_log (mul_pos (switchWeight_pos b) (shiftedRatio_pos _ _))
    (branch_ratio_le b y)
  rw [Real.log_mul (switchWeight_pos b).ne' (shiftedRatio_pos _ _).ne'] at hl
  have hcomp : Real.log (shiftedRatio (flashMean true b) y) + Real.log (switchWeight b) -
      idleCharge y ≤ -Real.log (flashRatio false y / flashRatio true y) := by
    rw [Real.log_div (flashRatio_pos false y).ne' (flashRatio_pos true y).ne']
    linarith only [hl, log_idle_le y]
  have hmin : min (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y)) +
      Real.log (switchWeight b) - idleCharge y ≤
      min (-Real.log flashPrior) (-Real.log (flashRatio false y / flashRatio true y)) := by
    apply le_min
    · have hlog := Real.log_nonpos (switchWeight_pos b).le (switchWeight_le_one b)
      linarith only [min_le_left (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y)),
        hlog, idleCharge_nonneg y]
    · have hle := min_le_right (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y))
      linarith only [hcomp, hle]
  exact (sub_le_sub_right hmin _).trans (h.trans (by unfold flashTest; rw [hmix]; exact le_max_right _ _))

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem mix_density :
    ENNReal.ofReal (1 - flashPrior) • flashOutput false + ENNReal.ofReal flashPrior • flashOutput true =
      (normalPair 0).withDensity (fun y => ENNReal.ofReal (mixtureRatio y)) := by
  rw [flashOutput_density false, flashOutput_density true,
    ← withDensity_smul _ (continuous_flashRatio false).measurable.ennreal_ofReal,
    ← withDensity_smul _ (continuous_flashRatio true).measurable.ennreal_ofReal,
    ← withDensity_add_left
      (f := ENNReal.ofReal (1 - flashPrior) • fun x => ENNReal.ofReal (flashRatio false x))
      (by
        change Measurable (fun x => ENNReal.ofReal (1 - flashPrior) * ENNReal.ofReal (flashRatio false x))
        exact measurable_const.mul (continuous_flashRatio false).measurable.ennreal_ofReal)]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixtureRatio]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr flashPrior_lt_one.le),
    ← ENNReal.ofReal_mul flashPrior_pos.le,
    ← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr flashPrior_lt_one.le) (flashRatio_pos _ _).le)
      (mul_nonneg flashPrior_pos.le (flashRatio_pos _ _).le)]

private theorem mix_mass : (∫⁻ y, ENNReal.ofReal (mixtureRatio y) ∂(normalPair 0)) = 1 := by
  have h := withDensity_apply (μ := normalPair 0) (fun y => ENNReal.ofReal (mixtureRatio y))
    MeasurableSet.univ
  rw [Measure.restrict_univ, ← mix_density] at h
  rw [← h]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr flashPrior_lt_one.le) flashPrior_pos.le]
  simp

private theorem active_mass : (∫⁻ y, ENNReal.ofReal (flashRatio true y) ∂(normalPair 0)) = 1 := by
  have h := withDensity_apply (μ := normalPair 0) (fun y => ENNReal.ofReal (flashRatio true y))
    MeasurableSet.univ
  rw [Measure.restrict_univ, ← flashOutput_density] at h
  rw [← h]
  exact measure_univ

private theorem exp_test_mul_le (y : ℝ × ℝ) :
    mixtureRatio y * Real.exp (flashTest y) ≤ mixtureRatio y + flashRatio true y := by
  unfold flashTest
  by_cases h : -Real.log (mixtureRatio y / flashRatio true y) ≤ 0
  · rw [max_eq_left h, Real.exp_zero, mul_one]
    exact le_add_of_nonneg_right (flashRatio_pos _ _).le
  · rw [max_eq_right (le_of_not_ge h), Real.exp_neg,
      Real.exp_log (div_pos (mixtureRatio_pos y) (flashRatio_pos _ _)), inv_div]
    have he : mixtureRatio y * (flashRatio true y / mixtureRatio y) = flashRatio true y := by
      field_simp [(mixtureRatio_pos y).ne']
    rw [he]
    exact le_add_of_nonneg_left (mixtureRatio_pos y).le

/-- The bounded nonnegative test uses clipping level zero. Its exponential
moment under the output mixture is at most two. -/
theorem flashTest_exp_le_two :
    (1 - flashPrior) * (∫ y, Real.exp (flashTest y) ∂(flashOutput false)) +
      flashPrior * (∫ y, Real.exp (flashTest y) ∂(flashOutput true)) ≤ 2 := by
  let g := fun y => Real.exp (flashTest y)
  have hg : Measurable g := continuous_flashTest.measurable.exp
  have hmixMeas : Measurable mixtureRatio :=
    (measurable_const.mul (continuous_flashRatio false).measurable).add
      (measurable_const.mul (continuous_flashRatio true).measurable)
  have hi (b : Bool) : Integrable g (flashOutput b) :=
    .of_bound hg.aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (flashTest_bounds y).2)
  have hlin :
      (∫⁻ y, ENNReal.ofReal (g y) ∂
        (ENNReal.ofReal (1 - flashPrior) • flashOutput false + ENNReal.ofReal flashPrior • flashOutput true)) ≤
      2 := by
    rw [mix_density, lintegral_withDensity_eq_lintegral_mul _
      hmixMeas.ennreal_ofReal hg.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (mixtureRatio y) + ENNReal.ofReal (flashRatio true y) ∂(normalPair 0) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (mixtureRatio y) * ENNReal.ofReal (g y) ≤
          ENNReal.ofReal (mixtureRatio y) + ENNReal.ofReal (flashRatio true y)
        rw [← ENNReal.ofReal_mul (mixtureRatio_pos y).le,
          ← ENNReal.ofReal_add (mixtureRatio_pos y).le (flashRatio_pos true y).le]
        exact ENNReal.ofReal_le_ofReal (exp_test_mul_le y)
      _ = 2 := by
        rw [lintegral_add_left hmixMeas.ennreal_ofReal, mix_mass, active_mass]
        norm_num
  have hi₀ := (hi false).smul_measure (c := ENNReal.ofReal (1 - flashPrior)) ENNReal.ofReal_ne_top
  have hi₁ := (hi true).smul_measure (c := ENNReal.ofReal flashPrior) ENNReal.ofReal_ne_top
  have hi' := hi₀.add_measure hi₁
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun y => (Real.exp_pos (flashTest y)).le)] at hlin
  have h : (∫ y, g y ∂
      (ENNReal.ofReal (1 - flashPrior) • flashOutput false + ENNReal.ofReal flashPrior • flashOutput true)) ≤ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (by simpa using hlin)
  rw [integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure] at h
  simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr flashPrior_lt_one.le),
    ENNReal.toReal_ofReal flashPrior_pos.le, smul_eq_mul] using h

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
