import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashClipping
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FiniteQuantizer

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

private def u (b : Bool) : ℝ := if b then 2 else 1 / 2

private theorem active_mean (b : Bool) :
    flashMean true b = (flashAmplitude, u b * Real.sqrt flashAmplitude) := by
  cases b <;> simp [flashMean, u] <;> ring

private theorem branch_squares (b : Bool) :
    (flashMean true b).1^2 + (flashMean true b).2^2 =
      flashAmplitude^2 + (u b)^2 * flashAmplitude := by
  rw [active_mean]
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ flashAmplitude by norm_num [flashAmplitude])]

private theorem negative_log_prior :
    -Real.log flashPrior = flashAmplitude^2/2 + 5 * flashAmplitude := by
  rw [flashPrior, Real.log_exp]
  ring

set_option maxHeartbeats 650000 in
private theorem normalPair_expected_idle (b : Bool) :
    Integrable idleCharge (normalPair (flashMean true b)) ∧
      (∫ y, idleCharge y ∂(normalPair (flashMean true b))) ≤ 1 := by
  let β := (3 / 2 : ℝ) * Real.sqrt flashAmplitude
  have hshape (y : ℝ × ℝ) :
      idleCharge y = idleRelayProb * Real.exp (β * y.2 - β^2/2) := by
    unfold idleCharge shiftedRatio
    simp [flashMean, β]
  have h := normalPair_exp_second (flashMean true b) β
  have he : idleCharge = (fun y : ℝ × ℝ => idleRelayProb * Real.exp (β*y.2-β^2/2)) :=
    funext hshape
  rw [he]
  have hi : Integrable (fun y : ℝ × ℝ => idleRelayProb * Real.exp (β*y.2-β^2/2))
      (normalPair (flashMean true b)) := h.1.const_mul idleRelayProb
  refine ⟨hi, ?_⟩
  rw [integral_const_mul, h.2]
  have hle : β * (flashMean true b).2 ≤ 3 * flashAmplitude := by
    rw [active_mean]
    change β * (u b * Real.sqrt flashAmplitude) ≤ _
    unfold β
    rw [show (3 / 2 : ℝ) * √flashAmplitude * (u b * √flashAmplitude) =
        (3 / 2) * u b * (√flashAmplitude)^2 by ring,
      Real.sq_sqrt (by norm_num [flashAmplitude])]
    cases b <;> norm_num [u, flashAmplitude]
  have ht := normalTail_le_exp (show 0 ≤ flashAmplitude + GaussianRelayThresholdGain.threshold by norm_num
    [flashAmplitude, GaussianRelayThresholdGain.threshold])
  unfold idleRelayProb
  calc
    _ ≤ Real.exp (-(flashAmplitude + GaussianRelayThresholdGain.threshold)^2/2) *
        Real.exp (3 * flashAmplitude) :=
      mul_le_mul ht (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by norm_num [flashAmplitude, GaussianRelayThresholdGain.threshold])

private theorem clipped_branch (b : Bool) :
    let H := fun y => min (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y))
    Integrable H (normalPair (flashMean true b)) ∧
      flashAmplitude^2/2 + flashAmplitude * ((u b)^2/2 - normalExcess (5 - (u b)^2/2)) - 2 ≤
        ∫ y, H y ∂(normalPair (flashMean true b)) := by
  dsimp only
  let x := flashMean true b
  let C := -Real.log flashPrior
  let L := fun y => Real.log (shiftedRatio x y)
  let B := fun z : ℝ => (x.1^2 + x.2^2)/2 + Real.sqrt (x.1^2 + x.2^2) * z
  have hL : Measurable L := by unfold L shiftedRatio; simp only [Real.log_exp]; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have he : (normalPair x).map L = (gaussianReal 0 1).map B := branch_log_map x
  have hInt : Integrable (fun z : ℝ => min C (B z)) (gaussianReal 0 1) :=
    (integrable_const _).inf
      ((integrable_const _).add ((memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).const_mul _))
  have hmin : Measurable (fun z : ℝ => min C z) := continuous_const.min continuous_id |>.measurable
  have hIB : Integrable (fun z => min C z) ((gaussianReal 0 1).map B) :=
    (integrable_map_measure hmin.aestronglyMeasurable hB.aemeasurable).2 hInt
  have hI : Integrable (fun y => min C (L y)) (normalPair x) :=
    (he.symm ▸ hIB).comp_measurable hL
  refine ⟨hI, ?_⟩
  change _ ≤ ∫ y, min C (L y) ∂(normalPair x)
  rw [← integral_map hL.aemeasurable hmin.aestronglyMeasurable, he,
    integral_map hB.aemeasurable hmin.aestronglyMeasurable]
  have h := clipped_gaussian_lower (A := flashAmplitude) (u := u b) (k := 5)
    (by norm_num [flashAmplitude])
  dsimp only at h
  have hU : (u b)^2/2 ≤ 2 := by cases b <;> norm_num [u]
  have hform (z : ℝ) : B z = flashAmplitude^2/2 + (u b)^2/2 * flashAmplitude +
      Real.sqrt (flashAmplitude^2 + (u b)^2 * flashAmplitude) * z := by
    unfold B x
    rw [branch_squares]
    ring
  simp_rw [hform]
  rw [show C = flashAmplitude^2/2 + 5*flashAmplitude from negative_log_prior]
  linarith only [h, hU]

private theorem branch_test_lower (b : Bool) :
    flashAmplitude^2/2 + flashAmplitude * ((u b)^2/2 - normalExcess (5 - (u b)^2/2)) +
      Real.log (switchWeight b) - 3 - Real.log 2 ≤
      ∫ y, flashTest y ∂(normalPair (flashMean true b)) := by
  let μ := normalPair (flashMean true b)
  let h := fun y => min (-Real.log flashPrior) (Real.log (shiftedRatio (flashMean true b) y))
  have hi : Integrable flashTest μ :=
    .of_bound continuous_flashTest.measurable.aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (flashTest_bounds y).1]
      exact (flashTest_bounds y).2)
  obtain ⟨hh, hlow⟩ := clipped_branch b
  obtain ⟨hc, hcle⟩ := normalPair_expected_idle b
  change Integrable h μ at hh
  change Integrable idleCharge μ at hc
  have hbase : Integrable (fun y => h y + Real.log (switchWeight b)) μ :=
    hh.add (integrable_const _)
  have hsub : Integrable (fun y => h y + Real.log (switchWeight b) - idleCharge y) μ := hbase.sub hc
  have hfull := (hsub.sub (integrable_const (Real.log 2)))
  have hm := integral_mono hfull hi (flashTest_branch_lower b)
  have hbaseEq : (∫ y, h y + Real.log (switchWeight b) ∂μ) =
      (∫ y, h y ∂μ) + ∫ _ : ℝ × ℝ, Real.log (switchWeight b) ∂μ :=
    integral_add hh (integrable_const _)
  have hsubEq : (∫ y, h y + Real.log (switchWeight b) - idleCharge y ∂μ) =
      (∫ y, h y + Real.log (switchWeight b) ∂μ) - ∫ y, idleCharge y ∂μ :=
    integral_sub hbase hc
  change (∫ y, h y + Real.log (switchWeight b) - idleCharge y - Real.log 2 ∂μ) ≤ _ at hm
  rw [integral_sub hsub (integrable_const _), hsubEq, hbaseEq, integral_const, integral_const] at hm
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hm
  linarith only [hm, hlow, hcle]

private theorem switch_entropy_bound :
    (1 - activeRelayProb) * Real.log (1 - activeRelayProb) +
      activeRelayProb * Real.log activeRelayProb ≥ -Real.log 2 := by
  let q := activeRelayProb
  have hq_pos : 0 < q := activeRelayProb_pos
  have h₁ : 0 < 1-q := switchWeight_pos false
  have hb := Known.binaryEntropy_le_one hq_pos.le (normalTail_le_one _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : binaryEntropy q * Real.log 2 =
      -((1-q) * Real.log (1-q) + q * Real.log q) := by
    unfold binaryEntropy negPLogP log2
    rw [ite_eq_right (not_le_of_gt hq_pos), ite_eq_right (not_le_of_gt h₁)]
    field_simp [hlog.ne']
    ring
  have hh := mul_le_mul_of_nonneg_right hb hlog.le
  change _ ≥ -Real.log 2
  linarith only [he, hh]

/-- The test expectation pays the exact energy with room for finite quantization. -/
theorem flash_information_margin :
    flashEnergy / 2 < flashPrior * ((∫ y, flashTest y ∂(flashOutput true)) - 1) := by
  let q := activeRelayProb
  let I := ∫ y, flashTest y ∂(flashOutput true)
  have hq : 0 ≤ q := activeRelayProb_pos.le
  have h₁ : 0 ≤ 1-q := (switchWeight_pos false).le
  have hi (b : Bool) : Integrable flashTest (normalPair (flashMean true b)) :=
    .of_bound continuous_flashTest.measurable.aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (flashTest_bounds y).1]
      exact (flashTest_bounds y).2)
  have hI : I = (1-q)*(∫ y, flashTest y ∂(normalPair (flashMean true false))) +
      q*(∫ y, flashTest y ∂(normalPair (flashMean true true))) := by
    unfold I flashOutput
    rw [integral_add_measure ((hi false).smul_measure ENNReal.ofReal_ne_top)
      ((hi true).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
    simp [relayProb, q, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal h₁]
  have hl₀ := mul_le_mul_of_nonneg_left (branch_test_lower false) h₁
  have hl₁ := mul_le_mul_of_nonneg_left (branch_test_lower true) hq
  have hS₀ : 5 - (u false)^2/2 = 39/8 := by norm_num [u]
  have hS₁ : 5 - (u true)^2/2 = 3 := by norm_num [u]
  have hu₀ : (u false)^2/2 = 1/8 := by norm_num [u]
  have hu₁ : (u true)^2/2 = 2 := by norm_num [u]
  have hw₀ : switchWeight false = 1-q := rfl
  have hw₁ : switchWeight true = q := rfl
  rw [hS₀, hu₀, hw₀] at hl₀
  rw [hS₁, hu₁, hw₁] at hl₁
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith only [h]
  have hEntropy : (1-q) * Real.log (1-q) + q * Real.log q ≥ -Real.log 2 :=
    switch_entropy_bound
  have hbound : I > flashAmplitude^2/2 + flashAmplitude *
      ((1-q)*(1/8-normalExcess (39/8)) + q*(2-normalExcess 3)) - 5 := by
    nlinarith only [hI, hl₀, hl₁, hEntropy, hlog]
  have hsave := flash_saving_of_information (I := flashPrior * I) (by
    rwa [mul_div_cancel_left₀ _ flashPrior_pos.ne'])
  change _ < flashPrior * (I - 1)
  nlinarith only [hsave, flashPrior_pos]

/-- A measurable finite-output grid inherits the exact strict saving. -/
theorem exists_flash_grid :
    ∃ k : ℕ, flashEnergy / 2 < (quantizedDMC flashOutput (gridIndex k) (measurable_gridIndex k)).mutualInfo
      (ProbDist.bernoulli flashPrior flashPrior_pos.le flashPrior_lt_one.le) * Real.log 2 :=
  exists_grid_of_variational_test flashOutput continuous_flashTest flashPrior_pos flashPrior_lt_one
    flashTest_bounds flashTest_exp_le_two flash_information_margin

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
