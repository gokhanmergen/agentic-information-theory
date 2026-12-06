import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

def flashRelayOn (active : Bool) (zr : ℝ) : Bool :=
  decide (flashAmplitude + GaussianRelayThresholdGain.threshold <
    (if active then flashAmplitude else 0) + zr)

def flashOutputSample (active : Bool) (noise : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  flashMean active (flashRelayOn active noise.1) + noise.2

theorem measurable_flashRelayOn (active : Bool) : Measurable (flashRelayOn active) := by
  unfold flashRelayOn
  apply measurable_to_bool
  have he : (fun zr : ℝ => decide (flashAmplitude + GaussianRelayThresholdGain.threshold <
      (if active then flashAmplitude else 0) + zr)) ⁻¹' {true} =
      {zr : ℝ | flashAmplitude + GaussianRelayThresholdGain.threshold <
        (if active then flashAmplitude else 0) + zr} := by ext; simp
  rw [he]
  exact measurableSet_lt measurable_const (measurable_const.add measurable_id)

theorem measurable_flashOutputSample (active : Bool) : Measurable (flashOutputSample active) := by
  unfold flashOutputSample
  exact ((Measurable.of_discrete (f := flashMean active)).comp
    ((measurable_flashRelayOn active).comp measurable_fst)).add measurable_snd

theorem flashRelayOn_prob (active : Bool) :
    gaussianReal 0 1 {zr | flashRelayOn active zr = true} = ENNReal.ofReal (relayProb active) := by
  have he : {zr | flashRelayOn active zr = true} =
      Ioi (if active then GaussianRelayThresholdGain.threshold else
            flashAmplitude + GaussianRelayThresholdGain.threshold) := by
    ext zr
    cases active <;> simp [flashRelayOn] <;> linarith
  rw [he,normalTail_prob]
  cases active <;> rfl

theorem normalPair_translate (m : ℝ × ℝ) :
    (normalPair 0).map (fun z => m + z) = normalPair m := by
  unfold normalPair
  simp only [Prod.fst_zero, Prod.snd_zero]
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map (m.1 + ·) (m.2 + ·)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_add,
    gaussianReal_map_const_add, zero_add, zero_add]

/-- The Gaussian three-noise block realizes the two-branch mixture. -/
theorem flashOutputSample_law (active : Bool) :
    ((gaussianReal 0 1).prod (normalPair 0)).map (flashOutputSample active) = flashOutput active := by
  ext U hU
  let S := {zr | flashRelayOn active zr = true}
  let V (b : Bool) := (fun z => flashMean active b + z) ⁻¹' U
  have hS : MeasurableSet S := (measurable_flashRelayOn active) (measurableSet_singleton _)
  have hV (b) : MeasurableSet (V b) := (measurable_const.add measurable_id) hU
  have hpre : (flashOutputSample active) ⁻¹' U = Sᶜ ×ˢ V false ∪ S ×ˢ V true := by
    ext w
    rcases w with ⟨r,z⟩
    cases hr : flashRelayOn active r <;> simp [flashOutputSample, S, V, hr]
  have hd : Disjoint (Sᶜ ×ˢ V false) (S ×ˢ V true) := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => h₁.1 h₂.1
  have hcomp : (gaussianReal 0 1) Sᶜ = ENNReal.ofReal (1 - relayProb active) := by
    rw [measure_compl hS (measure_ne_top _ _), show (gaussianReal 0 1) S = _ from flashRelayOn_prob active,
      measure_univ, ENNReal.ofReal_sub 1 (relayProb_nonneg active), ENNReal.ofReal_one]
  have hp (b : Bool) : (normalPair 0) (V b) = normalPair (flashMean active b) U := by
    rw [← normalPair_translate (flashMean active b)]
    exact (Measure.map_apply (show Measurable (fun z : ℝ × ℝ => flashMean active b + z) from
      by fun_prop) hU).symm
  rw [Measure.map_apply (measurable_flashOutputSample active) hU, hpre,
    measure_union hd (hS.prod (hV true)), Measure.prod_prod, Measure.prod_prod,
    hcomp, show (gaussianReal 0 1) S = _ from flashRelayOn_prob active, hp, hp]
  unfold flashOutput
  rw [add_apply, smul_apply, smul_apply]
  rfl

/-- The per-message mean relay energy in one two-slot block. -/
theorem flashBlock_relay_energy (active : Bool) :
    (∫⁻ zr, ENNReal.ofReal
      ((if flashRelayOn active zr then (3 / 2) * Real.sqrt flashAmplitude else 0)^2)
      ∂(gaussianReal 0 1)) =
    ENNReal.ofReal ((9 / 4) * flashAmplitude * relayProb active) := by
  let S := {zr | flashRelayOn active zr = true}
  have hS : MeasurableSet S := (measurable_flashRelayOn active) (measurableSet_singleton _)
  have hsq : ((3 / 2 : ℝ) * Real.sqrt flashAmplitude)^2 = (9/4)*flashAmplitude := by
    rw [mul_pow, Real.sq_sqrt (by norm_num [flashAmplitude])]
    ring
  have hf (zr : ℝ) :
      ENNReal.ofReal ((if flashRelayOn active zr then (3 / 2) * Real.sqrt flashAmplitude else 0)^2) =
      S.indicator (fun _ => ENNReal.ofReal ((9 / 4) * flashAmplitude)) zr := by
    cases hr : flashRelayOn active zr <;> simp [S, hr, hsq]
  simp_rw [hf]
  rw [lintegral_indicator hS, setLIntegral_const,
    show (gaussianReal 0 1) S = _ from flashRelayOn_prob active,
    ENNReal.ofReal_mul (show 0 ≤ (9 / 4) * flashAmplitude by norm_num [flashAmplitude]),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (9 / 4 : ℝ))]

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
