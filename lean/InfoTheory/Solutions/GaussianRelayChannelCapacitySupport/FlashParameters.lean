import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.GaussianTail

open Real

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open GaussianRelayThresholdGain (threshold threshold_gain finite_excess)

noncomputable section

def flashAmplitude : ℝ := 10^12

def flashPrior : ℝ := Real.exp (-(flashAmplitude^2) / 2 - 5 * flashAmplitude)

def activeRelayProb : ℝ := normalTail threshold

def idleRelayProb : ℝ := normalTail (flashAmplitude + threshold)

def flashSourceEnergy : ℝ := flashPrior * (flashAmplitude^2 + flashAmplitude / 4)

def flashRelayEnergy : ℝ :=
  (9 / 4) * flashAmplitude * ((1 - flashPrior) * idleRelayProb + flashPrior * activeRelayProb)

def flashEnergy : ℝ := flashSourceEnergy + flashRelayEnergy

theorem flashPrior_pos : 0 < flashPrior := Real.exp_pos _

theorem flashPrior_lt_one : flashPrior < 1 := by
  unfold flashPrior flashAmplitude
  exact Real.exp_lt_one_iff.mpr (by norm_num)

theorem idleRelayProb_pos : 0 < idleRelayProb := by
  unfold idleRelayProb
  refine lt_of_lt_of_le ?_ (normalTail_mills _)
  unfold GaussianRelayThresholdGain.density flashAmplitude threshold
  positivity

theorem activeRelayProb_pos : 0 < activeRelayProb := by
  unfold activeRelayProb
  refine lt_of_lt_of_le ?_ (normalTail_mills _)
  unfold GaussianRelayThresholdGain.density threshold
  positivity

theorem flashEnergy_pos : 0 < flashEnergy := by
  have hp := flashPrior_pos
  have h₁ := flashPrior_lt_one
  have hq₀ := idleRelayProb_pos
  have hq₁ := activeRelayProb_pos
  unfold flashEnergy flashSourceEnergy flashRelayEnergy flashAmplitude
  positivity

private theorem idleProb_le : idleRelayProb ≤ flashPrior * Real.exp (-flashAmplitude / 20) := by
  unfold idleRelayProb flashPrior
  rw [← Real.exp_add]
  refine (normalTail_le_exp (by norm_num [flashAmplitude, threshold])).trans ?_
  exact Real.exp_le_exp.mpr (by norm_num [flashAmplitude, threshold])

theorem idleRelayEnergy_half_le :
    (9 / 8) * flashAmplitude * ((1 - flashPrior) * idleRelayProb) / flashPrior ≤ 45 / 2 := by
  have hP : 0 < flashAmplitude := by norm_num [flashAmplitude]
  have htail : idleRelayProb / flashPrior ≤ Real.exp (-flashAmplitude / 20) :=
    (div_le_iff₀ flashPrior_pos).2 (by simpa only [mul_comm] using idleProb_le)
  have hmul :
      (1 - flashPrior) * idleRelayProb / flashPrior ≤ Real.exp (-flashAmplitude / 20) := by
    apply le_trans _ htail
    apply div_le_div_of_nonneg_right _ flashPrior_pos.le
    nlinarith only [mul_nonneg flashPrior_pos.le idleRelayProb_pos.le]
  have hx : flashAmplitude / 20 ≤ Real.exp (flashAmplitude / 20) := by
    linarith only [Real.add_one_le_exp (flashAmplitude / 20)]
  have he : flashAmplitude * Real.exp (-flashAmplitude / 20) ≤ 20 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hx]
  calc
    _ = (9 / 8) * flashAmplitude * ((1 - flashPrior) * idleRelayProb / flashPrior) := by ring
    _ ≤ (9 / 8) * flashAmplitude * Real.exp (-flashAmplitude / 20) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ _ := by linarith only [he]

/-- Once the two clipped active-branch expectations have been bounded,
the scalar certificate gives a strict margin over total energy. -/
theorem flash_saving_of_information {I : ℝ}
    (hI : I / flashPrior >
      flashAmplitude^2 / 2 + flashAmplitude *
        ((1 - activeRelayProb) * (1 / 8 - normalExcess (39 / 8)) +
          activeRelayProb * (2 - normalExcess 3)) - 5) :
    (145 / 2) * flashPrior < I - flashEnergy / 2 := by
  let γ := activeRelayProb * (3 / 4) -
    (1 - activeRelayProb) * normalExcess (39 / 8) - activeRelayProb * normalExcess 3
  have hγ : (1 / 10^10 : ℝ) < γ :=
    threshold_gain (normalTail_le_one _) (normalTail_mills _)
      (normalExcess_le (by norm_num)) (normalExcess_le (by norm_num))
  apply finite_excess flashPrior_pos hγ
  have hidle := idleRelayEnergy_half_le
  have henergy : flashEnergy / (2 * flashPrior) =
      flashAmplitude^2 / 2 + flashAmplitude / 8 + (9 / 8) * flashAmplitude * activeRelayProb +
        (9 / 8) * flashAmplitude * ((1 - flashPrior) * idleRelayProb) / flashPrior := by
    unfold flashEnergy flashSourceEnergy flashRelayEnergy
    field_simp [flashPrior_pos.ne']
    ring
  rw [henergy]
  unfold γ
  change _ > flashAmplitude * _ - 5 - 45 / 2
  nlinarith only [hI, hidle]

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
