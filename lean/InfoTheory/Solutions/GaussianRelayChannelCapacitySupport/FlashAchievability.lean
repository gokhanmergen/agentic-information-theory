import InfoTheory.Problems.GaussianRelayChannelCapacity
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashInformation
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashDecoder
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashSubcode

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open InfoTheory.Problems.GaussianRelayChannelCapacity
open InfoTheory.Known.CostConstrainedCoding

noncomputable section

private def flashCost (b : Bool) : ℝ := if b then 1 else 0

private def sourcePower (B : ℝ) : ℝ := B * (flashAmplitude^2 + flashAmplitude/4) / 2

private def relayPower (B : ℝ) : ℝ :=
  (9/4) * flashAmplitude * ((1-B)*idleRelayProb + B*activeRelayProb) / 2

private theorem sourcePower_pos {B : ℝ} (hB : 0 < B) : 0 < sourcePower B := by
  unfold sourcePower flashAmplitude
  positivity

private theorem relayPower_pos {B : ℝ} (hB : 0 < B) (h₁ : B < 1) : 0 < relayPower B := by
  have hq := activeRelayProb_pos
  have hq₀ := idleRelayProb_pos
  unfold relayPower flashAmplitude
  positivity

private theorem idle_le_active : idleRelayProb ≤ activeRelayProb := by
  unfold idleRelayProb activeRelayProb
  rw [← ENNReal.ofReal_le_ofReal_iff (normalTail_nonneg _), ← normalTail_prob, ← normalTail_prob]
  exact measure_mono (Set.Ioi_subset_Ioi (by norm_num [flashAmplitude]))

private theorem source_budget {l r : ℕ} {B : ℝ} (hB : 0 < B) (bits : Fin l → Bool)
    (hc : ∑ j, flashCost (bits j) ≤ (l : ℝ) * B) :
    ∑ i : Fin (l*2+r), (flashBlockEncoder bits i)^2 ≤ ((l*2+r : ℕ) : ℝ) * sourcePower B := by
  rw [physical_source_energy]
  have hform : ∀ b, pairedSourceEnergy b = (flashAmplitude^2 + flashAmplitude/4) * flashCost b := by
    intro b
    cases b <;> simp [pairedSourceEnergy, flashCost]
  simp_rw [hform]
  rw [← Finset.mul_sum]
  have hcoef : 0 ≤ flashAmplitude^2 + flashAmplitude/4 := by unfold flashAmplitude; positivity
  have h := mul_le_mul_of_nonneg_left hc hcoef
  push_cast
  have hr := mul_nonneg (Nat.cast_nonneg r) (sourcePower_pos hB).le
  unfold sourcePower at hr ⊢
  linarith only [h, hr]

private theorem relay_budget {l r : ℕ} {B : ℝ} (hB : 0 < B) (h₁ : B < 1) (bits : Fin l → Bool)
    (hc : ∑ j, flashCost (bits j) ≤ (l : ℝ) * B) :
    ∑ j, pairedRelayEnergy (bits j) ≤ ((l*2+r : ℕ) : ℝ) * relayPower B := by
  have hcoef : 0 ≤ (9/4) * flashAmplitude * (activeRelayProb - idleRelayProb) := by
    exact mul_nonneg (by norm_num [flashAmplitude]) (sub_nonneg.mpr idle_le_active)
  have hform : ∀ b, pairedRelayEnergy b = (9/4) * flashAmplitude * idleRelayProb +
      ((9/4) * flashAmplitude * (activeRelayProb - idleRelayProb)) * flashCost b := by
    intro b
    cases b <;> simp [pairedRelayEnergy, relayProb, flashCost] <;> ring
  have hsum : (∑ j : Fin l, ((9/4)*flashAmplitude*(activeRelayProb-idleRelayProb)) *
      flashCost (bits j)) = ((9/4)*flashAmplitude*(activeRelayProb-idleRelayProb)) *
        ∑ j, flashCost (bits j) := (Finset.mul_sum ..).symm
  simp_rw [hform]
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left hc hcoef
  push_cast
  have hr := mul_nonneg (Nat.cast_nonneg r) (relayPower_pos hB h₁).le
  unfold relayPower at hr ⊢
  linarith only [h, hr]

private def flashInput : ProbDist Bool :=
  ProbDist.bernoulli flashPrior flashPrior_pos.le flashPrior_lt_one.le

private theorem mean_flashCost : meanCost flashInput flashCost = flashPrior := by
  simp [flashInput, meanCost, Fintype.sum_bool, ProbDist.bernoulli, flashCost]

private theorem physical_error_bound {l r M : ℕ} (k : ℕ) (enc : Fin M → Fin l → Bool)
    (dec : (Fin l → GridBin k) → Fin M) (m : Fin M) {ε : ℝ}
    (h : msgError (flashGridDMC k) enc dec m ≤ ε) :
    (∫⁻ zr : Fin (l*2+r) → ℝ, ∫⁻ z : Fin (l*2+r) → ℝ,
      if dec (quantizeFlashWord k (physicalReceived (enc m) (zr,z))) ≠ m then
        ENNReal.ofReal ((∏ i, gaussianPdf1D 1 (zr i)) * (∏ i, gaussianPdf1D 1 (z i)))
      else 0) ≤ ENNReal.ofReal ε := by
  have hraw : Measurable (physicalReceived (enc m) : ((Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) →
      Fin (l*2+r) → ℝ) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_const.add ((measurable_realizedFlashRelay (enc m) i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hd : Measurable dec := Measurable.of_discrete
  have hset : MeasurableSet {p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ) |
      dec (quantizeFlashWord k (physicalReceived (enc m) p)) ≠ m} :=
    (measurableSet_singleton m).compl.preimage (hd.comp ((measurable_quantizeFlashWord k).comp hraw))
  rw [Bridge.relay_errProb_lintegral_eq_prod hset, physical_flash_error]
  exact ENNReal.ofReal_le_ofReal h

private theorem achievable_of_grid (k : ℕ) {B R S : ℝ} (hB : flashPrior < B) (h₁ : B < 1)
    (hR : 0 < R) (hS : 2*R < S) (hcap : S < (flashGridDMC k).mutualInfo flashInput) :
    IsGaussianRelayAchievable false 1 1 1 (sourcePower B) (relayPower B) R := by
  classical
  have hB₀ := flashPrior_pos.trans hB
  refine ⟨hR.le, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := dmc_cost_constrained_achievable (flashGridDMC k) flashInput flashCost
    (mean_flashCost.symm ▸ hB) (by linarith only [hR,hS] : 0 ≤ S) hcap
    (show 0 < ε/2 by positivity)
  have hSlack : 0 < S-2*R := sub_pos.mpr hS
  obtain ⟨L, hL⟩ := exists_nat_ge ((R+2)/(S-2*R))
  refine ⟨2 * max n₀ L + 1, by omega, fun n hn => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r : ℕ, r ≤ 1 ∧ n = l*2+r := by
    refine ⟨n/2, n%2, by omega, by omega⟩
  have hl₀ : n₀ ≤ l := by omega
  have hlL : (L : ℝ) ≤ l := by exact_mod_cast (show L ≤ l by omega)
  have hlarge := (div_le_iff₀ hSlack).mp (hL.trans hlL)
  let M := max 1 ⌊(2 : ℝ) ^ (((l*2+r : ℕ) : ℝ)*R)⌋₊
  have hM : 0 < M := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨enc, dec, hc, he⟩ := hn₀ l hl₀
  obtain ⟨e, d, hcost, herror⟩ := restrict_cost_code (flashGridDMC k) flashCost hε hM
    (flash_message_count_bound hR.le hr hlarge) enc dec hc he
  refine ⟨fun m => flashBlockEncoder (e m), flashBlockRelay, d ∘ quantizeFlashWord k,
    by simp, measurable_flashBlockRelay, (Measurable.of_discrete (f := d)).comp
      (measurable_quantizeFlashWord k), fun m => source_budget hB₀ (e m) (hcost m), ?_, ?_⟩
  · intro m
    simp only [one_mul]
    change (∫⁻ zr : Fin (l*2+r) → ℝ, ENNReal.ofReal ((∏ i, gaussianPdf1D 1 (zr i)) *
      ∑ i, (realizedFlashRelay (e m) zr i)^2)) ≤ _
    rw [Bridge.relay_power_lintegral_eq_awgnNoise (Finset.measurable_sum _
      (fun i _ => (measurable_realizedFlashRelay (e m) i).pow_const _)), physical_relay_energy]
    exact ENNReal.ofReal_le_ofReal (relay_budget hB₀ h₁ (e m) (hcost m))
  · dsimp only
    simp only [one_mul, Function.comp_apply]
    have hsum : (∑ m : Fin M, ∫⁻ zr : Fin (l*2+r) → ℝ, ∫⁻ z : Fin (l*2+r) → ℝ,
        if d (quantizeFlashWord k (physicalReceived (e m) (zr,z))) ≠ m then
          ENNReal.ofReal ((∏ i, gaussianPdf1D 1 (zr i)) * (∏ i, gaussianPdf1D 1 (z i)))
        else 0) ≤ (M : ℝ≥0∞) * ENNReal.ofReal ε := calc
      _ ≤ ∑ _ : Fin M, ENNReal.ofReal ε :=
        Finset.sum_le_sum fun m _ => physical_error_bound k e d m (herror m)
      _ = _ := by simp [nsmul_eq_mul]
    change (M : ℝ≥0∞)⁻¹ * _ ≤ _
    calc
      _ ≤ (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * ENNReal.ofReal ε) := by
        gcongr
        exact hsum
      _ = ENNReal.ofReal ε := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne')
          (ENNReal.natCast_ne_top M), one_mul]

/-- An operational unit-gain nonlinear relay code has energy per bit below
the linear-relay lower bound. -/
theorem flash_achievable_saving :
    ∃ P₁ P₂ R : ℝ, 0 < P₁ ∧ 0 < P₂ ∧ 0 < R ∧
      IsGaussianRelayAchievable false 1 1 1 P₁ P₂ R ∧
      P₁ + P₂ < (2 * Real.log 2) * R := by
  obtain ⟨k, hk⟩ := exists_flash_grid
  let I := (flashGridDMC k).mutualInfo flashInput
  have hk' : flashEnergy/2 < I * Real.log 2 := hk
  have hp : sourcePower flashPrior + relayPower flashPrior = flashEnergy/2 := by
    unfold sourcePower relayPower flashEnergy flashSourceEnergy flashRelayEnergy
    ring
  let slope := (flashAmplitude^2 + flashAmplitude/4)/2 +
    (9/8)*flashAmplitude*(activeRelayProb-idleRelayProb)
  have hslope : 0 ≤ slope := add_nonneg (by unfold flashAmplitude; positivity)
    (mul_nonneg (by norm_num [flashAmplitude]) (sub_nonneg.mpr idle_le_active))
  let gap := I * Real.log 2 - flashEnergy/2
  have hg : 0 < gap := sub_pos.mpr hk'
  let δ := min ((1-flashPrior)/2) (gap/(2*(slope+1)))
  have hδ : 0 < δ := lt_min (by linarith only [flashPrior_lt_one]) (by positivity)
  let B := flashPrior + δ
  have hB : flashPrior < B := lt_add_of_pos_right _ hδ
  have h₁ : B < 1 := by
    have hd : δ ≤ (1-flashPrior)/2 := min_le_left _ _
    unfold B
    linarith only [hd, flashPrior_lt_one]
  have hδ' : δ * (2*(slope+1)) ≤ gap :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hpow : sourcePower B + relayPower B < I * Real.log 2 := by
    have ha : sourcePower B + relayPower B =
        (sourcePower flashPrior + relayPower flashPrior) + δ*slope := by
      unfold B sourcePower relayPower slope
      ring
    rw [ha, hp]
    rw [show I * Real.log 2 = flashEnergy/2 + gap by unfold gap; ring]
    nlinarith only [hδ', hδ, hg, mul_nonneg hδ.le hslope]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint : (sourcePower B + relayPower B)/(2*Real.log 2) < I/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hpow]
  obtain ⟨R,hR₀,hR₁⟩ := exists_between hint
  have hP₁ := sourcePower_pos (flashPrior_pos.trans hB)
  have hP₂ := relayPower_pos (flashPrior_pos.trans hB) h₁
  have hR : 0 < R := (div_pos (add_pos hP₁ hP₂) (by positivity)).trans hR₀
  obtain ⟨S,hS₀,hS₁⟩ := exists_between (show 2*R < I by linarith only [hR₁])
  refine ⟨sourcePower B, relayPower B, R, hP₁, hP₂, hR, achievable_of_grid k hB h₁ hR hS₀ hS₁, ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp hR₀

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
