import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashSlots
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FiniteQuantizer
import InfoTheory.Bridge.GaussianConverse

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable section

def pairedSourceEnergy (b : Bool) : ℝ :=
  if b then flashAmplitude^2 + flashAmplitude/4 else 0

def pairedRelayEnergy (b : Bool) : ℝ :=
  (9/4) * flashAmplitude * relayProb b

theorem pairedSourceEnergy_nonneg (b : Bool) : 0 ≤ pairedSourceEnergy b := by
  unfold pairedSourceEnergy flashAmplitude
  split <;> norm_num

theorem pairedRelayEnergy_nonneg (b : Bool) : 0 ≤ pairedRelayEnergy b := by
  unfold pairedRelayEnergy
  exact mul_nonneg (by norm_num [flashAmplitude]) (relayProb_nonneg b)

theorem physical_source_energy {l r : ℕ} (bits : Fin l → Bool) :
    ∑ i : Fin (l*2+r), (flashBlockEncoder bits i)^2 = ∑ j, pairedSourceEnergy (bits j) := by
  rw [← Fintype.sum_equiv (flashSlots l r)
    (fun i => (flashBlockEncoder bits (flashSlots l r i))^2) _ (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, flashBlockEncoder, Equiv.symm_apply_apply,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : bits i
  · simp [hb, flashMean, pairedSourceEnergy]
  · simp only [flashMean, pairedSourceEnergy, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [div_pow, Real.sq_sqrt (by norm_num [flashAmplitude])]
    ring

def realizedFlashRelay {l r : ℕ} (bits : Fin l → Bool) (zr : Fin (l*2+r) → ℝ)
    (i : Fin (l*2+r)) : ℝ :=
  flashBlockRelay i (fun j => flashBlockEncoder bits ⟨j.1, j.2.trans i.2⟩ +
    zr ⟨j.1, j.2.trans i.2⟩)

theorem measurable_realizedFlashRelay {l r : ℕ} (bits : Fin l → Bool)
    (i : Fin (l*2+r)) : Measurable (fun zr => realizedFlashRelay bits zr i) :=
  (measurable_flashBlockRelay i).comp (measurable_pi_iff.mpr fun _ => measurable_const.add (measurable_pi_apply _))

@[simp] theorem realizedRelay_even {l r : ℕ} (bits : Fin l → Bool) (zr : Fin (l*2+r) → ℝ)
    (j : Fin l) : realizedFlashRelay bits zr (flashSlots l r (.inl (.inl j))) = 0 := by
  simp [realizedFlashRelay, flashBlockRelay]

@[simp] theorem realizedRelay_padding {l r : ℕ} (bits : Fin l → Bool) (zr : Fin (l*2+r) → ℝ)
    (j : Fin r) : realizedFlashRelay bits zr (flashSlots l r (.inr j)) = 0 := by
  simp only [realizedFlashRelay, flashBlockRelay, padding_slot_val]
  rw [dif_neg (by omega)]

theorem realizedRelay_odd {l r : ℕ} (bits : Fin l → Bool) (zr : Fin (l*2+r) → ℝ)
    (j : Fin l) : realizedFlashRelay bits zr (flashSlots l r (.inl (.inr j))) =
      if flashRelayOn (bits j) (blockEven zr j) then (3/2)*Real.sqrt flashAmplitude else 0 := by
  let i := flashSlots l r (.inl (.inr j))
  have hi : i.val < l*2 ∧ i.val % 2 = 1 := by
    dsimp [i]
    rw [odd_slot_val]
    omega
  have hp : (⟨i.val-1, by have hh := i.isLt; omega⟩ : Fin (l*2+r)) =
      flashSlots l r (.inl (.inl j)) := by
    apply Fin.ext
    simp [i]
  change realizedFlashRelay bits zr i = _
  unfold realizedFlashRelay flashBlockRelay
  rw [dif_pos hi]
  change (if flashAmplitude + GaussianRelayThresholdGain.threshold <
      flashBlockEncoder bits ⟨i.val - 1, _⟩ + zr ⟨i.val - 1, _⟩ then _ else _) = _
  rw [hp]
  unfold flashRelayOn blockEven flashBlockEncoder
  simp [flashMean]

theorem physical_relay_energy {l r : ℕ} (bits : Fin l → Bool) :
    (∫⁻ zr : Fin (l*2+r) → ℝ, ENNReal.ofReal (∑ i, (realizedFlashRelay bits zr i)^2)
      ∂(awgnNoise (l*2+r) 1)) = ENNReal.ofReal (∑ j, pairedRelayEnergy (bits j)) := by
  have hi (zr : Fin (l*2+r) → ℝ) :
      ∑ i, (realizedFlashRelay bits zr i)^2 =
        ∑ j, (if flashRelayOn (bits j) (blockEven zr j) then (3/2)*Real.sqrt flashAmplitude else 0)^2 := by
    rw [← Fintype.sum_equiv (flashSlots l r)
      (fun i => (realizedFlashRelay bits zr (flashSlots l r i))^2) _ (fun _ => rfl)]
    simp [Fintype.sum_sum_type, realizedRelay_odd]
  let f (j : Fin l) (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    ((if flashRelayOn (bits j) z then (3/2)*Real.sqrt flashAmplitude else 0)^2)
  have hf (j : Fin l) : Measurable (f j) :=
    (Measurable.of_discrete (f := fun b : Bool =>
      ENNReal.ofReal ((if b then (3/2)*Real.sqrt flashAmplitude else 0)^2))).comp
      (measurable_flashRelayOn (bits j))
  have he (j : Fin l) : Measurable (fun zr : Fin (l*2+r) → ℝ => blockEven zr j) :=
    (measurable_pi_apply j).comp measurable_blockEven
  simp_rw [hi, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  change (∫⁻ zr, ∑ j, f j (blockEven zr j) ∂(awgnNoise (l*2+r) 1)) = _
  refine (lintegral_finsetSum (μ := awgnNoise (l*2+r) 1) Finset.univ
    (f := fun j zr => f j (blockEven zr j)) (fun j _ => (hf j).comp (he j))).trans ?_
  refine (Finset.sum_congr (g := fun j => ENNReal.ofReal (pairedRelayEnergy (bits j)))
    rfl (fun j _ => ?_)).trans ?_
  · have hcoord : (awgnNoise (l*2+r) 1).map (fun z => blockEven z j) = gaussianReal 0 1 := by
      change (awgnNoise (l*2+r) 1).map ((fun z => z j) ∘ blockEven) = _
      rw [← Measure.map_map (measurable_pi_apply j) measurable_blockEven, blockEven_awgnNoise]
      simpa only [awgnNoise, Real.toNNReal_one] using
        (measurePreserving_eval (fun _ : Fin l => gaussianReal 0 1) j).map_eq
    change (∫⁻ zr, f j (blockEven zr j) ∂(awgnNoise (l*2+r) 1)) =
      ENNReal.ofReal (pairedRelayEnergy (bits j))
    rw [← lintegral_map (hf j) (he j), hcoord]
    exact flashBlock_relay_energy (bits j)
  · exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => pairedRelayEnergy_nonneg (bits i))).symm

def physicalReceived {l r : ℕ} (bits : Fin l → Bool) (p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ))
    (i : Fin (l*2+r)) : ℝ :=
  flashBlockEncoder bits i + realizedFlashRelay bits p.1 i + p.2 i

theorem physical_received_blocks {l r : ℕ} (bits : Fin l → Bool)
    (p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) (j : Fin l) :
    (blockEven (physicalReceived bits p) j, blockOdd (physicalReceived bits p) j) =
      flashOutputSample (bits j) (blockEven p.1 j, (blockEven p.2 j, blockOdd p.2 j)) := by
  unfold blockEven blockOdd physicalReceived
  simp only [realizedRelay_even, realizedRelay_odd, flashBlockEncoder, Equiv.symm_apply_apply,
    flashOutputSample, blockEven]
  by_cases h : flashRelayOn (bits j) (p.1 (flashSlots l r (.inl (.inl j)))) = true
  · simp [flashMean, h]
  · simp [flashMean, Bool.eq_false_of_not_eq_true h]

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
