import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.Shift
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FifoServiceShift

noncomputable section

private def waitingJointLaw (W S : Measure ℝ) : Measure (ℝ × ℝ) :=
  (W.prod S).map (fun p => (p.1, p.1 + p.2))

/-- Mutual information \(I(W; W+S)\) in nats for independent waiting and service laws. -/
def waitingInformation (W S : Measure ℝ) : ℝ≥0∞ :=
  klDiv (waitingJointLaw W S) (W.prod ((waitingJointLaw W S).map Prod.snd))

/-- Nonnegative waiting-time probability laws with mean at most the given budget. -/
def AdmissibleWaitingLaw (β : ℝ≥0∞) (W : Measure ℝ) : Prop :=
  IsProbabilityMeasure W ∧ (∀ᵐ w ∂W, 0 ≤ w) ∧ (∫⁻ w, ENNReal.ofReal w ∂W) ≤ β

/-- The single-letter full-feedback optimization per packet in nats. -/
def fullFeedbackPerPacket (S : Measure ℝ) (β : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {v | ∃ W : Measure ℝ, AdmissibleWaitingLaw β W ∧ waitingInformation W S = v}

private def outputTranslation (c : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + c)
  invFun p := (p.1, p.2 - c)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 c)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 c)
  measurable_toFun := by
    change Measurable (fun p : ℝ × ℝ => (p.1, p.2 + c))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × ℝ => (p.1, p.2 - c))
    fun_prop

/-- A deterministic service delay translates the second observation coordinate and
preserves mutual information for arbitrary waiting and service probability laws. -/
theorem waitingInformation_shift (W S : Measure ℝ) [IsProbabilityMeasure W]
    [IsProbabilityMeasure S] (c : ℝ) :
    waitingInformation W (S.map (fun s => s + c)) = waitingInformation W S := by
  let shift : ℝ → ℝ := fun s => s + c
  let sumPair : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.1 + p.2)
  let e := outputTranslation c
  let : IsProbabilityMeasure (waitingJointLaw W S) := by
    unfold waitingJointLaw
    infer_instance
  have hshift : Measurable shift := by
    dsimp [shift]
    fun_prop
  have hsum : Measurable sumPair := by
    dsimp [sumPair]
    fun_prop
  have hprodMap : Measurable (Prod.map id shift : (ℝ × ℝ) → ℝ × ℝ) :=
    measurable_id.prodMap hshift
  have hinput : W.prod (S.map shift) = (W.prod S).map (Prod.map id shift) := by
    simpa only [Measure.map_id] using Measure.map_prod_map W S measurable_id hshift
  have hjoint : waitingJointLaw W (S.map shift) = (waitingJointLaw W S).map e := by
    change (W.prod (S.map shift)).map sumPair = ((W.prod S).map sumPair).map e
    rw [hinput, Measure.map_map hsum hprodMap, Measure.map_map e.measurable hsum]
    congr 1
    funext p
    exact Prod.ext rfl (add_assoc p.1 p.2 c).symm
  have hmarginal :
      (waitingJointLaw W (S.map shift)).map Prod.snd =
        ((waitingJointLaw W S).map Prod.snd).map shift := by
    rw [hjoint, Measure.map_map measurable_snd e.measurable,
      Measure.map_map hshift measurable_snd]
    rfl
  have hreference :
      W.prod ((waitingJointLaw W (S.map shift)).map Prod.snd) =
        (W.prod ((waitingJointLaw W S).map Prod.snd)).map e := by
    rw [hmarginal]
    change W.prod (((waitingJointLaw W S).map Prod.snd).map shift) =
      (W.prod ((waitingJointLaw W S).map Prod.snd)).map (Prod.map id shift)
    simpa only [Measure.map_id] using
      Measure.map_prod_map W ((waitingJointLaw W S).map Prod.snd) measurable_id hshift
  change waitingInformation W (S.map shift) = waitingInformation W S
  unfold waitingInformation
  rw [hreference, hjoint]
  apply le_antisymm
  · exact klDiv_map_le _ _ e.measurable
  · simpa only [MeasurableEquiv.map_symm_map] using
      klDiv_map_le ((waitingJointLaw W S).map e)
        ((W.prod ((waitingJointLaw W S).map Prod.snd)).map e) e.symm.measurable

/-- Translating the service law preserves the full-feedback value at every waiting budget. -/
theorem fullFeedbackPerPacket_shift (S : Measure ℝ) [IsProbabilityMeasure S]
    (β : ℝ≥0∞) (c : ℝ) :
    fullFeedbackPerPacket (S.map (fun s => s + c)) β = fullFeedbackPerPacket S β := by
  unfold fullFeedbackPerPacket
  congr 1
  ext v
  constructor
  · rintro ⟨W, hW, hv⟩
    let : IsProbabilityMeasure W := hW.1
    exact ⟨W, hW, (waitingInformation_shift W S c).symm.trans hv⟩
  · rintro ⟨W, hW, hv⟩
    let : IsProbabilityMeasure W := hW.1
    exact ⟨W, hW, (waitingInformation_shift W S c).trans hv⟩

end

end InfoTheory.PaperProofs.FifoServiceShift

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.FifoServiceShift.waitingInformation_shift,
      ``InfoTheory.PaperProofs.FifoServiceShift.fullFeedbackPerPacket_shift,
      ``InfoTheory.Solutions.TimingChannelGeneralQueueSupport.queueNoFeedbackCapacity_perPacket_shift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
