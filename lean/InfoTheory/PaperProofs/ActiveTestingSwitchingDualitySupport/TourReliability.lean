module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourOutcomes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalVerification

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace Ω]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
    (count : ℕ → ℕ) (fallback : List A) (initial : H) (threshold : ℝ)
    (label : H → ℕ) (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => t.deploy count fallback initial threshold
local notation "c" => TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label
local notation "p" => FiniteController.policy
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) seed
local notation "d" => FiniteController.stopped
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) tr

def acceptedLeaf (j : H) : Set Ω :=
  {ω | ((c).replay ((d).time ω) (tr.atTime ((d).time ω) ω)).1 = .inr (.inr j)}

theorem acceptedLeaf_measurable_slice (j : H) (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      (M.acceptedLeaf t count fallback initial threshold label tr j ∩ {ω | (d).time ω = n}) := by
  let E : Set (TreePhase H) := {(Sum.inr (Sum.inr j) : TreePhase H)}
  have hE : MeasurableSet E := by
    change MeasurableSet ({Sum.inr (Sum.inr j)} : Set (TreePhase H))
    rw [← Set.image_singleton,← Set.image_singleton]
    exact (measurableSet_singleton j).inr_image.inr_image
  have he : M.acceptedLeaf t count fallback initial threshold label tr j ∩ {ω | (d).time ω = n} =
      {ω | ((c).replay n (tr.atTime n ω)).1 ∈ E} ∩ {ω | (d).time ω = n} := by
    ext ω
    simp only [acceptedLeaf,Set.mem_inter_iff,Set.mem_ofPred_eq,E,Set.mem_singleton_iff]
    let tag (m : ℕ) := ((c).replay m (tr.atTime m ω)).1
    change (tag ((d).time ω) = .inr (.inr j) ∧ (d).time ω = n) ↔
      (tag n = .inr (.inr j) ∧ (d).time ω = n)
    constructor <;> rintro ⟨h₁,h₂⟩
    · exact ⟨(congrArg tag h₂).symm.trans h₁,h₂⟩
    · exact ⟨(congrArg tag h₂).trans h₁,h₂⟩
  rw [he]
  refine MeasurableSet.inter ?_ ((d).time_slice n)
  exact ((measurable_fst.comp ((c).measurable_replay n)).comp
    (comap_measurable (tr.atTime n))) hE

/-- An accepted leaf satisfies the actual stopped likelihood threshold,
including on routes reached by a wrong branch. -/
theorem acceptedLeaf_score_ge (i j : H) (hne : i ≠ j) (ω : Ω)
    (hω : ω ∈ M.acceptedLeaf t count fallback initial threshold label tr j) :
    threshold ≤ (p).logLikelihood (M.law j) (M.law i) ((d).time ω)
      (tr.atTime ((d).time ω) ω) := by
  obtain ⟨n,hPre,hEnd | hFall⟩ := (T).first_route_exit M.law initial label tr ω
  · obtain ⟨rep,k,b,hPass,hState⟩ := hEnd
    have ht := ((T).stopped_at_leaf M.law initial label tr ω
      (fun m hm => hPre m (by omega)) hState).1
    have hb : b = j := by
      change ((c).stopped tr).time ω = n+1 at ht
      have hs : ((T).state M.law initial label tr ω ((d).time ω)).1 = .inr (.inr j) := hω
      rw [ht,hState] at hs
      exact Sum.inr.inj (Sum.inr.inj hs)
    subst b
    have hWin := t.topology.verifyLeaf_passes threshold rep k _ hPass i hne
    have hx := (T).state_stepScore_eq_logLikelihood M.law initial label tr ω seed n hPre j i
    let f (k : ℕ) := (p).logLikelihood (M.law j) (M.law i) k (tr.atTime k ω)
    exact (hWin.trans_eq hx).trans_eq (congrArg f ht.symm)
  · have hPhase : ((T).state M.law initial label tr ω (n+1)).1 = .inr (.inl fallback.length) :=
      congrArg Prod.fst hFall
    have ht := ((T).stopped_after_fallback M.law initial label tr ω hPhase
      (fun m hm => hPre m (by omega))).1
    have hAt := (T).state_in_fallback M.law initial label tr ω hPhase fallback.length
    have he : ((T).state M.law initial label tr ω ((d).time ω)).1 = .inr (.inr j) := hω
    change (d).time ω = n+1+fallback.length at ht
    rw [ht,hAt] at he
    cases he

theorem acceptedLeaf_error_le {μ : H → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) p (M.law i)) {i j : H} (hne : i ≠ j) :
    μ i (M.acceptedLeaf t count fallback initial threshold label tr j) ≤
      ENNReal.ofReal (Real.exp (-threshold)) :=
  tr.stopped_verification_error_le p (M.law j) (M.law i) (M.absolutelyContinuous j i)
    (M.absolutelyContinuous i j) (hLaw j) (hLaw i) (d).time _
    (M.acceptedLeaf_measurable_slice t count fallback initial threshold label tr j) threshold
    (fun ω hω => M.acceptedLeaf_score_ge t count fallback initial threshold label tr seed i j hne ω hω)

def fallbackSignError (n : ℕ) (i j : H) : Set Ω :=
  tr.atTime (n+fallback.length) ⁻¹'
    ((p).followedBatch n (listedSchedule a₀ fallback) fallback.length ∩
      {x | (p).batchScore (M.law i) (M.law j) n fallback.length x ≤ 0})

theorem fallbackSignError_le {μ : Measure Ω} (i j : H)
    (hLaw : tr.HasCausalLaw μ p (M.law i)) (n : ℕ) (N : ℕ)
    {q : ℝ≥0∞} (hq : q ≤ 1) (a : A) (hOccur : N ≤ fallback.count a)
    (hAff : CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q) :
    μ (M.fallbackSignError t count fallback initial threshold label tr seed n i j) ≤ q^N := by
  classical
  let act := listedSchedule a₀ fallback
  let E := (p).followedBatch n act fallback.length ∩
      {x | (p).batchScore (M.law i) (M.law j) n fallback.length x ≤ 0}
  have hE : MeasurableSet E := ((p).measurableSet_followedBatch n act fallback.length).inter
    (measurableSet_le ((p).measurable_batchScore _ _ _ _) measurable_const)
  change μ (tr.atTime (n+fallback.length) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (tr.measurable_atTime _) hE,hLaw.map_atTime]
  refine ((p).historyLaw_batch_sign_error_le (M.law i) (M.law j) n act fallback.length).trans ?_
  let C := (Finset.range fallback.length).filter fun k => act k = a
  have hC : N ≤ C.card := by
    change N ≤ ((Finset.range fallback.length).filter fun k => listedSchedule a₀ fallback k = a).card
    exact hOccur.trans_eq (listedSchedule_filter_card a₀ a fallback).symm
  calc
    _ ≤ ∏ k ∈ Finset.range fallback.length, if act k = a then q else 1 := by
      apply Finset.prod_le_prod
      intro k _
      by_cases ha : act k = a
      · simpa [ha] using hAff
      · simpa [ha] using (CausalPolicy.halfAffinity_le_one (M.law i) (M.law j) (act k)
          (M.absolutelyContinuous i j _) (M.absolutelyContinuous j i _)).1
    _ = q^C.card := by rw [← Finset.prod_filter]; simp [C]
    _ ≤ _ := pow_le_pow_right_of_le_one' hq hC

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
