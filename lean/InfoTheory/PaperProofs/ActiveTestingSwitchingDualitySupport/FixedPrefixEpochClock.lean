module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixRotation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedRewardCrossing

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H A : Type*} {R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Countable A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- The controller state after the observations strictly before index n. -/
def observedState (n : ℕ) (ω : Ω) : State H A :=
  (T.controller gain hGain).replay n (tr.atTime n ω)

theorem observedState_mode_measurable (n : ℕ) :
    Measurable[tr.historySigma n] (fun ω => (T.observedState tr gain hGain n ω).1) :=
  (measurable_fst.comp ((T.controller gain hGain).measurable_replay n)).comp
    (comap_measurable (tr.atTime n))

/-- The (k,j) epoch is entered when mode (k,j,0) is first observed.
An epoch never entered is assigned the controller's stopping time. -/
def epochEntry (k j : ℕ) : Ω → ℕ :=
  CausalTrace.firstTrigger (fun _ => 0) ((T.controller gain hGain).stopped tr).time
    (fun _ => Nat.zero_le _) (fun n => {ω | (T.observedState tr gain hGain n ω).1 = .stage k j 0})

theorem epochEntry_le_stop (k j : ℕ) (ω : Ω) :
    T.epochEntry tr gain hGain k j ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

theorem epochEntry_slice (k j n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.epochEntry tr gain hGain k j ω = n} := by
  unfold epochEntry
  apply tr.measurableSet_firstTrigger_slice _ _ _ _
  · intro a
    by_cases ha : 0 = a <;> simp [ha]
  · exact ((T.controller gain hGain).stopped tr).time_slice
  · intro a
    exact (T.observedState_mode_measurable tr gain hGain a) (measurableSet_singleton _)

theorem observedState_at_epochEntry (k j : ℕ) (ω : Ω)
    (hLive : T.epochEntry tr gain hGain k j ω < ((T.controller gain hGain).stopped tr).time ω) :
    (T.observedState tr gain hGain (T.epochEntry tr gain hGain k j ω) ω).1 = .stage k j 0 := by
  exact (CausalTrace.firstTrigger_spec _ _ _ _ ω).2.resolve_left hLive.not_ge

/-- Leave the epoch at the first subsequent history no longer in
the same stage and at the same tour position, or at the sample cap. -/
def epochExit (k j : ℕ) : Ω → ℕ :=
  CausalTrace.firstTrigger (T.epochEntry tr gain hGain k j) ((T.controller gain hGain).stopped tr).time
    (T.epochEntry_le_stop tr gain hGain k j)
    (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s})

theorem epochExit_slice (k j n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.epochExit tr gain hGain k j ω = n} := by
  unfold epochExit
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ (T.epochEntry_slice tr gain hGain k j)
    ((T.controller gain hGain).stopped tr).time_slice
  intro a
  have he : {ω | ¬ ∃ s, (T.observedState tr gain hGain a ω).1 = .stage k j s} =
      (⋃ s : ℕ, {ω | (T.observedState tr gain hGain a ω).1 = .stage k j s})ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion]
  rw [he]
  exact (@MeasurableSet.iUnion Ω _ (tr.historySigma a) _ _ fun s =>
    (T.observedState_mode_measurable tr gain hGain a) (measurableSet_singleton (.stage k j s))).compl

theorem epochEntry_lt_exit (k j : ℕ) (ω : Ω)
    (hLive : T.epochEntry tr gain hGain k j ω < ((T.controller gain hGain).stopped tr).time ω) :
    T.epochEntry tr gain hGain k j ω < T.epochExit tr gain hGain k j ω := by
  have hSpec := CausalTrace.firstTrigger_spec (T.epochEntry tr gain hGain k j)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
    (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω
  apply lt_of_le_of_ne hSpec.1
  intro he
  change T.epochEntry tr gain hGain k j ω = T.epochExit tr gain hGain k j ω at he
  change T.epochEntry tr gain hGain k j ω ≤ T.epochExit tr gain hGain k j ω ∧
    (((T.controller gain hGain).stopped tr).time ω ≤ T.epochExit tr gain hGain k j ω ∨
       ¬ ∃ s, (T.observedState tr gain hGain (T.epochExit tr gain hGain k j ω) ω).1 = .stage k j s) at hSpec
  rw [← he] at hSpec
  exact hSpec.2.resolve_left hLive.not_ge ⟨0,T.observedState_at_epochEntry tr gain hGain k j ω hLive⟩

/-- Throughout the actual epoch the chosen action agrees with the
designated fixed action in the stage schedule. -/
theorem action_between_epochEntry_and_exit (seed : Measure R) [IsProbabilityMeasure seed]
    (k j : ℕ) (ω : Ω) {n : ℕ}
    (hEntry : T.epochEntry tr gain hGain k j ω ≤ n)
    (hExit : n < T.epochExit tr gain hGain k j ω) :
    tr.sampleAction ((T.controller gain hGain).policy seed) n ω = T.stageAction k j := by
  have h := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k j)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
    (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω hEntry hExit
  obtain ⟨s,hs⟩ := Classical.not_not.mp h.2
  change T.phaseAction (T.observedState tr gain hGain n ω).1 = _
  rw [hs]
  rfl

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
