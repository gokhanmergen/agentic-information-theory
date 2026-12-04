module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageBounds

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- End of a scale stage at the first history outside that scale, or
the cap. A stage that was never entered has zero duration. -/
def stageExit (k : ℕ) : Ω → ℕ :=
  CausalTrace.firstTrigger (T.epochEntry tr gain hGain k 0) ((T.controller gain hGain).stopped tr).time
    (T.epochEntry_le_stop tr gain hGain k 0) (fun n =>
      {ω | ¬∃ j s, (T.observedState tr gain hGain n ω).1 = .stage k j s})

theorem stageExit_le_stop (k : ℕ) (ω : Ω) :
    T.stageExit tr gain hGain k ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

theorem stageEntry_le_exit (k : ℕ) (ω : Ω) :
    T.epochEntry tr gain hGain k 0 ω ≤ T.stageExit tr gain hGain k ω :=
  (CausalTrace.firstTrigger_spec _ _ _ _ ω).1

theorem stageExit_slice (k n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.stageExit tr gain hGain k ω = n} := by
  unfold stageExit
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ (T.epochEntry_slice tr gain hGain k 0)
    ((T.controller gain hGain).stopped tr).time_slice
  intro m
  have he : {ω | ¬∃ j s, (T.observedState tr gain hGain m ω).1 = .stage k j s} =
      (⋃ p : ℕ × ℕ, {ω | (T.observedState tr gain hGain m ω).1 = .stage k p.1 p.2})ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion,Prod.exists]
  rw [he]
  exact (@MeasurableSet.iUnion Ω _ (tr.historySigma m) _ _ fun (p : ℕ × ℕ) =>
    (T.observedState_mode_measurable tr gain hGain m) (measurableSet_singleton (.stage k p.1 p.2))).compl

theorem mode_between_stageEntry_and_exit (ω : Ω) (k n : ℕ)
    (he : T.epochEntry tr gain hGain k 0 ω ≤ n)
    (hf : n < T.stageExit tr gain hGain k ω) :
    ∃ j s, (T.observedState tr gain hGain n ω).1 = .stage k j s := by
  have h := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k 0)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k 0)
    (fun n => {ω | ¬∃ j s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω he hf
  exact Classical.not_not.mp h.2

theorem epochEntry_le_stageEntry_add (ω : Ω) (k j : ℕ)
    (hr : 0 < T.core.length) (hRadius : 0 ≤ T.radius k) (hN : 0 < T.localCap k)
    (hLive : ω ∈ T.epochReached tr gain hGain k j) :
    T.epochEntry tr gain hGain k j ω ≤ T.epochEntry tr gain hGain k 0 ω+j*T.localCap k := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hReach,hExit,_,_,_⟩ := T.previous_epoch_in_stage tr gain hGain ω k j hr hRadius hLive
    have h := (T.epoch_duration_le_cap tr gain hGain k j ω hN).trans
      (Nat.add_le_add_right (ih hReach) (T.localCap k))
    rw [hExit] at h
    simpa only [Nat.succ_mul,← Nat.add_assoc] using h

/-- The actual stage duration respects the product of the number of
tour positions and the local cap, including when the global cap stops
the last reached epoch. -/
theorem stageExit_le_stageEntry_add (ω : Ω) (k : ℕ)
    (hr : 0 < T.core.length) (hRadius : 0 ≤ T.radius k) (hN : 0 < T.localCap k) :
    T.stageExit tr gain hGain k ω ≤
      T.epochEntry tr gain hGain k 0 ω+T.core.length*T.localCap k := by
  by_contra! h
  let e := T.epochEntry tr gain hGain k 0 ω
  let n := e+T.core.length*T.localCap k
  obtain ⟨j,s,hMode⟩ := T.mode_between_stageEntry_and_exit tr gain hGain ω k n (Nat.le_add_right _ _) h
  have hLive := h.trans_le (T.stageExit_le_stop tr gain hGain k ω)
  obtain ⟨hClock,hInside⟩ := T.observedStage_time_inside_epoch tr gain hGain ω n k j s hr hLive hMode
  have hLive' : ω ∈ T.epochReached tr gain hGain k j := by
    change T.epochEntry tr gain hGain k j ω < _
    exact (show T.epochEntry tr gain hGain k j ω ≤ n by omega).trans_lt hLive
  have hEarlier := T.epochEntry_le_stageEntry_add tr gain hGain ω k j hr hRadius hN hLive'
  have hExit := T.epoch_duration_le_cap tr gain hGain k j ω hN
  have hv := T.phaseAValid_observedMode tr gain hGain hr ω n
  rw [hMode] at hv
  have hMul := Nat.mul_le_mul_right (T.localCap k) (Nat.succ_le_of_lt hv.2)
  rw [Nat.succ_mul] at hMul
  change e+T.core.length*T.localCap k < _ at h
  change n < _ at hInside
  change T.epochEntry tr gain hGain k j ω ≤ e+j*T.localCap k at hEarlier
  dsimp only [n] at hInside
  omega

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
