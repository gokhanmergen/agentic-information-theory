module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCenteredEpoch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixProbe

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [MeasurableSingletonClass A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

theorem observedStage_not_at_epochExit (k j : ℕ) (ω : Ω)
    (hCap : T.epochExit tr gain hGain k j ω < T.globalCap) :
    ¬ ∃ s, (T.observedState tr gain hGain (T.epochExit tr gain hGain k j ω) ω).1 = .stage k j s := by
  let C : FiniteController R Y (State H A) A := T.controller gain hGain
  let f := T.epochExit tr gain hGain k j ω
  have hx := CausalTrace.firstTrigger_spec (T.epochEntry tr gain hGain k j)
    (C.stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
    (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω
  change T.epochEntry tr gain hGain k j ω ≤ f ∧
    ((C.stopped tr).time ω ≤ f ∨ ¬ ∃ s, (T.observedState tr gain hGain f ω).1 = .stage k j s) at hx
  rcases hx.2 with h | h
  · have hTime : f = (C.stopped tr).time ω :=
      le_antisymm (CausalTrace.firstTrigger_le_stop _ _ _ _ _) h
    have hAnn := Nat.find_spec (C.rule.exists_announcement tr ⟨ω,C.trajectory_terminates tr ω⟩)
    change T.announcement (T.observedState tr gain hGain ((C.stopped tr).time ω) ω) ≠ 0 at hAnn
    rw [← hTime] at hAnn
    intro hMode
    obtain ⟨s,hs⟩ := hMode
    have hCount : (T.observedState tr gain hGain f ω).2.1 = f :=
      T.controller_replay_count gain hGain f (tr.atTime f ω)
    change (T.observedState tr gain hGain f ω).1 = .stage k j s at hs
    have hf : f < T.globalCap := hCap
    exact hAnn (by simp only [announcement,hCount,if_neg hf.not_ge,hs])
  · exact h

/-- If a live epoch exits without triggering the global cap or the
deviation monitor, its active coordinate crosses the target whenever
the local cap would force the coordinate below that target. -/
theorem epoch_exit_crosses_on_monitor_good (k j : ℕ) (ω : Ω)
    (hLive : ω ∈ T.epochReached tr gain hGain k j)
    (hCap : T.epochExit tr gain hGain k j ω < T.globalCap)
    (hAct : T.stageAction k j ∈ T.core)
    (hCapEnough : T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochEntry tr gain hGain k j ω) ω + T.radius k - (T.localCap k:ℝ) ≤ T.target k)
    (hGood : ∀ c ∈ T.core,
      let e := T.epochEntry tr gain hGain k j ω
      let f := T.epochExit tr gain hGain k j ω
      |T.observedCoordinate tr gain hGain c f ω-T.observedCoordinate tr gain hGain c e ω+
        (if c = T.stageAction k j then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k) :
    T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochExit tr gain hGain k j ω) ω ≤ T.target k := by
  let e := T.epochEntry tr gain hGain k j ω
  let f := T.epochExit tr gain hGain k j ω
  have he : e < f := T.epochEntry_lt_exit tr gain hGain k j ω hLive
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt he).ne'
  have hf : f = e+s+1 := by omega
  have hLast : e+s < f := by omega
  obtain ⟨hMode,hEntry⟩ := T.observedState_inside_epoch tr gain hGain k j ω s hLast
  have hDev : ¬ T.stageDeviation k j (s+1) (T.observedState tr gain hGain (e+s) ω).2.2.2
      (T.observedState tr gain hGain f ω).2.2.1 := by
    rintro ⟨c,hc,hBad⟩
    have hGood' := hGood c hc
    dsimp only at hGood'
    rw [hs] at hGood'
    change _ ≤ T.radius k at hGood'
    unfold observedCoordinate at hGood'
    rw [hEntry] at hBad
    exact (not_lt_of_ge hGood') hBad
  by_contra! hCross
  have hsCap : s+1 < T.localCap k := by
    have hh := (abs_le.mp (hGood (T.stageAction k j) hAct)).2
    change T.observedCoordinate tr gain hGain (T.stageAction k j) f ω -
      T.observedCoordinate tr gain hGain (T.stageAction k j) e ω +
      (if T.stageAction k j = T.stageAction k j then ((f-e:ℕ):ℝ) else 0) ≤ T.radius k at hh
    rw [if_pos rfl,hs] at hh
    change T.target k < T.observedCoordinate tr gain hGain (T.stageAction k j) f ω at hCross
    change T.observedCoordinate tr gain hGain (T.stageAction k j) e ω+
      T.radius k-(T.localCap k:ℝ) ≤ T.target k at hCapEnough
    exact_mod_cast (show ((s+1:ℕ):ℝ) < (T.localCap k:ℝ) by linarith only [hh,hCross,hCapEnough])
  have hn : (T.observedState tr gain hGain f ω).1 = .stage k j (s+1) := by
    let u := (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)
    have hu : T.observedState tr gain hGain f ω = T.update gain u := by
      rw [hf]
      exact T.observedState_succ tr gain hGain (e+s) ω
    rw [hu]
    change T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = _
    have hS : T.stepScore gain u = (T.observedState tr gain hGain f ω).2.2.1 := by rw [hu]; rfl
    rw [hS,show u.1.1 = .stage k j s from hMode]
    exact T.stageStep_continues k j s _ _ hDev hCross hsCap
  exact T.observedStage_not_at_epochExit tr gain hGain k j ω hCap ⟨s+1,hn⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
