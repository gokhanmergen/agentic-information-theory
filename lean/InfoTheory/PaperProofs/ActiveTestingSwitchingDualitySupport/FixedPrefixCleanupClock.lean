module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochTime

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

/-- Entry into the cyclic cleanup of the core. If the core is already
cleared, the controller skips this phase. -/
def cleanupEntry : Ω → ℕ :=
  CausalTrace.firstTrigger (fun _ => 0) ((T.controller gain hGain).stopped tr).time
    (fun _ => Nat.zero_le _) (fun n => {ω | (T.observedState tr gain hGain n ω).1 = .coreCleanup 0})

theorem cleanupEntry_le_stop (ω : Ω) :
    T.cleanupEntry tr gain hGain ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

theorem cleanupEntry_slice (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.cleanupEntry tr gain hGain ω = n} := by
  unfold cleanupEntry
  apply tr.measurableSet_firstTrigger_slice _ _ _ _
  · intro a
    by_cases h : 0 = a <;> simp [h]
  · exact ((T.controller gain hGain).stopped tr).time_slice
  · intro a
    exact (T.observedState_mode_measurable tr gain hGain a) (measurableSet_singleton _)

theorem observedState_at_cleanupEntry (ω : Ω)
    (hLive : T.cleanupEntry tr gain hGain ω < ((T.controller gain hGain).stopped tr).time ω) :
    (T.observedState tr gain hGain (T.cleanupEntry tr gain hGain ω) ω).1 = .coreCleanup 0 :=
  (CausalTrace.firstTrigger_spec _ _ _ _ ω).2.resolve_left hLive.not_ge

/-- End of the core cleanup on the actual trajectory. Exit is caused
by a clearing cycle or by reaching the overall sample cap. -/
def cleanupExit : Ω → ℕ :=
  CausalTrace.firstTrigger (T.cleanupEntry tr gain hGain) ((T.controller gain hGain).stopped tr).time
    (T.cleanupEntry_le_stop tr gain hGain)
    (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .coreCleanup s})

theorem cleanupExit_le_stop (ω : Ω) :
    T.cleanupExit tr gain hGain ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

private theorem nextNoncore_ne_coreCleanup (T : FixedPrefixPlan H A)
    (pending : List A) (score : FixedPrefixScore H) (n : ℕ) :
    T.nextNoncore pending score ≠ .coreCleanup n := by
  classical
  induction pending with
  | nil => simp [nextNoncore]
  | cons a as ih =>
    by_cases ha : T.coordinate score a ≤ 0 <;> simp [nextNoncore,ha,ih]

theorem advanceMode_coreCleanup_counter (T : FixedPrefixPlan H A)
    (n m : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hm : T.advanceMode (.coreCleanup n) entry score = .coreCleanup m) :
    m = n+1 ∧ ¬ ((n+1)%T.core.length = 0 ∧ T.coreCleared score) := by
  classical
  by_cases h : (n+1)%T.core.length = 0 ∧ T.coreCleared score
  · have hStep := T.coreCleanupStep_at_clear_boundary n entry score h.1 h.2
    rw [hStep] at hm
    exact (T.nextNoncore_ne_coreCleanup _ _ _ hm).elim
  · have he : T.advanceMode (.coreCleanup n) entry score = .coreCleanup (n+1) := by
      classical
      simp only [advanceMode,if_neg h]
    rw [he] at hm
    injection hm with hn
    exact ⟨hn.symm,h⟩

theorem observedState_inside_cleanup (ω : Ω) (s : ℕ)
    (hInside : T.cleanupEntry tr gain hGain ω+s < T.cleanupExit tr gain hGain ω) :
    (T.observedState tr gain hGain (T.cleanupEntry tr gain hGain ω+s) ω).1 = .coreCleanup s := by
  let e := T.cleanupEntry tr gain hGain ω
  let f := T.cleanupExit tr gain hGain ω
  have hExit := T.cleanupExit_le_stop tr gain hGain ω
  induction s with
  | zero =>
    rw [Nat.add_zero] at hInside ⊢
    exact T.observedState_at_cleanupEntry tr gain hGain ω (hInside.trans_le hExit)
  | succ s ih =>
    have hPrev : e+s < f := (Nat.lt_succ_self _).trans hInside
    have hMode := ih hPrev
    have hBefore := CausalTrace.firstTrigger_before (T.cleanupEntry tr gain hGain)
      ((T.controller gain hGain).stopped tr).time (T.cleanupEntry_le_stop tr gain hGain)
      (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .coreCleanup s}) ω
      (Nat.le_add_right e (s+1)) hInside
    obtain ⟨m,hm⟩ := Classical.not_not.mp hBefore.2
    simp only [← Nat.add_assoc] at hm ⊢
    rw [T.observedState_succ tr gain hGain (e+s) ω] at hm ⊢
    let u := (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)
    have hCounter : T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = .coreCleanup m := hm
    rw [show u.1.1 = .coreCleanup s from hMode] at hCounter
    have he := (T.advanceMode_coreCleanup_counter s m _ _ hCounter).1
    simpa only [he] using hm

/-- Inside cleanup the controller follows the full rotating core order. -/
theorem cleanup_action_at_offset (seed : Measure R) [IsProbabilityMeasure seed] (ω : Ω) (s : ℕ)
    (hInside : T.cleanupEntry tr gain hGain ω+s < T.cleanupExit tr gain hGain ω) :
    tr.sampleAction ((T.controller gain hGain).policy seed) (T.cleanupEntry tr gain hGain ω+s) ω =
      listedSchedule T.initialAction T.core (s%T.core.length) := by
  change T.phaseAction (T.observedState tr gain hGain (T.cleanupEntry tr gain hGain ω+s) ω).1 = _
  rw [T.observedState_inside_cleanup tr gain hGain ω s hInside]
  rfl

/-- If at least one further sample is taken after a positive number of
full cleanup sweeps, some core coordinate was still positive at that
boundary. -/
theorem core_not_cleared_inside_full_cycles (ω : Ω) (n : ℕ) (hn : 0 < n)
    (hCore : 0 < T.core.length)
    (hInside : T.cleanupEntry tr gain hGain ω+T.core.length*n < T.cleanupExit tr gain hGain ω) :
    ¬ T.coreCleared (T.observedState tr gain hGain
      (T.cleanupEntry tr gain hGain ω+T.core.length*n) ω).2.2.1 := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hCore hn).ne'
  rw [hs] at hInside ⊢
  let e := T.cleanupEntry tr gain hGain ω
  have hPrev : e+s < T.cleanupExit tr gain hGain ω := (Nat.lt_succ_self _).trans hInside
  have hMode := T.observedState_inside_cleanup tr gain hGain ω (s+1) hInside
  have hBefore := T.observedState_inside_cleanup tr gain hGain ω s hPrev
  simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at hMode ⊢
  rw [T.observedState_succ tr gain hGain (e+s) ω] at hMode ⊢
  let u := (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)
  have hNext : T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = .coreCleanup (s+1) := hMode
  rw [show u.1.1 = .coreCleanup s from hBefore] at hNext
  have hy := (T.advanceMode_coreCleanup_counter s (s+1) _ _ hNext).2
  have hMod : (s+1)%T.core.length = 0 := by
    change s.succ%T.core.length = 0
    rw [← hs,Nat.mul_mod_right]
  intro h
  exact hy ⟨hMod,h⟩


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
