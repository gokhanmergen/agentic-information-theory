module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochClock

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

theorem observedState_succ (n : ℕ) (ω : Ω) :
    T.observedState tr gain hGain (n+1) ω =
      T.update gain (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2) := by
  change T.update gain ((T.controller gain hGain).replay n (tr.atTime (n+1) ω).1,
      (tr.atTime (n+1) ω).2) = T.update gain
        ((T.controller gain hGain).replay n (tr.atTime n ω),(tr.atTime (n+1) ω).2)
  rw [tr.coherent]

theorem monitor_origin_at_epoch_zero (n : ℕ) (ω : Ω) (k j : ℕ)
    (hMode : (T.observedState tr gain hGain n ω).1 = .stage k j 0) :
    (T.observedState tr gain hGain n ω).2.2.2 =
      T.coordinate (T.observedState tr gain hGain n ω).2.2.1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [T.observedState_succ tr gain hGain n ω] at hMode ⊢
    change T.advanceMode _ _ _ = .stage k j 0 at hMode
    change T.setEntry _ _ _ = _
    rw [hMode]
    rfl

/-- The epoch counter increases by one on every continuation, and a
transition out of the epoch cannot reset that counter on the same epoch. -/
theorem advanceMode_same_epoch (k j n m : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hMode : T.advanceMode (.stage k j n) entry score = .stage k j m) :
    m = n+1 ∧ m < T.localCap k ∧
      T.target k < T.coordinate score (T.stageAction k j) ∧
      ¬ T.stageDeviation k j m entry score := by
  classical
  by_cases hd : T.stageDeviation k j (n+1) entry score
  · rw [T.stageStep_deviates k j n entry score hd] at hMode
    exact (T.stageAbort_ne_stage score k k j m hMode).elim
  by_cases hc : T.coordinate score (T.stageAction k j) ≤ T.target k
  · rw [T.stageStep_crosses k j n entry score hd hc] at hMode
    split at hMode
    · injection hMode
      omega
    · split at hMode
      · injection hMode
        omega
      · exact (T.enterCleanup_ne_stage score k j m hMode).elim
  by_cases hcap : T.localCap k ≤ n+1
  · rw [T.stageStep_cap k j n entry score hd (lt_of_not_ge hc) hcap] at hMode
    exact (T.stageAbort_ne_stage score k k j m hMode).elim
  rw [T.stageStep_continues k j n entry score hd (lt_of_not_ge hc) (lt_of_not_ge hcap)] at hMode
  injection hMode with h
  subst m
  exact ⟨rfl,lt_of_not_ge hcap,lt_of_not_ge hc,hd⟩

/-- The actual monitor uses the entry score, and its sample counter
equals the number of observations since that entry. -/
theorem observedState_inside_epoch (k j : ℕ) (ω : Ω) (s : ℕ)
    (hInside : T.epochEntry tr gain hGain k j ω+s < T.epochExit tr gain hGain k j ω) :
    let e := T.epochEntry tr gain hGain k j ω
    let st := T.observedState tr gain hGain (e+s) ω
    st.1 = .stage k j s ∧ st.2.2.2 =
      T.coordinate (T.observedState tr gain hGain e ω).2.2.1 := by
  let e := T.epochEntry tr gain hGain k j ω
  let out := T.epochExit tr gain hGain k j ω
  have hExit : out ≤ ((T.controller gain hGain).stopped tr).time ω :=
    CausalTrace.firstTrigger_le_stop _ _ _ _ _
  have hh (t : ℕ) (ht : e+t < out) : ∃ j', (T.observedState tr gain hGain (e+t) ω).1 = .stage k j j' := by
    have h := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k j)
      ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
      (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s})
      ω (Nat.le_add_right _ _) ht
    exact Classical.not_not.mp h.2
  induction s with
  | zero =>
    have hLive : e < ((T.controller gain hGain).stopped tr).time ω :=
      (by simpa only [Nat.add_zero] using hInside : e < out).trans_le hExit
    have hMode := T.observedState_at_epochEntry tr gain hGain k j ω hLive
    dsimp only
    rw [Nat.add_zero]
    exact ⟨hMode,T.monitor_origin_at_epoch_zero tr gain hGain e ω k j hMode⟩
  | succ s ih =>
    have hPrev : e+s < out := (Nat.lt_succ_self _).trans hInside
    obtain ⟨hMode,hEntry⟩ := ih hPrev
    obtain ⟨m,hm⟩ := hh (s+1) hInside
    dsimp only at hMode hEntry ⊢
    simp only [← Nat.add_assoc] at hm ⊢
    rw [T.observedState_succ tr gain hGain (e+s) ω] at hm ⊢
    let u := (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)
    have hm0 : T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = .stage k j m := hm
    have hMode' : u.1.1 = .stage k j s := hMode
    rw [hMode'] at hm0
    have hm' := (T.advanceMode_same_epoch k j s m _ _ hm0).1
    subst m
    refine ⟨hm,?_⟩
    change T.setEntry (T.update gain u).1 (T.stepScore gain u) u.1.2.2.2 =
      T.coordinate (T.observedState tr gain hGain e ω).2.2.1
    rw [show (T.update gain u).1 = .stage k j (s+1) from hm]
    exact hEntry

/-- Positive elapsed times inside an epoch are strictly below the
local cap and the active coordinate has yet to cross its target. -/
theorem inside_epoch_positive_bounds (k j : ℕ) (ω : Ω) (s : ℕ)
    (hInside : T.epochEntry tr gain hGain k j ω+(s+1) < T.epochExit tr gain hGain k j ω) :
    let e := T.epochEntry tr gain hGain k j ω
    s+1 < T.localCap k ∧ T.target k <
      T.coordinate (T.observedState tr gain hGain (e+(s+1)) ω).2.2.1 (T.stageAction k j) := by
  dsimp only
  let e := T.epochEntry tr gain hGain k j ω
  have hPrev : e+s < T.epochExit tr gain hGain k j ω :=
    (Nat.lt_succ_self _).trans hInside
  have hMode := (T.observedState_inside_epoch tr gain hGain k j ω (s+1) hInside).1
  have hBefore := (T.observedState_inside_epoch tr gain hGain k j ω s hPrev).1
  simp only [← Nat.add_assoc] at hMode ⊢
  rw [T.observedState_succ tr gain hGain (e+s) ω] at hMode ⊢
  change T.advanceMode _ _ _ = _ at hMode
  change (T.observedState tr gain hGain (e+s) ω).1 = .stage k j s at hBefore
  rw [hBefore] at hMode
  exact ⟨(T.advanceMode_same_epoch k j s (s+1) _ _ hMode).2.1,
    (T.advanceMode_same_epoch k j s (s+1) _ _ hMode).2.2.1⟩

theorem epoch_duration_le_cap (k j : ℕ) (ω : Ω) (hCap : 0 < T.localCap k) :
    T.epochExit tr gain hGain k j ω ≤ T.epochEntry tr gain hGain k j ω+T.localCap k := by
  by_contra! h
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hCap.ne'
  rw [hs] at h
  have h' := (T.inside_epoch_positive_bounds tr gain hGain k j ω s h).1
  omega

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
