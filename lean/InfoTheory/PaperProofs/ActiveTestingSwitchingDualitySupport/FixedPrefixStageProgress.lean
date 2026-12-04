module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageClock

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {H : Type*} {A : Type u} [DecidableEq A] (T : FixedPrefixPlan H A)

private theorem nextNoncore_not_stage (as : List A) (score : FixedPrefixScore H) (k j s : ℕ) :
    T.nextNoncore as score ≠ .stage k j s := by
  classical
  induction as with
  | nil => simp [nextNoncore]
  | cons a as ih => by_cases h : T.coordinate score a ≤ 0 <;> simp [nextNoncore,h,ih]

private theorem afterProbe_stage_only_at_first (score : FixedPrefixScore H) (k j s : ℕ)
    (h : T.afterProbe score = .stage k j s) : k=0 ∧ j=0 ∧ s=0 := by
  classical
  by_cases hp : T.probePasses score
  · by_cases hs : T.stages=0
    · rw [afterProbe,if_pos hp,if_pos hs] at h
      exact (T.enterCleanup_ne_stage score k j s h).elim
    · by_cases he : T.probeEntry score
      · simpa [afterProbe,hp,hs,he,eq_comm] using h
      · simp [afterProbe,hp,hs,he] at h
  · simp [afterProbe,hp] at h

private theorem advance_nonstage_to_stage (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (k j s : ℕ) (h : T.advanceMode old entry score = .stage k j s)
    (hOld : ∀ k' j' s', old ≠ .stage k' j' s') :
    k=0 ∧ j=0 ∧ s=0 := by
  classical
  cases old with
  | probe n =>
    by_cases hn : n+1<T.probeActions.length
    · simp [advanceMode,hn] at h
    · exact T.afterProbe_stage_only_at_first score k j s (by simpa [advanceMode,hn] using h)
  | stage k' j' s' => exact (hOld k' j' s' rfl).elim
  | coreCleanup n =>
    by_cases hn : (n+1)%T.core.length=0 ∧ T.coreCleared score
    · exact (T.nextNoncore_not_stage T.noncore score k j s (by simpa [advanceMode,hn] using h)).elim
    · simp [advanceMode,hn] at h
  | noncoreCleanup as =>
    cases as with
    | nil => simp [advanceMode] at h
    | cons a as =>
      by_cases hn : T.coordinate score a ≤ 0
      · exact (T.nextNoncore_not_stage as score k j s (by simpa [advanceMode,hn] using h)).elim
      · simp [advanceMode,hn] at h
  | done b => simp [advanceMode] at h

/-- A positive epoch counter has an immediate predecessor in the
same epoch, and its update obeys the monitor and remains above the target. -/
theorem advanceMode_to_stage_succ (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (k j s : ℕ)
    (hMode : T.advanceMode old entry score = .stage k j (s+1)) :
    old = .stage k j s ∧
      ¬ T.stageDeviation k j (s+1) entry score ∧
      T.target k < T.coordinate score (T.stageAction k j) := by
  classical
  by_cases h : ∃ k' j' s', old = .stage k' j' s'
  · obtain ⟨k',j',s',rfl⟩ := h
    by_cases hd : T.stageDeviation k' j' (s'+1) entry score
    · rw [T.stageStep_deviates k' j' s' entry score hd] at hMode
      exact (T.stageAbort_ne_stage score k' k j (s+1) hMode).elim
    by_cases hc : T.coordinate score (T.stageAction k' j') ≤ T.target k'
    · rw [T.stageStep_crosses k' j' s' entry score hd hc] at hMode
      split at hMode
      · simp at hMode
      · split at hMode
        · simp at hMode
        · exact (T.enterCleanup_ne_stage score k j (s+1) hMode).elim
    by_cases hcap : T.localCap k' ≤ s'+1
    · rw [T.stageStep_cap k' j' s' entry score hd (lt_of_not_ge hc) hcap] at hMode
      exact (T.stageAbort_ne_stage score k' k j (s+1) hMode).elim
    rw [T.stageStep_continues k' j' s' entry score hd (lt_of_not_ge hc) (lt_of_not_ge hcap)] at hMode
    injection hMode with hk hj hs
    have he : s' = s := by omega
    subst_vars
    exact ⟨rfl,hd,lt_of_not_ge hc⟩
  · exact (Nat.succ_ne_zero s (T.advance_nonstage_to_stage old entry score k j (s+1)
      hMode (fun k' j' s' hn => h ⟨k',j',s',hn⟩)).2.2).elim

/-- Any epoch after the first was reached by an actual checked
crossing of the preceding tour action or end-of-stage action. -/
theorem advanceMode_to_later_stage_zero (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (k j : ℕ) (hLater : k ≠ 0 ∨ j ≠ 0)
    (hValid : T.phaseAValid old) (hMode : T.advanceMode old entry score = .stage k j 0) :
    ∃ k' j' s, old = .stage k' j' s ∧
      ((k=k' ∧ j=j'+1) ∨ (k=k'+1 ∧ j=0 ∧ T.core.length=j'+1)) ∧
      ¬ T.stageDeviation k' j' (s+1) entry score ∧
      T.coordinate score (T.stageAction k' j') ≤ T.target k' := by
  classical
  by_cases h : ∃ k' j' s, old = .stage k' j' s
  · obtain ⟨k',j',s,rfl⟩ := h
    by_cases hd : T.stageDeviation k' j' (s+1) entry score
    · rw [T.stageStep_deviates k' j' s entry score hd] at hMode
      exact (T.stageAbort_ne_stage score k' k j 0 hMode).elim
    by_cases hc : T.coordinate score (T.stageAction k' j') ≤ T.target k'
    · rw [T.stageStep_crosses k' j' s entry score hd hc] at hMode
      by_cases hj' : j'+1<T.core.length
      · rw [if_pos hj'] at hMode
        injection hMode with hk hj
        exact ⟨k',j',s,rfl,Or.inl ⟨hk.symm,hj.symm⟩,hd,hc⟩
      · rw [if_neg hj'] at hMode
        by_cases hk' : k'+1<T.stages
        · rw [if_pos hk'] at hMode
          injection hMode with hk hj
          have hh : j'<T.core.length := hValid.2
          exact ⟨k',j',s,rfl,Or.inr ⟨hk.symm,hj.symm,by omega⟩,hd,hc⟩
        · rw [if_neg hk'] at hMode
          exact (T.enterCleanup_ne_stage score k j 0 hMode).elim
    by_cases hcap : T.localCap k' ≤ s+1
    · rw [T.stageStep_cap k' j' s entry score hd (lt_of_not_ge hc) hcap] at hMode
      exact (T.stageAbort_ne_stage score k' k j 0 hMode).elim
    rw [T.stageStep_continues k' j' s entry score hd (lt_of_not_ge hc) (lt_of_not_ge hcap)] at hMode
    simp at hMode
  · have hn := T.advance_nonstage_to_stage old entry score k j 0 hMode
      (fun k' j' s hh => h ⟨k',j',s,hh⟩)
    exact (hLater.elim (fun hh => hh hn.1) (fun hh => hh hn.2.1)).elim

variable {Ω : Type*} {R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Countable H]
    (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

theorem stage_position_identifies_epoch (old : FixedPrefixMode A) (k j : ℕ)
    (hk : k < T.stages) (hj : j < T.core.length) (hValid : T.phaseAValid old)
    (hPos : T.phaseAPosition old = 1+k*T.core.length+j) :
    ∃ s, old = .stage k j s := by
  have ht : 1+k*T.core.length+j < 1+T.stages*T.core.length := by
    have hh := Nat.mul_le_mul_right T.core.length (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hh
    omega
  cases old with
  | probe n => simp only [phaseAPosition] at hPos; omega
  | coreCleanup n => exact ((ne_of_lt ht) hPos.symm).elim
  | noncoreCleanup xs => exact ((ne_of_lt ht) hPos.symm).elim
  | done b => exact ((ne_of_lt ht) hPos.symm).elim
  | stage k' j' s =>
    have hk' : k' < T.stages := hValid.1
    have hj' : j' < T.core.length := hValid.2
    have he : k'*T.core.length+j' = k*T.core.length+j := by
      change 1+k'*T.core.length+j' = 1+k*T.core.length+j at hPos
      omega
    have heK : k' = k := by
      by_contra! h
      rcases lt_or_gt_of_ne h with hlt | hlt
      · have hm := Nat.mul_le_mul_right T.core.length (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hm
        omega
      · have hm := Nat.mul_le_mul_right T.core.length (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hm
        omega
    subst k'
    have heJ : j' = j := by omega
    subst j'
    exact ⟨s,rfl⟩

theorem observedStage_has_beginning (ω : Ω) (n k j s : ℕ)
    (hMode : (T.observedState tr gain hGain n ω).1 = .stage k j s) :
    ∃ e, e+s=n ∧ (T.observedState tr gain hGain e ω).1 = .stage k j 0 := by
  induction n generalizing s with
  | zero =>
    have h : T.initialMode = .stage k j s := hMode
    unfold initialMode at h
    split at h
    · have hs := (T.afterProbe_stage_only_at_first (fun _ => 0) k j s h).2.2
      subst s
      exact ⟨0,rfl,hMode⟩
    · simp at h
  | succ n ih =>
    cases s with
    | zero => exact ⟨n+1,rfl,hMode⟩
    | succ s =>
      have hn := hMode
      rw [T.observedState_succ tr gain hGain n ω] at hn
      have hk := (T.advanceMode_to_stage_succ _ _ _ k j s hn).1
      obtain ⟨e,he,hModeE⟩ := ih s hk
      exact ⟨e,by omega,hModeE⟩

/-- Every live observation in a stage is within the epoch assigned by
the actual first-entry and first-exit clocks. -/
theorem observedStage_time_inside_epoch (ω : Ω) (n k j s : ℕ)
    (hr : 0 < T.core.length) (hLive : n < ((T.controller gain hGain).stopped tr).time ω)
    (hMode : (T.observedState tr gain hGain n ω).1 = .stage k j s) :
    T.epochEntry tr gain hGain k j ω+s=n ∧ n < T.epochExit tr gain hGain k j ω := by
  obtain ⟨e,he,hMode₀⟩ := T.observedStage_has_beginning tr gain hGain ω n k j s hMode
  have he' : e ≤ n := by omega
  have hEntry := T.epochEntry_eq_of_mode_zero tr gain hGain hr ω k j e (he'.trans_lt hLive) hMode₀
  refine ⟨by rwa [hEntry],?_⟩
  by_contra! hExit
  let f := T.epochExit tr gain hGain k j ω
  have hF := CausalTrace.firstTrigger_spec (T.epochEntry tr gain hGain k j)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
    (fun t => {ω | ¬ ∃ s, (T.observedState tr gain hGain t ω).1 = .stage k j s}) ω
  change T.epochEntry tr gain hGain k j ω ≤ f ∧
    (((T.controller gain hGain).stopped tr).time ω ≤ f ∨
      ¬∃ s, (T.observedState tr gain hGain f ω).1 = .stage k j s) at hF
  have hNot := hF.2.resolve_left (hExit.trans_lt hLive).not_ge
  have hMon : Monotone (fun t => T.phaseAPosition (T.observedState tr gain hGain t ω).1) :=
    monotone_nat_of_le_succ fun t => (T.phaseAPosition_observedMode tr gain hGain hr ω t).1
  have hF₁ := hMon hF.1
  have hF₂ := hMon hExit
  dsimp only at hF₁ hF₂
  rw [hEntry,hMode₀] at hF₁
  rw [hMode] at hF₂
  have hValid := T.phaseAValid_observedMode tr gain hGain hr ω n
  rw [hMode] at hValid
  exact hNot (T.stage_position_identifies_epoch _ k j hValid.1 hValid.2
    (T.phaseAValid_observedMode tr gain hGain hr ω f) (le_antisymm hF₂ hF₁))

/-- The preceding epoch of a live entry was reached and crossed with a
valid monitor. Its actual exit is exactly the time of the new entry. -/
theorem previous_live_stage_exit (ω : Ω) (k j : ℕ) (hr : 0 < T.core.length)
    (hLate : k ≠ 0 ∨ j ≠ 0) (hLive : ω ∈ T.epochReached tr gain hGain k j) :
    ∃ k' j', ((k=k' ∧ j=j'+1) ∨ (k=k'+1 ∧ j=0 ∧ T.core.length=j'+1)) ∧
      (ω ∈ T.epochReached tr gain hGain k' j') ∧
      (let e := T.epochEntry tr gain hGain k' j' ω
       let f := T.epochExit tr gain hGain k' j' ω
       f = T.epochEntry tr gain hGain k j ω ∧
       T.observedCoordinate tr gain hGain (T.stageAction k' j') f ω ≤ T.target k' ∧
       ∀ c ∈ T.core,
         |T.observedCoordinate tr gain hGain c f ω-T.observedCoordinate tr gain hGain c e ω+
           (if c=T.stageAction k' j' then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k') := by
  let f := T.epochEntry tr gain hGain k j ω
  have hm := T.observedState_at_epochEntry tr gain hGain k j ω hLive
  have hf : 0 < f := by
    by_contra! h
    have hz : f=0 := by omega
    change (T.observedState tr gain hGain f ω).1 = _ at hm
    rw [hz] at hm
    change T.initialMode = _ at hm
    unfold initialMode at hm
    split at hm
    · have h0 := T.afterProbe_stage_only_at_first (fun _ => 0) k j 0 hm
      exact hLate.elim (fun h => h h0.1) (fun h => h h0.2.1)
    · simp at hm
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  have hm' : (T.observedState tr gain hGain (n+1) ω).1 = .stage k j 0 := by
    change (T.observedState tr gain hGain f ω).1 = _ at hm
    rwa [hn] at hm
  let u := (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2)
  rw [T.observedState_succ tr gain hGain n ω] at hm'
  have hm'' : T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = .stage k j 0 := hm'
  have hv : T.phaseAValid u.1.1 := T.phaseAValid_observedMode tr gain hGain hr ω n
  obtain ⟨k',j',s,hMode,hPrevious,hMonitor,hCross⟩ :=
    T.advanceMode_to_later_stage_zero _ _ _ k j hLate hv hm''
  have hTime : n < ((T.controller gain hGain).stopped tr).time ω :=
    (show n < f by omega).trans (show f < _ from hLive)
  obtain ⟨hEntry,hInside⟩ :=
    T.observedStage_time_inside_epoch tr gain hGain ω n k' j' s hr hTime hMode
  let e := T.epochEntry tr gain hGain k' j' ω
  let f' := T.epochExit tr gain hGain k' j' ω
  have hBefore : e ≤ n := by change e+s=n at hEntry; omega
  have hf' : f' = f := by
    apply le_antisymm _ (by omega)
    by_contra! h
    have hh := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k' j')
      ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k' j')
      (fun t => {ω | ¬ ∃ s, (T.observedState tr gain hGain t ω).1 = .stage k' j' s}) ω
      (hBefore.trans (show n ≤ f by omega)) h
    obtain ⟨s',hs'⟩ := Classical.not_not.mp hh.2
    change (T.observedState tr gain hGain f ω).1 = .stage k' j' s' at hs'
    change (T.observedState tr gain hGain f ω).1 = .stage k j 0 at hm
    rw [hm] at hs'
    injection hs' with hak haj
    rcases hPrevious with h | h <;> omega
  refine ⟨k',j',hPrevious,hBefore.trans_lt hTime,hf',?_,?_⟩
  · change T.observedCoordinate tr gain hGain (T.stageAction k' j') f' ω ≤ _
    rw [hf',hn]
    unfold observedCoordinate
    rw [T.observedState_succ tr gain hGain n ω]
    exact hCross
  · intro c hc
    have hEntryScore := (T.observedState_inside_epoch tr gain hGain k' j' ω s
      (by rw [hEntry]; exact hInside)).2
    change e+s=n at hEntry
    change (T.observedState tr gain hGain (e+s) ω).2.2.2 =
      T.coordinate (T.observedState tr gain hGain e ω).2.2.1 at hEntryScore
    rw [hEntry] at hEntryScore
    have hSub : f'-e = s+1 := by omega
    change |T.observedCoordinate tr gain hGain c f' ω-T.observedCoordinate tr gain hGain c e ω+
      (if c=T.stageAction k' j' then ((f'-e:ℕ):ℝ) else 0)| ≤ _
    rw [hSub,hf',hn]
    unfold observedCoordinate
    rw [T.observedState_succ tr gain hGain n ω]
    apply le_of_not_gt
    intro hb
    apply hMonitor
    exact ⟨c,hc,by rw [show u.1.2.2.2 = _ from hEntryScore]; exact hb⟩


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
