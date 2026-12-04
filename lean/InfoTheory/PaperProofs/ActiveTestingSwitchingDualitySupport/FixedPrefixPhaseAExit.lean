module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageExit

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

/-- The entire Phase A ends when the controller first leaves stage
mode, or at its sample cap. A launch that never entered this phase
assigns the controller's stop. -/
def phaseAExit : Ω → ℕ :=
  CausalTrace.firstTrigger (T.epochEntry tr gain hGain 0 0) ((T.controller gain hGain).stopped tr).time
    (T.epochEntry_le_stop tr gain hGain 0 0)
    (fun n => {ω | ¬∃ k j s, (T.observedState tr gain hGain n ω).1 = .stage k j s})

theorem phaseAExit_slice (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | T.phaseAExit tr gain hGain ω = n} := by
  unfold phaseAExit
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ (T.epochEntry_slice tr gain hGain 0 0)
    ((T.controller gain hGain).stopped tr).time_slice
  intro m
  have he : {ω | ¬∃ k j s, (T.observedState tr gain hGain m ω).1 = .stage k j s} =
      (⋃ p : ℕ × ℕ × ℕ, {ω | (T.observedState tr gain hGain m ω).1 = .stage p.1 p.2.1 p.2.2})ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion,Prod.exists]
  rw [he]
  exact (@MeasurableSet.iUnion Ω _ (tr.historySigma m) _ _ fun (p : ℕ × ℕ × ℕ) =>
    (T.observedState_mode_measurable tr gain hGain m) (measurableSet_singleton
      (.stage p.1 p.2.1 p.2.2))).compl

theorem phaseAExit_le_stop (ω : Ω) :
    T.phaseAExit tr gain hGain ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

theorem phaseAEntry_le_exit (ω : Ω) :
    T.epochEntry tr gain hGain 0 0 ω ≤ T.phaseAExit tr gain hGain ω :=
  (CausalTrace.firstTrigger_spec _ _ _ _ ω).1

theorem mode_between_phaseAEntry_and_exit (ω : Ω) (n : ℕ)
    (he : T.epochEntry tr gain hGain 0 0 ω ≤ n) (hf : n<T.phaseAExit tr gain hGain ω) :
    ∃ k j s, (T.observedState tr gain hGain n ω).1 = .stage k j s := by
  exact Classical.not_not.mp (CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain 0 0)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain 0 0)
    (fun n => {ω | ¬∃ k j s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω he hf).2

theorem mode_not_stage_at_phaseAExit (ω : Ω)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap) :
    ¬∃ k j s, (T.observedState tr gain hGain (T.phaseAExit tr gain hGain ω) ω).1 = .stage k j s := by
  rintro ⟨k,j,s,hMode⟩
  have hf := T.mode_stage_before_stop tr gain hGain ω _ k j s (T.phaseAExit_le_stop tr gain hGain ω) hCap hMode
  have hAt := (CausalTrace.firstTrigger_spec (T.epochEntry tr gain hGain 0 0)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain 0 0)
    (fun n => {ω | ¬∃ k j s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω).2
  exact (hAt.resolve_left hf.not_ge) ⟨k,j,s,hMode⟩

theorem epochFirstEntry_le_entry_of_reached (ω : Ω) (k j : ℕ)
    (hr : 0<T.core.length) (hLive : ω ∈ T.epochReached tr gain hGain k j) :
    T.epochEntry tr gain hGain k 0 ω ≤ T.epochEntry tr gain hGain k j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨k',j',hPrev,hLive',hExit,_,_⟩ :=
      T.previous_live_stage_exit tr gain hGain ω k (j+1) hr (Or.inr (Nat.succ_ne_zero j)) hLive
    rcases hPrev with ⟨rfl,hEq⟩ | h
    · have he : j=j' := by omega
      subst j'
      rw [← hExit]
      exact (ih hLive').trans (T.epochEntry_lt_exit tr gain hGain k j ω hLive').le
    · omega


theorem reached_first_stage_of_live_epoch (ω : Ω) (k j : ℕ)
    (hr : 0<T.core.length) (hReach : ω ∈ T.epochReached tr gain hGain k j) :
    ω ∈ T.epochReached tr gain hGain 0 0 := by
  have hk : ω ∈ T.epochReached tr gain hGain k 0 :=
    (T.epochFirstEntry_le_entry_of_reached tr gain hGain ω k j hr hReach).trans_lt hReach
  clear hReach j
  induction k with
  | zero => exact hk
  | succ k ih =>
    obtain ⟨k',j',hPrev,hPrevReach,_,_,_⟩ :=
      T.previous_live_stage_exit tr gain hGain ω (k+1) 0 hr (Or.inl (Nat.succ_ne_zero k)) hk
    rcases hPrev with h | ⟨h,_,_⟩
    · omega
    · have he : k=k' := by omega
      subst k'
      exact ih ((T.epochFirstEntry_le_entry_of_reached tr gain hGain ω k j' hr hPrevReach).trans_lt hPrevReach)

private theorem stage_position_lt_end (k j s : ℕ) (hk : k<T.stages) (hj : j<T.core.length) :
    T.phaseAPosition (.stage k j s) < 1+T.stages*T.core.length := by
  change 1+k*T.core.length+j < 1+T.stages*T.core.length
  have h := Nat.mul_le_mul_right T.core.length (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at h
  omega

theorem mode_not_stage_after_phaseAExit (ω : Ω) (n : ℕ)
    (hr : 0<T.core.length) (hReach : ω ∈ T.epochReached tr gain hGain 0 0)
    (hCap : T.phaseAExit tr gain hGain ω<T.globalCap) (hn : T.phaseAExit tr gain hGain ω≤n) :
    ¬∃ k j s, (T.observedState tr gain hGain n ω).1 = .stage k j s := by
  let e := T.epochEntry tr gain hGain 0 0 ω
  let f := T.phaseAExit tr gain hGain ω
  let m (j : ℕ) := (T.observedState tr gain hGain j ω).1
  have hMon : Monotone (fun j => T.phaseAPosition (m j)) :=
    monotone_nat_of_le_succ fun j => (T.phaseAPosition_observedMode tr gain hGain hr ω j).1
  have he := hMon (T.phaseAEntry_le_exit tr gain hGain ω)
  have heMode : m e = .stage 0 0 0 := T.observedState_at_epochEntry tr gain hGain 0 0 ω hReach
  change T.phaseAPosition (m e)≤T.phaseAPosition (m f) at he
  rw [heMode] at he
  have hNot : ¬∃ k j s, m f = .stage k j s := T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap
  have hf : T.phaseAPosition (m f) = 1+T.stages*T.core.length := by
    cases h : m f with
    | probe j => rw [h] at he; simp [phaseAPosition] at he
    | stage k j s => exact (hNot ⟨k,j,s,h⟩).elim
    | coreCleanup _ | noncoreCleanup _ | done _ => rfl
  rintro ⟨k,j,s,hMode⟩
  have hMode' : m n = .stage k j s := hMode
  have hv := T.phaseAValid_observedMode tr gain hGain hr ω n
  rw [hMode] at hv
  have h := hMon hn
  change T.phaseAPosition (m f)≤T.phaseAPosition (m n) at h
  rw [hf,hMode'] at h
  exact (T.stage_position_lt_end k j s hv.1 hv.2).not_ge h

/-- Once the live phase has ended below the global cap, every
reached constant-action epoch is already closed. -/
theorem epochExit_le_phaseAExit (ω : Ω) (k j : ℕ)
    (hr : 0<T.core.length) (hPhase : ω ∈ T.epochReached tr gain hGain 0 0)
    (hReach : ω ∈ T.epochReached tr gain hGain k j)
    (hCap : T.phaseAExit tr gain hGain ω<T.globalCap) :
    T.epochExit tr gain hGain k j ω ≤ T.phaseAExit tr gain hGain ω := by
  let f := T.phaseAExit tr gain hGain ω
  let e := T.epochEntry tr gain hGain k j ω
  have he : e≤f := by
    by_contra! h
    exact (T.mode_not_stage_after_phaseAExit tr gain hGain ω e hr hPhase hCap h.le)
      ⟨k,j,0,T.observedState_at_epochEntry tr gain hGain k j ω hReach⟩
  by_contra! h
  have hh := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k j)
    ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k j)
    (fun n => {ω | ¬∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω he h
  obtain ⟨s,hs⟩ := Classical.not_not.mp hh.2
  exact (T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap) ⟨k,j,s,hs⟩

/-- The exit of the entire phase is the exit of its last reached
scale and of that scale's last reached constant-action epoch. -/
theorem phaseAExit_eq_last_stage (ω : Ω) (hr : 0<T.core.length)
    (hLive : ω ∈ T.epochReached tr gain hGain 0 0)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap) :
    ∃ k<T.stages, (ω ∈ T.epochReached tr gain hGain k 0) ∧
      T.stageExit tr gain hGain k ω = T.phaseAExit tr gain hGain ω ∧
      ∃ j<T.core.length, (ω ∈ T.epochReached tr gain hGain k j) ∧
        T.epochExit tr gain hGain k j ω = T.phaseAExit tr gain hGain ω := by
  let e := T.epochEntry tr gain hGain 0 0 ω
  let f := T.phaseAExit tr gain hGain ω
  have hef : e<f := by
    refine lt_of_le_of_ne (T.phaseAEntry_le_exit tr gain hGain ω) ?_
    intro hh
    have hm := T.observedState_at_epochEntry tr gain hGain 0 0 ω hLive
    change (T.observedState tr gain hGain e ω).1 = _ at hm
    rw [hh] at hm
    exact (T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap) ⟨0,0,0,hm⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le e |>.trans_lt hef))
  have hnStop : n < ((T.controller gain hGain).stopped tr).time ω :=
    (show n < f by omega).trans_le (T.phaseAExit_le_stop tr gain hGain ω)
  obtain ⟨k,j,s,hm⟩ := T.mode_between_phaseAEntry_and_exit tr gain hGain ω n
    (show e≤n by omega) (show n<f by omega)
  have hv := T.phaseAValid_observedMode tr gain hGain hr ω n
  rw [hm] at hv
  obtain ⟨hTime,hInside⟩ := T.observedStage_time_inside_epoch tr gain hGain ω n k j s hr hnStop hm
  have hReach : ω ∈ T.epochReached tr gain hGain k j := (show T.epochEntry tr gain hGain k j ω ≤ n by omega).trans_lt hnStop
  let e' := T.epochEntry tr gain hGain k 0 ω
  have he' : e' ≤ n := (T.epochFirstEntry_le_entry_of_reached tr gain hGain ω k j hr hReach).trans (by omega)
  have hReach' : ω ∈ T.epochReached tr gain hGain k 0 := he'.trans_lt hnStop
  have hNot := T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap
  have heqEpoch : T.epochExit tr gain hGain k j ω=f := by
    apply le_antisymm _ (by omega)
    by_contra! hh
    have h := CausalTrace.firstTrigger_before (T.epochEntry tr gain hGain k j) ((T.controller gain hGain).stopped tr).time
      (T.epochEntry_le_stop tr gain hGain k j)
      (fun n => {ω | ¬ ∃ s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω
      (show T.epochEntry tr gain hGain k j ω≤f by omega) hh
    obtain ⟨p,hp⟩ := Classical.not_not.mp h.2
    exact hNot ⟨k,j,p,hp⟩
  let f' := T.stageExit tr gain hGain k ω
  have hle : f'≤f := by
    by_contra! h
    obtain ⟨p,s,hMode⟩ := T.mode_between_stageEntry_and_exit tr gain hGain ω k f (by omega) h
    exact hNot ⟨k,p,s,hMode⟩
  have hge : f≤f' := by
    by_contra! h
    have hPrep := CausalTrace.firstTrigger_spec (T.epochEntry tr gain hGain k 0)
      ((T.controller gain hGain).stopped tr).time (T.epochEntry_le_stop tr gain hGain k 0)
      (fun n => {ω | ¬∃ j s, (T.observedState tr gain hGain n ω).1 = .stage k j s}) ω
    change e'≤f' ∧ (((T.controller gain hGain).stopped tr).time ω ≤ f' ∨
      ¬∃ j s, (T.observedState tr gain hGain f' ω).1 = .stage k j s) at hPrep
    have hNot' := hPrep.2.resolve_left (h.trans_le (T.phaseAExit_le_stop tr gain hGain ω)).not_ge
    have hMon : Monotone (fun n => T.phaseAPosition (T.observedState tr gain hGain n ω).1) :=
      monotone_nat_of_le_succ fun n => (T.phaseAPosition_observedMode tr gain hGain hr ω n).1
    have hLower := hMon hPrep.1
    have hUpper := hMon (show f'≤n by omega)
    dsimp only at hLower hUpper
    rw [T.observedState_at_epochEntry tr gain hGain k 0 ω hReach'] at hLower
    rw [hm] at hUpper
    let pos := T.phaseAPosition (T.observedState tr gain hGain f' ω).1
    let p := pos-(1+k*T.core.length)
    change 1+k*T.core.length+0≤pos at hLower
    change pos≤1+k*T.core.length+j at hUpper
    have hLower' : 1+k*T.core.length≤pos := by simpa only [Nat.add_zero] using hLower
    have hP : p≤j := by change pos-(1+k*T.core.length)≤j; omega
    have hEq : pos = 1+k*T.core.length+p := (Nat.add_sub_of_le hLower').symm
    exact hNot' ⟨p,T.stage_position_identifies_epoch _ k p hv.1 (hP.trans_lt hv.2)
      (T.phaseAValid_observedMode tr gain hGain hr ω f') hEq⟩
  exact ⟨k,hv.1,hReach',le_antisymm hle hge,j,hv.2,hReach,heqEpoch⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
