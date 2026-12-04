module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchAcceptance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixPhaseAExit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalCoreExit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlModes

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

private theorem enterCleanup_core_or_noncore (score : FixedPrefixScore H) :
    T.enterCleanup score = .coreCleanup 0 ∨ noncoreWithin T.noncore (T.enterCleanup score) := by
  classical
  by_cases h : T.coreCleared score
  · exact Or.inr (by simpa only [enterCleanup,ite_eq_left h] using T.nextNoncore_within T.noncore score)
  · exact Or.inl (by simp only [enterCleanup,ite_eq_right h])

private theorem stageAbort_core_or_noncore (k : ℕ) (score : FixedPrefixScore H) :
    T.stageAbort k score = .coreCleanup 0 ∨ noncoreWithin T.noncore (T.stageAbort k score) := by
  by_cases h : T.largeStage k
  · exact Or.inr (Or.inr ⟨false, ite_eq_left h⟩)
  · simpa only [stageAbort, ite_eq_right h] using T.enterCleanup_core_or_noncore score

private theorem advance_stage_core_or_noncore (k j s : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hExit : ¬ ∃ k' j' s', T.advanceMode (.stage k j s) entry score = .stage k' j' s') :
    T.advanceMode (.stage k j s) entry score = .coreCleanup 0 ∨
      noncoreWithin T.noncore (T.advanceMode (.stage k j s) entry score) := by
  classical
  by_cases hDev : T.stageDeviation k j (s+1) entry score
  · simpa only [advanceMode,ite_eq_left hDev] using T.stageAbort_core_or_noncore k score
  by_cases hGoal : T.coordinate score (T.stageAction k j) ≤ T.target k
  · by_cases hJ : j+1 < T.core.length
    · exact (hExit ⟨k,j+1,0,by simp only [advanceMode,ite_eq_right hDev,ite_eq_left hGoal,ite_eq_left hJ]⟩).elim
    · by_cases hK : k+1 < T.stages
      · exact (hExit ⟨k+1,0,0,by
          simp only [advanceMode,ite_eq_right hDev,ite_eq_left hGoal,ite_eq_right hJ,ite_eq_left hK]⟩).elim
      · simpa only [advanceMode,ite_eq_right hDev,ite_eq_left hGoal,ite_eq_right hJ,ite_eq_right hK]
          using T.enterCleanup_core_or_noncore score
  · by_cases hCap : T.localCap k ≤ s+1
    · simpa only [advanceMode,ite_eq_right hDev,ite_eq_right hGoal,ite_eq_left hCap] using
        T.stageAbort_core_or_noncore k score
    · exact (hExit ⟨k,j,s+1,by
        simp only [advanceMode,ite_eq_right hDev,ite_eq_right hGoal,ite_eq_right hCap]⟩).elim

/-- Below the global sample cap, leaving an actually reached Phase A
either enters cyclic cleanup at offset zero or initializes a suffix of
the peeled cleanup list, possibly announcing the result immediately. -/
theorem observed_phaseAExit_core_or_noncore (ω : Ω)
    (hReach : ω ∈ T.epochReached tr gain hGain 0 0)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap) :
    let m := (T.observedState tr gain hGain (T.phaseAExit tr gain hGain ω) ω).1
    m = .coreCleanup 0 ∨ noncoreWithin T.noncore m := by
  let e := T.epochEntry tr gain hGain 0 0 ω
  let f := T.phaseAExit tr gain hGain ω
  have hNot := T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap
  have hef : e<f := by
    refine lt_of_le_of_ne (T.phaseAEntry_le_exit tr gain hGain ω) ?_
    intro h
    have hm := T.observedState_at_epochEntry tr gain hGain 0 0 ω hReach
    change (T.observedState tr gain hGain e ω).1 = _ at hm
    rw [h] at hm
    exact hNot ⟨0,0,0,hm⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le e).trans_lt hef).ne'
  have hPrev : n < f := by omega
  obtain ⟨k,j,s,hm⟩ := T.mode_between_phaseAEntry_and_exit tr gain hGain ω n (by omega) hPrev
  change (T.observedState tr gain hGain f ω).1 = .coreCleanup 0 ∨
    noncoreWithin T.noncore (T.observedState tr gain hGain f ω).1
  change ¬ ∃ k j s, (T.observedState tr gain hGain f ω).1 = .stage k j s at hNot
  rw [hn, T.observedState_succ tr gain hGain n ω] at hNot ⊢
  let w := (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2)
  change ¬ ∃ k j s, T.advanceMode w.1.1 w.1.2.2.2 (T.stepScore gain w) = .stage k j s at hNot
  change T.advanceMode w.1.1 w.1.2.2.2 (T.stepScore gain w) = .coreCleanup 0 ∨
    noncoreWithin T.noncore (T.advanceMode w.1.1 w.1.2.2.2 (T.stepScore gain w))
  rw [show w.1.1 = .stage k j s from hm] at hNot ⊢
  exact T.advance_stage_core_or_noncore k j s _ _ hNot

private theorem noncoreWithin_observed_after (ω : Ω) {n m : ℕ} (hnm : n ≤ m)
    (h : noncoreWithin T.noncore (T.observedState tr gain hGain n ω).1) :
    noncoreWithin T.noncore (T.observedState tr gain hGain m ω).1 := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [T.observedState_succ tr gain hGain m ω]
    exact T.advanceMode_noncoreWithin _ _ ih

private theorem afterProbe_firstStage_or_rejected (score : FixedPrefixScore H) (hStages : T.stages ≠ 0) :
    T.afterProbe score = .done false ∨ T.afterProbe score = .stage 0 0 0 := by
  classical
  by_cases hp : T.probePasses score
  · by_cases he : T.probeEntry score
    · exact Or.inr (by simp [afterProbe,hp,hStages,he])
    · exact Or.inl (by simp [afterProbe,hp,hStages,he])
  · exact Or.inl (by simp [afterProbe,hp])

private theorem noFirstStage_observedMode
    (ω : Ω) (hStages : T.stages ≠ 0) (hNever : ω ∉ T.epochReached tr gain hGain 0 0)
    (n : ℕ) (hn : n ≤ ((T.controller gain hGain).stopped tr).time ω) :
    let m := (T.observedState tr gain hGain n ω).1
    (∃ j, m = .probe j) ∨ m = .done false ∨ m = .stage 0 0 0 := by
  induction n with
  | zero =>
    change (∃ j, T.initialMode = .probe j) ∨ T.initialMode = .done false ∨ T.initialMode = .stage 0 0 0
    by_cases h : T.probeActions.isEmpty = true
    · simpa only [initialMode,h,if_true] using
        Or.inr (a := ∃ j, T.afterProbe (fun _ => 0) = .probe j)
          (T.afterProbe_firstStage_or_rejected (fun _ => 0) hStages)
    · exact Or.inl ⟨0,by simp [initialMode,h]⟩
  | succ n ih =>
    have hlt : n < ((T.controller gain hGain).stopped tr).time ω := Nat.lt_of_succ_le hn
    rcases ih hlt.le with ⟨j,hj⟩ | hj | hj
    · rw [T.observedState_succ tr gain hGain n ω]
      let w := (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2)
      let next := T.advanceMode w.1.1 w.1.2.2.2 (T.stepScore gain w)
      change (∃ j, next = .probe j) ∨ next = .done false ∨ next = .stage 0 0 0
      have hm : w.1.1 = .probe j := hj
      by_cases hj' : j+1 < T.probeActions.length
      · exact Or.inl ⟨j+1,by simp [next,hm,advanceMode,hj']⟩
      · exact Or.inr (by simpa [next,hm,advanceMode,hj'] using
          T.afterProbe_firstStage_or_rejected (T.stepScore gain w) hStages)
    · rw [T.observedState_succ tr gain hGain n ω]
      let w := (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2)
      refine Or.inr (Or.inl ?_)
      change T.advanceMode w.1.1 w.1.2.2.2 (T.stepScore gain w) = .done false
      rw [show w.1.1 = .done false from hj]
      rfl
    · have he : T.epochEntry tr gain hGain 0 0 ω ≤ n := by
        by_contra! h
        have hf := CausalTrace.firstTrigger_before (fun _ => 0) ((T.controller gain hGain).stopped tr).time
          (fun _ => Nat.zero_le _) (fun m => {w | (T.observedState tr gain hGain m w).1 = .stage 0 0 0})
          ω (Nat.zero_le n) h
        exact hf.2 hj
      exact (hNever (he.trans_lt hlt)).elim

/-- A controller with positive configured stages cannot reach either
cyclic cleanup or acceptance without having reached its first stage. -/
theorem firstStage_reached_of_cleanup_or_accept_mode (ω : Ω)
    (hStages : 0 < T.stages) (n : ℕ) (hn : n ≤ ((T.controller gain hGain).stopped tr).time ω)
    (hm : (∃ j, (T.observedState tr gain hGain n ω).1 = .coreCleanup j) ∨
      (T.observedState tr gain hGain n ω).1 = .done true) :
    ω ∈ T.epochReached tr gain hGain 0 0 := by
  by_contra hNever
  rcases T.noFirstStage_observedMode tr gain hGain ω hStages.ne' hNever n hn with ⟨j,h⟩ | h | h
  all_goals
    rcases hm with ⟨k,hm⟩ | hm <;> rw [h] at hm <;> cases hm

/-- A positive duration of actual cyclic cleanup makes its entry clock
equal to the departure clock of the reached Phase A. -/
theorem phaseAExit_eq_cleanupEntry_of_cleanup_live (ω : Ω)
    (hSize : 0<T.core.length) (hReach : ω ∈ T.epochReached tr gain hGain 0 0)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap)
    (hLive : 0 < T.cleanupDuration tr gain hGain ω) :
    T.phaseAExit tr gain hGain ω = T.cleanupEntry tr gain hGain ω := by
  let a := T.epochEntry tr gain hGain 0 0 ω
  let p := T.phaseAExit tr gain hGain ω
  let e := T.cleanupEntry tr gain hGain ω
  have he : e<T.cleanupExit tr gain hGain ω := Nat.sub_pos_iff_lt.mp hLive
  have eLive := he.trans_le (T.cleanupExit_le_stop tr gain hGain ω)
  have heMode := T.observedState_at_cleanupEntry tr gain hGain ω eLive
  have haMode := T.observedState_at_epochEntry tr gain hGain 0 0 ω hReach
  have hStage := T.phaseAValid_observedMode tr gain hGain hSize ω a
  rw [haMode] at hStage
  have hStages : 0 < T.stages := hStage.1
  have hPos : Monotone (fun n => T.phaseAPosition (T.observedState tr gain hGain n ω).1) :=
    monotone_nat_of_le_succ fun n => (T.phaseAPosition_observedMode tr gain hGain hSize ω n).1
  have hae : a≤e := by
    by_contra! h
    have h := hPos h.le
    change T.phaseAPosition (T.observedState tr gain hGain e ω).1 ≤
      T.phaseAPosition (T.observedState tr gain hGain a ω).1 at h
    rw [heMode,haMode] at h
    have hh : 0<T.stages*T.core.length := Nat.mul_pos hStages hSize
    simp only [phaseAPosition, Nat.zero_mul, Nat.add_zero] at h
    omega
  have hpe : p≤e := by
    by_contra! h
    obtain ⟨k,j,s,hm⟩ := T.mode_between_phaseAEntry_and_exit tr gain hGain ω e hae h
    rw [heMode] at hm
    cases hm
  rcases T.observed_phaseAExit_core_or_noncore tr gain hGain ω hReach hCap with hm | hm
  · apply le_antisymm hpe
    by_contra! hh
    have hc := CausalTrace.firstTrigger_before (fun _ => 0) ((T.controller gain hGain).stopped tr).time
      (fun _ => Nat.zero_le _) (fun n => {w | (T.observedState tr gain hGain n w).1 = .coreCleanup 0})
      ω (Nat.zero_le p) hh
    exact hc.2 hm
  · have hn := T.noncoreWithin_observed_after tr gain hGain ω hpe hm
    rw [heMode] at hn
    rcases hn with ⟨_,_,h,_⟩ | ⟨_,h⟩ <;> cases h

/-- If cyclic cleanup is skipped, the noncore suffix is already initialized
when the reached Phase A ends below the sample cap. -/
theorem phaseAExit_noncore_of_no_cleanup (ω : Ω)
    (hReach : ω ∈ T.epochReached tr gain hGain 0 0)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap)
    (hStop : T.phaseAExit tr gain hGain ω < ((T.controller gain hGain).stopped tr).time ω)
    (hZero : T.cleanupDuration tr gain hGain ω = 0) :
    noncoreWithin T.noncore (T.observedState tr gain hGain (T.phaseAExit tr gain hGain ω) ω).1 := by
  rcases T.observed_phaseAExit_core_or_noncore tr gain hGain ω hReach hCap with h | h
  · have hs : T.cleanupEntry tr gain hGain ω ≤ T.phaseAExit tr gain hGain ω := by
      by_contra! hh
      have hc := CausalTrace.firstTrigger_before (fun _ => 0) ((T.controller gain hGain).stopped tr).time
        (fun _ => Nat.zero_le _) (fun n => {w | (T.observedState tr gain hGain n w).1 = .coreCleanup 0})
        ω (Nat.zero_le _) hh
      exact hc.2 h
    have hLive := hs.trans_lt hStop
    have he : T.cleanupEntry tr gain hGain ω = T.cleanupExit tr gain hGain ω := by
      have hOrder := T.cleanupEntry_le_exit tr gain hGain ω
      change T.cleanupExit tr gain hGain ω-T.cleanupEntry tr gain hGain ω=0 at hZero
      omega
    have hSpec := (CausalTrace.firstTrigger_spec (T.cleanupEntry tr gain hGain)
      ((T.controller gain hGain).stopped tr).time (T.cleanupEntry_le_stop tr gain hGain)
      (fun n => {w | ¬ ∃ s, (T.observedState tr gain hGain n w).1 = .coreCleanup s}) ω).2
    change ((T.controller gain hGain).stopped tr).time ω ≤ T.cleanupExit tr gain hGain ω ∨
      ¬ ∃ s, (T.observedState tr gain hGain (T.cleanupExit tr gain hGain ω) ω).1 = .coreCleanup s at hSpec
    rw [← he] at hSpec
    exact ((hSpec.resolve_left hLive.not_ge)
      ⟨0,T.observedState_at_cleanupEntry tr gain hGain ω hLive⟩).elim
  · exact h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
    (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hGain" => B.deploymentGain_measurable
local notation "sd" => FiniteController.stopped (p) (tr)

/-- Acceptance after a launch with positive configured stages witnesses
actual first-stage entry and a Phase A exit below the sample cap. -/
theorem launch_accept_reaches_phaseA (ω : LaunchOutcomes Y) (hStages : 0<st.stages)
    (hAccept : (sd).report ω = 0) :
    ω ∈ (T).epochReached tr gain hGain 0 0 ∧ (T).phaseAExit tr gain hGain ω < (T).globalCap := by
  have ha := B.launchAccept_mode start st q L ω hAccept
  exact ⟨(T).firstStage_reached_of_cleanup_or_accept_mode tr gain hGain ω hStages ((sd).time ω)
      le_rfl (Or.inr ha.2),
    ((T).phaseAExit_le_stop tr gain hGain ω).trans_lt ha.1⟩

/-- Taking an actual cyclic cleanup sample likewise witnesses a reached
Phase A and an exit below the sample cap. -/
theorem launch_cleanup_live_reaches_phaseA (ω : LaunchOutcomes Y) (hStages : 0<st.stages)
    (hCore : 0<st.core.length) (hLive : 0<(T).cleanupDuration tr gain hGain ω) :
    ω ∈ (T).epochReached tr gain hGain 0 0 ∧ (T).phaseAExit tr gain hGain ω < (T).globalCap := by
  let e := (T).cleanupEntry tr gain hGain ω
  let a := (T).epochEntry tr gain hGain 0 0 ω
  have he : e < (sd).time ω :=
    (Nat.sub_pos_iff_lt.mp hLive).trans_le ((T).cleanupExit_le_stop tr gain hGain ω)
  have hm := (T).observedState_at_cleanupEntry tr gain hGain ω he
  have hReach := (T).firstStage_reached_of_cleanup_or_accept_mode tr gain hGain ω hStages e he.le
    (Or.inl ⟨0,hm⟩)
  have ha : a≤e := by
    by_contra! h
    have haMode := (T).observedState_at_epochEntry tr gain hGain 0 0 ω hReach
    have mono : Monotone (fun n => (T).phaseAPosition ((T).observedState tr gain hGain n ω).1) :=
      monotone_nat_of_le_succ fun n => ((T).phaseAPosition_observedMode tr gain hGain hCore ω n).1
    have hPos := mono h.le
    change (T).phaseAPosition ((T).observedState tr gain hGain e ω).1 ≤
      (T).phaseAPosition ((T).observedState tr gain hGain a ω).1 at hPos
    rw [hm,haMode] at hPos
    have hProd : 0<(T).stages*(T).core.length := Nat.mul_pos hStages hCore
    simp only [FixedPrefixPlan.phaseAPosition, Nat.zero_mul, Nat.add_zero] at hPos
    omega
  have hExit : (T).phaseAExit tr gain hGain ω ≤ e := by
    by_contra! h
    obtain ⟨k,j,s,hMode⟩ := (T).mode_between_phaseAEntry_and_exit tr gain hGain ω e ha h
    rw [hm] at hMode
    cases hMode
  exact ⟨hReach,hExit.trans_lt (he.trans_le ((T).controller_stops_by_cap gain hGain tr ω))⟩

/-- After cyclic cleanup, or from Phase A departure if it was skipped,
every remaining actual prefix pull lies in the noncore list. -/
theorem launchAction_mem_noncore_after_phaseA_cleanup (ω : LaunchOutcomes Y) (n : ℕ)
    (hReach : ω ∈ (T).epochReached tr gain hGain 0 0)
    (hCap : (T).phaseAExit tr gain hGain ω < (T).globalCap)
    (hAfter : (if 0 < (T).cleanupDuration tr gain hGain ω then
      (T).cleanupExit tr gain hGain ω else (T).phaseAExit tr gain hGain ω) ≤ n)
    (hAlive : n < (sd).time ω) :
    B.launchAction start st q L n ω ∈ st.noncore := by
  let d := (T).cleanupDuration tr gain hGain ω
  let e := (T).cleanupEntry tr gain hGain ω
  let f := (T).cleanupExit tr gain hGain ω
  let s := (T).phaseAExit tr gain hGain ω
  change (if 0<d then f else s) ≤ n at hAfter
  by_cases h : 0 < d
  · rw [ite_eq_left h] at hAfter
    have hFirst : e < (sd).time ω :=
      (Nat.sub_pos_iff_lt.mp h).trans_le ((T).cleanupExit_le_stop tr gain hGain ω)
    have hm := B.launchCleanupExit_cleared_and_nextNoncore start st q L ω hFirst
      (Or.inl (hAfter.trans_lt hAlive))
    have hSuffix : FixedPrefixPlan.noncoreWithin st.noncore (B.launchReplay start st q L f ω).1 := by
      change (T).coreCleared (B.launchReplay start st q L f ω).2.2.1 ∧
        (B.launchReplay start st q L f ω).1 =
          (T).nextNoncore st.noncore (B.launchReplay start st q L f ω).2.2.1 at hm
      rw [hm.2]
      exact (T).nextNoncore_within st.noncore _
    exact B.launchAction_mem_noncore_after start st q L ω hAfter hAlive hSuffix
  · rw [ite_eq_right h] at hAfter
    have hSuffix := (T).phaseAExit_noncore_of_no_cleanup tr gain hGain ω hReach hCap
      (hAfter.trans_lt hAlive) (Nat.eq_zero_of_not_pos h)
    exact B.launchAction_mem_noncore_after start st q L ω hAfter hAlive hSuffix

/-- The same post-cleanup route is a peeled-support route when the
configured noncore list consists of the peeled support actions. -/
theorem launchPeeled_route_after_phaseA_cleanup (ω : LaunchOutcomes Y) (n : ℕ)
    (hReach : ω ∈ (T).epochReached tr gain hGain 0 0)
    (hCap : (T).phaseAExit tr gain hGain ω < (T).globalCap)
    (hPeeled : ∀ a ∈ st.noncore, ∃ b : B.support, b ∉ B.core ∧ b.val = a)
    (hAfter : (if 0 < (T).cleanupDuration tr gain hGain ω then
      (T).cleanupExit tr gain hGain ω else (T).phaseAExit tr gain hGain ω) ≤ n)
    (hAlive : n < (sd).time ω) :
    ∃ b : B.support, b ∉ B.core ∧ B.launchAction start st q L n ω = b.val := by
  obtain ⟨b,hb,he⟩ := hPeeled _ (B.launchAction_mem_noncore_after_phaseA_cleanup start st q L ω n
    hReach hCap hAfter hAlive)
  exact ⟨b,hb,he.symm⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis


open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.observed_phaseAExit_core_or_noncore,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.firstStage_reached_of_cleanup_or_accept_mode,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launch_accept_reaches_phaseA,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launch_cleanup_live_reaches_phaseA,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.phaseAExit_eq_cleanupEntry_of_cleanup_live,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.phaseAExit_noncore_of_no_cleanup,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAction_mem_noncore_after_phaseA_cleanup,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPeeled_route_after_phaseA_cleanup] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
