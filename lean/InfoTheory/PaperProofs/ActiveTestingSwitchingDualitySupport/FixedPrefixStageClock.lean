module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLandingInterval
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupClock

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {H : Type*} {A : Type u} [DecidableEq A] (T : FixedPrefixPlan H A)

/-- The position within Phase A, with the probe and all cleanup modes
at the two endpoints of the order. -/
def phaseAPosition : FixedPrefixMode A → ℕ
  | .probe _ => 0
  | .stage k j _ => 1+k*T.core.length+j
  | _ => 1+T.stages*T.core.length

def phaseAValid : FixedPrefixMode A → Prop
  | .stage k j _ => k < T.stages ∧ j < T.core.length
  | _ => True

private theorem phaseAPosition_nextNoncore (as : List A) (score : FixedPrefixScore H) :
    T.phaseAPosition (T.nextNoncore as score) = 1+T.stages*T.core.length ∧
    T.phaseAValid (T.nextNoncore as score) ∧
    (∀ k j, T.nextNoncore as score ≠ .stage k j 0) := by
  classical
  induction as with
  | nil => simp [nextNoncore,phaseAPosition,phaseAValid]
  | cons a as ih =>
    by_cases h : T.coordinate score a ≤ 0
    · simpa only [nextNoncore,if_pos h] using ih
    · simp [nextNoncore,h,phaseAPosition,phaseAValid]

private theorem phaseAPosition_enterCleanup (score : FixedPrefixScore H) :
    T.phaseAPosition (T.enterCleanup score) = 1+T.stages*T.core.length ∧
    T.phaseAValid (T.enterCleanup score) ∧
    (∀ k j, T.enterCleanup score ≠ .stage k j 0) := by
  classical
  by_cases h : T.coreCleared score
  · simpa only [enterCleanup,if_pos h] using T.phaseAPosition_nextNoncore T.noncore score
  · simp [enterCleanup,h,phaseAPosition,phaseAValid]

private theorem phaseAPosition_stageAbort (k : ℕ) (score : FixedPrefixScore H) :
    T.phaseAPosition (T.stageAbort k score) = 1+T.stages*T.core.length ∧
    T.phaseAValid (T.stageAbort k score) ∧
    (∀ k' j, T.stageAbort k score ≠ .stage k' j 0) := by
  classical
  cases h : T.largeStage k with
  | false => simpa [stageAbort,h] using T.phaseAPosition_enterCleanup score
  | true => simp [stageAbort,h,phaseAPosition,phaseAValid]

private theorem phaseAPosition_afterProbe (hr : 0 < T.core.length) (score : FixedPrefixScore H) :
    0 < T.phaseAPosition (T.afterProbe score) ∧ T.phaseAValid (T.afterProbe score) := by
  classical
  by_cases hp : T.probePasses score
  · by_cases hs : T.stages = 0
    · simp only [afterProbe,if_pos hp,if_pos hs]
      obtain ⟨he,hv,_⟩ := T.phaseAPosition_enterCleanup score
      exact ⟨by rw [he]; omega,hv⟩
    · by_cases he : T.probeEntry score
      · simp [afterProbe,hp,hs,he,phaseAPosition,phaseAValid,hr,Nat.pos_of_ne_zero hs]
      · simp [afterProbe,hp,hs,he,phaseAPosition,phaseAValid]
  · simp [afterProbe,hp,phaseAPosition,phaseAValid]

theorem phaseAValid_initialMode (hr : 0 < T.core.length) : T.phaseAValid T.initialMode := by
  unfold initialMode
  split
  · exact (T.phaseAPosition_afterProbe hr _).2
  · trivial

/-- The chronological epoch index never decreases, and every actual
entry to a new epoch strictly increases it. -/
theorem phaseAPosition_advanceMode (hr : 0 < T.core.length)
    (old : FixedPrefixMode A) (entry : A → ℝ) (score : FixedPrefixScore H)
    (hValid : T.phaseAValid old) :
    let new := T.advanceMode old entry score
    T.phaseAValid new ∧ T.phaseAPosition old ≤ T.phaseAPosition new ∧
      ∀ k j, new = .stage k j 0 → T.phaseAPosition old < T.phaseAPosition new := by
  classical
  dsimp only
  cases old with
  | probe n =>
    by_cases h : n+1<T.probeActions.length
    · simp [advanceMode,h,phaseAValid,phaseAPosition]
    · have hh := T.phaseAPosition_afterProbe hr score
      simpa only [advanceMode,if_neg h,phaseAPosition] using
        ⟨hh.2,hh.1.le,fun (_ _ : ℕ) _ => hh.1⟩
  | stage k j n =>
    have hk : k < T.stages := hValid.1
    have hj : j < T.core.length := hValid.2
    have hEnd : T.phaseAPosition (.stage k j n) ≤ 1+T.stages*T.core.length := by
      have hh := Nat.mul_le_mul_right T.core.length (show k+1 ≤ T.stages by omega)
      rw [Nat.add_mul,one_mul] at hh
      dsimp [phaseAPosition]
      omega
    by_cases hd : T.stageDeviation k j (n+1) entry score
    · rw [T.stageStep_deviates k j n entry score hd]
      obtain ⟨he,hv,hn⟩ := T.phaseAPosition_stageAbort k score
      exact ⟨hv,he ▸ hEnd,fun k' j' hh => (hn k' j' hh).elim⟩
    · by_cases hCross : T.coordinate score (T.stageAction k j) ≤ T.target k
      · rw [T.stageStep_crosses k j n entry score hd hCross]
        by_cases hj' : j+1<T.core.length
        · rw [if_pos hj']
          exact ⟨⟨hk,hj'⟩,by simp [phaseAPosition],fun _ _ _ => by simp [phaseAPosition]⟩
        · rw [if_neg hj']
          by_cases hk' : k+1<T.stages
          · rw [if_pos hk']
            have hs : T.phaseAPosition (.stage k j n) < T.phaseAPosition (.stage (k+1) 0 0) := by
              simp only [phaseAPosition,Nat.add_mul,one_mul,Nat.add_zero]
              omega
            exact ⟨⟨hk',hr⟩,hs.le,fun _ _ _ => hs⟩
          · rw [if_neg hk']
            obtain ⟨he,hv,hn⟩ := T.phaseAPosition_enterCleanup score
            exact ⟨hv,he ▸ hEnd,fun k' j' hh => (hn k' j' hh).elim⟩
      · by_cases hcap : T.localCap k ≤ n+1
        · rw [T.stageStep_cap k j n entry score hd (lt_of_not_ge hCross) hcap]
          obtain ⟨he,hv,hn⟩ := T.phaseAPosition_stageAbort k score
          exact ⟨hv,he ▸ hEnd,fun k' j' hh => (hn k' j' hh).elim⟩
        · rw [T.stageStep_continues k j n entry score hd (lt_of_not_ge hCross) (lt_of_not_ge hcap)]
          simp [phaseAPosition,phaseAValid,hk,hj]
  | coreCleanup n =>
    by_cases h : (n+1)%T.core.length = 0 ∧ T.coreCleared score
    · rw [T.coreCleanupStep_at_clear_boundary n entry score h.1 h.2]
      obtain ⟨he,hv,hn⟩ := T.phaseAPosition_nextNoncore T.noncore score
      exact ⟨hv,by rw [he]; rfl,fun k j hh => (hn k j hh).elim⟩
    · simp [advanceMode,h,phaseAValid,phaseAPosition]
  | noncoreCleanup as =>
    cases as with
    | nil => simp [advanceMode,phaseAValid,phaseAPosition]
    | cons a as =>
      by_cases h : T.coordinate score a ≤ 0
      · simp only [advanceMode,if_pos h]
        obtain ⟨he,hv,hn⟩ := T.phaseAPosition_nextNoncore as score
        exact ⟨hv,by rw [he]; rfl,fun k j hh => (hn k j hh).elim⟩
      · simp [advanceMode,h,phaseAValid,phaseAPosition]
  | done b => simp [advanceMode,phaseAValid,phaseAPosition]

variable {Ω : Type*} {R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Countable A] [Countable H]
    (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

theorem phaseAValid_observedMode (hr : 0 < T.core.length) (ω : Ω) (n : ℕ) :
    T.phaseAValid (T.observedState tr gain hGain n ω).1 := by
  induction n with
  | zero => exact T.phaseAValid_initialMode hr
  | succ n ih =>
    rw [T.observedState_succ tr gain hGain n ω]
    exact (T.phaseAPosition_advanceMode hr _ _ _ ih).1

theorem phaseAPosition_observedMode (hr : 0 < T.core.length) (ω : Ω) (n : ℕ) :
    let old := (T.observedState tr gain hGain n ω).1
    let new := (T.observedState tr gain hGain (n+1) ω).1
    T.phaseAPosition old ≤ T.phaseAPosition new ∧
      ∀ k j, new = .stage k j 0 → T.phaseAPosition old < T.phaseAPosition new := by
  dsimp only
  rw [T.observedState_succ tr gain hGain n ω]
  exact (T.phaseAPosition_advanceMode hr _ _ _ (T.phaseAValid_observedMode tr gain hGain hr ω n)).2

/-- The clock identifies any live zero-count visit to the indicated
epoch as its first entry. -/
theorem epochEntry_eq_of_mode_zero (hr : 0 < T.core.length) (ω : Ω)
    (k j e : ℕ) (hLive : e < ((T.controller gain hGain).stopped tr).time ω)
    (hMode : (T.observedState tr gain hGain e ω).1 = .stage k j 0) :
    T.epochEntry tr gain hGain k j ω = e := by
  have hLe : T.epochEntry tr gain hGain k j ω ≤ e := by
    by_contra! he
    exact (CausalTrace.firstTrigger_before (fun _ => 0) ((T.controller gain hGain).stopped tr).time
      (fun _ => Nat.zero_le _) (fun n => {ω | (T.observedState tr gain hGain n ω).1 = .stage k j 0})
      ω (Nat.zero_le _) he).2 hMode
  by_contra! hNe
  have hEarly : T.epochEntry tr gain hGain k j ω < e := lt_of_le_of_ne hLe hNe
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hEarly))
  have hMon : Monotone (fun n => T.phaseAPosition (T.observedState tr gain hGain n ω).1) :=
    monotone_nat_of_le_succ fun n => (T.phaseAPosition_observedMode tr gain hGain hr ω n).1
  have hEarlier := hMon (Nat.le_of_lt_succ hEarly)
  have hHit := T.observedState_at_epochEntry tr gain hGain k j ω (hEarly.trans hLive)
  have hJump := (T.phaseAPosition_observedMode tr gain hGain hr ω n).2 k j hMode
  dsimp only at hEarlier hJump
  rw [hHit] at hEarlier
  rw [hMode] at hJump
  omega

theorem mode_stage_before_stop (ω : Ω) (e k j s : ℕ)
    (hLe : e ≤ ((T.controller gain hGain).stopped tr).time ω) (hCap : e < T.globalCap)
    (hMode : (T.observedState tr gain hGain e ω).1 = .stage k j s) :
    e < ((T.controller gain hGain).stopped tr).time ω := by
  let C : FiniteController R Y (State H A) A := T.controller gain hGain
  apply lt_of_le_of_ne hLe
  intro he
  have hAnn := Nat.find_spec (C.rule.exists_announcement tr ⟨ω,C.trajectory_terminates tr ω⟩)
  change T.announcement (T.observedState tr gain hGain ((C.stopped tr).time ω) ω) ≠ 0 at hAnn
  rw [← he] at hAnn
  have hCount : (T.observedState tr gain hGain e ω).2.1 = e :=
    T.controller_replay_count gain hGain e (tr.atTime e ω)
  exact hAnn (by simp only [announcement,hCount,if_neg hCap.not_ge,hMode])

/-- The observation that crosses the target with a valid monitor
advances the actual controller to the next epoch, or enters cleanup
at the end of the stage schedule. -/
theorem observedMode_at_good_epochExit (ω : Ω) (k j : ℕ)
    (hLive : ω ∈ T.epochReached tr gain hGain k j)
    (hCross : T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochExit tr gain hGain k j ω) ω ≤ T.target k)
    (hGood : ∀ c ∈ T.core,
      let e := T.epochEntry tr gain hGain k j ω
      let f := T.epochExit tr gain hGain k j ω
      |T.observedCoordinate tr gain hGain c f ω-T.observedCoordinate tr gain hGain c e ω+
        (if c = T.stageAction k j then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k) :
    let f := T.epochExit tr gain hGain k j ω
    let st := T.observedState tr gain hGain f ω
    st.1 = if j+1<T.core.length then .stage k (j+1) 0
      else if k+1<T.stages then .stage (k+1) 0 0 else T.enterCleanup st.2.2.1 := by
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
    have hh := hGood c hc
    dsimp only at hh
    rw [hs] at hh
    unfold observedCoordinate at hh
    rw [hEntry] at hBad
    exact (not_lt_of_ge hh) hBad
  let u := (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)
  have hu : T.observedState tr gain hGain f ω = T.update gain u := by
    rw [hf]
    exact T.observedState_succ tr gain hGain (e+s) ω
  have hS : T.stepScore gain u = (T.observedState tr gain hGain f ω).2.2.1 := by rw [hu]; rfl
  change (T.observedState tr gain hGain f ω).1 = _
  conv_lhs => rw [hu]
  change T.advanceMode u.1.1 u.1.2.2.2 (T.stepScore gain u) = _
  rw [hS,show u.1.1 = .stage k j s from hMode]
  exact T.stageStep_crosses k j s _ _ hDev hCross

theorem epochExit_le_stop (ω : Ω) (k j : ℕ) :
    T.epochExit tr gain hGain k j ω ≤ ((T.controller gain hGain).stopped tr).time ω :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

/-- On an actual live stage boundary or an in-stage epoch boundary,
the exit of the preceding epoch is exactly the entry of the next. -/
theorem epochEntry_eq_previous_exit (hr : 0 < T.core.length) (ω : Ω)
    (k j k' j' : ℕ)
    (hCap : T.epochExit tr gain hGain k j ω < T.globalCap)
    (hMode : (T.observedState tr gain hGain (T.epochExit tr gain hGain k j ω) ω).1 = .stage k' j' 0) :
    T.epochEntry tr gain hGain k' j' ω = T.epochExit tr gain hGain k j ω ∧
      ω ∈ T.epochReached tr gain hGain k' j' := by
  have hLive := T.mode_stage_before_stop tr gain hGain ω _ k' j' 0
    (T.epochExit_le_stop tr gain hGain ω k j) hCap hMode
  have he := T.epochEntry_eq_of_mode_zero tr gain hGain hr ω k' j' _ hLive hMode
  exact ⟨he,by change T.epochEntry tr gain hGain k' j' ω < _; rwa [he]⟩

/-- Every live sample strictly before the exit has passed the actual
coordinate monitor. At entry the centered displacement is zero. -/
theorem monitor_good_inside_epoch (ω : Ω) (k j s : ℕ)
    (hRadius : 0 ≤ T.radius k)
    (hInside : T.epochEntry tr gain hGain k j ω+s < T.epochExit tr gain hGain k j ω)
    (c : A) (hc : c ∈ T.core) :
    let e := T.epochEntry tr gain hGain k j ω
    |T.observedCoordinate tr gain hGain c (e+s) ω-
      T.observedCoordinate tr gain hGain c e ω+
      (if c=T.stageAction k j then (s:ℝ) else 0)| ≤ T.radius k := by
  dsimp only
  cases s with
  | zero => simpa using hRadius
  | succ s =>
    let e := T.epochEntry tr gain hGain k j ω
    have hPrev : e+s < T.epochExit tr gain hGain k j ω := (Nat.lt_succ_self _).trans hInside
    obtain ⟨hm,hEntry⟩ := T.observedState_inside_epoch tr gain hGain k j ω s hPrev
    have hn := (T.observedState_inside_epoch tr gain hGain k j ω (s+1) hInside).1
    change (T.observedState tr gain hGain (e+s+1) ω).1 = _ at hn
    rw [T.observedState_succ tr gain hGain (e+s) ω] at hn
    have hn' : T.advanceMode (T.observedState tr gain hGain (e+s) ω).1
        (T.observedState tr gain hGain (e+s) ω).2.2.2
        (T.stepScore gain (T.observedState tr gain hGain (e+s) ω,(tr.atTime (e+s+1) ω).2)) =
        .stage k j (s+1) := hn
    rw [hm] at hn'
    have hd := (T.advanceMode_same_epoch k j s (s+1) _ _ hn').2.2.2
    rw [hEntry] at hd
    change ¬ ∃ c ∈ T.core, T.radius k <
      |T.coordinate (T.stepScore gain (T.observedState tr gain hGain (e+s) ω,
        (tr.atTime (e+s+1) ω).2)) c-
        T.coordinate (T.observedState tr gain hGain e ω).2.2.1 c+
        (if c=T.stageAction k j then ((s+1:ℕ):ℝ) else 0)| at hd
    apply le_of_not_gt
    intro h
    apply hd
    refine ⟨c,hc,?_⟩
    change _ < |T.coordinate (T.observedState tr gain hGain (e+s+1) ω).2.2.1 c-
      T.coordinate (T.observedState tr gain hGain e ω).2.2.1 c+
      (if c=T.stageAction k j then ((s+1:ℕ):ℝ) else 0)| at h
    rwa [T.observedState_succ tr gain hGain (e+s) ω] at h


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
