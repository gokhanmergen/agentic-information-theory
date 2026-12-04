module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixState

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] [Countable A] (T : FixedPrefixPlan H A)

theorem measurableSet_coreCleared :
    MeasurableSet {score | T.coreCleared score} := by
  have he : {score | T.coreCleared score} =
      ⋂ a : {a : A // a ∈ T.core}, {score | T.coordinate score a.val ≤ 0} := by
    ext score
    simp only [mem_setOf_eq,mem_iInter,coreCleared,Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter fun a => measurableSet_le (T.coordinate_measurable a.val) measurable_const

theorem measurableSet_probeEntry :
    MeasurableSet {score | T.probeEntry score} := by
  have he : {score | T.probeEntry score} =
      ⋂ a : {a : A // a ∈ T.core},
        {score | T.entryLower ≤ T.coordinate score a.val} ∩
          {score | T.coordinate score a.val ≤ T.entryUpper} := by
    ext score
    simp only [mem_setOf_eq,mem_iInter,mem_inter_iff,probeEntry,Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter fun a =>
    (measurableSet_le measurable_const (T.coordinate_measurable a.val)).inter
      (measurableSet_le (T.coordinate_measurable a.val) measurable_const)

theorem measurable_nextNoncore (pending : List A) : Measurable (T.nextNoncore pending) := by
  classical
  induction pending with
  | nil =>
    have he : T.nextNoncore [] =
        fun score => if T.terminalPasses score then .done true else .done false := by
      funext score
      by_cases h : T.terminalPasses score <;> simp [nextNoncore,h]
    rw [he]
    exact Measurable.ite T.terminal_measurable measurable_const measurable_const
  | cons a as ih =>
    exact Measurable.ite (measurableSet_le (T.coordinate_measurable a) measurable_const)
      ih measurable_const

theorem measurable_enterCleanup : Measurable T.enterCleanup := by
  classical
  exact Measurable.ite T.measurableSet_coreCleared
    (T.measurable_nextNoncore T.noncore) measurable_const

theorem measurable_afterProbe : Measurable T.afterProbe := by
  classical
  apply Measurable.ite T.probe_measurable
  · by_cases h : T.stages = 0
    · simpa [h] using T.measurable_enterCleanup
    · let yes : FixedPrefixMode A := .stage 0 0 0
      let no : FixedPrefixMode A := .done false
      have hMeas : Measurable (fun score => if T.probeEntry score then yes else no) :=
        Measurable.ite T.measurableSet_probeEntry measurable_const measurable_const
      simpa only [if_neg h,yes,no] using hMeas
  · exact measurable_const

theorem measurableSet_stageDeviation (k j n : ℕ) :
    MeasurableSet {p : (A → ℝ) × FixedPrefixScore H | T.stageDeviation k j n p.1 p.2} := by
  classical
  let F (a : A) (p : (A → ℝ) × FixedPrefixScore H) :=
    |T.coordinate p.2 a - p.1 a + if a = T.stageAction k j then (n:ℝ) else 0|
  have he : {p : (A → ℝ) × FixedPrefixScore H | T.stageDeviation k j n p.1 p.2} =
      ⋃ a : {a : A // a ∈ T.core}, {p | T.radius k < F a.val p} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion,stageDeviation,F]
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨⟨a,ha⟩,h⟩
    · rintro ⟨a,h⟩
      exact ⟨a.val,a.property,h⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro a
  have hC : Measurable (fun p : (A → ℝ) × FixedPrefixScore H => T.coordinate p.2 a.val) :=
    (T.coordinate_measurable a.val).comp measurable_snd
  have hA : Measurable (fun p : (A → ℝ) × FixedPrefixScore H => p.1 a.val) :=
    (measurable_pi_apply a.val).comp measurable_fst
  have hS : Measurable (fun p : (A → ℝ) × FixedPrefixScore H =>
      T.coordinate p.2 a.val - p.1 a.val + if a.val = T.stageAction k j then (n:ℝ) else 0) :=
    (hC.sub hA).add measurable_const
  have hh : Measurable (F a.val) := continuous_abs.measurable.comp hS
  exact measurableSet_lt measurable_const hh

theorem measurable_stageAbort (k : ℕ) : Measurable (T.stageAbort k) := by
  by_cases h : T.largeStage k = true
  · have he : T.stageAbort k = fun _ => .done false := by funext x; simp [stageAbort,h]
    rw [he]
    exact measurable_const
  · have he : T.stageAbort k = T.enterCleanup := by funext x; simp [stageAbort,h]
    rw [he]
    exact T.measurable_enterCleanup

theorem measurable_advanceMode (old : FixedPrefixMode A) :
    Measurable (fun p : (A → ℝ) × FixedPrefixScore H => T.advanceMode old p.1 p.2) := by
  classical
  cases old with
  | probe n =>
    by_cases h : n+1 < T.probeActions.length
    · simp [advanceMode,h]
    · simpa [advanceMode,h,Function.comp_def] using T.measurable_afterProbe.comp measurable_snd
  | stage k j n =>
    simp only [advanceMode]
    apply Measurable.ite (T.measurableSet_stageDeviation k j (n+1))
      ((T.measurable_stageAbort k).comp measurable_snd)
    apply Measurable.ite (measurableSet_le ((T.coordinate_measurable _).comp measurable_snd) measurable_const)
    · by_cases hj : j+1 < T.core.length
      · simp [hj]
      · by_cases hk : k+1 < T.stages
        · simp [hj,hk]
        · simpa [hj,hk,Function.comp_def] using T.measurable_enterCleanup.comp measurable_snd
    · by_cases hc : T.localCap k ≤ n+1
      · simpa [hc,Function.comp_def] using (T.measurable_stageAbort k).comp measurable_snd
      · simp [hc]
  | coreCleanup n =>
    by_cases h : (n+1)%T.core.length = 0
    · simp only [advanceMode,h,true_and]
      exact Measurable.ite (T.measurableSet_coreCleared.preimage measurable_snd)
        ((T.measurable_nextNoncore T.noncore).comp measurable_snd) measurable_const
    · simp [advanceMode,h]
  | noncoreCleanup as =>
    cases as with
    | nil =>
      simpa [advanceMode,nextNoncore,Function.comp_def] using (T.measurable_nextNoncore []).comp measurable_snd
    | cons a as =>
      exact Measurable.ite (measurableSet_le ((T.coordinate_measurable a).comp measurable_snd) measurable_const)
        ((T.measurable_nextNoncore as).comp measurable_snd) measurable_const
  | done b => exact measurable_const

abbrev State (H A : Type*) := FixedPrefixMode A × ℕ × FixedPrefixScore H × (A → ℝ)

def setEntry (mode : FixedPrefixMode A) (score : FixedPrefixScore H) (old : A → ℝ) : A → ℝ :=
  match mode with
  | .stage _ _ (_+1) => old
  | _ => T.coordinate score

theorem measurable_setEntry :
    Measurable (fun p : FixedPrefixMode A × FixedPrefixScore H × (A → ℝ) => T.setEntry p.1 p.2.1 p.2.2) := by
  apply measurable_from_prod_countable_right
  intro mode
  have hCoord : Measurable (fun p : FixedPrefixScore H × (A → ℝ) => T.coordinate p.1) :=
    Measurable.of_eval fun a => (T.coordinate_measurable a).comp measurable_fst
  cases mode with
  | stage _ _ n => cases n <;> first | exact hCoord | exact measurable_snd
  | _ => exact hCoord

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

def stepScore (gain : A → H → Y → ℝ) (p : State H A × Y) : FixedPrefixScore H :=
  fun j => p.1.2.2.1 j + gain (T.phaseAction p.1.1) j p.2

theorem measurable_stepScore (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j)) :
    Measurable (T.stepScore gain) := by
  apply Measurable.of_eval
  intro j
  have hScore : Measurable (fun p : State H A × Y => p.1.2.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hTerm : Measurable (fun q : FixedPrefixMode A × Y => gain (T.phaseAction q.1) j q.2) :=
    measurable_from_prod_countable_right fun m => hgain (T.phaseAction m) j
  exact hScore.add (hTerm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

def update (gain : A → H → Y → ℝ) (p : State H A × Y) : State H A :=
  let score := T.stepScore gain p
  let mode := T.advanceMode p.1.1 p.1.2.2.2 score
  (mode,p.1.2.1+1,score,T.setEntry mode score p.1.2.2.2)

theorem measurable_update (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j)) :
    Measurable (T.update gain) := by
  let mode (p : State H A × Y) := T.advanceMode p.1.1 p.1.2.2.2 (T.stepScore gain p)
  have hM : Measurable (fun p : FixedPrefixMode A × (A → ℝ) × FixedPrefixScore H =>
      T.advanceMode p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right T.measurable_advanceMode
  have hEntry : Measurable (fun p : State H A × Y => p.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hPhase : Measurable (fun p : State H A × Y => p.1.1) := measurable_fst.comp measurable_fst
  have hs := T.measurable_stepScore gain hgain
  have hm : Measurable mode := hM.comp (hPhase.prodMk (hEntry.prodMk hs))
  have hc : Measurable (fun p : State H A × Y => p.1.2.1+1) :=
    (measurable_of_countable (fun n : ℕ => n+1)).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact hm.prodMk (hc.prodMk (hs.prodMk (T.measurable_setEntry.comp (hm.prodMk (hs.prodMk hEntry)))))

/-- Announcement 1 accepts the target hypothesis, and 2 calls the fallback.
A cap hit always calls the fallback. -/
def announcement (s : State H A) : ℕ :=
  if T.globalCap ≤ s.2.1 then 2 else
    match s.1 with
    | .done true => 1
    | .done false => 2
    | _ => 0

theorem measurable_announcement : Measurable T.announcement := by
  have he : Measurable (fun q : FixedPrefixMode A × ℕ =>
      if T.globalCap ≤ q.2 then (2:ℕ) else match q.1 with
      | .done true => 1
      | .done false => 2
      | _ => 0) := measurable_of_countable _
  exact he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

def controller (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j)) :
    FiniteController R Y (State H A) A where
  initial _ := (T.initialMode,0,fun _ => 0,T.coordinate (fun _ => 0))
  action s := T.phaseAction s.1
  update := T.update gain
  announcement := T.announcement
  rank s := T.globalCap-s.2.1
  initial_measurable := measurable_const
  action_measurable := (measurable_of_countable T.phaseAction).comp measurable_fst
  update_measurable := T.measurable_update gain hgain
  announcement_measurable := T.measurable_announcement
  progress s h y := by
    have hn : s.2.1 < T.globalCap := by
      by_contra! hcap
      simp [announcement,hcap] at h
    change T.globalCap-(s.2.1+1) < T.globalCap-s.2.1
    omega

theorem controller_stops_by_cap {Ω : Type*} [MeasurableSpace Ω]
    (gain : A → H → Y → ℝ) (hgain : ∀ a j, Measurable (gain a j))
    (tr : CausalTrace Ω R Y) (ω : Ω) :
    ((T.controller gain hgain).stopped tr).time ω ≤ T.globalCap :=
  (T.controller gain hgain).stopped_time_le_rank tr ω

end FixedPrefixPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
