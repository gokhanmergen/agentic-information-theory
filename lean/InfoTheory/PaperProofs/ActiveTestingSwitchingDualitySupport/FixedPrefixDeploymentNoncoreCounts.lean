module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreVisits
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentEntry

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

universe u

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

private theorem afterProbe_ne_probe (score : FixedPrefixScore H) (n : ℕ) :
    T.afterProbe score ≠ .probe n := by
  classical
  have h : T.nextNoncore T.noncore score ≠ .probe n := by
    rcases T.nextNoncore_within T.noncore score with ⟨_,_,hm,_⟩ | ⟨_,hm⟩ <;> simp [hm]
  unfold afterProbe enterCleanup
  split
  · split
    · split
      · exact h
      · simp
    · split <;> simp
  · simp

/-- A probe mode carries the actual replay time as its sample index and
cannot persist beyond the configured probe schedule. -/
theorem controller_probe_index {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace A] [Countable A]
    (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j)) :
    ∀ n (x : CausalHistory R Y n) k, ((T.controller gain hg).replay n x).1 = .probe k →
      k = n ∧ n < T.probeActions.length := by
  classical
  intro n
  induction n with
  | zero =>
    intro x k h
    change T.initialMode = .probe k at h
    unfold initialMode at h
    split at h
    · exact ((T.afterProbe_ne_probe _ _) h).elim
    · rename_i he
      have hLen : 0 < T.probeActions.length := by
        cases hx : T.probeActions with
        | nil => simp [hx] at he
        | cons => simp
      exact ⟨(FixedPrefixMode.probe.inj h).symm,hLen⟩
  | succ n ih =>
    intro x k h
    let old := (T.controller gain hg).replay n x.1
    let score := T.stepScore gain (old,x.2)
    change T.advanceMode old.1 old.2.2.2 score = .probe k at h
    have hn : ∃ j, old.1 = .probe j := by
      have hEntry : T.enterCleanup score ≠ .probe k := by
        unfold enterCleanup
        split
        · rcases T.nextNoncore_within T.noncore score with ⟨_,_,hm,_⟩ | ⟨_,hm⟩ <;> simp [hm]
        · simp
      have hAbort (l : ℕ) : T.stageAbort l score ≠ .probe k := by
        unfold stageAbort
        split
        · simp
        · exact hEntry
      cases ho : old.1 with
      | probe j => exact ⟨j,rfl⟩
      | stage l j d =>
        simp only [ho,advanceMode] at h
        split at h
        · exact (hAbort l h).elim
        · split at h
          · split at h
            · contradiction
            · split at h
              · contradiction
              · exact (hEntry h).elim
          · split at h
            · exact (hAbort l h).elim
            · contradiction
      | coreCleanup j =>
        simp only [ho,advanceMode] at h
        split at h
        · rcases T.nextNoncore_within T.noncore score with ⟨_,_,hm,_⟩ | ⟨_,hm⟩ <;> simp [hm] at h
        · contradiction
      | noncoreCleanup as =>
        have he := T.advanceMode_noncoreWithin old.2.2.2 score
          (Or.inl ⟨as,[],ho,rfl⟩ : noncoreWithin as old.1)
        rw [h] at he
        rcases he with ⟨_,_,hf,_⟩ | ⟨_,hf⟩ <;> contradiction
      | done b => simp [ho,advanceMode] at h
    obtain ⟨j,hj⟩ := hn
    have hIndex := (ih x.1 j hj).1
    rw [hj,hIndex] at h
    simp only [advanceMode] at h
    split at h
    · rename_i hLen
      exact ⟨(FixedPrefixMode.probe.inj h).symm,hLen⟩
    · exact ((T.afterProbe_ne_probe _ _) h).elim

def noCoreMode : FixedPrefixMode A → Prop
  | .stage _ _ _ => False
  | .coreCleanup _ => False
  | _ => True

private theorem noCoreMode_of_noncoreWithin {xs : List A} {m : FixedPrefixMode A}
    (h : noncoreWithin xs m) : noCoreMode m := by
  rcases h with ⟨_,_,rfl,_⟩ | ⟨_,rfl⟩ <;> trivial

private theorem afterProbe_noCoreMode (score : FixedPrefixScore H)
    (hEmpty : T.core = []) (hStages : T.stages = 0) :
    noCoreMode (T.afterProbe score) := by
  classical
  have hc : T.coreCleared score := by simp [coreCleared,hEmpty]
  by_cases hp : T.probePasses score
  · simpa only [afterProbe,hp,if_true,hStages,enterCleanup,hc] using
      noCoreMode_of_noncoreWithin (T.nextNoncore_within T.noncore score)
  · simp [afterProbe,hp,noCoreMode]

/-- With an empty core and no rotation stages, a replay never executes
a core mode, including after a cap hit. -/
theorem controller_noCoreMode {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace A] [Countable A]
    (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))
    (hEmpty : T.core = []) (hStages : T.stages = 0) :
    ∀ n (x : CausalHistory R Y n), noCoreMode ((T.controller gain hg).replay n x).1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    change noCoreMode T.initialMode
    unfold initialMode
    split
    · exact T.afterProbe_noCoreMode _ hEmpty hStages
    · trivial
  | succ n ih =>
    intro x
    let old := (T.controller gain hg).replay n x.1
    let score := T.stepScore gain (old,x.2)
    have h := ih x.1
    change noCoreMode old.1 at h
    change noCoreMode (T.advanceMode old.1 old.2.2.2 score)
    cases he : old.1 with
    | probe k =>
      simp only [he,advanceMode]
      split
      · trivial
      · exact T.afterProbe_noCoreMode _ hEmpty hStages
    | stage k j l => simp [he,noCoreMode] at h
    | coreCleanup k => simp [he,noCoreMode] at h
    | noncoreCleanup as =>
      exact noCoreMode_of_noncoreWithin (T.advanceMode_noncoreWithin _ _
        (Or.inl ⟨as,[],rfl,rfl⟩ : noncoreWithin as (.noncoreCleanup as)))
    | done b => simp [he,advanceMode,noCoreMode]

end FixedPrefixPlan

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "d" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L

private theorem listedSchedule_mod_mem (a : A) (as : List A) (n : ℕ) (h : as ≠ []) :
    listedSchedule a as (n%as.length) ∈ as := by
  have hn : n%as.length < as.length := Nat.mod_lt _ (List.length_pos_iff.mpr h)
  simpa [listedSchedule,List.getElem?_eq_getElem hn] using List.getElem_mem hn

/-- On an accepting trajectory with no non-core visit to an action
outside the core, that action was sampled at most during the probe. -/
theorem launchNoncore_unvisited_pullCount_bound (a : B.support) (ω : LaunchOutcomes Y)
    (ha : a.val ∉ st.core) (hZero : st.core = [] → st.stages = 0) (hAccept : (d).report ω = 0)
    (hVisit : ω ∉ B.launchNoncoreEntered start st q L a) (n : ℕ) (hn : n ≤ (d).time ω) :
    B.launchPullCount start st q L a.val n ω ≤ (B.launchProbeActions q L).length := by
  classical
  have hCap := (B.launchAccept_mode start st q L ω hAccept).1
  let probe := (B.launchProbeActions q L).length
  have hNoAction (k : ℕ) (hk : probe ≤ k) (ht : k < (d).time ω) :
      B.launchAction start st q L k ω ≠ a.val := by
    have hAnn := (p).announcement_before_stop (tr) ω k ht
    change (T).announcement ((s) k ω) = 0 at hAnn
    have hAction : B.launchAction start st q L k ω = (T).phaseAction (((s) k ω).1) := rfl
    have hCore (h : st.core = []) : FixedPrefixPlan.noCoreMode (((s) k ω).1) :=
      (T).controller_noCoreMode B.deploymentGain B.deploymentGain_measurable h (hZero h) k ((tr).atTime k ω)
    cases hm : ((s) k ω).1 with
    | probe j =>
      have hidx := (T).controller_probe_index B.deploymentGain B.deploymentGain_measurable k
        ((tr).atTime k ω) j hm
      exact (not_lt_of_ge hk hidx.2).elim
    | stage i j t =>
      by_cases he : st.core = []
      · exact (show False from by simpa [hm,FixedPrefixPlan.noCoreMode] using hCore he).elim
      · rw [hAction,hm]
        have h : (T).stageAction i j ∈ st.core :=
          listedSchedule_mod_mem _ _ _ he
        exact fun heq => ha (heq ▸ h)
    | coreCleanup j =>
      by_cases he : st.core = []
      · exact (show False from by simpa [hm,FixedPrefixPlan.noCoreMode] using hCore he).elim
      · rw [hAction,hm]
        have h : listedSchedule start.val st.core (j%st.core.length) ∈ st.core :=
          listedSchedule_mod_mem _ _ _ he
        exact fun heq => ha (heq ▸ h)
    | noncoreCleanup pending =>
      have hInv := (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable k
        ((tr).atTime k ω)
      change (T).noncoreInvariant st.noncore ((s) k ω).1 ((s) k ω).2.2.1 at hInv
      obtain ⟨b,bs,_,rfl,_,_⟩ := hInv pending hm
      rw [hAction,hm]
      change b ≠ a.val
      intro he
      apply hVisit
      exact ⟨k,ht.trans hCap,bs,by rwa [he] at hm⟩
    | done b =>
      by_cases hc : (T).globalCap ≤ ((s) k ω).2.1 <;>
        cases b <;> simp [FixedPrefixPlan.announcement,hc,hm] at hAnn
  induction n with
  | zero => simp [launchPullCount,fixedPullCount]
  | succ n ih =>
    by_cases hb : n < probe
    · exact (B.launchPullCount_le start st q L a.val (n+1) ω).trans (Nat.succ_le_of_lt hb)
    · rw [B.launchPullCount_succ start st q L,if_neg (hNoAction n (Nat.le_of_not_gt hb)
        (Nat.lt_of_succ_le hn)),Nat.add_zero]
      exact ih ((Nat.le_succ _).trans hn)

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_probe_index,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_noCoreMode,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncore_unvisited_pullCount_bound]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
