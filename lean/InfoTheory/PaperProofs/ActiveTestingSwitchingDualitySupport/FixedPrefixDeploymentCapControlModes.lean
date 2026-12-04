module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlClock

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace FixedPrefixPlan

variable {H A : Type*} [DecidableEq A] (T : FixedPrefixPlan H A)

private theorem nextNoncore_not_coreCleanup (xs : List A) (score : FixedPrefixScore H) (k : ℕ) :
    T.nextNoncore xs score ≠ .coreCleanup k := by
  rcases T.nextNoncore_within xs score with ⟨_,_,he,_⟩ | ⟨_,he⟩ <;> simp [he]

private theorem enterCleanup_core_index (score : FixedPrefixScore H) (k : ℕ)
    (h : T.enterCleanup score = .coreCleanup k) : k=0 := by
  classical
  unfold enterCleanup at h
  split at h
  · exact (T.nextNoncore_not_coreCleanup _ _ _ h).elim
  · exact (FixedPrefixMode.coreCleanup.inj h).symm

private theorem afterProbe_core_index (score : FixedPrefixScore H) (k : ℕ)
    (h : T.afterProbe score = .coreCleanup k) : k=0 := by
  classical
  unfold afterProbe at h
  split at h
  · split at h
    · exact T.enterCleanup_core_index _ _ h
    · split at h <;> contradiction
  · contradiction

theorem initialMode_core_index (k : ℕ) (h : T.initialMode = .coreCleanup k) : k=0 := by
  classical
  unfold initialMode at h
  split at h
  · exact T.afterProbe_core_index _ _ h
  · contradiction

private theorem stageAbort_core_index (k m : ℕ) (score : FixedPrefixScore H)
    (h : T.stageAbort k score = .coreCleanup m) : m=0 := by
  classical
  unfold stageAbort at h
  split at h
  · contradiction
  · exact T.enterCleanup_core_index _ _ h

/-- Entrance to the core cleanup starts its counter at zero. -/
theorem advanceMode_core_entry_index (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) (k : ℕ)
    (hOld : ∀ n, old ≠ .coreCleanup n)
    (h : T.advanceMode old entry score = .coreCleanup k) : k=0 := by
  classical
  cases old with
  | probe n =>
    simp only [advanceMode] at h
    split at h
    · contradiction
    · exact T.afterProbe_core_index _ _ h
  | stage m j n =>
    simp only [advanceMode] at h
    split at h
    · exact T.stageAbort_core_index _ _ _ h
    · split at h
      · split at h
        · contradiction
        · split at h
          · contradiction
          · exact T.enterCleanup_core_index _ _ h
      · split at h
        · exact T.stageAbort_core_index _ _ _ h
        · contradiction
  | coreCleanup m => exact (hOld m rfl).elim
  | noncoreCleanup as =>
    have he := T.advanceMode_noncoreWithin entry score
      (Or.inl ⟨as,[],rfl,rfl⟩ : noncoreWithin as (.noncoreCleanup as))
    rw [h] at he
    rcases he with ⟨_,_,hf,_⟩ | ⟨_,hf⟩ <;> contradiction
  | done b => contradiction

end FixedPrefixPlan

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "sd" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L
local notation "entry" => B.launchCleanupEntry start st q L
local notation "exit" => B.launchCleanupExit start st q L

private theorem launchCore_has_entry_before (ω : LaunchOutcomes Y) (t : ℕ) :
    ∀ k, ((s) t ω).1 = .coreCleanup k →
      ∃ n ≤ t, ((s) n ω).1 = .coreCleanup 0 := by
  classical
  induction t with
  | zero =>
    intro k hk
    have h0 : (T).initialMode = .coreCleanup k := hk
    obtain rfl := (T).initialMode_core_index k h0
    exact ⟨0,le_rfl,hk⟩
  | succ t ih =>
    intro k hk
    by_cases h : ∃ j, ((s) t ω).1 = .coreCleanup j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨n,hn,he⟩ := ih j hj
      exact ⟨n,hn.trans (Nat.le_succ _),he⟩
    · have hNot (j : ℕ) : ((s) t ω).1 ≠ .coreCleanup j := fun hj => h ⟨j,hj⟩
      rw [B.launchMode_succ start st q L] at hk
      have h0 := (T).advanceMode_core_entry_index _ _ _ _ hNot hk
      exact ⟨t+1,le_rfl,h0 ▸ ((B.launchMode_succ start st q L t ω).trans hk)⟩

theorem launchMode_noncoreWithin_after (ω : LaunchOutcomes Y) (xs : List A) (n t : ℕ)
    (ht : n ≤ t) (hMode : FixedPrefixPlan.noncoreWithin xs (((s) n ω).1)) :
    FixedPrefixPlan.noncoreWithin xs (((s) t ω).1) := by
  induction t, ht using Nat.le_induction with
  | base => exact hMode
  | succ t _ ih =>
    rw [B.launchMode_succ start st q L]
    exact (T).advanceMode_noncoreWithin _ _ ih

/-- After entry into a non-core suffix, every subsequent observed
pre-stop action belongs to the configured non-core list. -/
theorem launchAction_mem_noncore_after (ω : LaunchOutcomes Y) {n k : ℕ}
    (hnk : n ≤ k) (hk : k < (sd).time ω)
    (hEntry : FixedPrefixPlan.noncoreWithin st.noncore (((s) n ω).1)) :
    B.launchAction start st q L k ω ∈ st.noncore := by
  have hMode := B.launchMode_noncoreWithin_after start st q L ω st.noncore n k hnk hEntry
  rcases hMode with ⟨pending,front,hPending,hSuffix⟩ | ⟨b,hDone⟩
  · have hInv := (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable k
      ((tr).atTime k ω)
    change (T).noncoreInvariant st.noncore (((s) k ω).1) (((s) k ω).2.2.1) at hInv
    obtain ⟨a,as,_,rfl,_,_⟩ := hInv pending hPending
    change (T).phaseAction (((s) k ω).1) ∈ st.noncore
    rw [hPending,hSuffix]
    exact List.mem_append_right front List.mem_cons_self
  · have hAnn := (p).announcement_before_stop (tr) ω k hk
    change (T).announcement ((s) k ω) = 0 at hAnn
    by_cases hCap : (T).globalCap ≤ ((s) k ω).2.1 <;>
      cases b <;> simp [FixedPrefixPlan.announcement,hCap,hDone] at hAnn

/-- All actual core-cleanup observations belong to the one cleanup
interval defined by the causal entry and exit clocks. -/
theorem launchCore_inside_actual_interval (ω : LaunchOutcomes Y) {t : ℕ}
    (ht : t < (sd).time ω) (k : ℕ) (hk : ((s) t ω).1 = .coreCleanup k) :
    (entry) ω ≤ t ∧ t < (exit) ω := by
  classical
  obtain ⟨n,hn,hMode⟩ := B.launchCore_has_entry_before start st q L ω t k hk
  have hEntry : (entry) ω ≤ n := by
    unfold launchCleanupEntry FixedPrefixPlan.cleanupEntry CausalTrace.firstTrigger
    apply Nat.find_min'
    exact ⟨Nat.zero_le _,Or.inr hMode⟩
  refine ⟨hEntry.trans hn,?_⟩
  by_contra! hExit
  let e := (entry) ω
  let f := (exit) ω
  have hF : f < (sd).time ω := hExit.trans_lt ht
  have hExitMode : ¬∃ j, ((s) f ω).1 = .coreCleanup j := by
    have hf := (CausalTrace.firstTrigger_spec
      ((T).cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable)
      ((sd).time) ((T).cleanupEntry_le_stop (tr) B.deploymentGain B.deploymentGain_measurable)
      (fun n => {ω | ¬ ∃ j,
        ((T).observedState (tr) B.deploymentGain B.deploymentGain_measurable n ω).1 = .coreCleanup j})
      ω).2
    exact hf.resolve_left hF.not_ge
  have hEF : e ≤ f := B.launchCleanupEntry_le_exit start st q L ω
  have hEF' : e < f := by
    by_contra! hn
    have heq : e = f := le_antisymm hEF hn
    have hE : e < (sd).time ω := heq ▸ hF
    have hc := (T).observedState_at_cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable ω hE
    have hc' : ((s) e ω).1 = .coreCleanup 0 := hc
    rw [heq] at hc'
    exact hExitMode ⟨0,hc'⟩
  let j := f-e-1
  have heq : e+j+1 = f := by omega
  have hj : e+j < f := by omega
  have hPrev : ((s) (e+j) ω).1 = .coreCleanup j :=
    (T).observedState_inside_cleanup (tr) B.deploymentGain B.deploymentGain_measurable ω j hj
  have hN := B.launchMode_succ start st q L (e+j) ω
  rw [hPrev,heq] at hN
  have hAtExit : FixedPrefixPlan.noncoreWithin st.noncore (((s) f ω).1) := by
    rw [hN]
    simp only [FixedPrefixPlan.advanceMode]
    split
    · exact (T).nextNoncore_within _ _
    · rename_i hf
      have eMode : ((s) f ω).1 = .coreCleanup (j+1) := by
        simpa only [FixedPrefixPlan.advanceMode,if_neg hf] using hN
      exact (hExitMode ⟨_,eMode⟩).elim
  have hAtT := B.launchMode_noncoreWithin_after start st q L ω st.noncore f t hExit hAtExit
  rw [hk] at hAtT
  rcases hAtT with ⟨_,_,hf,_⟩ | ⟨_,hf⟩ <;> contradiction

/-- On histories past the probe and outside the actual cyclic cleanup,
the non-core controller's positivity check leaves only the Phase A
stage positivity to be supplied. -/
theorem launchOutside_own_positive_of_stage
    (ω : LaunchOutcomes Y)
    (hStage : ∀ k < (sd).time ω, ∀ l j n,
      ((s) k ω).1 = .stage l j n →
      ∀ a : B.support, B.launchAction start st q L k ω = a.val →
        0 < B.launchCoordinate start st q L a k ω) :
    ∀ k < (sd).time ω, (B.launchProbeActions q L).length ≤ k →
      k < (entry) ω ∨ (exit) ω ≤ k →
      ∀ a : B.support, B.launchAction start st q L k ω = a.val →
        0 < B.launchCoordinate start st q L a k ω := by
  intro k hk hProbe hOutside a hAction
  cases hMode : ((s) k ω).1 with
  | probe j =>
    have hh := (T).controller_probe_index B.deploymentGain B.deploymentGain_measurable k
      ((tr).atTime k ω) j hMode
    exact (not_lt_of_ge hProbe hh.2).elim
  | stage l j n => exact hStage k hk l j n hMode a hAction
  | coreCleanup n =>
    have h := B.launchCore_inside_actual_interval start st q L ω hk n hMode
    omega
  | noncoreCleanup as =>
    have h := (T).controller_noncoreInvariant B.deploymentGain B.deploymentGain_measurable k ((tr).atTime k ω)
    change (T).noncoreInvariant st.noncore (((s) k ω).1) (((s) k ω).2.2.1) at h
    obtain ⟨b,bs,_,rfl,_,hPos⟩ := h _ hMode
    have hOwn : (T).phaseAction (((s) k ω).1) = a.val := hAction
    rw [hMode] at hOwn
    change b = a.val at hOwn
    rw [B.launchCoordinate_eq_controller start st q L,← hOwn]
    exact hPos
  | done accepted =>
    have h := (p).announcement_before_stop (tr) ω k hk
    change (T).announcement ((s) k ω) = 0 at h
    by_cases hc : (T).globalCap ≤ ((s) k ω).2.1 <;>
      cases accepted <;> simp [FixedPrefixPlan.announcement,hc,hMode] at h

end Launch

/-- The global-cap contradiction on the actual launch reduces to the
Phase A live-action positivity and the upper coordinate bound at core
cleanup entry. All other sample counts and cleanup clocks are derived. -/
theorem eventually_launchPrefix_stops_before_cap_of_stage
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) (r : ℕ)
    {ε d u : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hSlack : (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ st : FixedPrefixDeploymentStages A, st.core.length = r →
      (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) → st.core.Nodup →
      (st.core = [] → st.stages = 0) →
      ∀ ω ∈ B.launchGoodEvent start st q L ε,
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let N := (p.stopped (launchTrace (Y := Y))).time ω
      let e := B.launchCleanupEntry start st q L ω
      (∀ k < N, ∀ l j n,
        (B.launchReplay start st q L k ω).1 = .stage l j n →
        ∀ a : B.support, B.launchAction start st q L k ω = a.val →
          0 < B.launchCoordinate start st q L a k ω) →
      (e < N → ∀ a : B.support, a.val ∈ st.core →
        B.launchCoordinate start st q L a e ω ≤ d*L+2*(ε*L)+u) →
      N < B.launchCap L := by
  filter_upwards [B.eventually_launchPrefix_stops_before_cap_of_cleanup_clock start hq hQ r hε hd hu hSlack] with L hL
  intro st hr hCore hNoncore hNodup hZero ω hG p N e hStage hEntry
  exact hL st hr hCore hNoncore hNodup hZero ω hG
    (B.launchOutside_own_positive_of_stage start st q L ω hStage) hEntry


end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.initialMode_core_index,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.advanceMode_core_entry_index,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchMode_noncoreWithin_after,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAction_mem_noncore_after,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCore_inside_actual_interval,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchOutside_own_positive_of_stage,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.eventually_launchPrefix_stops_before_cap_of_stage]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
