module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlClock

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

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
local notation "sd" => FiniteController.stopped (p) (tr)
local notation "s" => B.launchReplay start st q L
local notation "eTime" => B.launchCleanupEntry start st q L
local notation "fTime" => B.launchCleanupExit start st q L

/-- Exit from a genuinely entered cyclic cleanup occurs at a cleared
core and initializes the non-core list unless the global cap interrupts
the cleanup at its stopping time. -/
theorem launchCleanupExit_cleared_and_nextNoncore (ω : LaunchOutcomes Y)
    (hEntry : (eTime) ω < (sd).time ω)
    (hUncapped : (fTime) ω < (sd).time ω ∨ (sd).time ω < B.launchCap L) :
    let v := (s) ((fTime) ω) ω
    (T).coreCleared v.2.2.1 ∧ v.1 = (T).nextNoncore st.noncore v.2.2.1 := by
  classical
  let e := (eTime) ω
  let f := (fTime) ω
  have hExitLe := B.launchCleanupExit_le_stop start st q L ω
  have hExitMode : ¬∃ k, ((s) f ω).1 = .coreCleanup k := by
    by_cases hStrict : f < (sd).time ω
    · have hf := (CausalTrace.firstTrigger_spec
        ((T).cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable)
        ((sd).time) ((T).cleanupEntry_le_stop (tr) B.deploymentGain B.deploymentGain_measurable)
        (fun n => {ω | ¬ ∃ j,
          ((T).observedState (tr) B.deploymentGain B.deploymentGain_measurable n ω).1 = .coreCleanup j})
        ω).2
      exact hf.resolve_left hStrict.not_ge
    · have hf : f = (sd).time ω := le_antisymm hExitLe (Nat.le_of_not_gt hStrict)
      have hNoCap := hUncapped.resolve_left hStrict
      rintro ⟨k,hk⟩
      have hAnn := (p).announcement_at_stop (tr) ω
      change (T).announcement ((s) ((sd).time ω) ω) = (sd).report ω+1 at hAnn
      rw [← hf] at hAnn
      have ht : (((s) f ω).2.1) = f :=
        (T).controller_replay_count B.deploymentGain B.deploymentGain_measurable f ((tr).atTime f ω)
      have hc : ¬ (T).globalCap ≤ (((s) f ω).2.1) := by
        rw [ht,hf]
        exact hNoCap.not_ge
      simp [FixedPrefixPlan.announcement,hc,hk] at hAnn
  have hEF : e ≤ f := B.launchCleanupEntry_le_exit start st q L ω
  have hEF' : e < f := by
    by_contra! hf
    have heq : e = f := le_antisymm hEF hf
    have hMode : ((s) e ω).1 = .coreCleanup 0 :=
      (T).observedState_at_cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable ω hEntry
    rw [heq] at hMode
    exact hExitMode ⟨0,hMode⟩
  let k := f-e-1
  have heq : e+k+1=f := by omega
  have hj : e+k < f := by omega
  have hBefore : ((s) (e+k) ω).1 = .coreCleanup k :=
    (T).observedState_inside_cleanup (tr) B.deploymentGain B.deploymentGain_measurable ω k hj
  have hStep := B.launchMode_succ start st q L (e+k) ω
  rw [heq,hBefore] at hStep
  change (T).coreCleared (((s) f ω).2.2.1) ∧
    ((s) f ω).1 = (T).nextNoncore st.noncore (((s) f ω).2.2.1)
  by_cases hClear : (k+1)%(T).core.length = 0 ∧ (T).coreCleared (((s) f ω).2.2.1)
  · refine ⟨hClear.2,?_⟩
    change ((s) f ω).1 = (T).nextNoncore (T).noncore (((s) f ω).2.2.1)
    simpa only [FixedPrefixPlan.advanceMode,if_pos hClear] using hStep
  · have hMode : ((s) f ω).1 = .coreCleanup (k+1) := by
      simpa only [FixedPrefixPlan.advanceMode,if_neg hClear] using hStep
    exact (hExitMode ⟨_,hMode⟩).elim

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanupExit_cleared_and_nextNoncore
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
