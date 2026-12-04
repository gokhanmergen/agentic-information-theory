module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlEndpoint
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectationProcess

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "sd" => FiniteController.stopped (p) (tr)

def launchCleanupEntry : LaunchOutcomes Y → ℕ :=
  (T).cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable

def launchCleanupExit : LaunchOutcomes Y → ℕ :=
  (T).cleanupExit (tr) B.deploymentGain B.deploymentGain_measurable

theorem launchCleanupEntry_le_exit (ω : LaunchOutcomes Y) :
    B.launchCleanupEntry start st q L ω ≤ B.launchCleanupExit start st q L ω :=
  (T).cleanupEntry_le_exit (tr) B.deploymentGain B.deploymentGain_measurable ω

theorem launchCleanupExit_le_stop (ω : LaunchOutcomes Y) :
    B.launchCleanupExit start st q L ω ≤ (sd).time ω :=
  (T).cleanupExit_le_stop (tr) B.deploymentGain B.deploymentGain_measurable ω

theorem launchCleanupExit_eq_entry_of_noCore
    (hCore : st.core = []) (hStages : st.stages = 0) (ω : LaunchOutcomes Y) :
    B.launchCleanupExit start st q L ω = B.launchCleanupEntry start st q L ω := by
  apply le_antisymm ?_ (B.launchCleanupEntry_le_exit start st q L ω)
  by_contra! hlt
  let e := B.launchCleanupEntry start st q L ω
  have hPos : e < (sd).time ω := hlt.trans_le (B.launchCleanupExit_le_stop start st q L ω)
  have hMode := (T).observedState_at_cleanupEntry (tr) B.deploymentGain B.deploymentGain_measurable ω hPos
  have hEmpty := (T).controller_noCoreMode B.deploymentGain B.deploymentGain_measurable
    hCore hStages e ((tr).atTime e ω)
  change ((B.launchReplay start st q L e ω).1) = .coreCleanup 0 at hMode
  change FixedPrefixPlan.noCoreMode ((B.launchReplay start st q L e ω).1) at hEmpty
  simpa [hMode,FixedPrefixPlan.noCoreMode] using hEmpty

theorem launchCleanup_action_at_offset (ω : LaunchOutcomes Y) (k : ℕ)
    (hk : k < B.launchCleanupExit start st q L ω-B.launchCleanupEntry start st q L ω) :
    B.launchAction start st q L (B.launchCleanupEntry start st q L ω+k) ω =
      listedSchedule start.val st.core (k%st.core.length) := by
  apply (T).cleanup_action_at_offset (tr) B.deploymentGain B.deploymentGain_measurable seed ω k
  have h := B.launchCleanupEntry_le_exit start st q L ω
  change B.launchCleanupEntry start st q L ω+k < B.launchCleanupExit start st q L ω
  omega

theorem launchCleanup_positive_inside_full_cycles (ω : LaunchOutcomes Y) (k : ℕ)
    (hk : 0 < k) (hCore : st.core ≠ []) (hSupport : ∀ a ∈ st.core, a ∈ B.support)
    (hInside : st.core.length*k <
      B.launchCleanupExit start st q L ω-B.launchCleanupEntry start st q L ω) :
    ∃ a : B.support, a.val ∈ st.core ∧
      0 < B.launchCoordinate start st q L a
        (B.launchCleanupEntry start st q L ω+st.core.length*k) ω := by
  let e := B.launchCleanupEntry start st q L ω
  have hLive : e+st.core.length*k < B.launchCleanupExit start st q L ω := by omega
  have h := (T).core_not_cleared_inside_full_cycles (tr) B.deploymentGain
    B.deploymentGain_measurable ω k hk (List.length_pos_iff.mpr hCore) hLive
  change ¬ ∀ a ∈ st.core,
    (T).coordinate (B.launchReplay start st q L (e+st.core.length*k) ω).2.2.1 a ≤ 0 at h
  push Not at h
  obtain ⟨a,ha,hPos⟩ := h
  refine ⟨⟨a,hSupport a ha⟩,ha,?_⟩
  rw [B.launchCoordinate_eq_controller start st q L]
  exact hPos

end Launch

/-- The global cap cannot be reached on the common good event when
the Phase A positivity and cleanup-entry coordinate bounds hold.
The cleanup interval, rotation and survival checks here are those
of the actual causal controller. -/
theorem eventually_launchPrefix_stops_before_cap_of_cleanup_clock
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) (r : ℕ)
    {ε d u : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hSlack : (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a) :
    ∀ᶠ L : ℝ in atTop, ∀ st : FixedPrefixDeploymentStages A, st.core.length = r →
      (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) → st.core.Nodup →
      (st.core = [] → st.stages = 0) →
      ∀ ω ∈ B.launchGoodEvent start st q L ε,
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let N := (p.stopped (launchTrace (Y := Y))).time ω
      let e := B.launchCleanupEntry start st q L ω
      let f := B.launchCleanupExit start st q L ω
      (∀ k < N, (B.launchProbeActions q L).length ≤ k → k < e ∨ f ≤ k →
        ∀ a : B.support, B.launchAction start st q L k ω = a.val →
          0 < B.launchCoordinate start st q L a k ω) →
      (e < N → ∀ a : B.support, a.val ∈ st.core →
        B.launchCoordinate start st q L a e ω ≤ d*L+2*(ε*L)+u) →
      N < B.launchCap L := by
  filter_upwards [B.eventually_launchPrefix_stops_before_cap start hq hQ r hε hd hu hSlack] with L hL
  intro st hr hCore hNoncore hNodup hZero ω hG p N e f hOutside hEntry
  have hSchedule := B.launchCleanup_action_at_offset start st q L ω
  apply hL st hr hCore hNoncore hNodup ω hG e f (B.launchCleanupEntry_le_exit start st q L ω)
    (B.launchCleanupExit_le_stop start st q L ω)
    (fun h => B.launchCleanupExit_eq_entry_of_noCore start st q L h (hZero h) ω)
    hOutside hEntry hSchedule
  intro k hk hInside
  by_cases hEmpty : st.core = []
  · have heq : f=e := B.launchCleanupExit_eq_entry_of_noCore start st q L hEmpty (hZero hEmpty) ω
    rw [heq,Nat.sub_self] at hInside
    omega
  · exact B.launchCleanup_positive_inside_full_cycles start st q L ω k hk hEmpty hCore hInside

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanupEntry_le_exit,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanupExit_eq_entry_of_noCore,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanup_action_at_offset,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanup_positive_inside_full_cycles,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.eventually_launchPrefix_stops_before_cap_of_cleanup_clock]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
