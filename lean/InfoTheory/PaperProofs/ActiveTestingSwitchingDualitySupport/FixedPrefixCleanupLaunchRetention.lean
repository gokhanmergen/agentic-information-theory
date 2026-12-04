module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreEntry

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
    (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "tr" => launchTrace (Y := Y)
local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "launchStopClock" => StoppedPolicy.time (FiniteController.stopped (p) tr)
local notation "gain" => B.deploymentGain
local notation "hGain" => B.deploymentGain_measurable
local notation "ν" => B.launchPrefixLaw start st q L i
local notation "cleanupEndClock" => FixedPrefixPlan.cleanupExit (T) tr gain hGain

/-- All core coordinates remain unchanged on the actual launch law
through any interval of pulls belonging to the peeled support. -/
theorem launchCoreCoordinate_ae_retained_interval :
    ∀ᵐ ω ∂ν, ∀ (c : B.support) (hc : c ∈ B.core) (n m : ℕ), n ≤ m →
      (∀ k, n ≤ k → k < m → ∃ a : B.support, a ∉ B.core ∧
        B.launchAction start st q L k ω = a.val) →
      (T).observedCoordinate tr gain hGain c.val m ω =
        (T).observedCoordinate tr gain hGain c.val n ω := by
  filter_upwards [B.launchCoordinate_ae_preserved_block start st q L] with ω hPres c hc n m hnm hAction
  have h := hPres c n m hnm (by
    intro k hkn hkm
    obtain ⟨a,ha,he⟩ := hAction k hkn hkm
    refine ⟨a,fun h => ha (h ▸ hc), ?_,he⟩
    exact no_edge_from_peeled_to_core B.transverseEdge (Finset.mem_univ a) ha hc)
  rw [B.launchCoordinate_eq_controller start st q L c m ω,
    B.launchCoordinate_eq_controller start st q L c n ω] at h
  exact h

/-- On any event where the actual post-cleanup route is confined to the
peeled support, the expected terminal core magnitude on that event is
bounded by the mean core magnitude at the cleanup exit. -/
theorem launchCoreTerminalMagnitude_lintegral_le_cleanupExit {E : Set (LaunchOutcomes Y)}
    (hE : MeasurableSet E)
    (hCore : ∀ c ∈ st.core, c ∈ B.coreActions)
    (hNoncore : ∀ a ∈ st.noncore, ∃ b : B.support, b ∉ B.core ∧ b.val = a)
    (hRoute : ∀ ω ∈ E, ∀ k, (cleanupEndClock) ω ≤ k → k < (launchStopClock) ω →
      B.launchAction start st q L k ω ∈ st.noncore) :
    (∫⁻ ω in E, ∑ c ∈ st.core.toFinset, ‖(T).observedCoordinate tr gain hGain c ((launchStopClock) ω) ω‖ₑ ∂ν)
      ≤ ∫⁻ ω, ∑ c ∈ st.core.toFinset, ‖(T).observedCoordinate tr gain hGain c ((cleanupEndClock) ω) ω‖ₑ ∂ν := by
  have hRet := B.launchCoreCoordinate_ae_retained_interval start st q L
  have hSum : ∀ᵐ ω ∂ν, ω ∈ E →
      (∑ c ∈ st.core.toFinset, ‖(T).observedCoordinate tr gain hGain c ((launchStopClock) ω) ω‖ₑ) =
        ∑ c ∈ st.core.toFinset, ‖(T).observedCoordinate tr gain hGain c ((cleanupEndClock) ω) ω‖ₑ := by
    filter_upwards [hRet] with ω hω hw
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨hSup,hc'⟩ := (B.mem_coreActions_iff c).mp (hCore c (List.mem_toFinset.mp hc))
    have h := hω (⟨c,hSup⟩ : B.support) hc' ((cleanupEndClock) ω) ((launchStopClock) ω)
      ((T).cleanupExit_le_stop tr gain hGain ω) (by
        intro k hk he
        obtain ⟨b,hb,hbe⟩ := hNoncore _ (hRoute ω hw k hk he)
        exact ⟨b,hb,hbe.symm⟩)
    exact congrArg (fun x : ℝ => ‖x‖ₑ) h
  rw [← ae_restrict_iff' hE] at hSum
  exact (lintegral_congr_ae hSum).trans_le (setLIntegral_le_lintegral E _)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoreCoordinate_ae_retained_interval,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoreTerminalMagnitude_lintegral_le_cleanupExit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
