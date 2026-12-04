module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentRestart
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTarget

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
local notation "cleanupStartClock" => FixedPrefixPlan.cleanupEntry (T) tr gain hGain
local notation "cleanupEndClock" => FixedPrefixPlan.cleanupExit (T) tr gain hGain

/-- When no cyclic cleanup sample is taken, the cleanup clock
is the terminal launch clock. This includes early probe rejection
and direct fallback. -/
theorem launchCoreCleanup_entry_eq_stop_of_duration_eq_zero (ω : LaunchOutcomes Y)
    (hD : (T).cleanupDuration tr gain hGain ω = 0) :
    (cleanupStartClock) ω = (launchStopClock) ω := by
  have hOrder := (T).cleanupEntry_le_exit tr gain hGain ω
  have hLe := (T).cleanupExit_le_stop tr gain hGain ω
  change (cleanupEndClock) ω-(cleanupStartClock) ω = 0 at hD
  have hEq : (cleanupStartClock) ω = (cleanupEndClock) ω := by omega
  have hSpec := (CausalTrace.firstTrigger_spec (cleanupStartClock) (launchStopClock)
    ((T).cleanupEntry_le_stop tr gain hGain)
    (fun n => {w | ¬ ∃ s, ((T).observedState tr gain hGain n w).1 = .coreCleanup s}) ω).2
  change (launchStopClock) ω ≤ (cleanupEndClock) ω ∨ ¬ ∃ s, ((T).observedState tr gain hGain ((cleanupEndClock) ω) ω).1 =
    .coreCleanup s at hSpec
  rw [← hEq] at hSpec
  by_contra hne
  have he : (cleanupStartClock) ω < (launchStopClock) ω := lt_of_le_of_ne (hEq.symm ▸ hLe) hne
  exact (hSpec.resolve_left he.not_ge) ⟨0,(T).observedState_at_cleanupEntry tr gain hGain ω he⟩

set_option maxHeartbeats 450000 in
/-- On rare histories taking no cyclic cleanup sample, the core entry
charge is bounded by the capped terminal-coordinate second moment. -/
theorem exists_launchCoreEntry_rare_noCleanup_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A)
      (q : ℝ≥0∞) (L : ℝ), 1 ≤ L →
      (∀ c ∈ st.core, c ∈ B.support) → ∀ E : Set (LaunchOutcomes Y), MeasurableSet E →
      (∀ ω ∈ E, (B.fixedPrefixLaunch start st q L).cleanupDuration tr gain hGain ω = 0) →
      let plan := B.fixedPrefixLaunch start st q L
      let law := B.launchPrefixLaw start st q L i
      (∫⁻ ω in E, ENNReal.ofReal (plan.cleanupEntryMagnitude tr gain hGain ω) ∂law) ≤
        ENNReal.ofReal ((st.core.toFinset.card:ℝ)*C*L*Real.sqrt (law.real E)) := by
  obtain ⟨C,hC,hRare⟩ := B.exists_launchTerminal_rareSet_bound
  obtain ⟨K,hK,hMom⟩ := B.exists_launchResidual_second_bound
  refine ⟨C,hC,?_⟩
  intro start st q L hL hCore E hE hNo
  dsimp only
  let plan := B.fixedPrefixLaunch start st q L
  let law := B.launchPrefixLaw start st q L i
  let stop₀ := (FiniteController.stopped
    (B.fixedPrefixLaunchController (R := LaunchSeed) start st q L) tr).time
  let s := st.core.toFinset
  let out (c : A) (ω : LaunchOutcomes Y) :=
    |plan.observedCoordinate tr gain hGain c (stop₀ ω) ω|
  have ht (c : A) (hc : c ∈ s) :
      out c = (fun ω => |B.launchTerminalCoordinate start st q L ⟨c,hCore c (List.mem_toFinset.mp hc)⟩ ω|) := by
    funext ω
    exact congrArg abs (B.launchTerminalCoordinate_eq_controller start st q L
      ⟨c,hCore c (List.mem_toFinset.mp hc)⟩ ω).symm
  have hInt (c : A) (hc : c ∈ s) : Integrable (out c) law := by
    rw [ht c hc]
    let a : B.support := ⟨c,hCore c (List.mem_toFinset.mp hc)⟩
    change Integrable (fun ω => |∑ j : B.active, B.inverse a j*B.launchResidual start st q L j.val ω|) law
    exact (integrable_finsetSum _ fun j _ =>
      ((hMom start st q L j.val hL).1.integrable (by norm_num)).const_mul _).abs
  have hSmall (c : A) (hc : c ∈ s) :
      (∫⁻ ω in E, ENNReal.ofReal (out c ω) ∂law) ≤ ENNReal.ofReal (C*L*Real.sqrt (law.real E)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt c hc).integrableOn
      (ae_of_all _ fun _ => abs_nonneg _), ht c hc]
    exact ENNReal.ofReal_le_ofReal (hRare start st q L hL ⟨c,hCore c (List.mem_toFinset.mp hc)⟩ E)
  calc
    _ ≤ ∫⁻ ω in E, ∑ c ∈ s, ENNReal.ofReal (out c ω) ∂law := by
      apply setLIntegral_mono' hE
      intro ω hω
      unfold FixedPrefixPlan.cleanupEntryMagnitude
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
        B.launchCoreCleanup_entry_eq_stop_of_duration_eq_zero start st q L ω (hNo ω hω)]
      exact le_rfl
    _ = ∑ c ∈ s, ∫⁻ ω in E, ENNReal.ofReal (out c ω) ∂law :=
      lintegral_finsetSum' _ fun c hc => (hInt c hc).integrableOn.aemeasurable.ennreal_ofReal
    _ ≤ ∑ _c ∈ s, ENNReal.ofReal (C*L*Real.sqrt (law.real E)) := Finset.sum_le_sum hSmall
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]
      congr 1
      dsimp only [s]
      ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoreCleanup_entry_eq_stop_of_duration_eq_zero,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchCoreEntry_rare_noCleanup_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
