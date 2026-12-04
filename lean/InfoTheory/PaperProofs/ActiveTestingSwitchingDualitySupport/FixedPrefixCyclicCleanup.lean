module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicEntryMoment
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchAcceptance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicAcceptance

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} {B : FixedChernoffBasis M i}
    (D : B.CyclicLaunchSchedule) (L : ℝ)

local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable

def cleanupRoute : Prop :=
  let cfg := D.configs L
  let plan := B.fixedPrefixLaunch D.start cfg D.affinity L
  let departure := plan.phaseAExit tr gain hG
  let entry := plan.cleanupEntry tr gain hG
  let finish := plan.cleanupExit tr gain hG
  let duration := plan.cleanupDuration tr gain hG
  let stopped := (B.fixedPrefixLaunchController (R := LaunchSeed) D.start cfg D.affinity L).stopped tr
  (∀ ω, 0<duration ω → ω ∈ D.livePhaseADeparture L ∧ departure ω=entry ω) ∧
  (∀ ω ∈ D.prefixAccept L, ω ∈ D.livePhaseADeparture L) ∧
  (∀ ω ∈ D.prefixAccept L, ∀ n, (if 0<duration ω then finish ω else departure ω)≤n →
    n<stopped.time ω →
    ∃ b : B.support, b ∉ B.core ∧ B.launchAction D.start cfg D.affinity L n ω=b.val)

set_option maxHeartbeats 1000000 in
/-- A bounded departure norm gives uniform actual cleanup duration and
accepted overshoots after instantiating the physical phase clocks. -/
theorem exists_cyclic_cleanup_budgets_of_route
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a)))
    (hRoute : ∀ᶠ L : ℝ in atTop, D.cleanupRoute L) :
    ∃ U K : ℝ, 0≤U ∧ 0≤K ∧ ∀ᶠ L : ℝ in atTop,
      let cfg := D.configs L
      let μ := B.launchPrefixLaw D.start cfg D.affinity L i
      (∫ ω, (B.launchCleanupDuration D.start cfg D.affinity L ω:ℝ) ∂μ) ≤ U ∧
      ∀ a : B.support, (∫ ω in D.prefixAccept L,
        |B.launchTerminalCoordinate D.start cfg D.affinity L a ω| ∂μ) ≤ K := by
  obtain ⟨V,hV,hVbound⟩ := D.exists_phaseADepartureNorm_uniform
  obtain ⟨Ud,Kd,hUd,hKd,hCleanup⟩ := B.exists_launchCoreTerminal_acceptance_bound D.start hExp
  obtain ⟨N,hN,hNon⟩ := D.exists_cyclic_noncore_overshoot hExp
  let U := Ud*(1+V)
  let K := Kd*(1+V)
  have hU : U≠⊤ := ENNReal.mul_ne_top hUd (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hV⟩)
  have hK : K≠⊤ := ENNReal.mul_ne_top hKd (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hV⟩)
  refine ⟨U.toReal,max N K.toReal,ENNReal.toReal_nonneg,hN.trans (le_max_left _ _),?_⟩
  filter_upwards [hVbound,hRoute,hNon] with L hVbound hRoute hNonBound
  let cfg := D.configs L
  let plan := B.fixedPrefixLaunch D.start cfg D.affinity L
  let departure := plan.phaseAExit tr gain hG
  let entry := plan.cleanupEntry tr gain hG
  let finish := plan.cleanupExit tr gain hG
  let duration := plan.cleanupDuration tr gain hG
  let stopped := FiniteController.stopped (B.fixedPrefixLaunchController (R := LaunchSeed) D.start cfg D.affinity L) tr
  let μ := B.launchPrefixLaw D.start cfg D.affinity L i
  let X := D.phaseADepartureNorm L
  let E := D.prefixAccept L
  have hCore : (cfg).core = D.core := (D.config_data L).1
  have hr : 0<(cfg).core.length := by rw [hCore]; exact D.core_pos
  have hNu : (cfg).core.Nodup := (D.config_geometry L).2.1
  have hExact : ∀ a ∈ (cfg).core, a ∈ B.coreActions := by
    rw [hCore]
    exact fun a ha => (D.core_exact a).mp ha
  have hEm : MeasurableSet E := (stopped).measurable_report (measurableSet_singleton 0)
  have hNorm (ω : LaunchOutcomes Y) (hω : 0<duration ω) (c : A) (hc : c ∈ (cfg).core) :
      (plan).observedCoordinate tr gain hG c (entry ω) ω ≤ X ω := by
    obtain ⟨hDep,he⟩ := hRoute.1 ω hω
    change (plan).observedCoordinate tr gain hG c (entry ω) ω ≤ D.phaseADepartureNorm L ω
    have he' : plan.phaseAExit tr gain hG ω = entry ω := he
    rw [D.phaseADepartureNorm_eq L ω hDep,he']
    change _ ≤ ∑ a ∈ cfg.core.toFinset, |plan.observedCoordinate tr gain hG a (entry ω) ω|
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun a => |plan.observedCoordinate tr gain hG a (entry ω) ω|)
      (fun _ _ => abs_nonneg _) (List.mem_toFinset.mpr hc))
  have hBounds := hCleanup (cfg) D.affinity L hr hNu hExact X (D.measurable_phaseADepartureNorm L)
    (D.phaseADepartureNorm_nonneg L) hNorm departure E hEm ((fun ω _ => (plan).phaseAExit_le_stop tr gain hG ω))
    (fun ω _ hd => (hRoute.1 ω hd).2)
    (fun ω hω => (D.phaseADepartureNorm_eq L ω (hRoute.2.1 ω hω)).ge) hRoute.2.2
  have hUpperU : (∫⁻ ω, (duration ω:ℝ≥0∞) ∂μ) ≤ U :=
    hBounds.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hVbound) bot_le)
  have hUpperK : (∫⁻ ω in E, ∑ c ∈ (cfg).core.toFinset,
      ‖(plan).observedCoordinate tr gain hG c ((stopped).time ω) ω‖ₑ ∂μ) ≤ K :=
    hBounds.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hVbound) bot_le)
  refine ⟨?_,?_⟩
  · have hMeas : Measurable (fun ω => (B.launchCleanupDuration D.start (cfg) D.affinity L ω:ℝ)) :=
      (measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp
        (B.measurable_launchCleanupDuration D.start (cfg) D.affinity L)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _) hMeas.aestronglyMeasurable]
    have he (ω : LaunchOutcomes Y) : B.launchCleanupDuration D.start cfg D.affinity L ω = duration ω := rfl
    simp only [ENNReal.ofReal_natCast,he]
    exact ENNReal.toReal_mono hU hUpperU
  · intro a
    by_cases ha : a∈B.core
    · have hm : a.val∈(cfg).core.toFinset := List.mem_toFinset.mpr (((D.config_geometry L).2.2.2.2.1 a).mpr ha)
      have hC (ω : LaunchOutcomes Y) : B.launchTerminalCoordinate D.start (cfg) D.affinity L a ω =
          (plan).observedCoordinate tr gain hG a.val ((stopped).time ω) ω :=
        B.launchTerminalCoordinate_eq_controller D.start (cfg) D.affinity L a ω
      have hMeas := ((plan).measurable_observedCoordinate_of_clock tr gain hG a.val (stopped).measurable_time)
      have hB : (∫⁻ ω in E, ENNReal.ofReal |(plan).observedCoordinate tr gain hG a.val ((stopped).time ω) ω| ∂μ) ≤ K := by
        refine (lintegral_mono (fun ω => ?_)).trans hUpperK
        rw [← Real.eNorm_eq_ofReal_abs]
        exact Finset.single_le_sum
          (f := fun c => ‖plan.observedCoordinate tr gain hG c (stopped.time ω) ω‖ₑ)
          (fun _ _ => zero_le) hm
      change (∫ ω in E, |B.launchTerminalCoordinate D.start cfg D.affinity L a ω| ∂μ) ≤ _
      simp_rw [hC]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
        (continuous_abs.measurable.comp hMeas).aestronglyMeasurable]
      exact (ENNReal.toReal_mono hK hB).trans (le_max_right _ _)
    · exact (hNonBound a ha).trans (le_max_left _ _)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule
