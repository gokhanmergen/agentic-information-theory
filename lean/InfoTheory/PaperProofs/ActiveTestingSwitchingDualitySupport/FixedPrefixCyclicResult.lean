module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicUpper
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicCleanup
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchPhaseBridge
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCyclicPrice

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y] [Nontrivial H] [Nonempty A]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

namespace CyclicLaunchSchedule

variable {B} (D : B.CyclicLaunchSchedule)

theorem actual_cleanup_route :
    ∀ᶠ L : ℝ in atTop, let st := D.configs L
      let T := B.fixedPrefixLaunch D.start st D.affinity L
      let tr := launchTrace (Y := Y)
      let g := B.deploymentGain
      let hg := B.deploymentGain_measurable
      let σ := T.phaseAExit tr g hg
      let e := T.cleanupEntry tr g hg
      let f := T.cleanupExit tr g hg
      let d := T.cleanupDuration tr g hg
      let stop := (B.fixedPrefixLaunchController (R := LaunchSeed) D.start st D.affinity L).stopped tr
      (∀ ω, 0<d ω → ω ∈ D.livePhaseADeparture L ∧ σ ω=e ω) ∧
      (∀ ω ∈ D.prefixAccept L, ω ∈ D.livePhaseADeparture L) ∧
      (∀ ω ∈ D.prefixAccept L, ∀ n, (if 0<d ω then f ω else σ ω)≤n → n<stop.time ω →
        ∃ b : B.support, b ∉ B.core ∧ B.launchAction D.start st D.affinity L n ω=b.val) := by
  filter_upwards [D.scale_data] with L hs
  dsimp only at hs ⊢
  let st := D.configs L
  let T := B.fixedPrefixLaunch D.start st D.affinity L
  let tr := launchTrace (Y := Y)
  have hn : 0 < st.stages := by have h := hs.1; change 2≤st.stages at h; omega
  have hCore : 0<st.core.length := by rw [(D.config_data L).1]; exact D.core_pos
  have hAccept (ω : LaunchOutcomes Y) (h : ω ∈ D.prefixAccept L) : ω ∈ D.livePhaseADeparture L :=
    B.launch_accept_reaches_phaseA D.start st D.affinity L ω hn h
  refine ⟨?_,hAccept,?_⟩
  · intro ω hd
    have h := B.launch_cleanup_live_reaches_phaseA D.start st D.affinity L ω hn hCore hd
    exact ⟨h,T.phaseAExit_eq_cleanupEntry_of_cleanup_live tr B.deploymentGain B.deploymentGain_measurable
      ω hCore h.1 h.2 hd⟩
  · intro ω hω n hn hLive
    obtain ⟨hReach,hCap⟩ := hAccept ω hω
    refine B.launchPeeled_route_after_phaseA_cleanup D.start st D.affinity L ω n hReach hCap ?_ hn hLive
    intro a ha
    rw [(D.config_data L).2.1] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,(D.order_exact b).mp hb,rfl⟩

end CyclicLaunchSchedule

/-- The constructed scale-one cyclic family attains the manuscript's
Hamiltonian upper coefficient, with simultaneous rival rates. -/
theorem exists_fixedCyclic_scaleOne_family (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (hCore : B.coreActions.Nonempty)
    (hCard : 0 < Fintype.card B.coreActions)
    (hExp : ∀ a (j : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a))) :
    ∃ (X : ℝ → M.fixedPriceModel.OperationalTest) (C : ℝ),
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
        (X L).integrableCost a₀ 1 ∧
        (X L).fixedCost a₀ i ≤ L/B.rate+B.fixedCyclicUpperCoefficient hCard*Real.log (Real.log L)+C) ∧
      (∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
        (𝓝 (1/M.fixedFallbackRate j.val))) := by
  classical
  let B' := B.fixedPriceBasis
  have hCore' : B'.coreActions.Nonempty := hCore
  have hExp' : ∀ a (j : Rival i),
      0 ∈ interior (integrableExpSet (B'.deploymentGain a j) (M.fixedPriceModel.law i a)) := hExp
  have hSupport : B'.support.Nonempty := Finset.card_pos.mp (by have h := B'.size; omega)
  let start : B'.support := ⟨hSupport.choose,hSupport.choose_spec⟩
  obtain ⟨D⟩ := B'.exists_cyclicLaunchSchedule start hCore' hExp'
  obtain ⟨U,K,hU,hK,hCleanup⟩ := D.exists_cyclic_cleanup_budgets_of_route hExp' D.actual_cleanup_route
  obtain ⟨X,C,_,hReliab,hRival,hBound⟩ :=
    B'.exists_cyclic_operational_upper_of_cleanup D a₀ label hLabel rfl hExp' U K hK hCleanup
  refine ⟨X,C,?_,hRival⟩
  filter_upwards [hReliab,hBound] with L hr hb
  exact ⟨hr.1,hr.2,hb⟩

/-- The cyclic achievability in Theorem 2, at the original fixed
directed switching prices and with simultaneous first-order limits. -/
theorem fixedCyclic_operational_theorem (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hCore : B.coreActions.Nonempty) (hCard : 0 < Fintype.card B.coreActions)
    (hBE : ShevtsovaBerryEsseen.{u})
    (hExp : ∀ a (j : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a))) :
    ∃ (Y : ℝ → M.OperationalTest) (C : ℝ),
    (∃ D : ℝ, ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), ∀ T : M.OperationalTest, T.reliable label α →
      ENNReal.ofReal (Real.log (1/α)/B.rate +
        (minimumCycleMean (fun a b : B.coreActions => M.transition a.val b.val)/Real.log 2) *
          switchingScale α - D*Real.log (switchingScale α)) ≤
      ∫⁻ ω, ENNReal.ofReal (T.trace.policyCost T.policy M.sampling M.transition a₀ T.stopped.time ω) ∂T.law i) ∧
    (∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), (Y α).reliable label α ∧
      (∀ j, (Y α).integrableFixedCost M a₀ j) ∧
      (Y α).fixedTransitionCost M a₀ i - Real.log (1/α)/B.rate ≤
        B.fixedCyclicUpperCoefficient hCard*switchingScale α+C) ∧
    (∀ j : H, Tendsto (fun α : ℝ => (Y α).fixedTransitionCost M a₀ j/Real.log (1/α))
      (𝓝[>] (0:ℝ)) (𝓝 (1/M.fixedFallbackRate j))) := by
  obtain ⟨X,C,hX,hRival⟩ := B.exists_fixedCyclic_scaleOne_family a₀ label hLabel hCore hCard hExp
  exact ⟨fun α => (X (Real.log (1/α))).fromFixedPriceModel,C,
    B.fixedCyclic_operational_bounds_of_scaleOne a₀ label hLabel hCore hCard hBE
      (B.fixedCyclic_thirdMoment_of_exp hExp) X C hX hRival⟩

/-- Theorem 3 with the actual operational infimum and the two equal
formulas for the exact fixed-cost two-action coefficient. -/
theorem fixedExcess_two_action_limit (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (a b : B.coreActions) (hab : a ≠ b) (hAll : ({a,b} : Set B.coreActions) = Set.univ)
    (hBE : ShevtsovaBerryEsseen.{u})
    (hExp : ∀ a (j : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a))) :
    let c := (M.transition a.val b.val+M.transition b.val a.val)/(2*Real.log 2)
    Tendsto (fun α => M.fixedExcess a₀ label i B.rate α/switchingScale α) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    c = minimumHamiltonianWeight (fun a b : B.coreActions => M.transition a.val b.val)
      (Fintype.card_pos_iff.mpr ⟨a⟩)/(2*Real.log 2) := by
  have hCore : B.coreActions.Nonempty := ⟨a.val,a.property⟩
  have hCard : 0 < Fintype.card B.coreActions := Fintype.card_pos_iff.mpr ⟨a⟩
  obtain ⟨X,C,hX,_⟩ := B.exists_fixedCyclic_scaleOne_family a₀ label hLabel hCore hCard hExp
  refine ⟨B.fixedExcess_two_action_limit_of_scaleOne a₀ label hLabel hCard a b hab hAll hBE
    (B.fixedCyclic_thirdMoment_of_exp hExp) X C hX,?_⟩
  rw [minimumHamiltonianWeight_two_actions _ _ a b hab hAll]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
