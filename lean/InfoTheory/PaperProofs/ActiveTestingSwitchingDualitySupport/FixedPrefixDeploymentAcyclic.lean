module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalBudget
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentUpper

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- In the acyclic case the actual prefix uses the probe, followed
immediately by topological cleanup. -/
def fixedAcyclicStages {A : Type*} (order : List A) : FixedPrefixDeploymentStages A where
  core := []
  noncore := order
  stages := 0
  target := fun _ => 0
  radius := fun _ => 0
  localCap := fun _ => 0
  largeStage := fun _ => false
  entryLower := 0
  entryUpper := 0

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The explicit acyclic launch has a uniformly small restart
probability and bounded terminal overshoot, independently of its
switching bill. -/
theorem exists_fixedAcyclic_prefix_estimates (hCoreEmpty : B.core = ∅)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a → CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q) :
    ∃ (order : List B.support) (R K : ℝ), order.Nodup ∧ 0 ≤ R ∧ 0 ≤ K ∧
      (∀ᶠ L : ℝ in atTop,
        let st := fixedAcyclicStages (order.map Subtype.val)
        let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
        let ν := B.launchPrefixLaw start st q L i
        let E := {ω | (p.stopped (launchTrace (Y := Y))).report ω = 1}
        ν.real E ≤ R/(L+1)^4 ∧ ∀ a : B.support,
          (∫ ω in Eᶜ, |B.launchTerminalCoordinate start st q L a ω| ∂ν) ≤ K) := by
  classical
  obtain ⟨order,hNoDup,hMem,hOrder⟩ := B.exists_launchNoncore_order
  let st := fixedAcyclicStages (order.map Subtype.val)
  obtain ⟨d,εCap,hd,hεCap,hCapSlack⟩ := B.exists_launchCap_small_tolerances start 0
  obtain ⟨εTerminal,hεTerminal,hTerminalSlack⟩ := B.exists_launchTerminal_slack_allowance
  let ε := min εCap εTerminal
  have hε : 0 < ε := lt_min hεCap hεTerminal
  have hCap : (B.support.card:ℝ)*ε+((0:ℕ):ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a :=
    hCapSlack ε ⟨hε.le,min_le_left _ _⟩
  obtain ⟨R,hR,hRare⟩ :=
    B.exists_launchPrefix_rare_restart_of_stage_route start hq hQ hAff hExp order hNoDup hOrder hMem
      (fun _ => st) 0 (d := d) hε hd.le (u := 0) (by norm_num) (K := 0) (by norm_num) hCap
      (Filter.Eventually.of_forall (by intro L; simp [st,fixedAcyclicStages,hCoreEmpty]))
      (by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
        exact hTerminalSlack ε L hε.le (min_le_right _ _) hL)
      (fun _ => ∅) (Filter.Eventually.of_forall (by intro L; simp))
      (Filter.Eventually.of_forall (by
        intro L
        dsimp only
        intro ω _ _ _
        refine ⟨?_,?_,?_,?_⟩
        · simp [st,fixedAcyclicStages]
        · simp [st,fixedAcyclicStages]
        · intro t _ k j n hMode
          have hc := (B.fixedPrefixLaunch start st q L).controller_noCoreMode
            B.deploymentGain B.deploymentGain_measurable (by rfl) (by rfl) t
            ((launchTrace (Y := Y)).atTime t ω)
          change FixedPrefixPlan.noCoreMode (B.launchReplay start st q L t ω).1 at hc
          exact (show False from by simpa [hMode,FixedPrefixPlan.noCoreMode] using hc).elim
        · simp [st,fixedAcyclicStages]))
  have hOver (a : B.support) :=
    B.exists_launchNoncore_overshoot_all_accepts start hq hQ hExp order hNoDup hOrder
      a ((hMem a).mpr (by simp [hCoreEmpty]))
  choose K hK hBounds using hOver
  let C := ∑ a : B.support, K a
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => hK a
  have hFin := Filter.eventually_all.mpr hBounds
  refine ⟨order,R,C,hNoDup,hR,hC,?_⟩
  filter_upwards [hRare,hFin] with L hRare hFin
  dsimp only at hRare ⊢
  refine ⟨hRare,?_⟩
  intro a
  let T := B.fixedPrefixLaunch start st q L
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let d := p.stopped (launchTrace (Y := Y))
  let E := {ω | d.report ω = 1}
  have he : Eᶜ = {ω | d.report ω = 0} := by
    ext ω
    change d.report ω ≠ 1 ↔ d.report ω = 0
    have h := T.controller_report_cases B.deploymentGain B.deploymentGain_measurable
      (launchTrace (Y := Y)) ω
    change d.report ω = 0 ∨ d.report ω = 1 at h
    omega
  change (∫ ω in Eᶜ, |B.launchTerminalCoordinate start st q L a ω| ∂B.launchPrefixLaw start st q L i) ≤ C
  rw [he]
  exact (hFin a st (by simp [st,fixedAcyclicStages]) rfl (by simp [st,fixedAcyclicStages])
    (fun _ => rfl)).trans (Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ _))

/-- The actual acyclic deployment gives a reliable family with constant
designated excess once its bounded physical switching bill is supplied. -/
theorem exists_fixedAcyclic_deployment_of_switch_bound (hCoreEmpty : B.core = ∅)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (start : B.support) (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hSwitch : ∀ order : List B.support, order.Nodup → ∀ q : ℝ≥0∞, 0 < q → q < 1 →
      ∃ W ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
        let st := fixedAcyclicStages (order.map Subtype.val)
        ∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂B.launchPrefixLaw start st q L i ≤ W) :
    ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧ (X L).integrableCost a₀ 1) ∧
      (∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
        (𝓝 (1/M.fixedFallbackRate j.val))) ∧
      (∀ᶠ L : ℝ in atTop, (X L).fixedCost a₀ i ≤ L*(1/B.rate)+C) := by
  obtain ⟨q,hq,hQ,hAff⟩ := M.exists_affinity_of_distinguishing
  obtain ⟨order,R,K,hNoDup,hR,hK,hPrefix⟩ := B.exists_fixedAcyclic_prefix_estimates
    hCoreEmpty hExp start hq hQ (fun a i j => hAff i j a)
  obtain ⟨W,hW,hSwitch⟩ := hSwitch order hNoDup q hq hQ
  let st := fixedAcyclicStages (order.map Subtype.val)
  have hBound : ∀ᶠ L : ℝ in atTop,
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let ν := B.launchPrefixLaw start st q L i
      let E := {ω | (p.stopped (launchTrace (Y := Y))).report ω = 1}
      (∀ a ∈ st.core, a ∈ B.support) ∧ (∀ a ∈ st.noncore, a ∈ B.support) ∧
      ν.real E ≤ R/(L+1)^4 ∧
      (∀ a : B.support, (∫ ω in Eᶜ, |B.launchTerminalCoordinate start st q L a ω| ∂ν) ≤ K) ∧
      (∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂ν) ≤ W := by
    filter_upwards [hPrefix,hSwitch] with L hPrefix hSwitch
    refine ⟨by simp [st,fixedAcyclicStages],?_,hPrefix.1,hPrefix.2,hSwitch⟩
    intro a ha
    change a ∈ order.map Subtype.val at ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact b.property
  obtain ⟨X,C,hC,hRel,hRival,hMain⟩ := B.exists_fixedPrefix_upper_of_prefix_estimates
    start (fun _ => st) q hq hQ (fun a i j => hAff i j a) a₀ label hLabel hR hK (fun _ => W) hBound
  refine ⟨X,W+C,add_nonneg hW hC,hRel,hRival,?_⟩
  simpa only [add_assoc] using hMain

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_fixedAcyclic_prefix_estimates,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_fixedAcyclic_deployment_of_switch_bound]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
