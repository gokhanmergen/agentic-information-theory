module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalRoute
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlModes

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- On the actual fixed prefix, the required fourth-power restart
bound follows from the large-stage abort event and the successful
Stage A path estimates. The common concentration event, probe error,
global cap, non-core clearing and terminal tests are accounted for
in this theorem. -/
theorem exists_launchPrefix_rare_restart_of_stage_route
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (order : List B.support) (hNoDup : order.Nodup)
    (hOrder : order.Pairwise (fun a b => ¬ B.transverseEdge b a))
    (hOrderMem : ∀ a : B.support, a ∈ order ↔ a ∉ B.core)
    (stages : ℝ → FixedPrefixDeploymentStages A) (r : ℕ)
    {ε d u K : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hCapSlack : (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a)
    (hGeom : ∀ᶠ L : ℝ in atTop,
      let st := stages L
      st.core.length = r ∧ st.core.Nodup ∧ st.noncore = order.map Subtype.val ∧
        (∀ a ∈ st.core, a ∈ B.support) ∧ (∀ a : B.support, a.val ∈ st.core ↔ a ∈ B.core) ∧
        (st.core = [] → st.stages = 0))
    (hSlack : ∀ᶠ L : ℝ in atTop, ∀ (j : Rival i), j ∉ B.active →
      (ε*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
        ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1))
    (badStage : ℝ → Set (LaunchOutcomes Y))
    (hBad : ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (stages L) q L i).real (badStage L) ≤ K/(L+1)^4)
    (hPath : ∀ᶠ L : ℝ in atTop, let st := stages L
      let T := B.fixedPrefixLaunch start st q L
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let σ := (p.stopped (launchTrace (Y := Y))).time
      let S := B.launchReplay start st q L
      ∀ ω ∈ B.launchGoodEvent start st q L ε, ω ∉ B.launchProbeReject start st q L →
        ω ∉ badStage L →
        (st.stages ≠ 0 → T.probeEntry ((S (B.launchProbeActions q L).length ω).2.2.1)) ∧
        (∀ t < σ ω, ∀ k j n, (S t ω).1 = .stage k j n → st.largeStage k = true →
          ¬ T.stageDeviation k j (n+1) (S t ω).2.2.2 (S (t+1) ω).2.2.1 ∧
            (T.coordinate (S (t+1) ω).2.2.1 (T.stageAction k j) ≤ st.target k ∨
              n+1 < st.localCap k)) ∧
        (∀ t < σ ω, ∀ k j n, (S t ω).1 = .stage k j n →
          ∀ a : B.support, B.launchAction start st q L t ω = a.val →
            0 < B.launchCoordinate start st q L a t ω) ∧
        (B.launchCleanupEntry start st q L ω < σ ω → ∀ a : B.support, a.val ∈ st.core →
          B.launchCoordinate start st q L a (B.launchCleanupEntry start st q L ω) ω ≤
            d*L+2*(ε*L)+u)) :
    ∃ R ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (stages L) q L i).real
        {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed) start (stages L) q L).stopped
          (launchTrace (Y := Y))).report ω = 1} ≤ R/(L+1)^4 := by
  classical
  obtain ⟨c,hc,hGood⟩ := B.exists_launchGoodEvent_exponential hExp hε start
  have hGoodBound : ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (stages L) q L i).real
        (B.launchGoodEvent start (stages L) q L ε)ᶜ ≤
          2*(Fintype.card (B.support ⊕ Rival i):ℝ)*Real.exp (-c*L) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact hGood (stages L) q L hL
  apply B.exists_launchPrefix_restart_bound start hq hQ hAff stages
    (ε := ε) hc hK badStage hGoodBound hBad
  have hCap := B.eventually_launchPrefix_stops_before_cap_of_stage start hq hQ r
    hε.le hd hu hCapSlack
  filter_upwards [hCap,hGeom,hSlack,hPath,eventually_ge_atTop (0:ℝ)] with L hCap hGeom hSlack hPath hL
  let st := stages L
  obtain ⟨hr,hNodup,hNoncore,hCore,hCoreExact,hEmpty⟩ := hGeom
  have hNonSupport (b : A) (hb : b ∈ st.noncore) : b ∈ B.support := by
    rw [hNoncore] at hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact a.property
  have hCover (a : B.support) : a.val ∈ st.core ∨ a.val ∈ st.noncore := by
    by_cases hc : a ∈ B.core
    · exact Or.inl ((hCoreExact a).mpr hc)
    · rw [hNoncore]
      exact Or.inr (List.mem_map_of_mem ((hOrderMem a).mpr hc))
  have hProtect := B.launchCleanup_preservation_pairs st order hNoDup hOrder
    (fun a ha => (hOrderMem a).mp ha) hNoncore (fun a => (hCoreExact a).mp)
  have hAccept := B.launchAccept_ae_of_noncore_route start st q L
    hCore hNonSupport hCover hProtect hL hSlack
  filter_upwards [hAccept] with ω hAccept hFallback
  by_cases hProbe : ω ∈ B.launchProbeReject start st q L
  · exact Or.inl (Or.inl hProbe)
  by_cases hG : ω ∈ B.launchGoodEvent start st q L ε
  · by_cases hAb : ω ∈ badStage L
    · exact Or.inr hAb
    · obtain ⟨hEnter,hLarge,hPos,hEntry⟩ := hPath ω hG hProbe hAb
      have hNoCap := hCap st hr hCore hNonSupport hNodup hEmpty ω hG hPos hEntry
      have hEntryNoncore := B.launch_has_cleared_noncore_entry start st q L ω hNoCap
        (not_not.mp hProbe) hEnter hLarge
      have he : ((B.fixedPrefixLaunchController (R := LaunchSeed) start (stages L) q L).stopped
          (launchTrace (Y := Y))).report ω = 0 := hAccept hG hNoCap hEntryNoncore
      exact (Nat.zero_ne_one (he.symm.trans hFallback)).elim
  · exact Or.inl (Or.inr hG)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchPrefix_rare_restart_of_stage_route
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
