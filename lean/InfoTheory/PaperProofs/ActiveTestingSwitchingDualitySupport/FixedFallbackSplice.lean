module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceAttach
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceBounds

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [Nontrivial H] [Nonempty A]
  [DecidableEq H] [DecidableEq A] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

variable (M : MacroscopicExperiment H A Y)

set_option maxHeartbeats 900000 in
/-- Adding a certified fresh fallback to any finite prefix preserves its
stopped law. At every true hypothesis the expected cost of the combined
test is the prefix cost plus a conditional first-order cost on restart.
The alternative linear cap is useful when restarts are rare. -/
theorem exists_fixedFallbackSplice_bounds (initial : H) (label : H → ℕ) :
    ∃ (trees : (a : A) → AdaptiveTree M.divergence a) (q : ℝ≥0∞) (B : ℝ),
      0 < q ∧ q < 1 ∧ 0 ≤ B ∧ ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
        ∀ (R S : Type u) [MeasurableSpace R] [MeasurableSpace S] (i : H)
          (p : FiniteController R Y S A) (a₀ : A) (target : ℕ)
          (seed : Measure R) [IsProbabilityMeasure seed],
          let t := CausalTrace.realizedTrace (R := R) (Y := Y)
          let f := M.fixedFallbackSuffix trees q initial label L
          let c := p.spliceFallback f a₀ target
          let μ := (c.policy seed).realizedLaw (M.law i)
          let ν := (p.policy seed).realizedLaw (M.law i)
          let E := {ω | (p.stopped t).report ω = 1}
          let pre := ∫⁻ ω, ENNReal.ofReal
            (t.policyCost (p.policy seed) M.sampling (M.price 1) a₀ (p.stopped t).time ω) ∂ν
          let full := ∫⁻ ω, ENNReal.ofReal
            (t.policyCost (c.policy seed) M.sampling (M.price 1) a₀ (c.stopped t).time ω) ∂μ
          μ {ω | (c.stopped t).report ω ≠ label i} ≤
            (if target = label i then 0 else ν Eᶜ) + ENNReal.ofReal (Real.exp (-L))*μ E ∧
          pre + ENNReal.ofReal (L*(1/M.fixedFallbackRate i-η))*μ E ≤ full ∧
          full ≤ pre + ENNReal.ofReal (L*(1/M.fixedFallbackRate i+η))*μ E ∧
          full ≤ pre + ENNReal.ofReal (B*L)*μ E := by
  classical
  obtain ⟨trees,q,B,hq,hQL,hB,hFall⟩ := M.exists_firstOrderFixedFallback initial label
  refine ⟨trees,q,B,hq,hQL,hB,fun η hη => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hFall η hη] with L hL hFall
  intro R S _ _ i p a₀ target seed _
  dsimp only
  let tr := CausalTrace.realizedTrace (R := R) (Y := Y)
  let f := M.fixedFallbackSuffix trees q initial label L
  let c := p.spliceFallback f a₀ target
  let μ := (c.policy seed).realizedLaw (M.law i)
  let ν := (p.policy seed).realizedLaw (M.law i)
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((c.policy seed).realizedLaw (M.law i)))
  have hμ : tr.HasCausalLaw μ (c.policy seed) (M.law i) :=
    (c.policy seed).realizedLaw_hasCausalLaw (M.law i)
  have hν : tr.HasCausalLaw ν (p.policy seed) (M.law i) :=
    (p.policy seed).realizedLaw_hasCausalLaw (M.law i)
  let C (j : ℕ×A) := FiniteController.spliceTailCost (R := R) f M.sampling (M.price 1) j.1 j.2
  let er := ENNReal.ofReal (Real.exp (-L))
  let lo := ENNReal.ofReal (L*(1/M.fixedFallbackRate i-η))
  let hi := ENNReal.ofReal (L*(1/M.fixedFallbackRate i+η))
  let cap := ENNReal.ofReal (B*L)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hs (a : A) := (M.samplingPositive a).le
  have hw (a b : A) := M.price_nonneg zero_le_one a b
  have hCond (j : ℕ×A) (x : CausalHistory R Y j.1) (hx : x ∈ p.spliceEntry a₀ j.1 2 j.2) :
      let law := (c.policy seed).trajectoryRestart (M.law i) j.1 x
      let d := (f j.2).stopped (CausalTrace.spliceTail j.1)
      law {z | d.report z ≠ label i} ≤ er ∧
        lo ≤ ∫⁻ z, ENNReal.ofReal (C j z) ∂law ∧
        (∫⁻ z, ENNReal.ofReal (C j z) ∂law) ≤ hi ∧
        (∫⁻ z, ENNReal.ofReal (C j z) ∂law) ≤ cap := by
    let law := (M.attachFixedFallback (trees j.2) q initial label L (p.policy seed) j.1).trajectoryRestart
      (M.law i) j.1 x
    let T := M.fixedFallbackPlan (trees j.2) q initial L
    let rest := CausalTrace.restartTrace (R := R) (Y := Y) j.1
    let d := (T.controller M.law initial label).stopped rest
    have hEq := M.fixedFallbackSplice_trajectoryRestart trees q initial label L p a₀ target
      seed i j.1 j.2 hx
    rw [hEq]
    obtain ⟨hErr,hCap,hInt,hMean⟩ := hFall R j.2 (p.policy seed) j.1 x i
    have hReal (z) := M.fixedFallbackSuffix_cost trees q initial label L j.1 j.2 x z
    have hRisk :
        {z | ((f j.2).stopped (CausalTrace.spliceTail j.1)).report z ≠ label i} =
        {z | d.report z ≠ label i} := by
      ext z
      change ((f j.2).stopped (CausalTrace.spliceTail j.1)).report z ≠ label i ↔ _
      rw [(M.fixedFallbackSuffix_outcome trees q initial label L j.1 j.2 z).2]
      rfl
    have hα : law {z | d.report z ≠ label i} ≤ er := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top law _)]
      exact ENNReal.ofReal_le_ofReal hErr
    have hI : Integrable (C j) law := by
      apply hInt.congr
      exact ae_of_all _ fun z => (hReal z).symm
    have hN (z) : 0 ≤ C j z := CausalTrace.actionCost_nonneg _ _ _ _ _ hs hw
    have hJ := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hN)
    have hIntegral : (∫ z, C j z ∂law) =
        ∫ z, M.normalizedCost rest ((T.controller M.law initial label).policy (Measure.dirac x))
          d j.2 1 z ∂law := integral_congr_ae (ae_of_all _ hReal)
    have hMean' : |(∫ z, C j z ∂law)/L - 1/M.fixedFallbackRate i| < η := by
      rw [hIntegral]
      exact hMean
    have hBoth := abs_lt.mp hMean'
    have hLow : L*(1/M.fixedFallbackRate i-η) ≤ ∫ z, C j z ∂law := by
      rw [mul_comm]
      apply (le_div_iff₀ hp).mp
      linarith only [hBoth.1]
    have hUp : (∫ z, C j z ∂law) ≤ L*(1/M.fixedFallbackRate i+η) := by
      rw [mul_comm]
      apply (div_le_iff₀ hp).mp
      linarith only [hBoth.2]
    refine ⟨hRisk.symm ▸ hα, hJ ▸ ENNReal.ofReal_le_ofReal hLow, hJ ▸ ENNReal.ofReal_le_ofReal hUp,?_⟩
    have hLin (z) : ENNReal.ofReal (C j z) ≤ cap :=
      ENNReal.ofReal_le_ofReal ((hReal z).le.trans (hCap z))
    exact (lintegral_mono hLin).trans_eq (by simp [cap])
  have hE := p.splice_report_error_le f a₀ target tr seed (M.law i) hμ hν (label i) er
    (fun j x hx => (hCond j x hx).1)
  have hM := p.splice_cost_lintegral_bounds f a₀ target tr seed (M.law i) hμ hν
    M.sampling (M.price 1) hs hw lo hi (fun j x hx => ⟨(hCond j x hx).2.1,(hCond j x hx).2.2.1⟩)
  have hC := p.splice_cost_lintegral_bounds f a₀ target tr seed (M.law i) hμ hν
    M.sampling (M.price 1) hs hw 0 cap (fun j x hx => ⟨zero_le,(hCond j x hx).2.2.2⟩)
  exact ⟨hE,hM.1,hM.2,hC.2⟩

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_stopped_accept,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_stopped_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_policyCost_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_historyLaw_waiting,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_historyLaw_entry,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_lintegral_prefix_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_prefix_acceptance_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_prefix_cost_lintegral_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.trajectoryRestart_eq_on_prefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.fixedFallbackSplice_trajectoryRestart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_lintegral_restart_bounds,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_report_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FiniteController.splice_cost_lintegral_bounds,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_fixedFallbackSplice_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
