module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCyclicConverse

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The cyclic converse for every reliable causal test. The expected
cost is an extended integral, so it includes tests with infinite mean
cost as well as the finite-cost tests used in the operational infimum. -/
theorem fixedCyclic_converse_extended (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hCore : B.coreActions.Nonempty) (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a)) :
    ∃ D : ℝ, ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ), ∀ T : M.OperationalTest, T.reliable label α →
      ENNReal.ofReal (Real.log (1/α)/B.rate +
        (minimumCycleMean (fun a b : B.coreActions => M.transition a.val b.val)/Real.log 2) *
          switchingScale α - D*Real.log (switchingScale α)) ≤
      ∫⁻ ω, ENNReal.ofReal (T.trace.policyCost T.policy M.sampling M.transition a₀ T.stopped.time ω) ∂T.law i := by
  obtain ⟨D,hD⟩ := B.fixed_cyclic_converse a₀ label hLabel hCore hBE hThird
  refine ⟨D,?_⟩
  filter_upwards [hD] with α hα
  intro T hR
  let f := T.trace.policyCost T.policy M.sampling M.transition a₀ T.stopped.time
  let μ := T.law i
  let S := ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
  change _ ≤ S
  have hMeas : Measurable f := T.trace.measurable_policyCost T.policy M.sampling M.transition
    a₀ T.stopped.time T.stopped.measurable_time (measurable_of_countable _)
    (measurable_of_countable _)
  have hNonneg : 0 ≤ᵐ[μ] f := ae_of_all _ fun ω => CausalTrace.actionCost_nonneg
    M.sampling M.transition _ _ _ (fun a => (M.samplingPositive a).le) M.transition_nonneg
  by_cases hS : S = ∞
  · rw [hS]
    exact le_top
  · have hI : T.integrableFixedCost M a₀ i :=
      ⟨hMeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hNonneg).2 (lt_top_iff_ne_top.2 hS)⟩
    have hCost : T.fixedTransitionCost M a₀ i = S.toReal :=
      integral_eq_lintegral_of_nonneg_ae hNonneg hMeas.aestronglyMeasurable
    have hh := hα T hR hI
    rw [hCost] at hh
    exact (ENNReal.ofReal_le_ofReal (by linarith only [hh])).trans_eq (ENNReal.ofReal_toReal hS)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
