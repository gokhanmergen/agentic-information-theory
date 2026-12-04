module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedDecision
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroContinuationBudgets

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

namespace CausalDecisionRule

/-- Paths on which the decision rule eventually announces a hypothesis. -/
def terminates (rule : CausalDecisionRule R Y) (tr : CausalTrace Ω R Y) : Set Ω :=
  ⋃ k, {ω | rule.announce k (tr.atTime k ω) ≠ 0}

theorem measurableSet_terminates (rule : CausalDecisionRule R Y) (tr : CausalTrace Ω R Y) :
    MeasurableSet (rule.terminates tr) :=
  MeasurableSet.iUnion fun k => (((rule.measurable_announce k).comp
    (tr.measurable_atTime k)) (measurableSet_singleton 0)).compl

end CausalDecisionRule

namespace CausalTrace

/-- A finite original decision yields almost-sure termination under the
rival's restarted law at almost every stopped prefix under the reference
hypothesis. The stopped likelihood is strictly positive, so a null set
under the rival law of the whole trajectory remains null after restarting
on those prefixes. -/
theorem ae_initialRunExit_restart_terminates
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    (τ decide : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (rule : CausalDecisionRule R Y)
    (hAnn : ∀ n ω, rule.announce n (tr.atTime n ω) = if τ ω = n then decide ω+1 else 0)
    (a : A) :
    let σ := tr.initialRunExit policy τ a
    ∀ᵐ ω ∂μ, (policy.trajectoryRestart Q (σ ω) (tr.atTime (σ ω) ω))
      ((rule.restartAt (σ ω)).terminates (restartTrace (σ ω)))ᶜ = 0 := by
  dsimp only
  let σ := tr.initialRunExit policy τ a
  let E n := ((rule.restartAt n).terminates (restartTrace n))ᶜ
  let f (n : ℕ) := (E n).indicator (fun _ => (1:ℝ≥0∞))
  have hE (n : ℕ) : MeasurableSet (E n) :=
    ((rule.restartAt n).measurableSet_terminates (restartTrace n)).compl
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hE n)
  have hzero (ω : Ω) : f (σ ω) (tr.trajectory ω) = 0 := by
    apply Set.indicator_of_notMem
    change ¬ tr.trajectory ω ∈ ((rule.restartAt (σ ω)).terminates (restartTrace (σ ω)))ᶜ
    apply Set.notMem_compl_iff.mpr
    apply Set.mem_iUnion.mpr
    refine ⟨τ ω-σ ω,?_⟩
    change (rule.restartAt (σ ω)).announce (τ ω-σ ω)
      ((restartTrace (σ ω)).atTime (τ ω-σ ω) (tr.trajectory ω)) ≠ 0
    rw [rule.restartAt_announce_of_realized tr τ decide hAnn _ _ _
      (tr.initialRunExit_le_stop policy τ a ω), ite_eq_left rfl]
    exact Nat.succ_ne_zero _
  have hSlice (n : ℕ) : MeasurableSet[tr.historySigma n]
      (Set.univ ∩ {ω | σ ω = n}) := by
    simpa only [Set.univ_inter] using tr.measurableSet_initialRunExit_slice policy τ a hτ n
  let weight (ω : Ω) := ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q (σ ω)
    (tr.atTime (σ ω) ω)))
  let continuation := tr.continuationExpectation policy Q σ f
  have hIntegral : (∫⁻ ω, weight ω * continuation ω ∂μ) = 0 := by
    have h := tr.stopped_trajectory_continuation_likelihood policy P Q hPQ hQP hμ hν σ
      Set.univ hSlice f hf
    change (∫⁻ ω in Set.univ, f (σ ω) (tr.trajectory ω) ∂ν) =
      ∫⁻ ω in Set.univ, weight ω * continuation ω ∂μ at h
    simpa only [hzero, lintegral_zero, Measure.restrict_univ] using h.symm
  have hσ := tr.measurable_initialRunExit policy τ a hτ
  have hW : Measurable weight := ((measurable_indexed _ hσ _ fun n =>
    (policy.measurable_logLikelihood P Q n).comp (tr.measurable_atTime n)).neg.exp).ennreal_ofReal
  have hC : Measurable continuation :=
    tr.measurable_continuationExpectation policy Q σ hσ f hf
  have hAe := (lintegral_eq_zero_iff' (hW.mul hC).aemeasurable).mp hIntegral
  filter_upwards [hAe] with ω hω
  have hw : weight ω ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc : continuation ω = 0 := (mul_eq_zero.mp hω).resolve_left hw
  change (∫⁻ y, (E (σ ω)).indicator (fun _ => (1 : ℝ≥0∞)) y
    ∂policy.trajectoryRestart Q (σ ω) (tr.atTime (σ ω) ω)) = 0 at hc
  rw [lintegral_indicator (hE (σ ω)), lintegral_const, one_mul, Measure.restrict_apply_univ] at hc
  exact hc

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
