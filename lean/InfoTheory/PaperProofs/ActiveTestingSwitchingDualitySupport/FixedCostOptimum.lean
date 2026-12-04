module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CostNormalization
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedChernoffCoordinates
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TwoActionCycle

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y] (M : MacroscopicExperiment H A Y)

/-- Mean sampling and transition cost under one hypothesis, using the
fixed directed transition prices of the experiment. -/
def OperationalTest.fixedTransitionCost (T : M.OperationalTest) (a : A) (i : H) : ℝ :=
  ∫ ω, T.trace.policyCost T.policy M.sampling M.transition a T.stopped.time ω ∂T.law i

def OperationalTest.integrableFixedCost (T : M.OperationalTest) (a : A) (i : H) : Prop :=
  Integrable (T.trace.policyCost T.policy M.sampling M.transition a T.stopped.time) (T.law i)

theorem OperationalTest.fixedTransitionCost_nonneg (T : M.OperationalTest) (a : A) (i : H) :
    0 ≤ T.fixedTransitionCost M a i := by
  exact integral_nonneg fun ω =>
    CausalTrace.actionCost_nonneg M.sampling M.transition _ _ _
      (fun b => (M.samplingPositive b).le) M.transition_nonneg

/-- Only finite expected-cost tests are needed to compute the optimum. -/
def feasibleFixedCosts (a : A) (label : H → ℕ) (i : H) (α : ℝ) : Set ℝ :=
  {c | ∃ T : M.OperationalTest, T.reliable label α ∧
      T.integrableFixedCost M a i ∧ T.fixedTransitionCost M a i = c}

def fixedExcess (a : A) (label : H → ℕ) (i : H) (D α : ℝ) : ℝ :=
  sInf (M.feasibleFixedCosts a label i α) - Real.log (1/α)/D

theorem feasibleFixedCosts_bddBelow (a : A) (label : H → ℕ) (i : H) (α : ℝ) :
    BddBelow (M.feasibleFixedCosts a label i α) := by
  refine ⟨0, ?_⟩
  rintro c ⟨T, _, _, rfl⟩
  exact T.fixedTransitionCost_nonneg M a i

theorem le_fixedExcess (a : A) (label : H → ℕ) (i : H) (D α b : ℝ)
    (hExist : (M.feasibleFixedCosts a label i α).Nonempty)
    (hBound : ∀ T : M.OperationalTest, T.reliable label α → T.integrableFixedCost M a i →
      b ≤ T.fixedTransitionCost M a i - Real.log (1/α)/D) :
    b ≤ M.fixedExcess a label i D α := by
  unfold fixedExcess
  apply le_sub_iff_add_le.mpr
  apply le_csInf hExist
  rintro c ⟨T,hRel,hCost,rfl⟩
  exact le_sub_iff_add_le.mp (hBound T hRel hCost)

theorem fixedExcess_le (a : A) (label : H → ℕ) (i : H) (D α : ℝ)
    (T : M.OperationalTest) (hRel : T.reliable label α) (hCost : T.integrableFixedCost M a i) :
    M.fixedExcess a label i D α ≤ T.fixedTransitionCost M a i - Real.log (1/α)/D := by
  unfold fixedExcess
  exact sub_le_sub_right (csInf_le (M.feasibleFixedCosts_bddBelow a label i α)
    ⟨T,hRel,hCost,rfl⟩) _

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
