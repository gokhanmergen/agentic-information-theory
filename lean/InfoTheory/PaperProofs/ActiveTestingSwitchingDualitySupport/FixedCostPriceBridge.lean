module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostOptimum
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeployment

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y] {M : MacroscopicExperiment H A Y}

/-- For fixed prices, choose the macroscopic scale factor one. Both
cost definitions then evaluate the same stopped switching bill. -/
theorem OperationalTest.fixedTransitionCost_eq_fixedCost (T : M.OperationalTest)
    (a₀ : A) (i : H) (hPrice : M.κ = 1) :
    T.fixedTransitionCost M a₀ i = T.fixedCost a₀ i := by
  have hW : M.price 1 = M.transition := by
    funext a b
    simp [price,hPrice]
  simp only [fixedTransitionCost,fixedCost,normalizedCost,hW,div_one]

theorem OperationalTest.integrableFixedCost_of_scaleOne (T : M.OperationalTest)
    (a₀ : A) (i : H) (hPrice : M.κ = 1) (hI : T.integrableCost a₀ 1) :
    T.integrableFixedCost M a₀ i := by
  have hW : M.price 1 = M.transition := by
    funext a b
    simp [price,hPrice]
  have he : M.normalizedCost T.trace T.policy T.stopped a₀ 1 =
      T.trace.policyCost T.policy M.sampling M.transition a₀ T.stopped.time := by
    funext ω
    simp only [normalizedCost,hW,div_one]
  have h := hI i
  rw [he] at h
  exact h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment
