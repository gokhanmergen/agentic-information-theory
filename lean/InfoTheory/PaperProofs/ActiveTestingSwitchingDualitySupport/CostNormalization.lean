module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroscopicLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    (M : MacroscopicExperiment H A Y)

/-- The unnormalized expected sampling and switching cost. -/
def OperationalTest.rawCost (T : M.OperationalTest) (a : A) (L : ℝ) : ℝ :=
  ∑ i, M.prior i*(∫ ω, T.trace.policyCost T.policy M.sampling (M.price L) a T.stopped.time ω ∂T.law i)

theorem OperationalTest.rawCost_div (T : M.OperationalTest) (a : A) (L : ℝ) :
    T.rawCost M a L/L = T.cost a L := by
  unfold rawCost cost bayesianCost normalizedCost
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div,mul_div_assoc]
  rfl

/-- Expected unnormalized costs of reliable policies with finite cost. -/
def feasibleRawCosts (a : A) (label : H → ℕ) (α : ℝ) : Set ℝ :=
  {c | ∃ T : M.OperationalTest, T.reliable label α ∧
    T.integrableCost a (Real.log (1/α)) ∧ T.rawCost M a (Real.log (1/α)) = c}

theorem normalizedOptimum_eq_sInf_raw_div (a : A) (label : H → ℕ) {α : ℝ}
    (hL : 0 < Real.log (1/α)) (hExist : (M.feasibleCosts a label α).Nonempty) :
    M.normalizedOptimum a label α = sInf (M.feasibleRawCosts a label α)/Real.log (1/α) := by
  let L := Real.log (1/α)
  let S := M.feasibleCosts a label α
  let T := M.feasibleRawCosts a label α
  have hST : S = (fun x => x/L) '' T := by
    ext x
    constructor
    · rintro ⟨P,hRel,hInt,rfl⟩
      exact ⟨P.rawCost M a L,⟨P,hRel,hInt,rfl⟩,P.rawCost_div M a L⟩
    · rintro ⟨_,⟨P,hRel,hInt,rfl⟩,rfl⟩
      exact ⟨P,hRel,hInt,(P.rawCost_div M a L).symm⟩
  change S.Nonempty at hExist
  have hT : T.Nonempty := by
    have hImg := hExist
    rw [hST] at hImg
    obtain ⟨_,⟨x,hx,_⟩⟩ := hImg
    exact ⟨x,hx⟩
  have hSB : BddBelow S := by
    refine ⟨0,?_⟩
    rintro x ⟨P,_,_,rfl⟩
    exact P.cost_nonneg a hL.le
  have hTB : BddBelow T := by
    refine ⟨0,?_⟩
    rintro x ⟨P,_,_,rfl⟩
    have he := P.cost_nonneg a hL.le
    rw [← P.rawCost_div M a L] at he
    change 0 ≤ P.rawCost M a L
    simpa only [zero_mul] using (le_div_iff₀ hL).mp he
  change sInf S = sInf T/L
  apply le_antisymm
  · apply (le_div_iff₀ hL).mpr
    apply le_csInf hT
    intro x hx
    exact (le_div_iff₀ hL).mp (csInf_le hSB (hST.symm ▸ ⟨x,hx,rfl⟩))
  · apply le_csInf hExist
    intro x hx
    change x ∈ S at hx
    rw [hST] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact div_le_div_of_nonneg_right (csInf_le hTB hy) hL.le

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
