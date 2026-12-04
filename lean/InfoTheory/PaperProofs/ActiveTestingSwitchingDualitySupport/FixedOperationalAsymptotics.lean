module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostPriceBridge
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCyclicConverse
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.SwitchingAsymptotic

@[expose] public section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The confidence conversion for a family of actual fixed-price tests.
The law and finite expected cost enter the same infimum as the converse. -/
theorem fixedExcess_upper_of_operational_family (a₀ : A) (label : H → ℕ)
    (X : ℝ → M.OperationalTest) (coeff C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableFixedCost M a₀ i ∧
      (X L).fixedTransitionCost M a₀ i ≤ L/B.rate+coeff*Real.log (Real.log L)+C) :
    ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      (M.feasibleFixedCosts a₀ label i α).Nonempty ∧
      M.fixedExcess a₀ label i B.rate α ≤ coeff*switchingScale α+C := by
  have hL : Tendsto (fun α : ℝ => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [Function.comp_def,one_div,Real.log_inv] using h
  filter_upwards [hL.eventually hX,self_mem_nhdsWithin] with α hd hα
  let L := Real.log (1/α)
  obtain ⟨hRel,hI,hCost⟩ := hd
  change 0 < α at hα
  have hLDef : Real.exp (-L) = α := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hα),one_div,inv_inv]
  change (X L).reliable label (Real.exp (-L)) at hRel
  rw [hLDef] at hRel
  refine ⟨⟨_,X L,hRel,hI,rfl⟩,?_⟩
  have hEx := M.fixedExcess_le a₀ label i B.rate α (X L) hRel hI
  have hScale : switchingScale α = Real.log (Real.log L) := rfl
  change _ ≤ (X L).fixedTransitionCost M a₀ i-L/B.rate at hEx
  change (X L).fixedTransitionCost M a₀ i ≤ L/B.rate+coeff*Real.log (Real.log L)+C at hCost
  rw [hScale]
  linarith only [hEx,hCost]

/-- Once a bounded achievability family is supplied, the infimum has
bounded excess, with the uniform previously verified lower bound. -/
theorem fixedExcess_bounded_of_operational_family (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (X : ℝ → M.OperationalTest) (C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableFixedCost M a₀ i ∧ (X L).fixedTransitionCost M a₀ i ≤ L/B.rate+C) :
    ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      -(4/B.rate) ≤ M.fixedExcess a₀ label i B.rate α ∧
      M.fixedExcess a₀ label i B.rate α ≤ C := by
  have hUpper := B.fixedExcess_upper_of_operational_family a₀ label X 0 C
    (by simpa only [zero_mul,add_zero] using hX)
  have hL : Tendsto (fun α : ℝ => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [Function.comp_def,one_div,Real.log_inv] using h
  filter_upwards [hUpper,hL.eventually (eventually_gt_atTop (1:ℝ)),self_mem_nhdsWithin] with α hU hL₁ hα
  let L := Real.log (1/α)
  have hLDef : Real.exp (-L) = α := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hα),one_div,inv_inv]
  refine ⟨M.le_fixedExcess a₀ label i B.rate α _ hU.1 (fun T hR hI => ?_),?_⟩
  · exact B.fixed_uniform_lower a₀ label hLabel T hL₁ (by rwa [hLDef]) hI
  · simpa only [zero_mul,zero_add] using hU.2

/-- The two-action squeeze on the actual operational infimum. Its only
achievability input is a family of real stopped tests with the matched
Hamiltonian coefficient, measured in the directed fixed prices. -/
theorem fixedExcess_two_action_limit_of_operational_family (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (a b : B.coreActions) (hab : a ≠ b)
    (hAll : ({a,b} : Set B.coreActions) = Set.univ) (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), MeasureTheory.Integrable (fun y => |B.ratio a j y|^3) (M.law i a))
    (X : ℝ → M.OperationalTest) (C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableFixedCost M a₀ i ∧ (X L).fixedTransitionCost M a₀ i ≤
        L/B.rate+((M.transition a.val b.val+M.transition b.val a.val)/(2*Real.log 2))*
          Real.log (Real.log L)+C) :
    Tendsto (fun α => M.fixedExcess a₀ label i B.rate α/switchingScale α) (𝓝[>] (0:ℝ))
      (𝓝 ((M.transition a.val b.val+M.transition b.val a.val)/(2*Real.log 2))) := by
  let w (a b : B.coreActions) := M.transition a.val b.val
  let c := (w a b+w b a)/(2*Real.log 2)
  obtain ⟨D,hD⟩ := B.fixed_cyclic_converse a₀ label hLabel ⟨a.val,a.property⟩ hBE hThird
  have hUpper := B.fixedExcess_upper_of_operational_family a₀ label X c C hX
  have hLower : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      (minimumCycleMean w / Real.log 2) * switchingScale α-D*Real.log (switchingScale α) ≤
        M.fixedExcess a₀ label i B.rate α := by
    filter_upwards [hUpper,hD] with α hU h
    exact M.le_fixedExcess a₀ label i B.rate α _ hU.1 h
  exact switching_limit_of_two_action_bounds w a b hab hAll _ D C hLower (hUpper.mono fun _ h => h.2)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
