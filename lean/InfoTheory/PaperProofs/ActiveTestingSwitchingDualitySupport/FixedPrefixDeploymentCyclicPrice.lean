module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentAcyclicPrice
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCyclicPriceConverse
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedOperationalAsymptotics
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TwoActionTour

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The coefficient of the cyclic upper bound in the original
directed switching prices. -/
def fixedCyclicUpperCoefficient (hCard : 0 < Fintype.card B.coreActions) : ℝ :=
  ((Fintype.card B.coreActions:ℝ)-1)/(Fintype.card B.coreActions:ℝ) *
    minimumHamiltonianWeight (fun a b : B.coreActions => M.transition a.val b.val) hCard / Real.log 2


/-- The local exponential-moment assumption on each log likelihood
provides the third absolute moments used by the cyclic converse. -/
theorem fixedCyclic_thirdMoment_of_exp
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a))) :
    ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a) := by
  intro a j
  exact integrable_pow_abs_of_mem_interior_integrableExpSet (hExp a j.val) 3


private theorem log_log_div_tendsto_zero :
    Tendsto (fun L : ℝ => Real.log (Real.log L)/L) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with L hL
    have hLog : 1 ≤ Real.log L := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hL
    exact div_nonneg (Real.log_nonneg hLog) ((Real.exp_pos _).le.trans hL)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with L hL
    have hLog : 1 ≤ Real.log L := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hL
    exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLog)).trans (by linarith))
      ((Real.exp_pos _).le.trans hL)

/-- A verified scale-one deployment gives the same causal test and the
same fixed directed cost in the original model. The designated
hypothesis is first-order optimal by the bounded-error lower bound
and the explicit cyclic overhead, and rival rates are preserved. -/
theorem fixedCyclic_physical_family_of_scaleOne (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (hCard : 0 < Fintype.card B.coreActions)
    (X : ℝ → M.fixedPriceModel.OperationalTest) (C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableCost a₀ 1 ∧
      (X L).fixedCost a₀ i ≤ L/B.rate+B.fixedCyclicUpperCoefficient hCard*Real.log (Real.log L)+C)
    (hRival : ∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
      (𝓝 (1/M.fixedFallbackRate j.val))) :
    let Y (L : ℝ) := (X L).fromFixedPriceModel
    (∀ᶠ L : ℝ in atTop, (Y L).reliable label (Real.exp (-L)) ∧
      (∀ j, (Y L).integrableFixedCost M a₀ j) ∧
      (Y L).fixedTransitionCost M a₀ i ≤ L/B.rate+B.fixedCyclicUpperCoefficient hCard*Real.log (Real.log L)+C) ∧
    (∀ j : H, Tendsto (fun L : ℝ => (Y L).fixedTransitionCost M a₀ j/L) atTop
      (𝓝 (1/M.fixedFallbackRate j))) := by
  let Y (L : ℝ) := (X L).fromFixedPriceModel
  let coeff := B.fixedCyclicUpperCoefficient hCard
  have hFamily : ∀ᶠ L : ℝ in atTop, (Y L).reliable label (Real.exp (-L)) ∧
      (∀ j, (Y L).integrableFixedCost M a₀ j) ∧
      (Y L).fixedTransitionCost M a₀ i ≤ L/B.rate+coeff*Real.log (Real.log L)+C := by
    filter_upwards [hX] with L hL
    exact ⟨hL.1,fun j => (X L).fromFixedPriceModel_integrable a₀ j hL.2.1,
      ((X L).fromFixedPriceModel_cost a₀ i).trans_le hL.2.2⟩
  refine ⟨hFamily,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    have hInv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
    have hLow : Tendsto (fun L : ℝ => 1/B.rate+(-(4/B.rate))/L) atTop (𝓝 (1/B.rate)) := by
      simpa only [div_eq_mul_inv,mul_zero,add_zero,one_mul] using
        (tendsto_const_nhds (x := 1/B.rate)).add (hInv.const_mul (-(4/B.rate)))
    have hHigh : Tendsto (fun L : ℝ => 1/B.rate+coeff*(Real.log (Real.log L)/L)+C/L)
        atTop (𝓝 (1/B.rate)) := by
      simpa only [div_eq_mul_inv,mul_zero,add_zero,one_mul] using
        ((tendsto_const_nhds (x := 1/B.rate)).add (log_log_div_tendsto_zero.const_mul coeff)).add
          (hInv.const_mul C)
    have hRate (L : ℝ) (hL : 0 < L) : (L/B.rate)/L = 1/B.rate := by
      rw [div_eq_mul_inv L,mul_comm L,mul_div_cancel_right₀ _ hL.ne',one_div]
    change Tendsto (fun L : ℝ => (Y L).fixedTransitionCost M a₀ i/L) atTop (𝓝 (1/B.rate))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh ?_ ?_
    · filter_upwards [hFamily,eventually_gt_atTop (1:ℝ)] with L hFam hL
      have hPos := zero_lt_one.trans hL
      have h := B.fixed_uniform_lower a₀ label hLabel (Y L) hL hFam.1 (hFam.2.1 i)
      have hl : L/B.rate+(-(4/B.rate)) ≤ (Y L).fixedTransitionCost M a₀ i := by linarith only [h]
      have hh := (div_le_div_iff_of_pos_right hPos).2 hl
      rwa [add_div,hRate L hPos] at hh
    · filter_upwards [hFamily,eventually_gt_atTop (1:ℝ)] with L hFam hL
      have hPos := zero_lt_one.trans hL
      have hh := (div_le_div_iff_of_pos_right hPos).2 hFam.2.2
      rwa [add_div,add_div,hRate L hPos,mul_div_assoc] at hh
  · exact (hRival ⟨j,hj⟩).congr' (Eventually.of_forall fun L =>
      congrArg (fun x : ℝ => x/L) ((X L).fromFixedPriceModel_cost a₀ j).symm)

private theorem log_inv_tendsto_atTop :
    Tendsto (fun α : ℝ => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
  have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [Function.comp_def,one_div,Real.log_inv] using h

/-- Theorem 2(b) in confidence coordinates, using the same physical
experiment for the converse and the attaining test family. -/
theorem fixedCyclic_operational_bounds_of_scaleOne (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (hCore : B.coreActions.Nonempty)
    (hCard : 0 < Fintype.card B.coreActions) (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a))
    (X : ℝ → M.fixedPriceModel.OperationalTest) (C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableCost a₀ 1 ∧
      (X L).fixedCost a₀ i ≤ L/B.rate+B.fixedCyclicUpperCoefficient hCard*Real.log (Real.log L)+C)
    (hRival : ∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
      (𝓝 (1/M.fixedFallbackRate j.val))) :
    let Y (α : ℝ) := (X (Real.log (1/α))).fromFixedPriceModel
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
  obtain ⟨hFam,hFirst⟩ := B.fixedCyclic_physical_family_of_scaleOne a₀ label hLabel hCard X C hX hRival
  refine ⟨B.fixedCyclic_converse_extended a₀ label hLabel hCore hBE hThird,?_,?_⟩
  · filter_upwards [log_inv_tendsto_atTop.eventually hFam,self_mem_nhdsWithin] with α hα hPos
    change 0 < α at hPos
    have hConf : Real.exp (-Real.log (1/α)) = α := by
      rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hPos),one_div,inv_inv]
    rw [hConf] at hα
    refine ⟨hα.1,hα.2.1,?_⟩
    rw [show switchingScale α = Real.log (Real.log (Real.log (1/α))) from rfl]
    linarith only [hα.2.2]
  · exact fun j => (hFirst j).comp log_inv_tendsto_atTop

/-- On a core of two actions the exact coefficient is half the
two-edge cycle weight divided by the stage logarithm. -/
theorem fixedCyclicUpperCoefficient_two_actions (hCard : 0 < Fintype.card B.coreActions)
    (a b : B.coreActions) (hab : a ≠ b) (hAll : ({a,b} : Set B.coreActions) = Set.univ) :
    B.fixedCyclicUpperCoefficient hCard =
      (M.transition a.val b.val+M.transition b.val a.val)/(2*Real.log 2) := by
  have hc : Fintype.card B.coreActions = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_two_iff.mpr ⟨a,b,hab,hAll⟩
  rw [fixedCyclicUpperCoefficient,minimumHamiltonianWeight_two_actions _ hCard a b hab hAll,hc]
  norm_num
  ring

/-- Theorem 3 for the same infimum over actual fixed-price tests used
in the cyclic converse. -/
theorem fixedExcess_two_action_limit_of_scaleOne (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (hCard : 0 < Fintype.card B.coreActions)
    (a b : B.coreActions) (hab : a ≠ b) (hAll : ({a,b} : Set B.coreActions) = Set.univ)
    (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a))
    (X : ℝ → M.fixedPriceModel.OperationalTest) (C : ℝ)
    (hX : ∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
      (X L).integrableCost a₀ 1 ∧
      (X L).fixedCost a₀ i ≤ L/B.rate+B.fixedCyclicUpperCoefficient hCard*Real.log (Real.log L)+C) :
    Tendsto (fun α => M.fixedExcess a₀ label i B.rate α/switchingScale α) (𝓝[>] (0:ℝ))
      (𝓝 ((M.transition a.val b.val+M.transition b.val a.val)/(2*Real.log 2))) := by
  apply B.fixedExcess_two_action_limit_of_operational_family a₀ label hLabel a b hab hAll hBE hThird
    (fun L => (X L).fromFixedPriceModel) C
  filter_upwards [hX] with L hL
  have he := B.fixedCyclicUpperCoefficient_two_actions hCard a b hab hAll
  refine ⟨hL.1,(X L).fromFixedPriceModel_integrable a₀ i hL.2.1,?_⟩
  exact ((X L).fromFixedPriceModel_cost a₀ i).trans_le (by simpa only [he] using hL.2.2)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedCyclic_converse_extended,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedCyclic_thirdMoment_of_exp,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedCyclic_physical_family_of_scaleOne,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedCyclic_operational_bounds_of_scaleOne,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedCyclicUpperCoefficient_two_actions,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedExcess_two_action_limit_of_scaleOne] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
