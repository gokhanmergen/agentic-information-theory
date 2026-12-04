module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentAcyclic
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostPriceBridge
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCyclicConverse

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y] (M : MacroscopicExperiment H A Y)

/-- The scale previously used for macroscopic pricing plays no role
in the fixed directed-cost test. Choose it equal to one internally. -/
def fixedPriceModel : MacroscopicExperiment H A Y := { M with κ := 1, κPositive := zero_lt_one }

variable {M}

/-- Use the same observations, controller and laws in the original
experiment after internally setting the fixed-price scale to one. -/
def OperationalTest.fromFixedPriceModel (X : M.fixedPriceModel.OperationalTest) : M.OperationalTest where
  Outcomes := X.Outcomes
  Seed := X.Seed
  outcomeMeasurable := X.outcomeMeasurable
  seedMeasurable := X.seedMeasurable
  trace := X.trace
  policy := X.policy
  stopped := X.stopped
  law := X.law
  law_probability := X.law_probability
  causal := X.causal

theorem OperationalTest.fromFixedPriceModel_cost (X : M.fixedPriceModel.OperationalTest) (a₀ : A) (i : H) :
    X.fromFixedPriceModel.fixedTransitionCost M a₀ i = X.fixedCost a₀ i :=
  X.fixedTransitionCost_eq_fixedCost a₀ i rfl

theorem OperationalTest.fromFixedPriceModel_integrable (X : M.fixedPriceModel.OperationalTest)
    (a₀ : A) (i : H) (h : X.integrableCost a₀ 1) :
    X.fromFixedPriceModel.integrableFixedCost M a₀ i :=
  X.integrableFixedCost_of_scaleOne a₀ i rfl h

end MacroscopicExperiment

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

def fixedPriceBasis : FixedChernoffBasis M.fixedPriceModel i where
  support := B.support
  active := B.active
  size := B.size
  square := B.square
  count := B.count
  dual := B.dual
  inverse := B.inverse
  count_positive := B.count_positive
  dual_positive := B.dual_positive
  count_zero := B.count_zero
  tight := B.tight
  primal_slack := B.primal_slack
  dual_tight := B.dual_tight
  dual_slack := B.dual_slack
  inverse_left := B.inverse_left
  inverse_right := B.inverse_right

theorem fixedPriceBasis_rate : B.fixedPriceBasis.rate = B.rate := rfl

theorem fixedPriceBasis_core : B.fixedPriceBasis.core = B.core := rfl

private theorem rate_term_div_multiplier (d : ℝ) {L : ℝ} (hL : L ≠ 0) :
    (L/d)/L = 1/d := by
  calc
    _ = (d⁻¹*L)/L := by rw [div_eq_mul_inv L,mul_comm L]
    _ = _ := by rw [mul_div_cancel_right₀ _ hL,one_div]

/-- A bounded fixed-price upper family translates to the original
experiment, with the same physical switching prices and the same
first-order cost under every hypothesis. -/
theorem exists_fixedAcyclic_physical_family_of_switch_bound (hCoreEmpty : B.core = ∅)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (start : B.support) (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hSwitch : ∀ order : List B.support, order.Nodup → ∀ q : ℝ≥0∞, 0 < q → q < 1 →
      ∃ W ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
        let st := fixedAcyclicStages (order.map Subtype.val)
        ∫ ω, B.fixedPriceBasis.launchPrefixSwitching start st q L a₀ ω
          ∂B.fixedPriceBasis.launchPrefixLaw start st q L i ≤ W) :
    ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧
        (∀ j, (X L).integrableFixedCost M a₀ j) ∧
        (X L).fixedTransitionCost M a₀ i ≤ L/B.rate+C) ∧
      (∀ j : H, Tendsto (fun L : ℝ => (X L).fixedTransitionCost M a₀ j/L) atTop
        (𝓝 (1/M.fixedFallbackRate j))) := by
  obtain ⟨X,C,hC,hRel,hRival,hCost⟩ :=
    B.fixedPriceBasis.exists_fixedAcyclic_deployment_of_switch_bound
      (B.fixedPriceBasis_core.trans hCoreEmpty) hExp start a₀ label hLabel hSwitch
  let Y (L : ℝ) := (X L).fromFixedPriceModel
  have hFamily : ∀ᶠ L : ℝ in atTop, (Y L).reliable label (Real.exp (-L)) ∧
      (∀ j, (Y L).integrableFixedCost M a₀ j) ∧
      (Y L).fixedTransitionCost M a₀ i ≤ L/B.rate+C := by
    filter_upwards [hRel,hCost] with L hRel hCost
    refine ⟨hRel.1,fun j => (X L).fromFixedPriceModel_integrable a₀ j hRel.2,?_⟩
    rw [show (Y L).fixedTransitionCost M a₀ i = (X L).fixedCost a₀ i from
      (X L).fromFixedPriceModel_cost a₀ i]
    simpa only [B.fixedPriceBasis_rate,div_eq_mul_inv,one_div,one_mul] using hCost
  refine ⟨Y,C,hC,hFamily,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    have hLim (D : ℝ) : Tendsto (fun L : ℝ => 1/B.rate+D/L) atTop (𝓝 (1/B.rate)) := by
      have hi : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
      simpa only [div_eq_mul_inv,mul_zero,add_zero,one_mul] using
        (tendsto_const_nhds (x := 1/B.rate)).add (hi.const_mul D)
    have lower (L : ℝ) (hL : 1 < L) (hRel : (Y L).reliable label (Real.exp (-L)))
        (hI : (Y L).integrableFixedCost M a₀ i) :
        L/B.rate+-(4/B.rate) ≤ (Y L).fixedTransitionCost M a₀ i := by
      have hh := B.fixed_uniform_lower a₀ label hLabel (Y L) hL hRel hI
      linarith only [hh]
    change Tendsto (fun L : ℝ => (Y L).fixedTransitionCost M a₀ i/L) atTop (𝓝 (1/B.rate))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hLim (-(4/B.rate))) (hLim C) ?_ ?_
    · filter_upwards [hFamily,eventually_gt_atTop (1:ℝ)] with L hFam hL
      have h := (div_le_div_iff_of_pos_right (zero_lt_one.trans hL)).mpr (lower L hL hFam.1 (hFam.2.1 i))
      rw [add_div,rate_term_div_multiplier B.rate (zero_lt_one.trans hL).ne'] at h
      exact h
    · filter_upwards [hFamily,eventually_gt_atTop (1:ℝ)] with L hFam hL
      have h := (div_le_div_iff_of_pos_right (zero_lt_one.trans hL)).mpr hFam.2.2
      rw [add_div,rate_term_div_multiplier B.rate (zero_lt_one.trans hL).ne'] at h
      exact h
  · exact (hRival ⟨j,hj⟩).congr' (Filter.Eventually.of_forall fun L =>
      congrArg (fun c : ℝ => c/L) ((X L).fromFixedPriceModel_cost a₀ j).symm)

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.OperationalTest.fromFixedPriceModel_cost,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.OperationalTest.fromFixedPriceModel_integrable,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedPriceBasis_rate,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.fixedPriceBasis_core,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_fixedAcyclic_physical_family_of_switch_bound]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
