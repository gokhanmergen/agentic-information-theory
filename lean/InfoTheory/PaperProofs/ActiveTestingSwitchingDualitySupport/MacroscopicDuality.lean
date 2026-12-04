module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourLimit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CostNormalization

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [Nonempty H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y] (M : MacroscopicExperiment H A Y)

/-- The macroscopic upper bound is achieved by an actual finite
causal test, with the same normalization and worst-case error
constraint as the converse. -/
theorem macroscopic_upper_at_small_error (a₀ : A) (label : H → ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      ∃ c ∈ M.feasibleCosts a₀ label α, c ≤ M.macroTreeValue a₀+e := by
  classical
  letI : MeasurableSpace H := ⊤
  letI : MeasurableSingletonClass H := ⟨fun _ => trivial⟩
  let initial := Classical.choice (inferInstance : Nonempty H)
  have hDist i j (hij : i ≠ j) : ∃ a, 0 < M.divergence a i j := by
    obtain ⟨b,hb⟩ := M.distinguishable i j hij
    exact ⟨b,(M.divergence_pos_iff b i j).mpr hb⟩
  obtain ⟨t,hOpt⟩ := (tree_pruning_and_attainment M.divergence a₀ M.divergence_nonneg hDist
    M.prior M.sampling M.priorPositive M.samplingPositive M.transition M.transition_nonneg
    M.transitionTriangle M.κ M.κPositive.le).2.1
  obtain ⟨q,hq,hql,hAff⟩ := M.exists_affinity_of_distinguishing
  let S := ∑ i, M.prior i*M.plannedSampling t i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (M.priorPositive i).le (M.plannedSampling_nonneg t i)
  let ε := e/(2*(S+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heS : ε*S ≤ e/2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (2*(S+1):ℝ) by positivity)).mpr
    nlinarith only [he,hS]
  have hValue : t.bayesCost M.prior M.sampling M.transition M.κ = M.macroTreeValue a₀ := by
    rw [M.macroTreeValue_eq_tree_objective]
    exact hOpt.csInf_eq.symm
  have hL : Tendsto (fun α => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with α hα
    change 0 < α at hα
    rw [Function.comp_apply,Real.log_div one_ne_zero hα.ne',Real.log_one,zero_sub]
  have hAC := M.traversalTest_expected_atTop t hq hql hAff hε (half_pos he) initial label
  have hRel := M.traversalTest_reliable t hq hql hAff hε.le initial label
  filter_upwards [hL.eventually hAC,hL.eventually hRel,self_mem_nhdsWithin] with α hCost hR hα
  change 0 < α at hα
  let L := Real.log (1/α)
  let X := M.traversalTest t q ε L initial label
  have hEq : Real.exp (-L) = α := by
    rw [show L = Real.log (1/α) from rfl,Real.log_div one_ne_zero hα.ne',
      Real.log_one,zero_sub,neg_neg,Real.exp_log hα]
  have hTest : X.reliable label α := hEq ▸ hR
  refine ⟨X.cost a₀ L,⟨X,hTest,hCost.1,rfl⟩,?_⟩
  have hCost' : X.cost a₀ L ≤ M.macroTreeValue a₀ + ε*S + e/2 := by
    simpa only [hValue,S] using hCost.2
  linarith only [hCost',heS]

/-- The limit for the infimum over normalized policy costs. -/
theorem macroscopic_switching_normalized_tree_duality (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) :
    Tendsto (M.normalizedOptimum a₀ label) (𝓝[>] (0:ℝ))
      (𝓝 (sInf (Set.range fun t : AdaptiveTree M.divergence a₀ =>
        t.bayesCost M.prior M.sampling M.transition M.κ))) := by
  rw [← M.macroTreeValue_eq_tree_objective]
  exact M.macroscopic_limit_of_achievability a₀ label hLabel
    (fun _ he => M.macroscopic_upper_at_small_error a₀ label he)

/-- Theorem 1. The small-error limit of the infimum of the Bayesian cost
of reliable causal stopping strategies, divided by `ln(1/α)`, is the
infimum over all feasible adaptive switching trees. -/
theorem macroscopic_switching_tree_duality (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) :
    Tendsto (fun α => sInf (M.feasibleRawCosts a₀ label α)/Real.log (1/α))
      (𝓝[>] (0:ℝ))
      (𝓝 (sInf (Set.range fun t : AdaptiveTree M.divergence a₀ =>
        t.bayesCost M.prior M.sampling M.transition M.κ))) := by
  apply (M.macroscopic_switching_normalized_tree_duality a₀ label hLabel).congr'
  have hL : Tendsto (fun α => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with α hα
    change 0 < α at hα
    rw [Function.comp_apply,Real.log_div one_ne_zero hα.ne',Real.log_one,zero_sub]
  filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ)),
    M.macroscopic_upper_at_small_error a₀ label zero_lt_one] with α hα hne
  obtain ⟨cost,hCost,_⟩ := hne
  exact M.normalizedOptimum_eq_sInf_raw_div a₀ label (zero_lt_one.trans_le hα) ⟨cost,hCost⟩

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
