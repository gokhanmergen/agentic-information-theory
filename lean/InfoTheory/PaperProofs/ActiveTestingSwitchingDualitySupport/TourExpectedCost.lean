module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourCostControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y Ω : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace Ω]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
    (count : ℕ → ℕ) (fallback : List A) (initial : H) (threshold : ℝ)
    (label : H → ℕ) (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => t.deploy count fallback initial threshold
local notation "p" => FiniteController.policy
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) seed
local notation "d" => FiniteController.stopped
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) tr

theorem normalizedCost_bound {L sMax wMax : ℝ} (hL : 0 < L)
    (hs : ∀ a, M.sampling a ≤ sMax) (hw : ∀ a b, M.κ*M.transition a b ≤ wMax) (ω : Ω) :
    M.normalizedCost tr p d a₀ L ω ≤ ((T).durationBound initial : ℝ)*(sMax/L + wMax) := by
  have hCoeff : 0 ≤ sMax + wMax*L := by
    have hs₀ := (M.samplingPositive a₀).le.trans (hs a₀)
    have hza := hw a₀ a₀
    rw [M.transitionZero,mul_zero] at hza
    positivity
  have hcap := (T).stopped_time_le_durationBound M.law initial label tr ω
  have hsum := actionCost_le_uniform M.sampling (M.price L) a₀
    (fun n => (p).next n (tr.atTime n ω)) ((d).time ω)
    (fun a b => add_le_add (hs b) (mul_le_mul_of_nonneg_right (hw a b) hL.le))
  change actionCost _ _ _ _ _ / L ≤ _
  apply (div_le_iff₀ hL).mpr
  refine hsum.trans ?_
  calc
    _ ≤ ((T).durationBound initial : ℝ)*(sMax+wMax*L) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) hCoeff
    _ = _ := by field_simp [hL.ne']

theorem deployed_cost_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {L sMax wMax : ℝ} (hL : 0 < L)
    (hs : ∀ a, M.sampling a ≤ sMax) (hw : ∀ a b, M.κ*M.transition a b ≤ wMax) :
    Integrable (M.normalizedCost tr p d a₀ L) μ := by
  have hm : Measurable (M.normalizedCost tr p d a₀ L) :=
    (tr.measurable_policyCost p M.sampling (M.price L) a₀ (d).time (d).measurable_time
      (measurable_of_countable _) (measurable_of_countable _)).div_const _
  refine (integrable_const (((T).durationBound initial:ℝ)*(sMax/L+wMax))).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (M.normalizedCost_nonneg tr p d a₀ L hL.le ω)]
    exact M.normalizedCost_bound t count fallback initial threshold label tr seed hL hs hw ω

/-- Each expected route cost is the planned cost plus its leaf-failure
charge and its first wrong-branch charge. -/
theorem deployed_expected_cost_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (i : H) (hLaw : tr.HasCausalLaw μ p (M.law i)) (hc : ∀ u, 0 < count u)
    {L sMax wMax B : ℝ} (hL : 0 < L)
    (hs : ∀ a, M.sampling a ≤ sMax) (hw : ∀ a b, M.κ*M.transition a b ≤ wMax)
    (hBatch : ∀ a, actionCost M.sampling (M.price L) a (listedSchedule a₀ fallback)
      fallback.length/L ≤ B) :
    (∫ ω, M.normalizedCost tr p d a₀ L ω ∂μ) ≤
      M.plannedNormalizedCost t count fallback initial threshold L i +
        B * μ.real (M.leafFailure t count fallback initial threshold label tr seed i) +
        (((T).durationBound initial:ℝ)*(sMax/L+wMax)) *
          μ.real (M.badBranch t count fallback initial threshold label tr seed i) := by
  let E := M.leafFailure t count fallback initial threshold label tr seed i
  let F := M.badBranch t count fallback initial threshold label tr seed i
  let C := ((T).durationBound initial:ℝ)*(sMax/L+wMax)
  refine integral_cost_with_exceptions μ
    (M.deployed_cost_integrable t count fallback initial threshold label tr seed hL hs hw)
    (M.measurableSet_leafFailure t count fallback initial threshold label tr seed i)
    (M.measurableSet_badBranch t count fallback initial threshold label tr seed i) _ B C ?_
  have hb : 0 ≤ B := (div_nonneg (CausalTrace.actionCost_nonneg _ _ _ _ _
      (fun a => (M.samplingPositive a).le) (M.price_nonneg hL.le)) hL.le).trans (hBatch a₀)
  have hPlan : 0 ≤ M.plannedNormalizedCost t count fallback initial threshold L i :=
    div_nonneg (CausalTrace.actionCost_nonneg _ _ _ _ _
      (fun a => (M.samplingPositive a).le) (M.price_nonneg hL.le)) hL.le
  filter_upwards [M.ae_intended_route_of_no_badBranch t count fallback initial threshold
    label tr seed i hLaw hc] with ω hIntended
  change M.normalizedCost tr p d a₀ L ω ≤ _ + E.indicator (fun _ => B) ω + F.indicator (fun _ => C) ω
  by_cases hω : ω ∈ F
  · rw [Set.indicator_of_mem hω]
    have hc' := M.normalizedCost_bound t count fallback initial threshold label tr seed hL hs hw ω
    exact hc'.trans (le_add_of_nonneg_left (add_nonneg hPlan (indicator_nonneg (fun _ _ => hb) ω)))
  · rw [Set.indicator_of_notMem hω,add_zero]
    exact M.cost_after_intended_route t count fallback initial threshold label tr seed i ω hL hc B
      hBatch (hIntended hω)

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
