module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourOutcomes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ScheduledLeaf

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [Fintype A] [DecidableEq H]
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

def leafFailureComparison (i j : H) : Set Ω :=
  let k := (t.topology.path i).length
  let n := (T).blockTime i k
  tr.atTime n ⁻¹' ((p).followedSchedule (listedSchedule a₀ ((T).samples i k)) n ∩
    {x | (p).logLikelihood (M.law i) (M.law j) n x ≤ threshold})

theorem measurableSet_leafFailureComparison (i j : H) :
    MeasurableSet (M.leafFailureComparison t count fallback initial threshold label tr seed i j) :=
  tr.measurable_atTime _ (((p).measurableSet_followedSchedule _ _).inter
    (measurableSet_le ((p).measurable_logLikelihood _ _ _) measurable_const))

def leafFailure (i : H) : Set Ω :=
  ⋃ j : {j // j ≠ i}, M.leafFailureComparison t count fallback initial threshold label tr seed i j.val

theorem measurableSet_leafFailure (i : H) :
    MeasurableSet (M.leafFailure t count fallback initial threshold label tr seed i) :=
  MeasurableSet.iUnion fun j =>
    M.measurableSet_leafFailureComparison t count fallback initial threshold label tr seed i j.val

theorem leafFailure_comparison_bound {μ : Measure Ω}
    (i j : H) (hLaw : tr.HasCausalLaw μ p (M.law i)) {gap v : ℝ} (hGap : 0 < gap) (hv : 0 ≤ v)
    (hVar : ∀ a, variance (llr (M.law i a) (M.law j a)) (M.law i a) ≤ v)
    (hMean : let k := (t.topology.path i).length
      let n := (T).blockTime i k
      threshold+gap ≤ ∑ l ∈ Finset.range n,
        M.divergence (listedSchedule a₀ ((T).samples i k) l) i j) :
    μ.real (M.leafFailureComparison t count fallback initial threshold label tr seed i j) ≤
      v*((T).blockTime i (t.topology.path i).length)/gap^2 := by
  let k := (t.topology.path i).length
  let n := (T).blockTime i k
  let E := (p).followedSchedule (listedSchedule a₀ ((T).samples i k)) n ∩
    {x | (p).logLikelihood (M.law i) (M.law j) n x ≤ threshold}
  have hE : MeasurableSet E := ((p).measurableSet_followedSchedule _ _).inter
      (measurableSet_le ((p).measurable_logLikelihood _ _ _) measurable_const)
  change μ.real (tr.atTime n ⁻¹' E) ≤ _
  have he : μ.real (tr.atTime n ⁻¹' E) = ((p).historyLaw (M.law i) n).real E := by
    unfold Measure.real
    rw [← Measure.map_apply (tr.measurable_atTime n) hE,hLaw.map_atTime]
  rw [he]
  exact (p).historyLaw_scheduled_leaf_failure_le (M.law i) (M.law j)
    (M.absolutelyContinuous i j) (M.logRatioL2 i j) hv hVar _ _ hE
    Set.inter_subset_left hGap hMean (fun _ hx => hx.2)

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
