module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixRivalProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {J A R Y : Type u} {Ω : Type*} [DecidableEq A] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace Ω] (T : FixedPrefixPlan J A)
  (gain : A → J → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))

local notation "c" => FixedPrefixPlan.controller T gain hg

/-- A rival incurs at most the probe cost plus the full deterministic cap
on the event that the prefix continues after probing. -/
theorem controller_prefix_cost_lintegral_le (tr : CausalTrace Ω R Y) (seed : Measure R)
    [IsProbabilityMeasure seed] (a₀ : A) (s : A → ℝ) (w : A → A → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hUnit : ∀ a b, s b+w a b ≤ W)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫⁻ ω, ENNReal.ofReal (tr.policyCost ((c).policy seed) s w a₀ ((c).stopped tr).time ω) ∂μ) ≤
      ENNReal.ofReal (T.probeActions.length*W) + ENNReal.ofReal (T.globalCap*W) *
        μ {ω | T.probeActions.length < ((c).stopped tr).time ω} := by
  let d := (c).stopped tr
  let E := {ω | T.probeActions.length < d.time ω}
  let c₁ := ENNReal.ofReal (T.probeActions.length*W)
  let c₂ := ENNReal.ofReal (T.globalCap*W)
  have hE : MeasurableSet E := measurableSet_lt measurable_const d.measurable_time
  have hPoint (ω : Ω) :
      ENNReal.ofReal (tr.policyCost ((c).policy seed) s w a₀ d.time ω) ≤
        c₁+E.indicator (fun _ => c₂) ω := by
    have hAll := actionCost_le_uniform s w a₀
      (fun n => ((c).policy seed).next n (tr.atTime n ω)) (d.time ω) hUnit
    by_cases he : ω ∈ E
    · have ht : (d.time ω:ℝ) ≤ T.globalCap := by
        exact_mod_cast T.controller_stops_by_cap gain hg tr ω
      rw [Set.indicator_of_mem he]
      exact (ENNReal.ofReal_le_ofReal (hAll.trans (mul_le_mul_of_nonneg_right ht hW))).trans
        (le_add_of_nonneg_left zero_le)
    · have ht : (d.time ω:ℝ) ≤ T.probeActions.length := by
        have hn : d.time ω ≤ T.probeActions.length := le_of_not_gt he
        exact_mod_cast hn
      rw [Set.indicator_of_notMem he,add_zero]
      exact ENNReal.ofReal_le_ofReal (hAll.trans (mul_le_mul_of_nonneg_right ht hW))
  calc
    _ ≤ ∫⁻ ω, c₁+E.indicator (fun _ => c₂) ω ∂μ := lintegral_mono hPoint
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator hE),lintegral_const,
        lintegral_indicator_const hE,measure_univ,mul_one]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
