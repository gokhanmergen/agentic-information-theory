module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedOperationalDeficit

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The first-order lower bound with a bounded error applies even when
the transverse-noise core is empty. -/
theorem fixed_uniform_lower (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (T : M.OperationalTest) {L : ℝ} (hL : 1 < L)
    (hRel : T.reliable label (Real.exp (-L))) (hCost : T.integrableFixedCost M a₀ i) :
    -(4/B.rate) ≤ T.fixedTransitionCost M a₀ i-L/B.rate := by
  obtain ⟨_,hb⟩ := B.fixed_operational_deficit T a₀ label hLabel L hL hRel hCost
  rw [← zero_sub (4/B.rate)]
  refine (sub_le_sub_right ?_ _).trans hb
  apply integral_nonneg
  intro ω
  unfold cyclicPenalty
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · unfold CausalTrace.stoppedSwitchCost stoppedSum
    exact Finset.sum_nonneg fun _ _ => M.transition_nonneg _ _
  · rw [T.trace.stoppedOutsideCount_eq_card T.policy B.support T.stopped.time ω]
    exact mul_nonneg B.outsideDeficitCoeff_pos.le (Nat.cast_nonneg _)
  · exact Set.indicator_nonneg (fun _ _ => mul_nonneg B.terminalDeficitCoeff_pos.le
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) _

/-- The cyclic lower bound in Theorem 2 under the actual fixed-cost
observation laws. The constants are uniform in the causal policy. -/
theorem fixed_cyclic_converse (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hCore : B.coreActions.Nonempty) (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a)) :
    ∃ C : ℝ, ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      ∀ T : M.OperationalTest, T.reliable label α → T.integrableFixedCost M a₀ i →
        (minimumCycleMean (fun a b : B.coreActions => M.transition a.val b.val)/Real.log 2) *
          switchingScale α - C*Real.log (switchingScale α) ≤
          T.fixedTransitionCost M a₀ i - Real.log (1/α)/B.rate := by
  obtain ⟨C,hLower⟩ := B.cyclic_penalty_lower hCore hBE hThird B.outsideDeficitCoeff B.terminalDeficitCoeff
    B.outsideDeficitCoeff_pos B.terminalDeficitCoeff_pos
  refine ⟨C+4/B.rate,?_⟩
  have hL : Tendsto (fun α : ℝ => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [Function.comp_def,one_div,Real.log_inv] using h
  have hLog : Tendsto (fun α : ℝ => Real.log (switchingScale α)) (𝓝[>] (0:ℝ)) atTop :=
    Real.tendsto_log_atTop.comp switchingScale_tendsto_atTop
  filter_upwards [hL.eventually hLower,hL.eventually (eventually_gt_atTop (1:ℝ)),
    hLog.eventually (eventually_ge_atTop (1:ℝ)),self_mem_nhdsWithin] with α hA hL₁ hLog₁ hPos
  intro T hT hCost
  let L := Real.log (1/α)
  have hα : 0 < α := hPos
  have hLDef : Real.exp (-L) = α := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hα),one_div,inv_inv]
  have hT' : T.reliable label (Real.exp (-L)) := by simpa only [hLDef] using hT
  let E := {ω | T.stopped.report ω = label i}
  have hE : MeasurableSet E := T.stopped.measurable_report (measurableSet_singleton (label i))
  have hErr : (T.law i).real Eᶜ ≤ Real.exp (-L) := hT' i
  obtain ⟨hI,hCostBound⟩ := B.fixed_operational_deficit T a₀ label hLabel L hL₁ hT' hCost
  have h := hA T.trace T.policy a₀ (T.causal i) T.stopped.time T.stopped.time_slice E hE hErr hI
  have hGap : 0 ≤ 4/B.rate := div_nonneg (by norm_num) B.rate_pos.le
  have hCorrection := mul_le_mul_of_nonneg_left hLog₁ hGap
  have hz : switchingScale α = Real.log (Real.log L) := rfl
  rw [hz] at hLog₁ hCorrection ⊢
  change _ ≤ T.fixedTransitionCost M a₀ i-L/B.rate
  rw [add_mul]
  linarith only [h,hCostBound,hCorrection]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
