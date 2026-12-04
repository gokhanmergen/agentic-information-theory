module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackTopology
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y]

/-- Relative dwell inflation for a margin of order `L^(3/4)`. -/
def fixedFallbackInflation (L : ℝ) : ℝ := L ^ (-(1/4 : ℝ))

theorem fixedFallbackInflation_pos {L : ℝ} (hL : 0 < L) :
    0 < fixedFallbackInflation L := Real.rpow_pos_of_pos hL _

theorem fixedFallbackInflation_le_one {L : ℝ} (hL : 1 ≤ L) :
    fixedFallbackInflation L ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

theorem fixedFallbackInflation_tendsto :
    Tendsto fixedFallbackInflation atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

theorem fixedFallback_margin {L : ℝ} (hL : 0 < L) :
    fixedFallbackInflation L * L = L ^ (3/4 : ℝ) := by
  unfold fixedFallbackInflation
  nth_rw 2 [← Real.rpow_one L]
  rw [← Real.rpow_add hL]
  norm_num

omit [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem eventually_fixedFallback_threshold :
    ∀ᶠ L : ℝ in atTop, AdaptiveTree.tourThreshold (H := H) L +
      fixedFallbackInflation L * L / 2 ≤ (1+fixedFallbackInflation L)*L := by
  have hPow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).eventually_ge_atTop
    (2 * Real.log (2*(Fintype.card H:ℝ)))
  filter_upwards [hPow, eventually_ge_atTop (1:ℝ)] with L hL hL'
  rw [AdaptiveTree.tourThreshold, add_mul, one_mul, fixedFallback_margin (zero_lt_one.trans_le hL')]
  linarith

theorem fixedFallback_chebyshev_tendsto :
    Tendsto (fun L : ℝ => (fixedFallbackInflation L ^ 2 * L)⁻¹) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hp : 0 < L := zero_lt_one.trans_le hL
  unfold fixedFallbackInflation
  have hs : (L ^ (-(1/4:ℝ))) ^ (2:ℕ) = L ^ (-(1/2:ℝ)) := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hprod : L ^ (-(1/2:ℝ)) * L = L ^ (1/2:ℝ) := calc
    _ = L ^ (-(1/2:ℝ)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num
  rw [hs, hprod, Real.rpow_neg hp.le]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)

theorem exists_fixedFallback_duration {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) (initial : H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L ≥ 1,
      let T := t.deploy (t.tourCount q (fixedFallbackInflation L) L)
        (AdaptiveTree.tourFallback q L) initial (AdaptiveTree.tourThreshold (H := H) L)
      ((T.durationBound initial:ℝ) ≤ B*L) ∧
        ∀ i, (T.blockTime i (t.topology.path i).length:ℝ) ≤ B*L := by
  obtain ⟨B,hB,hcap⟩ := t.exists_tour_duration_bounds hq hql (ε := 1) zero_le_one initial
  refine ⟨B,hB,fun L hL => ?_⟩
  let c := t.tourCount q (fixedFallbackInflation L) L
  let c' := t.tourCount q 1 L
  let F := AdaptiveTree.tourFallback (A := A) q L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let T := t.deploy c F initial th
  let T' := t.deploy c' F initial th
  have hcount (u : ℕ) : c u ≤ c' u := by
    unfold c c' AdaptiveTree.tourCount inflatedDwellCount
    apply Nat.add_le_add_left (Nat.ceil_mono _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_right (fixedFallbackInflation_le_one hL) 1)
        (zero_le_one.trans hL)) (t.nonnegative u)
  have hsup : T.countBound ≤ T'.countBound := Finset.sup_mono_fun fun u _ => hcount u
  have hpath (i : H) : T.path i = T'.path i := rfl
  have hnode : T.node initial 0 = T'.node initial 0 := congrArg (fun xs => xs[0]?.getD 0) (hpath initial)
  have htime i : T.blockTime i (t.topology.path i).length ≤
      T'.blockTime i (t.topology.path i).length := by
    unfold TreeControllerPlan.blockTime TreeControllerPlan.samples
    rw [hpath, routeSamples_length_eq_sum, routeSamples_length_eq_sum]
    exact List.sum_le_sum fun u _ => hcount u
  have hbound : T.durationBound initial ≤ T'.durationBound initial := by
    unfold TreeControllerPlan.durationBound
    change T.depthBound*(T.countBound+1)+min T.countBound (c (T.node initial 0))+
      F.length+1 ≤ T.depthBound*(T'.countBound+1)+min T'.countBound (c' (T'.node initial 0))+
        F.length+1
    rw [hnode]
    gcongr
    exact hcount _
  exact ⟨(by exact_mod_cast hbound : (T.durationBound initial:ℝ) ≤ T'.durationBound initial).trans
    (hcap L hL).1, fun i => (by exact_mod_cast htime i : (T.blockTime i _:ℝ) ≤ T'.blockTime i _).trans
      ((hcap L hL).2 i)⟩

/-- Dividing the planned fixed-price cost by the confidence parameter
leaves exactly the nominal sampling objective in the limit. -/
theorem fixedFallback_planned_cost_tendsto {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1)
    (initial i : H) :
    Tendsto (fun L : ℝ => M.plannedNormalizedCost t
      (t.tourCount q (fixedFallbackInflation L) L) (AdaptiveTree.tourFallback q L)
      initial (AdaptiveTree.tourThreshold (H := H) L) 1 i / L) atTop (𝓝 (M.plannedSampling t i)) := by
  let P := t.topology.path i
  let s := M.sampling
  let w := M.price 1
  let g := (P.map fun u => s (t.topology.action u)).sum
  let S := M.plannedSampling t i
  let W := directedSwitchCost w a₀ (P.map t.topology.action)
  let c := fun L => t.tourCount q (fixedFallbackInflation L) L
  let f := fun L => M.plannedNormalizedCost t (c L) (AdaptiveTree.tourFallback q L)
    initial (AdaptiveTree.tourThreshold (H := H) L) 1 i / L
  have hForm (L : ℝ) :
      f L = ((P.map fun u => (c L u:ℝ) * s (t.topology.action u)).sum + W) / L := by
    dsimp only [f,plannedNormalizedCost, TreeControllerPlan.samples, AdaptiveTree.deploy]
    rw [List.take_length, div_one, listedSchedule_cost, routeSamples_sum, routeSamples_switchCost
      _ _ _ _ (M.price_diagonal 1) _ (fun u _ => t.tourCount_pos q _ _ u)]
  have hSwitch : ∀ (a : A) (xs : List A), 0 ≤ directedSwitchCost w a xs := by
    intro a xs
    induction xs generalizing a with
    | nil => exact le_rfl
    | cons b bs ih => exact add_nonneg (M.price_nonneg zero_le_one _ _) (ih b)
  have hW : 0 ≤ W := hSwitch _ _
  have hInv : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hProbe : Tendsto (fun L : ℝ => ((tourProbeBudget q L:ℝ)+1)/L) atTop (𝓝 0) := by
    simpa only [← add_div,add_zero] using (tourProbe_ratio_tendsto_zero hq hql).add hInv
  have hCore : Tendsto (fun L : ℝ => (1+fixedFallbackInflation L)*S) atTop (𝓝 S) := by
    simpa only [add_zero,one_mul] using (fixedFallbackInflation_tendsto.const_add 1).mul_const S
  have hLim : Tendsto (fun L : ℝ => (1+fixedFallbackInflation L)*S +
      ((tourProbeBudget q L:ℝ)+1)/L*g + W*(1/L)) atTop (𝓝 S) := by
    simpa only [zero_mul,mul_zero,add_zero] using (hCore.add (hProbe.mul_const g)).add (hInv.const_mul W)
  change Tendsto f atTop (𝓝 S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hCore hLim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hp := zero_lt_one.trans_le hL
    have hE := (fixedFallbackInflation_pos hp).le
    rw [hForm]
    apply (le_div_iff₀ hp).mpr
    refine le_add_of_le_of_nonneg ?_ hW
    have hEq : (1+fixedFallbackInflation L)*S*L =
        (P.map fun u => ((1+fixedFallbackInflation L)*L*t.dwell u) * s (t.topology.action u)).sum := by
      rw [show (1+fixedFallbackInflation L)*S*L = ((1+fixedFallbackInflation L)*L)*S by ring]
      dsimp only [S,plannedSampling,P]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro u _
      ring
    rw [hEq]
    exact List.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
      (inflatedDwellCount_bounds hp.le hE (t.nonnegative u) (tourProbeBudget q L)).1
      (M.samplingPositive _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hp := zero_lt_one.trans_le hL
    have hE := (fixedFallbackInflation_pos hp).le
    rw [hForm]
    apply (div_le_iff₀ hp).mpr
    have hEq : ((1+fixedFallbackInflation L)*S + ((tourProbeBudget q L:ℝ)+1)/L*g +
        W*(1/L))*L = (P.map fun u =>
        ((1+fixedFallbackInflation L)*L)*(s (t.topology.action u)*t.dwell u) +
          ((tourProbeBudget q L:ℝ)+1)*s (t.topology.action u)).sum + W := by
      rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]
      change _ = ((1+fixedFallbackInflation L)*L)*S + ((tourProbeBudget q L:ℝ)+1)*g + W
      field_simp [hp.ne']
    rw [hEq]
    apply add_le_add_left
    apply List.sum_le_sum
    intro u _
    calc
      _ ≤ ((1+fixedFallbackInflation L)*L*t.dwell u+tourProbeBudget q L+1) *
          s (t.topology.action u) := mul_le_mul_of_nonneg_right
        (inflatedDwellCount_bounds hp.le hE (t.nonnegative u) (tourProbeBudget q L)).2
        (M.samplingPositive _).le
      _ = _ := by ring

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
