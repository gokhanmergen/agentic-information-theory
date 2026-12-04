module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackError

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y Ω : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Ω]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
  (q : ℝ≥0∞) (initial : H) (label : H → ℕ) (tr : CausalTrace Ω R Y)
  (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => M.fixedFallbackPlan t q initial
local notation "p" => fun L => FiniteController.policy (TreeControllerPlan.controller (T L) M.law initial label) seed
local notation "d" => fun L => FiniteController.stopped (TreeControllerPlan.controller (T L) M.law initial label) tr
local notation "C" => fun L => M.normalizedCost tr (p L) (d L) a₀ 1

private def fixedFallbackPlanned (L : ℝ) (i : H) : ℝ :=
  M.plannedNormalizedCost t (t.tourCount q (fixedFallbackInflation L) L)
    (AdaptiveTree.tourFallback q L) initial (AdaptiveTree.tourThreshold (H := H) L) 1 i

local notation "P" => M.fixedFallbackPlanned t q initial

omit [DecidableEq A] in
private theorem fixedFallback_cost_on_route {L : ℝ} {i : H} {ω : Ω}
    (h : (T L).followsThrough M.law initial label tr ω i (t.topology.path i).length) :
    P L i ≤ C L ω := by
  let k := (t.topology.path i).length
  let n := (T L).blockTime i k
  let controller : FiniteController R Y (TreePhase H × TreeScore H) A :=
    (T L).controller M.law initial label
  have hTime : n ≤ (d L).time ω := by
    by_contra! hh
    let z : controller.rule.terminates tr := ⟨ω,controller.trajectory_terminates tr ω⟩
    have hAnn := Nat.find_spec (controller.rule.exists_announcement tr z)
    change (controller.rule.announce ((d L).time ω) (tr.atTime ((d L).time ω) ω)) ≠ 0 at hAnn
    apply hAnn
    obtain ⟨j,b,r,hState⟩ := h.2 ((d L).time ω) hh
    change (T L).announcement label ((T L).state M.law initial label tr ω ((d L).time ω)) = 0
    simp [TreeControllerPlan.announcement,hState]
  have hAct : actionCost M.sampling (M.price 1) a₀ (fun l => (p L).next l (tr.atTime l ω)) n =
      P L i := by
    change _ = actionCost M.sampling (M.price 1) a₀
      (listedSchedule a₀ ((T L).samples i k)) n / 1
    rw [div_one]
    apply actionCost_congr_before
    intro l hl
    exact h.1 l hl
  rw [← hAct]
  change actionCost _ _ _ _ n ≤ actionCost _ _ _ _ ((d L).time ω) / 1
  rw [div_one]
  unfold actionCost
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTime)
  intro a _ _
  unfold stepCost
  exact add_nonneg (M.samplingPositive _).le (M.price_nonneg zero_le_one _ _)

private theorem fixedFallback_expected_lower {L : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (i : H) (hLaw : tr.HasCausalLaw μ (p L) (M.law i))
    (hInt : Integrable (C L) μ) :
    let E := M.badBranch t (t.tourCount q (fixedFallbackInflation L) L)
      (AdaptiveTree.tourFallback q L) initial (AdaptiveTree.tourThreshold (H := H) L) label tr seed i
    (1-μ.real E)*P L i ≤ ∫ ω, C L ω ∂μ := by
  let co := t.tourCount q (fixedFallbackInflation L) L
  let F := AdaptiveTree.tourFallback (A := A) q L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let E := M.badBranch t co F initial th label tr seed i
  have hE : MeasurableSet E := M.measurableSet_badBranch t co F initial th label tr seed i
  have hIntended := M.ae_intended_route_of_no_badBranch t co F initial th label tr seed i hLaw
    (t.tourCount_pos q _ L)
  have hAE : ∀ᵐ ω ∂μ, Eᶜ.indicator (fun _ => P L i) ω ≤ C L ω := by
    filter_upwards [hIntended] with ω hGood
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (fun hn : ω ∈ Eᶜ => hn hω)]
      exact M.normalizedCost_nonneg tr (p L) (d L) a₀ 1 zero_le_one ω
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from hω)]
      let k := (t.topology.path i).length - 1
      have hn := t.topology.path_length_pos i
      have hk : k+1 = (t.topology.path i).length := by dsimp [k]; omega
      obtain ⟨hBefore,hAt⟩ := hGood hω k (by omega)
      apply M.fixedFallback_cost_on_route t q initial label tr seed
      rw [← hk]
      exact (T L).followsThrough_next M.law initial label tr ω (by exact Nat.lt_of_succ_le hk.le)
        hBefore hAt
  have he := integral_mono_ae ((integrable_const _).indicator hE.compl) hInt hAE
  rwa [integral_indicator_const _ hE.compl, measureReal_compl hE, probReal_univ, smul_eq_mul] at he

set_option maxHeartbeats 600000 in
/-- Fixed-price expected costs converge to the LP sampling objective,
uniformly in the fresh trace laws. The upper error terms are the price of
a correction batch times its leaf-failure probability and the cost cap
times the probability of selecting a wrong route. -/
theorem eventually_fixedFallback_expected (hq : 0 < q) (hql : q < 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a →
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q^2)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (R Ω : Type u) [MeasurableSpace R] [MeasurableSpace Ω]
      (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]
      (i : H) (μ : Measure Ω) [IsProbabilityMeasure μ],
      let controller := (T L).controller (R := R) M.law initial label
      let policy := controller.policy seed
      let cost := M.normalizedCost tr policy (controller.stopped tr) a₀ 1
      tr.HasCausalLaw μ policy (M.law i) →
      Integrable cost μ ∧ |(∫ ω, cost ω ∂μ) / L - M.plannedSampling t i| < η := by
  classical
  obtain ⟨B,hB,hCap⟩ := M.exists_fixedFallback_duration t hq hql initial
  let sMax := ∑ a, M.sampling a
  let wMax := ∑ ab : A×A, M.κ*M.transition ab.1 ab.2
  let f (x : H×H×A) := |variance (llr (M.law x.1 x.2.2) (M.law x.2.1 x.2.2)) (M.law x.1 x.2.2)|
  let v := ∑ x, f x
  let C₀ := B*(sMax+wMax)
  let m := (Fintype.card H:ℝ)
  let K (i : H) := ((t.topology.path i).length:ℝ)*m
  let pr (L : ℝ) (i : H) := K i * ((L+1)^4)⁻¹
  let E (L : ℝ) := (m*(4*v*B))*(fixedFallbackInflation L ^ 2 * L)⁻¹
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs₀ : 0 ≤ sMax := Finset.sum_nonneg fun a _ => (M.samplingPositive a).le
  have hw₀ : 0 ≤ wMax := Finset.sum_nonneg fun a _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hB (add_nonneg hs₀ hw₀)
  have hVar (i j : H) (a : A) : variance (llr (M.law i a) (M.law j a)) (M.law i a) ≤ v :=
    (le_abs_self _).trans (Finset.single_le_sum (f := f) (fun k _ => abs_nonneg _)
      (Finset.mem_univ (i,j,a)))
  have hs (a : A) : M.sampling a ≤ sMax :=
    Finset.single_le_sum (fun b _ => (M.samplingPositive b).le) (Finset.mem_univ a)
  have hw (a b : A) : M.κ*M.transition a b ≤ wMax :=
    Finset.single_le_sum (f := fun c : A×A => M.κ*M.transition c.1 c.2)
      (fun c _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)) (Finset.mem_univ (a,b))
  have hPr (i : H) : Tendsto (fun L => pr L i) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
    have ht := (hInv.pow 4).const_mul (K i)
    simpa only [pr, id_eq, Function.comp_def, inv_pow, zero_pow (by norm_num : (4:ℕ) ≠ 0), mul_zero] using ht
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,mul_zero] using fixedFallback_chebyshev_tendsto.const_mul (m*(4*v*B))
  have hP (i : H) : Tendsto (fun L => P L i/L) atTop (𝓝 (M.plannedSampling t i)) :=
    M.fixedFallback_planned_cost_tendsto t hq hql initial i
  have hLo : ∀ᶠ L : ℝ in atTop, ∀ i, M.plannedSampling t i-η < (1-pr L i)*(P L i/L) := by
    refine eventually_all.mpr fun i => ?_
    have hLim : Tendsto (fun L => (1-pr L i)*(P L i/L)) atTop (𝓝 (M.plannedSampling t i)) := by
      simpa only [sub_zero,one_mul] using ((hPr i).const_sub 1).mul (hP i)
    exact hLim.eventually (Ioi_mem_nhds (sub_lt_self _ hη))
  have hHi : ∀ᶠ L : ℝ in atTop, ∀ i, P L i/L+C₀*E L+C₀*pr L i < M.plannedSampling t i+η := by
    refine eventually_all.mpr fun i => ?_
    have hLim : Tendsto (fun L => P L i/L+C₀*E L+C₀*pr L i) atTop (𝓝 (M.plannedSampling t i)) := by
      simpa only [mul_zero,add_zero] using ((hP i).add (hE.const_mul C₀)).add ((hPr i).const_mul C₀)
    exact hLim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη))
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_fixedFallback_threshold (H := H),hLo,hHi]
    with L hL hTh hLower hUpper
  intro R Ω _ _ tr seed _ i μ _
  dsimp only
  intro hLaw
  let ctl := (T L).controller (R := R) M.law initial label
  let cost := M.normalizedCost tr (ctl.policy seed) (ctl.stopped tr) a₀ 1
  change Integrable cost μ ∧ |(∫ ω, cost ω ∂μ)/L - M.plannedSampling t i| < η
  let co := t.tourCount q (fixedFallbackInflation L) L
  let F := AdaptiveTree.tourFallback (A := A) q L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let Branch := M.badBranch t co F initial th label tr seed i
  let Leaf := M.leafFailure t co F initial th label tr seed i
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hCost : Integrable cost μ :=
    M.deployed_cost_integrable t co F initial th label tr seed zero_lt_one hs hw
  have hBranch : μ.real Branch ≤ pr L i :=
    M.fixedFallback_badBranch_le t q initial label tr seed hq hql hAff hp.le i hLaw
  have hLeaf : μ.real Leaf ≤ E L := by
    have he := M.tour_leaf_failure_le t hp (fixedFallbackInflation_pos hp) hB hv hVar (q := q)
      initial label tr seed i hTh hLaw ((hCap L hL).2 i)
    refine he.trans_eq ?_
    dsimp only [E,m]
    have hInfl := (fixedFallbackInflation_pos hp).ne'
    field_simp [hInfl,hp.ne']
  have hBound : ((T L).durationBound initial:ℝ)*(sMax+wMax) ≤ C₀*L := by
    unfold C₀
    rw [mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (hCap L hL).1 (add_nonneg hs₀ hw₀)
  have hBatch (a : A) : actionCost M.sampling (M.price 1) a (listedSchedule a₀ F) F.length / 1 ≤ C₀*L := by
    rw [div_one]
    refine (actionCost_le_uniform M.sampling (M.price 1) a (listedSchedule a₀ F) F.length
      (fun a b => add_le_add (hs b) (by simpa [price] using hw a b))).trans ?_
    apply (mul_le_mul_of_nonneg_right _ (add_nonneg hs₀ hw₀)).trans hBound
    have hn : F.length ≤ (T L).durationBound initial := by
      change (T L).fallback.length ≤ _
      unfold TreeControllerPlan.durationBound
      omega
    exact_mod_cast hn
  refine ⟨hCost,abs_lt.mpr ⟨?_,?_⟩⟩
  · have hP₀ : 0 ≤ P L i := div_nonneg (CausalTrace.actionCost_nonneg _ _ _ _ _
      (fun a => (M.samplingPositive a).le) (M.price_nonneg zero_le_one)) zero_le_one
    have hLow := M.fixedFallback_expected_lower t q initial label tr seed i hLaw hCost
    change (1-μ.real Branch)*P L i ≤ _ at hLow
    have hh := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left hBranch 1) hP₀).trans hLow) hp.le
    rw [mul_div_assoc] at hh
    linarith only [hLower i,hh]
  · have hUp := M.deployed_expected_cost_le t co F initial th label tr seed i hLaw
      (t.tourCount_pos q _ L) zero_lt_one hs hw hBatch
    simp only [div_one] at hUp
    have hU' : (∫ ω, cost ω ∂μ) ≤ P L i+(C₀*L)*(E L)+(C₀*L)*pr L i :=
      hUp.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hLeaf (mul_nonneg hC₀ hp.le)))
        (mul_le_mul hBound hBranch ENNReal.toReal_nonneg (mul_nonneg hC₀ hp.le)))
    have hh := div_le_div_of_nonneg_right hU' hp.le
    rw [add_div,add_div,mul_right_comm C₀ L,mul_right_comm C₀ L,
      mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_right₀ _ hp.ne'] at hh
    linarith only [hUpper i,hh]

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
