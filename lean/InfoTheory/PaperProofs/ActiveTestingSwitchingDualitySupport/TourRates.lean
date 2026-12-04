module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourAllocation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)

theorem tourFallback_cost_le {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) {L sMax wMax : ℝ}
    (hL : 1 ≤ L) (hs : ∀ a, M.sampling a ≤ sMax) (hw : ∀ a b, M.κ*M.transition a b ≤ wMax)
    (a : A) :
    let xs := AdaptiveTree.tourFallback (A := A) q L
    actionCost M.sampling (M.price L) a (listedSchedule a₀ xs) xs.length/L ≤
      (Fintype.card A:ℝ)*((2/(-Real.log q.toReal)+2)*sMax+wMax) := by
  let xs := (Finset.univ : Finset A).toList
  let K := tourFallbackBudget q L
  let w := M.price L
  let s := M.sampling
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs₀ : 0 ≤ sMax := (M.samplingPositive a).le.trans (hs a)
  change actionCost s w a (listedSchedule a₀ (routeSamples id (fun _ : A => K) xs))
    (routeSamples id (fun _ : A => K) xs).length/L ≤ _
  rw [listedSchedule_cost,routeSamples_sum,routeSamples_switchCost id
    (fun _ : A => K) xs w (M.price_diagonal L) a (fun _ _ => tourFallbackBudget_pos _ _)]
  have hsample : ((xs.map fun a => (K:ℝ)*s (id a)).sum) ≤ (K:ℝ)*sMax*(Fintype.card A:ℝ) := by
    calc
      _ ≤ (xs.map fun _ => (K:ℝ)*sMax).sum :=
        List.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hs b) (Nat.cast_nonneg K)
      _ = _ := by simp [xs,nsmul_eq_mul,mul_comm]
  have hswitch := directedSwitchCost_le_const w a (xs.map id)
    (C := wMax*L) (fun b c => mul_le_mul_of_nonneg_right (hw b c) hLp.le)
  have hxlen : xs.length = Fintype.card A := by simp [xs]
  simp only [List.map_id,hxlen] at hswitch ⊢
  have hK := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tourFallback_count_upper hq hql hL) hs₀)
      (show 0 ≤ (Fintype.card A:ℝ) by positivity)
  change (K:ℝ)*sMax*(Fintype.card A:ℝ) ≤
    (2/(-Real.log q.toReal)+2)*L*sMax*(Fintype.card A:ℝ) at hK
  apply (div_le_iff₀ hLp).mpr
  nlinarith only [hsample,hswitch,hK]

variable {R : Type u} {Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]

theorem tour_leaf_failure_le {L ε B v : ℝ} (hL : 0 < L) (he : 0 < ε) (hB : 0 ≤ B)
    (hv : 0 ≤ v)
    (hVar : ∀ i j a, variance (llr (M.law i a) (M.law j a)) (M.law i a) ≤ v)
    {q : ℝ≥0∞} (initial : H) (label : H → ℕ) (tr : CausalTrace Ω R Y)
    (seed : Measure R) [IsProbabilityMeasure seed]
    (i : H)
    (hThreshold : AdaptiveTree.tourThreshold (H := H) L + ε*L/2 ≤ (1+ε)*L)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw :
      let T := t.deploy (t.tourCount q ε L) (AdaptiveTree.tourFallback q L) initial
        (AdaptiveTree.tourThreshold (H := H) L)
      tr.HasCausalLaw μ ((T.controller M.law initial label).policy seed) (M.law i))
    (hLength :
      let T := t.deploy (t.tourCount q ε L) (AdaptiveTree.tourFallback q L) initial
        (AdaptiveTree.tourThreshold (H := H) L)
      (T.blockTime i (t.topology.path i).length:ℝ) ≤ B*L) :
    μ.real (M.leafFailure t (t.tourCount q ε L) (AdaptiveTree.tourFallback q L) initial
      (AdaptiveTree.tourThreshold (H := H) L) label tr seed i) ≤
        (Fintype.card H:ℝ)*(4*v*B/ε^2)/L := by
  classical
  let F := AdaptiveTree.tourFallback (A := A) q L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let T := t.deploy (t.tourCount q ε L) F initial th
  let k := (t.topology.path i).length
  let n := T.blockTime i k
  have hGap : 0 < ε*L/2 := by positivity
  have hMean (j : H) (hij : i ≠ j) : th + ε*L/2 ≤
      ∑ l ∈ Finset.range n, M.divergence (listedSchedule a₀ (T.samples i k) l) i j := by
    refine hThreshold.trans ?_
    have h := tree_route_mean_score_ge t M.divergence_nonneg i j hij hL.le he.le (tourProbeBudget q L)
    change (1+ε)*L ≤ ∑ l ∈ Finset.range n,
      M.divergence (listedSchedule a₀ (T.samples i k) l) i j
    dsimp only [n,k,T,TreeControllerPlan.blockTime,TreeControllerPlan.samples,AdaptiveTree.deploy]
    simp only [List.take_length]
    exact h
  have hR (j : {j // j ≠ i}) :
      μ.real (M.leafFailureComparison t (t.tourCount q ε L) F initial th label tr seed i j.val) ≤
        (4*v*B/ε^2)/L := by
    have hf := M.leafFailure_comparison_bound t (t.tourCount q ε L) F initial th label tr seed
      i j.val hLaw hGap hv (hVar i j.val) (hMean j.val j.property.symm)
    refine hf.trans ?_
    have hlen : (n:ℝ) ≤ B*L := hLength
    change v*n/(ε*L/2)^2 ≤ _
    calc
      _ ≤ v*(B*L)/(ε*L/2)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hv) (sq_nonneg _)
      _ = _ := by field_simp [he.ne',hL.ne']; ring
  unfold leafFailure
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun j _ => hR j)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : (Fintype.card {j // j ≠ i}:ℝ) ≤ (Fintype.card H:ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective
  have hCoeff : 0 ≤ (4*v*B/ε^2)/L := by positivity
  calc
    _ ≤ (Fintype.card H:ℝ)*((4*v*B/ε^2)/L) := mul_le_mul_of_nonneg_right hCard hCoeff
    _ = _ := (mul_div_assoc _ _ _).symm

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
