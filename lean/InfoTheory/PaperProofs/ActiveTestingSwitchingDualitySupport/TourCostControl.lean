module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourLeafCosts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourReportGuarantee

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y Ω : Type u} [Fintype H] [Fintype A] [DecidableEq H]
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

def plannedNormalizedCost (L : ℝ) (i : H) : ℝ :=
  let samples := (T).samples i (t.topology.path i).length
  actionCost M.sampling (M.price L) a₀ (listedSchedule a₀ samples) samples.length/L

/-- A realized traversal following its intended route incurs exactly
the planned list cost if the leaf confirms, and exactly one appended
batch's cost if it does not. -/
theorem cost_after_intended_route (i : H) (ω : Ω) {L : ℝ} (hL : 0 < L)
    (hc : ∀ u, 0 < count u) (B : ℝ)
    (hBatch : ∀ a, actionCost M.sampling (M.price L) a (listedSchedule a₀ fallback)
      fallback.length / L ≤ B)
    (hIntended : ∀ k < (t.topology.path i).length,
      (T).followsThrough M.law initial label tr ω i k ∧
        (T).atRouteBlock M.law initial label tr ω i k) :
    M.normalizedCost tr p d a₀ L ω ≤ M.plannedNormalizedCost t count fallback initial threshold L i +
      (M.leafFailure t count fallback initial threshold label tr seed i).indicator (fun _ => B) ω := by
  let K := (t.topology.path i).length
  let k := K-1
  have hK : 0 < K := t.topology.path_length_pos i
  have hk : k+1 = K := by omega
  obtain ⟨hBefore,hAt⟩ := hIntended k (by omega)
  let n := (T).blockTime i (k+1)
  let act := fun l => (p).next l (tr.atTime l ω)
  let samples := (T).samples i (k+1)
  let s := M.sampling
  let w := M.price L
  let E := M.leafFailure t count fallback initial threshold label tr seed i
  let score := (T).stepScore M.law ((T).state M.law initial label tr ω (n-1),
    (tr.atTime (n-1+1) ω).2)
  obtain ⟨hPath,j,hj,hout⟩ :=
    t.intended_leaf_outcome count fallback initial threshold M.law label tr i ω hc k hk hBefore hAt
  have hcost : M.plannedNormalizedCost t count fallback initial threshold L i =
      actionCost s w a₀ (listedSchedule a₀ samples) n / L := by
    unfold plannedNormalizedCost
    dsimp only [samples,n,s,w]
    rw [hk]
    rfl
  have hB : 0 ≤ B := (div_nonneg (CausalTrace.actionCost_nonneg _ _ _ _ _
    (fun a => (M.samplingPositive a).le) (M.price_nonneg hL.le)) hL.le).trans (hBatch a₀)
  cases hVer : t.topology.verifyLeaf threshold j k score with
  | some h =>
    change (T).state M.law initial label tr ω n =
      (match t.topology.verifyLeaf threshold j k score with
       | some u => (.inr (.inr u),score)
       | none => (.inr (.inl fallback.length),fun _ => 0)) at hout
    rw [hVer] at hout
    have ht := ((T).stopped_of_followsThrough M.law initial label tr ω hPath
      (congrArg Prod.fst hout)).1
    change actionCost s w a₀ act ((d).time ω)/L ≤ _+E.indicator (fun _ => B) ω
    change (d).time ω = n at ht
    have hExact : actionCost s w a₀ act n =
        actionCost s w a₀ (listedSchedule a₀ samples) n :=
      actionCost_congr_before s w a₀ hPath.1
    rw [ht,hExact,hcost]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hB) ω)
  | none =>
    have hn : 0 < n := by
      dsimp only [n]
      rw [(T).blockTime_succ i (by omega : k < K)]
      exact Nat.add_pos_right _ (hc _)
    have hFail : ω ∈ E := by
      by_contra hNo
      have hTrue : i ∈ t.topology.branchPool j (k+1) := (t.topology.mem_branchPool).mpr hj.symm
      have h' : TreeTopology.verifyScore threshold score i := by
        intro b hb
        have hs := (T).followsThrough_score M.law initial label tr ω seed hPath hn i b
        change score (i,b) = (p).logLikelihood (M.law i) (M.law b) n (tr.atTime n ω) at hs
        change threshold ≤ score (i,b)
        rw [hs]
        apply le_of_not_gt
        intro hWrong
        apply hNo
        refine Set.mem_iUnion.mpr ⟨⟨b,hb⟩,?_⟩
        have hSch := (T).followsThrough_schedule M.law initial label tr ω seed hPath
        have hMark : tr.atTime n ω ∈ (p).followedSchedule (listedSchedule a₀ samples) n ∩
            {x | (p).logLikelihood (M.law i) (M.law b) n x ≤ threshold} := ⟨hSch,hWrong.le⟩
        let Event (m : ℕ) : Prop :=
          let time := (T).blockTime i m
          tr.atTime time ω ∈ (p).followedSchedule
            (listedSchedule a₀ ((T).samples i m)) time ∩
            {x | (p).logLikelihood (M.law i) (M.law b) time x ≤ threshold}
        exact Eq.mp (congrArg Event hk) hMark
      exact (t.topology.verifyLeaf_ne_none threshold j k score hTrue h') hVer
    change (T).state M.law initial label tr ω n =
      (match t.topology.verifyLeaf threshold j k score with
       | some u => (.inr (.inr u),score)
       | none => (.inr (.inl fallback.length),fun _ => 0)) at hout
    rw [hVer] at hout
    have hEntry : ((T).state M.law initial label tr ω n).1 = .inr (.inl fallback.length) :=
      congrArg Prod.fst hout
    have ht := ((T).stopped_after_fallback M.law initial label tr ω hEntry hPath.2).1
    have hstream (l : ℕ) (hl : l < n+fallback.length) :
        act l = listedSchedule a₀ (samples++fallback) l := by
      by_cases h : l < n
      · have hAct : act l = listedSchedule a₀ samples l := hPath.1 l h
        rw [hAct]
        exact (congrArg (fun x : Option A => x.getD a₀) (List.getElem?_append_left h)).symm
      · have hge := Nat.le_of_not_gt h
        have hlt : l-n < fallback.length := by omega
        have hAct := (T).fallbackAction_at M.law initial label tr ω seed hEntry hlt
        rw [Nat.add_sub_of_le hge] at hAct
        exact hAct.trans (congrArg (fun x : Option A => x.getD a₀)
          (List.getElem?_append_right hge)).symm
    change actionCost s w a₀ act ((d).time ω)/L ≤ _+E.indicator (fun _ => B) ω
    change (d).time ω = n+fallback.length at ht
    have hCost : actionCost s w a₀ act (n+fallback.length) =
        actionCost s w a₀ (listedSchedule a₀ (samples++fallback)) (samples++fallback).length := by
      have hLen : (samples++fallback).length = n+fallback.length := List.length_append
      rw [hLen]
      exact actionCost_congr_before s w a₀ hstream
    rw [ht,hCost,listedSchedule_cost_append,add_div,hcost,Set.indicator_of_mem hFail]
    exact add_le_add le_rfl (hBatch (samples.getLastD a₀))

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
