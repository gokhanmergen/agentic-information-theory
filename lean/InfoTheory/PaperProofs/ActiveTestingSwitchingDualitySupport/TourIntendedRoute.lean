module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourDeployment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [Fintype A] [DecidableEq H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace Ω]

namespace AdaptiveTree

variable {D : A → H → H → ℝ} {a₀ : A} (t : AdaptiveTree D a₀)
    (count : ℕ → ℕ) (fallback : List A) (initial : H) (threshold : ℝ)
    (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
    (label : H → ℕ) (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => t.deploy count fallback initial threshold
local notation "p" => FiniteController.policy
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M initial label) seed

/-- All possible first wrong branches of the true route are contained
in scheduled pairwise sign-error events. This deterministic statement
uses antisymmetry of the accumulated score at the finitely many planned
branch times. -/
theorem intended_route_reached (i : H) (ω : Ω) (hCount : ∀ v, 0 < count v)
    (hAnti : ∀ k j, let n := (T).blockTime i (k+1)
      (p).logLikelihood (M i) (M j) n (tr.atTime n ω) +
        (p).logLikelihood (M j) (M i) n (tr.atTime n ω) = 0)
    (hSign : ∀ k j, k+1 < (t.topology.path i).length →
        (t.topology.path j).take (k+1) = (t.topology.path i).take (k+1) →
        (t.topology.path j).take (k+2) ≠ (t.topology.path i).take (k+2) →
      let n := (T).blockTime i (k+1)
      tr.atTime n ω ∈ (p).followedSchedule (listedSchedule a₀ ((T).samples i (k+1))) n →
      0 < (p).logLikelihood (M i) (M j) n (tr.atTime n ω)) :
    ∀ k < (t.topology.path i).length,
      (T).followsThrough M initial label tr ω i k ∧
        (T).atRouteBlock M initial label tr ω i k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact (T).atRouteBlock_initial M initial label tr ω i
      ((t.topology.mem_branchPool).mp (t.topology.all_share_root i initial))
      (t.deploy_count count fallback initial threshold i (t.topology.path_length_pos i))
  | succ k ih =>
    intro hk
    have hk' : k < (t.topology.path i).length := by omega
    obtain ⟨hBefore,hAt⟩ := ih hk'
    have hFollow := (T).followsThrough_next M initial label tr ω hk' hBefore hAt
    refine ⟨hFollow,(T).atRouteBlock_next M initial label tr ω hk
      (t.deploy_depth count fallback initial threshold i) t.topology.leaf
      (hCount _) (t.deploy_count count fallback initial threshold i hk) hAt ?_⟩
    intro j hj
    let n := (T).blockTime i (k+1)
    let m := n-1
    let score := (T).stepScore M ((T).state M initial label tr ω m,(tr.atTime (m+1) ω).2)
    have hn : 0 < n := by
      change 0 < (T).blockTime i (k+1)
      rw [(T).blockTime_succ i hk']
      exact Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right (hCount _))
    have hScore a b : score (a,b) = (p).logLikelihood (M a) (M b) n (tr.atTime n ω) :=
      (T).followsThrough_score M initial label tr ω seed hFollow hn a b
    have hi : i ∈ t.topology.branchPool j (k+1) := (t.topology.mem_branchPool).mpr hj.symm
    have hanti b : score (i,b) + score (b,i) = 0 := by
      rw [hScore,hScore]
      exact hAnti k b
    have hWin b (hb : b ∈ t.topology.branchPool j (k+1))
        (hNe : (t.topology.path b).take (k+2) ≠ (t.topology.path i).take (k+2)) :
        0 < score (i,b) := by
      rw [hScore]
      exact hSign k b hk (((t.topology.mem_branchPool).mp hb).trans hj) hNe
        ((T).followsThrough_schedule M initial label tr ω seed hFollow)
    exact t.topology.chooseBranch_correct i j k score hi hanti hWin

/-- Completing the last intended block either reports a hypothesis
certified against all rivals or starts the fresh batch with zero score. -/
theorem intended_leaf_outcome (i : H) (ω : Ω) (hCount : ∀ v, 0 < count v)
    (k : ℕ) (hk : k+1 = (t.topology.path i).length)
    (hBefore : (T).followsThrough M initial label tr ω i k)
    (hAt : (T).atRouteBlock M initial label tr ω i k) :
    let n := (T).blockTime i (k+1)
    let m := n-1
    let score := (T).stepScore M ((T).state M initial label tr ω m,(tr.atTime (m+1) ω).2)
    (T).followsThrough M initial label tr ω i (k+1) ∧
      ∃ j, (t.topology.path j).take (k+1) = (t.topology.path i).take (k+1) ∧
        (T).state M initial label tr ω n =
          match t.topology.verifyLeaf threshold j k score with
          | some l => (.inr (.inr l),score)
          | none => (.inr (.inl fallback.length),fun _ => 0) := by
  dsimp only
  have hk' : k < (t.topology.path i).length := by omega
  have hFollow := (T).followsThrough_next M initial label tr ω hk' hBefore hAt
  obtain ⟨j,hj,hState⟩ := hAt
  let n := (T).blockTime i (k+1)
  have hn : n-1 = (T).blockTime i k + (count ((T).node i k)-1) := by
    dsimp only [n]
    rw [(T).blockTime_succ i hk']
    have hp := hCount ((T).node i k)
    change _ + count ((T).node i k) - 1 = _
    omega
  have ht : n-1+1 = n := by
    have hnPos : 0 < n := by
      change 0 < (T).blockTime i (k+1)
      rw [(T).blockTime_succ i hk']
      exact Nat.add_pos_right _ (hCount _)
    omega
  have hs : ((T).state M initial label tr ω (n-1)).1 = .inl (j,k,1) := by
    rw [hn,(T).state_in_block M initial label tr ω hState]
    · have hp := hCount ((T).node i k)
      have hunit : count ((T).node i k)-(count ((T).node i k)-1) = 1 := by omega
      change (Sum.inl (j,k,count ((T).node i k)-(count ((T).node i k)-1)) : TreePhase H) = .inl (j,k,1)
      rw [hunit]
    · exact Nat.sub_lt (hCount _) (by decide)
  have hTake : (t.topology.path i).take (k+1) = t.topology.path i :=
    List.take_of_length_le hk.symm.le
  have hp : t.topology.path i <+: t.topology.path j := by
    change (t.topology.path j).take (k+1) = (t.topology.path i).take (k+1) at hj
    rw [← hTake,← hj]
    exact List.take_prefix _ _
  have hlen := congrArg List.length (t.topology.leaf i j hp)
  have hout := (T).state_leaf_decision M initial label tr ω hs (by decide) (by
    change ¬(k+1 < (T).depthBound ∧ k+1 < (t.topology.path j).length)
    omega)
  refine ⟨hFollow,j,hj,?_⟩
  exact (congrArg ((T).state M initial label tr ω) ht).symm.trans hout

end AdaptiveTree

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
