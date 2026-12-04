module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ControllerTrace
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalPlan

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y H A : Type u} {Ω : Type*}
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] [Countable A]
  [MeasurableSingletonClass A] [MeasurableSpace Ω]

namespace TreeControllerPlan

variable (T : TreeControllerPlan H A)

def samples (i : H) (k : ℕ) : List A := routeSamples T.action T.count ((T.path i).take k)

def blockTime (i : H) (k : ℕ) : ℕ := (T.samples i k).length

theorem samples_append_block (i : H) {k : ℕ} (hk : k < (T.path i).length) :
    T.samples i (k+1) = T.samples i k ++ List.replicate (T.count (T.node i k))
      (T.action (T.node i k)) := by
  simp only [samples,List.take_succ_eq_append_getElem hk,routeSamples,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,node,getElem?_pos (T.path i) k hk,Option.getD_some]

theorem blockTime_succ (i : H) {k : ℕ} (hk : k < (T.path i).length) :
    T.blockTime i (k+1) = T.blockTime i k + T.count (T.node i k) := by
  simp only [blockTime,T.samples_append_block i hk,List.length_append,List.length_replicate]

theorem node_eq_of_take_eq {i j : H} {k : ℕ}
    (h : (T.path i).take (k+1) = (T.path j).take (k+1)) : T.node i k = T.node j k := by
  have h' := congrArg (fun p : List ℕ => p[k]?) h
  simp only [List.getElem?_take_of_succ] at h'
  exact congrArg (fun u : Option ℕ => u.getD 0) h'

variable (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
  (initialRoute : H) (label : H → ℕ)
  (tr : CausalTrace Ω R Y) (ω : Ω)

/-- This invariant records both the physical action schedule up to the
entry time and the branch-label prefix of the controller's current state. -/
def followsThrough (i : H) (n : ℕ) : Prop :=
  (∀ l < T.blockTime i n, T.phaseAction (T.state M initialRoute label tr ω l).1 =
    listedSchedule T.initialAction (T.samples i n) l) ∧
  (∀ l < T.blockTime i n, ∃ j k r, (T.state M initialRoute label tr ω l).1 = .inl (j,k,r))

def atRouteBlock (i : H) (k : ℕ) : Prop :=
  ∃ j, (T.path j).take (k+1) = (T.path i).take (k+1) ∧
    (T.state M initialRoute label tr ω (T.blockTime i k)).1 =
      .inl (j,k,T.count (T.node i k))

theorem atRouteBlock_initial (i : H)
    (hp : (T.path initialRoute).take 1 = (T.path i).take 1)
    (hcount : T.count (T.node i 0) ≤ T.countBound) :
    T.followsThrough M initialRoute label tr ω i 0 ∧
      T.atRouteBlock M initialRoute label tr ω i 0 := by
  refine ⟨⟨?_,?_⟩,initialRoute,hp,?_⟩
  · simp [blockTime,samples,routeSamples]
  · simp [blockTime,samples,routeSamples]
  · have he := T.node_eq_of_take_eq hp
    change (Sum.inl (initialRoute,0,min T.countBound (T.count (T.node initialRoute 0))) : TreePhase H) =
      .inl (initialRoute,0,T.count (T.node i 0))
    rw [he,min_eq_right hcount]

/-- Executing one known route block extends the exact action agreement to
the block endpoint. The next decision has not been used in this estimate. -/
theorem followsThrough_next {i : H} {k : ℕ} (hk : k < (T.path i).length)
    (hPre : T.followsThrough M initialRoute label tr ω i k)
    (hState : T.atRouteBlock M initialRoute label tr ω i k) :
    T.followsThrough M initialRoute label tr ω i (k+1) := by
  obtain ⟨j,hj,hState⟩ := hState
  have hnode := T.node_eq_of_take_eq hj
  have inside {l : ℕ} (hh : T.blockTime i k ≤ l) (hl : l < T.blockTime i (k+1)) :
      (T.state M initialRoute label tr ω l).1 =
        .inl (j,k,T.count (T.node i k)-(l-T.blockTime i k)) := by
    have hd : l-T.blockTime i k < T.count (T.node i k) := by
      rw [T.blockTime_succ i hk] at hl
      omega
    have h := T.state_in_block M initialRoute label tr ω hState (l-T.blockTime i k) hd
    rwa [Nat.add_sub_of_le hh] at h
  constructor
  · intro l hl
    by_cases hh : l < T.blockTime i k
    · rw [hPre.1 l hh,T.samples_append_block i hk]
      unfold listedSchedule
      rw [List.getElem?_append_left hh]
    · have hh' := le_of_not_gt hh
      rw [inside hh' hl,T.samples_append_block i hk]
      change T.action (T.node j k) =
        ((T.samples i k ++ List.replicate (T.count (T.node i k)) (T.action (T.node i k)))[l]?).getD
          T.initialAction
      have hd : l-T.blockTime i k < T.count (T.node i k) := by
        rw [T.blockTime_succ i hk] at hl
        omega
      rw [hnode,List.getElem?_append_right hh']
      change T.action (T.node i k) =
        ((List.replicate (T.count (T.node i k)) (T.action (T.node i k)))[l-T.blockTime i k]?).getD
          T.initialAction
      rw [List.getElem?_replicate_of_lt hd]
      rfl
  · intro l hl
    by_cases hh : l < T.blockTime i k
    · exact hPre.2 l hh
    · exact ⟨j,k,_,inside (le_of_not_gt hh) hl⟩

/-- At the block's last sample, the next state follows from its
likelihood-driven child test. -/
theorem atRouteBlock_next {i : H} {k : ℕ}
    (hk : k+1 < (T.path i).length) (hDepth : (T.path i).length ≤ T.depthBound)
    (allLeaf : ∀ a b, T.path a <+: T.path b → T.path a = T.path b)
    (hCount : 0 < T.count (T.node i k))
    (hNextCount : T.count (T.node i (k+1)) ≤ T.countBound)
    (hState : T.atRouteBlock M initialRoute label tr ω i k)
    (good : ∀ j, (T.path j).take (k+1) = (T.path i).take (k+1) →
      let n := T.blockTime i (k+1)-1
      let score := T.stepScore M (T.state M initialRoute label tr ω n,(tr.atTime (n+1) ω).2)
      (T.path (T.branch j k score)).take (k+2) = (T.path i).take (k+2)) :
    T.atRouteBlock M initialRoute label tr ω i (k+1) := by
  obtain ⟨j,hj,h⟩ := hState
  let n := T.blockTime i (k+1)-1
  have hn : n = T.blockTime i k + (T.count (T.node i k)-1) := by
    dsimp [n]
    rw [T.blockTime_succ i (by omega : k < (T.path i).length)]
    omega
  have hlast := T.state_in_block M initialRoute label tr ω h (T.count (T.node i k)-1) (by omega)
  have hs : (T.state M initialRoute label tr ω n).1 = .inl (j,k,1) := by
    rw [hn,hlast]
    have he : T.count (T.node i k)-(T.count (T.node i k)-1) = 1 := by omega
    rw [he]
  have hlen : k+1 < (T.path j).length := by
    by_contra! hcontra
    have hp : T.path j <+: T.path i := by
      rw [← List.take_of_length_le hcontra,hj]
      exact List.take_prefix _ _
    have hlen := congrArg List.length (allLeaf j i hp)
    omega
  let score := T.stepScore M (T.state M initialRoute label tr ω n,(tr.atTime (n+1) ω).2)
  let b := T.branch j k score
  have hb : (T.path b).take (k+2) = (T.path i).take (k+2) := good j hj
  have he := T.state_block_decision M initialRoute label tr ω hs ⟨by omega,hlen⟩
  have ht : n+1 = T.blockTime i (k+1) := by rw [hn,T.blockTime_succ i (by omega : k < (T.path i).length)]; omega
  refine ⟨b,hb,?_⟩
  rw [← ht,he]
  simp only [score,b]
  rw [T.node_eq_of_take_eq hb,min_eq_right hNextCount]

variable (seed : Measure R) [IsProbabilityMeasure seed]

theorem followedSchedule_atTime_iff (policy : CausalPolicy R Y A) (schedule : ℕ → A) (n : ℕ) :
    tr.atTime n ω ∈ policy.followedSchedule schedule n ↔
      ∀ k < n, policy.next k (tr.atTime k ω) = schedule k := by
  induction n with
  | zero => simp [CausalPolicy.followedSchedule]
  | succ n ih =>
    change ((tr.atTime (n+1) ω).1,(tr.atTime (n+1) ω).2) ∈
      (policy.followedSchedule schedule n ∩ policy.next n ⁻¹' {schedule n}) ×ˢ (Set.univ : Set Y) ↔ _
    simp only [Set.mem_prod,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,
      Set.mem_univ,and_true,tr.coherent,ih]
    constructor
    · intro h k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact h.1 _ hlt
      · exact h.2
    · intro h
      exact ⟨fun k hk => h k (by omega),h n (by omega)⟩

theorem followsThrough_schedule {i : H} {k : ℕ}
    (h : T.followsThrough M initialRoute label tr ω i k) :
    tr.atTime (T.blockTime i k) ω ∈ ((T.controller M initialRoute label).policy seed).followedSchedule
      (listedSchedule T.initialAction (T.samples i k)) (T.blockTime i k) :=
  (followedSchedule_atTime_iff tr ω _ _ _).mpr h.1

theorem followsThrough_score {i : H} {k : ℕ}
    (h : T.followsThrough M initialRoute label tr ω i k) (hn : 0 < T.blockTime i k)
    (a b : H) :
    let m := T.blockTime i k - 1
    T.stepScore M (T.state M initialRoute label tr ω m,(tr.atTime (m+1) ω).2) (a,b) =
      ((T.controller M initialRoute label).policy seed).logLikelihood (M a) (M b)
        (T.blockTime i k) (tr.atTime (T.blockTime i k) ω) := by
  dsimp only
  have htotal : T.blockTime i k-1+1 = T.blockTime i k := by omega
  let get (n : ℕ) := ((T.controller M initialRoute label).policy seed).logLikelihood
    (M a) (M b) n (tr.atTime n ω)
  have hScore := T.state_stepScore_eq_logLikelihood M initialRoute label tr ω seed
    (T.blockTime i k-1) (fun m hm => h.2 m (by omega)) a b
  exact hScore.trans (congrArg get htotal)

theorem stopped_of_followsThrough {i j : H} {k : ℕ}
    (h : T.followsThrough M initialRoute label tr ω i k)
    (hState : (T.state M initialRoute label tr ω (T.blockTime i k)).1 = .inr (.inr j)) :
    ((T.controller M initialRoute label).stopped tr).time ω = T.blockTime i k ∧
      ((T.controller M initialRoute label).stopped tr).report ω = label j := by
  apply ((T.controller M initialRoute label).stopped_outcome_iff tr ω _ _).mpr
  constructor
  · change T.announcement label (T.state M initialRoute label tr ω _) = _
    simp [announcement,hState]
  · refine Set.mem_iInter.mpr fun m => ?_
    change T.announcement label (T.state M initialRoute label tr ω m.val) = 0
    obtain ⟨a,r,s,hm⟩ := h.2 m.val m.isLt
    simp [announcement,hm]

end TreeControllerPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
