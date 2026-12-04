module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Tree
public import Mathlib.Data.List.Chain

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- A simple directed cycle with at least two edges, represented by its
first vertex and the other vertices in order. -/
structure SimpleDirectedCycle (A : Type*) where
  first : A
  remaining : List A
  nonempty : remaining ≠ []
  simple : (first::remaining).Nodup

def SimpleDirectedCycle.weight {A : Type*} (w : A → A → ℝ) (cycle : SimpleDirectedCycle A) : ℝ :=
  directedSwitchCost w cycle.first (cycle.remaining++[cycle.first])

def SimpleDirectedCycle.mean {A : Type*} (w : A → A → ℝ) (cycle : SimpleDirectedCycle A) : ℝ :=
  cycle.weight w/(cycle.remaining.length+1)

def minimumCycleMean {A : Type*} (w : A → A → ℝ) : ℝ :=
  sInf (Set.range (SimpleDirectedCycle.mean w))

private theorem directedSwitchCost_append {A : Type*} (w : A → A → ℝ) (a : A)
    (p q : List A) :
    directedSwitchCost w a (p++q) =
      directedSwitchCost w a p + directedSwitchCost w (p.getLastD a) q := by
  induction p generalizing a with
  | nil => simp [directedSwitchCost]
  | cons b bs ih =>
    simp only [List.cons_append,directedSwitchCost,ih,List.getLastD_cons]
    rw [add_assoc]

/-- Erasing cycles leaves a simple path. Each erased edge is charged
at the given common lower bound for simple-cycle means. -/
theorem directedWalk_simple_remainder {A : Type*} (w : A → A → ℝ) (μ : ℝ)
    (hCycle : ∀ c : SimpleDirectedCycle A, μ ≤ c.mean w) (a : A) (p : List A)
    (hWalk : (a::p).IsChain (· ≠ ·)) :
    ∃ q : List A, (a::q).Nodup ∧ q.length ≤ p.length ∧
      directedSwitchCost w a p ≥ directedSwitchCost w a q + μ*((p.length:ℝ)-q.length) := by
  classical
  induction p generalizing a with
  | nil =>
    exact ⟨[],by simp,le_rfl,by simp [directedSwitchCost]⟩
  | cons b ps ih =>
    obtain ⟨hab,hps⟩ := List.isChain_cons_cons.mp hWalk
    obtain ⟨qs,hq,hlen,hWeight⟩ := ih b hps
    have hFirst : directedSwitchCost w a (b::ps) ≥
        directedSwitchCost w a (b::qs) + μ*((ps.length:ℝ)-qs.length) := by
      simp only [directedSwitchCost]
      linarith only [hWeight]
    by_cases ha : a ∈ b::qs
    · obtain ⟨pre,post,hsplit⟩ := List.mem_iff_append.mp ha
      have hPN : pre ≠ [] := by
        intro he
        subst pre
        simp only [List.nil_append,List.cons.injEq] at hsplit
        exact hab hsplit.1.symm
      rw [hsplit,List.nodup_append,List.nodup_cons] at hq
      have hcN : (a::pre).Nodup := List.nodup_cons.mpr
        ⟨fun ha' => hq.2.2 a ha' a List.mem_cons_self rfl,hq.1⟩
      let c : SimpleDirectedCycle A := ⟨a,pre,hPN,hcN⟩
      have hmean := (le_div_iff₀ (by positivity : 0 < (pre.length:ℝ)+1)).mp (hCycle c)
      have hc : μ*((pre.length:ℝ)+1) ≤ directedSwitchCost w a (pre++[a]) := hmean
      have hCosts : directedSwitchCost w a (b::qs) =
          directedSwitchCost w a (pre++[a]) + directedSwitchCost w a post := by
        rw [hsplit,show pre++a::post = (pre++[a])++post by simp, directedSwitchCost_append]
        simp
      have hLenEq : qs.length = pre.length+post.length := by
        have h := congrArg List.length hsplit
        simp only [List.length_cons,List.length_append] at h
        omega
      refine ⟨post,List.nodup_cons.mpr hq.2.1,by simp only [List.length_cons]; omega,?_⟩
      rw [hCosts] at hFirst
      have hLenEq' : (qs.length:ℝ) = pre.length+post.length := by exact_mod_cast hLenEq
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [hLenEq'] at hFirst
      nlinarith only [hFirst,hc]
    · refine ⟨b::qs,List.nodup_cons.mpr ⟨ha,hq⟩,Nat.succ_le_succ hlen,?_⟩
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub] using hFirst

/-- The virtual-core walk pays its minimum cycle mean per transition,
up to the most it could lose on a simple path. -/
theorem directedWalk_cycleMean_lower {A : Type*} [Fintype A] (w : A → A → ℝ)
    (hNonneg : ∀ a b, 0 ≤ w a b) (a : A) (p : List A)
    (hWalk : (a::p).IsChain (· ≠ ·)) :
    directedSwitchCost w a p ≥ minimumCycleMean w*((p.length:ℝ) - (Fintype.card A:ℝ)) := by
  have hcost (b : A) (xs : List A) : 0 ≤ directedSwitchCost w b xs := by
    induction xs generalizing b with
    | nil => simp [directedSwitchCost]
    | cons d ds ih => exact add_nonneg (hNonneg b d) (ih d)
  have hμ : 0 ≤ minimumCycleMean w := by
    unfold minimumCycleMean
    by_cases h : (Set.range (SimpleDirectedCycle.mean w)).Nonempty
    · exact le_csInf h (fun x ⟨c,hc⟩ => hc ▸ div_nonneg (hcost _ _) (by positivity))
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      simp
  have hBdd : BddBelow (Set.range (SimpleDirectedCycle.mean w)) :=
    ⟨0,fun x ⟨c,hc⟩ => hc ▸ div_nonneg (hcost _ _) (by positivity)⟩
  obtain ⟨q,hq,_,hh⟩ := directedWalk_simple_remainder w (minimumCycleMean w)
    (fun c => csInf_le hBdd ⟨c,rfl⟩) a p hWalk
  have hlen : (q.length:ℝ) ≤ Fintype.card A := by
    have hn : q.length ≤ Fintype.card A :=
      (Nat.le_succ _).trans hq.length_le_card
    exact_mod_cast hn
  have hscale := mul_le_mul_of_nonneg_left (sub_le_sub_left hlen (p.length:ℝ)) hμ
  linarith only [hh,hscale,hcost a q]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
