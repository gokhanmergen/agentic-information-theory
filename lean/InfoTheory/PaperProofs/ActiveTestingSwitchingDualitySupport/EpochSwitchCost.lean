module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.VirtualEpochs
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.VirtualTransitions
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

open Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω A : Type*} [Fintype A] [DecidableEq A]

/-- The transition charge of the chronological list is the sequential
formula with the designated initial action before the first observation. -/
theorem directedSwitchCost_ofFn (w : A → A → ℝ) (act : ℕ → A) (a₀ : A) (n : ℕ) :
    directedSwitchCost w a₀ (List.ofFn (fun j : Fin n => act j)) =
      ∑ j ∈ Finset.range n, w (if j = 0 then a₀ else act (j-1)) (act j) := by
  induction n generalizing a₀ act with
  | zero => simp [directedSwitchCost]
  | succ n ih =>
    rw [List.ofFn_succ, directedSwitchCost, Finset.sum_range_succ']
    have he (j : ℕ) : (if j=0 then act 0 else act (j-1+1)) = act j := by
      cases j <;> simp
    change w a₀ (act 0) + directedSwitchCost w (act 0)
      (List.ofFn (fun j : Fin n => act (j.val+1))) = _
    rw [ih (fun j => act (j+1)) (act 0)]
    simp_rw [he]
    simp [add_comm]

namespace CausalTrace.VirtualEpochs

variable [MeasurableSpace Ω]

theorem clock_monotone (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) (ω : Ω) :
    Monotone (fun e => clock C act τ e ω) := by
  apply monotone_nat_of_le_succ
  intro e
  have hs := clock_le C act τ ω e
  have hb := endTime_lower C act τ (clock C act τ e) ω
  exact (le_min (Nat.le_succ _) hs).trans hb

/-- Every completed virtual transition contributes to the path of distinct
successive core labels. The actual sample list contains that path in order. -/
theorem clock_switch_cost_lower (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) (K : ℕ) (hLive : clock C act τ K ω < τ ω)
    (w : A → A → ℝ) (h₀ : ∀ a b, 0 ≤ w a b) (hTriangle : ∀ a b c, w a c ≤ w a b+w b c)
    (a₀ : A) :
    minimumCycleMean (fun a b : C => w a.val b.val) * ((K : ℝ)-C.card) ≤
      ∑ n ∈ Finset.range (τ ω), w (if n=0 then a₀ else act (n-1) ω) (act n ω) := by
  let atTime (e : Fin (K+1)) : Fin (τ ω) :=
    ⟨clock C act τ e.val ω, ((clock_monotone C act τ ω) (Nat.le_of_lt_succ e.isLt)).trans_lt hLive⟩
  have ht : StrictMono atTime := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro e
    exact clock_strict C act τ ω e.val (atTime e.castSucc).isLt
  let label (e : Fin (K+1)) : C :=
    ⟨act (atTime e).val ω, clock_action_core C act τ ω e.val (atTime e).isLt⟩
  let fine := List.ofFn (fun j : Fin (τ ω) => act j.val ω)
  have hAdj : (List.ofFn label).IsChain (· ≠ ·) := by
    apply List.isChain_ofFn.mpr
    intro e he
    have h := endTime_next_action C act τ (clock C act τ e) ω (atTime ⟨e+1,he⟩).isLt
    intro hEq
    exact h.2 (congrArg Subtype.val hEq.symm)
  have hSub : ((List.ofFn label).map Subtype.val).Sublist fine := by
    rw [List.map_ofFn]
    unfold fine
    apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    let idx (j : Fin (List.ofFn (fun e => (label e).val)).length) :
        Fin (List.ofFn (fun e : Fin (τ ω) => act e.val ω)).length :=
      ⟨(atTime ⟨j.val, by simpa using j.isLt⟩).val, by
        simpa using (atTime ⟨j.val, by simpa using j.isLt⟩).isLt⟩
    have hi : StrictMono idx := by
      intro x y hxy
      exact ht (show (⟨x.val, _⟩ : Fin (K+1)) < ⟨y.val, _⟩ from hxy)
    refine ⟨OrderEmbedding.ofStrictMono idx hi,fun j => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  rw [← directedSwitchCost_ofFn w (fun n => act n ω) a₀ (τ ω)]
  change _ ≤ directedSwitchCost w a₀ fine
  rw [List.ofFn_succ] at hAdj hSub
  have h := virtual_core_transition_lower C w h₀ hTriangle a₀ fine
    (label 0) (List.ofFn fun j : Fin K => label j.succ) hAdj hSub
  simpa using h

end CausalTrace.VirtualEpochs

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
