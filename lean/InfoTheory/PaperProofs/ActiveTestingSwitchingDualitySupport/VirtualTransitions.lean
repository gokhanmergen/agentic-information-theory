module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.DirectedCycleCosts

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Dropping intermediate actions cannot raise the transition charge
when prices are nonnegative and obey the directed triangle inequality. -/
theorem directedSwitchCost_sublist_le {A : Type*} (w : A → A → ℝ)
    (h₀ : ∀ a b, 0 ≤ w a b) (hTriangle : ∀ a b c, w a c ≤ w a b+w b c)
    {xs ys : List A} (hSub : xs.Sublist ys) (initial : A) :
    directedSwitchCost w initial xs ≤ directedSwitchCost w initial ys := by
  have hDrop (a b : A) (zs : List A) :
      directedSwitchCost w a zs ≤ w a b+directedSwitchCost w b zs := by
    cases zs with
    | nil => simpa [directedSwitchCost] using h₀ a b
    | cons z zs =>
      simp only [directedSwitchCost]
      linarith only [hTriangle a b z]
  induction hSub generalizing initial with
  | slnil => exact le_rfl
  | cons b h ij =>
    exact (ij initial).trans (hDrop initial b _)
  | cons_cons b h ij =>
    exact add_le_add le_rfl (ij b)

/-- The cyclic-converse walk on the core is a subsequence of actual
actions. Its cycle-mean lower bound therefore applies to the cost
charged to the original strategy. -/
theorem virtual_core_transition_lower {A : Type*} [DecidableEq A] (S : Finset A)
    (w : A → A → ℝ) (h₀ : ∀ a b, 0 ≤ w a b)
    (hTriangle : ∀ a b c, w a c ≤ w a b+w b c) (a₀ : A) (actions : List A)
    (root : S) (path : List S) (hPath : (root::path).IsChain (· ≠ ·))
    (hSub : ((root::path).map Subtype.val).Sublist actions) :
    minimumCycleMean (fun a b : S => w a.val b.val) * ((path.length:ℝ)-S.card) ≤
      directedSwitchCost w a₀ actions := by
  let v : S → S → ℝ := fun a b => w a.val b.val
  have hcost := directedWalk_cycleMean_lower v (fun a b => h₀ a.val b.val) root path hPath
  have he (start : S) (zs : List S) :
      directedSwitchCost v start zs = directedSwitchCost w start.val (zs.map Subtype.val) := by
    induction zs generalizing start with
    | nil => rfl
    | cons a as ih => simp [directedSwitchCost,v,ih]
  rw [he,Fintype.card_coe] at hcost
  refine hcost.trans ?_
  have h := directedSwitchCost_sublist_le w h₀ hTriangle hSub a₀
  change w a₀ root.val + directedSwitchCost w root.val (path.map Subtype.val) ≤ _ at h
  exact (le_add_of_nonneg_left (h₀ a₀ root.val)).trans h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
