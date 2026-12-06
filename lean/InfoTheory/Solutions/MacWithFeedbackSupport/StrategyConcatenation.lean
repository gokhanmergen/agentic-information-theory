import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyPadding

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Concatenate two strategies, resetting feedback memory at the block boundary. -/
def concatStrategy {X Y : Type*} {m n : ℕ} (s : MACFeedbackStrat m X Y)
    (t : MACFeedbackStrat n X Y) : MACFeedbackStrat (m + n) X Y :=
  Fin.addCases (motive := fun i => (Fin i.val → Y) → X)
    (fun i h => s i h) (fun i h => t i fun j => h ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)

/-- With the feedback reset, the joint block likelihood is the product of the two
constituent likelihoods. -/
theorem strategyLikelihood_concat {m n : ℕ} (W : MACChannel X₁ X₂ Y)
    (s₁ : MACFeedbackStrat m X₁ Y) (t₁ : MACFeedbackStrat n X₁ Y)
    (s₂ : MACFeedbackStrat m X₂ Y) (t₂ : MACFeedbackStrat n X₂ Y)
    (y : Fin m → Y) (z : Fin n → Y) :
    strategyLikelihood W (concatStrategy s₁ t₁, concatStrategy s₂ t₂) (Fin.addCases y z) =
      strategyLikelihood W (s₁, s₂) y * strategyLikelihood W (t₁, t₂) z := by
  unfold strategyLikelihood
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hp (j : Fin i.val) :
        Fin.addCases (motive := fun _ => Y) y z ⟨j.val, j.isLt.trans (i.castAdd n).isLt⟩ =
          y ⟨j.val, j.isLt.trans i.isLt⟩ :=
      Fin.addCases_left ⟨j.val, j.isLt.trans i.isLt⟩
    simp only [concatStrategy, Fin.addCases_left, hp]
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hp (j : Fin i.val) :
        Fin.addCases (motive := fun _ => Y) y z
            ⟨m + j.val, (Nat.add_lt_add_left j.isLt m).trans (i.natAdd m).isLt⟩ =
          z ⟨j.val, j.isLt.trans i.isLt⟩ :=
      Fin.addCases_right ⟨j.val, j.isLt.trans i.isLt⟩
    simp only [concatStrategy, Fin.addCases_right, hp]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.strategyLikelihood_concat
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
