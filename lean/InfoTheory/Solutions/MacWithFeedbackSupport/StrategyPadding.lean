import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureStrategyLift

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open InfoTheory.Bridge (dmcRow iidDist)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Append a suffix of arbitrary outputs after the two encoders have become idle. -/
theorem strategyLikelihood_extend_add {m n : ℕ} (W : MACChannel X₁ X₂ Y)
    (idle₁ : X₁) (idle₂ : X₂) (s : MACFeedbackStrat m X₁ Y) (t : MACFeedbackStrat m X₂ Y)
    (y : Fin m → Y) (z : Fin n → Y) :
    strategyLikelihood W (extendStrategy idle₁ s, extendStrategy idle₂ t) (Fin.addCases y z) =
      strategyLikelihood W (s, t) y * (iidDist (dmcRow W (idle₁, idle₂)) n).pmf z := by
  unfold strategyLikelihood
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hp (j : Fin i.val) :
        Fin.addCases (motive := fun _ => Y) y z ⟨j.val, j.isLt.trans (i.castAdd n).isLt⟩ =
          y ⟨j.val, j.isLt.trans i.isLt⟩ :=
      Fin.addCases_left ⟨j.val, j.isLt.trans i.isLt⟩
    simp only [extendStrategy, Prod.fst, Prod.snd, Fin.addCases_left, Fin.val_castAdd,
      dite_eq_left i.isLt, hp]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [extendStrategy, dmcRow]

/-- Split an output into its consecutive prefix and suffix blocks. -/
def wordSplit (m n : ℕ) : (Fin (m + n) → Y) ≃ (Fin m → Y) × (Fin n → Y) where
  toFun y := (fun i => y (i.castAdd n), fun i => y (i.natAdd m))
  invFun p := Fin.addCases p.1 p.2
  left_inv y := by funext i; induction i using Fin.addCases <;> simp
  right_inv := by rintro ⟨y, z⟩; simp only [Fin.addCases_left, Fin.addCases_right]

open Classical in
/-- Removing the idle suffix recovers the shorter strategy channel exactly. -/
theorem strategyLikelihood_extend_prefix {m n : ℕ} (W : MACChannel X₁ X₂ Y)
    (idle₁ : X₁) (idle₂ : X₂) (s : MACFeedbackStrat m X₁ Y) (t : MACFeedbackStrat m X₂ Y)
    (y : Fin m → Y) :
    (∑ z : Fin (m + n) → Y, if (fun i : Fin m => z (i.castAdd n)) = y then
      strategyLikelihood W (extendStrategy idle₁ s, extendStrategy idle₂ t) z else 0) =
        strategyLikelihood W (s, t) y := by
  classical
  rw [← (wordSplit (Y := Y) m n).symm.sum_comp, Fintype.sum_prod_type]
  have h (a : Fin m → Y) (b : Fin n → Y) :
      (fun i : Fin m => ((wordSplit (Y := Y) m n).symm (a, b)) (i.castAdd n)) = a := by
    funext i
    change Fin.addCases (motive := fun _ => Y) a b (i.castAdd n) = a i
    exact Fin.addCases_left i
  simp_rw [h]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true]
    change (∑ b : Fin n → Y, strategyLikelihood W (extendStrategy idle₁ s, extendStrategy idle₂ t)
      (Fin.addCases y b)) = _
    simp_rw [strategyLikelihood_extend_add, ← Finset.mul_sum, ProbDist.sum_one, mul_one]
  · intro a _ ha
    simp [ha]
  · simp

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.strategyLikelihood_extend_add,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.strategyLikelihood_extend_prefix] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
