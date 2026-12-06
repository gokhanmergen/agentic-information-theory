import InfoTheory.Problems.MacWithFeedback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- The binary random selector, with probability `δ` of replacing the selected bit by a fair bit. -/
noncomputable def selector (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    MACChannel (Fin 2) (Fin 2) (Fin 2) where
  trans x y := (1 - δ) * (((if x.1 = y then 1 else 0) + (if x.2 = y then 1 else 0)) / 2)
    + δ / 2
  nonneg x y := by
    have h : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
    split_ifs <;> positivity
  sum_one x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two] <;> ring

/-- Retain the output with probability `ε` and let output 2 flag an erasure. -/
def thinBinary (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : MACChannel (Fin 2) (Fin 2) (Fin 3) where
  trans x y := if hy : y.val < 2 then ε * W.trans x ⟨y.val, hy⟩ else 1 - ε
  nonneg x y := by
    split_ifs
    · exact mul_nonneg hε₀ (W.nonneg _ _)
    · exact sub_nonneg.mpr hε₁
  sum_one x := by
    have h := W.sum_one x
    rw [Fin.sum_univ_two] at h
    rw [Fin.sum_univ_three]
    change ε * W.trans x 0 + ε * W.trans x 1 + (1 - ε) = 1
    rw [← mul_add, h]
    ring

/-- Select either input with equal probability. -/
noncomputable def randomSelector : MACChannel (Fin 2) (Fin 2) (Fin 2) :=
  selector 0 le_rfl zero_le_one

/-- The unsmoothed ternary-output witness with an independent half erasure. -/
noncomputable def randomSelectorHalf : MACChannel (Fin 2) (Fin 2) (Fin 3) :=
  thinBinary randomSelector (1 / 2) (by norm_num) (by norm_num)

/-- Exact entries of the unsmoothed witness. -/
theorem randomSelectorHalf_trans (a b : Fin 2) (y : Fin 3) :
    randomSelectorHalf.trans (a, b) y =
      if hy : y.val < 2 then
        (if a = ⟨y.val, hy⟩ then 1 / 4 else 0) +
          (if b = ⟨y.val, hy⟩ then 1 / 4 else 0)
      else 1 / 2 := by
  by_cases hy : y.val < 2
  · simp only [randomSelectorHalf, thinBinary, dite_eq_left hy, randomSelector, selector,
      sub_zero, one_mul, zero_div, add_zero, mul_div_assoc]
    by_cases ha : a = ⟨y.val, hy⟩ <;> by_cases hb : b = ⟨y.val, hy⟩ <;>
      simp only [ha, hb, ite_true, ite_false] <;> norm_num
  · simp only [randomSelectorHalf, thinBinary, dite_eq_right hy]
    norm_num

/-- The strictly positive rational channel in the all-horizon counterexample. -/
noncomputable def selectorHalf : MACChannel (Fin 2) (Fin 2) (Fin 3) :=
  thinBinary (selector (1 / 10000000) (by norm_num) (by norm_num)) (1 / 2)
    (by norm_num) (by norm_num)

/-- The exact rows in the order `0, 1, erasure`. -/
theorem selectorHalf_trans (a b : Fin 2) (y : Fin 3) :
    selectorHalf.trans (a, b) y =
      if y.val = 2 then 1 / 2
      else if a ≠ b then 1 / 4
      else if a.val = y.val then 19999999 / 40000000 else 1 / 40000000 := by
  by_cases hy : y.val < 2
  · have hy' : y.val ≠ 2 := by omega
    simp only [selectorHalf, thinBinary, dite_eq_left hy, selector, ite_eq_right hy', Fin.ext_iff]
    by_cases hab : a = b
    · subst b
      simp only [ne_eq, not_true_eq_false, ite_false]
      split_ifs <;> norm_num
    · have hab' : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
      rw [ite_eq_left hab]
      by_cases ha : a.val = y.val <;> by_cases hb : b.val = y.val
      · omega
      · norm_num [ha, hb]
      · norm_num [ha, hb]
      · omega
  · have hy' : y.val = 2 := by omega
    simp only [selectorHalf, thinBinary, dite_eq_right hy, ite_eq_left hy']
    norm_num

theorem selectorHalf_pos (x : Fin 2 × Fin 2) (y : Fin 3) :
    0 < selectorHalf.trans x y := by
  rcases x with ⟨a, b⟩
  rw [selectorHalf_trans]
  split_ifs <;> norm_num

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.randomSelectorHalf_trans,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.selectorHalf_trans,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.selectorHalf_pos] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
