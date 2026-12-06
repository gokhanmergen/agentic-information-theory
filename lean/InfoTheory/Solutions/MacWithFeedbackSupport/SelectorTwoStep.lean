import InfoTheory.Solutions.MacWithFeedbackSupport.Selector
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

def firstSymbol (i : Fin 8) : Fin 2 := ⟨i.val / 4, by have := i.isLt; omega⟩
def replyZero (i : Fin 8) : Fin 2 := ⟨i.val / 2 % 2, Nat.mod_lt _ (by decide)⟩
def replyOne (i : Fin 8) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
def replySymbol (i : Fin 8) (y : Fin 2) : Fin 2 := if y = 0 then replyZero i else replyOne i

/-- Three bits in the same order as the numerical certificate: first input, reply to zero,
and reply to one. -/
def twoStepStrategy (i : Fin 8) : MACFeedbackStrat 2 (Fin 2) (Fin 2) :=
  Fin.cases (fun _ => firstSymbol i) (fun j h => replySymbol i (h ⟨0, Nat.succ_pos j.val⟩))

/-- Relabel a length-two output by its two binary symbols. -/
def twoStepOutputs : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) where
  toFun z := Fin.cases z.1 (fun _ => z.2)
  invFun z := (z 0, z 1)
  left_inv z := by
    rcases z with ⟨z₀, z₁⟩
    rfl
  right_inv z := by
    funext i
    fin_cases i <;> rfl

def selectorCount (a b y : Fin 2) : ℕ :=
  (if a = y then 1 else 0) + (if b = y then 1 else 0)

theorem randomSelector_trans (a b y : Fin 2) :
    randomSelector.trans (a, b) y = (selectorCount a b y : ℝ) / 2 := by
  simp only [randomSelector, selector, selectorCount, sub_zero, one_mul, zero_div, add_zero,
    Nat.cast_add]
  split_ifs <;> norm_num

def twoStepCount (a b : Fin 8) (z : Fin 2 × Fin 2) : ℕ :=
  selectorCount (firstSymbol a) (firstSymbol b) z.1 *
    selectorCount (replySymbol a z.1) (replySymbol b z.1) z.2

/-- The two-use strategy channel on the certificate's integer labels. -/
noncomputable def twoStepSelector : MACChannel (Fin 8) (Fin 8) (Fin 2 × Fin 2) where
  trans s z := strategyLikelihood randomSelector (twoStepStrategy s.1, twoStepStrategy s.2)
    (twoStepOutputs z)
  nonneg _ _ := Finset.prod_nonneg fun _ _ => randomSelector.nonneg _ _
  sum_one s := by
    rw [Fintype.sum_equiv twoStepOutputs _ _ (fun _ => rfl)]
    exact (strategyChannel randomSelector 2).sum_one (twoStepStrategy s.1, twoStepStrategy s.2)

theorem twoStepSelector_trans (a b : Fin 8) (z : Fin 2 × Fin 2) :
    twoStepSelector.trans (a, b) z = (twoStepCount a b z : ℝ) / 4 := by
  change strategyLikelihood randomSelector (twoStepStrategy a, twoStepStrategy b)
    (twoStepOutputs z) = _
  unfold strategyLikelihood
  rw [Fin.prod_univ_two]
  change randomSelector.trans (firstSymbol a, firstSymbol b) z.1 *
      randomSelector.trans (replySymbol a z.1, replySymbol b z.1) z.2 = _
  rw [randomSelector_trans, randomSelector_trans]
  simp only [twoStepCount, Nat.cast_mul]
  ring

theorem twoStepCount_sum (a b : Fin 8) : ∑ z, twoStepCount a b z = 4 := by
  have h := twoStepSelector.sum_one (a, b)
  simp_rw [twoStepSelector_trans] at h
  rw [← Finset.sum_div, div_eq_iff (by norm_num)] at h
  exact_mod_cast (by simpa using h : (∑ z, (twoStepCount a b z : ℝ)) = 4)

theorem twoStepCount_le (a b : Fin 8) (z : Fin 2 × Fin 2) : twoStepCount a b z ≤ 4 := by
  rw [← twoStepCount_sum a b]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.twoStepSelector_trans,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.twoStepCount_sum] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
