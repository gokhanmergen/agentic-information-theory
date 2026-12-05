import InfoTheory.Problems.MacWithFeedback
import InfoTheory.Bridge.FeedbackConverse
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- The likelihood of a block given a pair of causal strategies. -/
def strategyLikelihood {k : ℕ} (W : MACChannel X₁ X₂ Y)
    (s : MACFeedbackStrat k X₁ Y × MACFeedbackStrat k X₂ Y) (y : Fin k → Y) : ℝ :=
  ∏ i : Fin k, W.trans (s.1 i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩),
    s.2 i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)

open Classical in
/-- The memoryless channel with one pair of causal strategies as its input and the resulting
block as its output. Its transition is the product in the frozen region definition. -/
noncomputable def strategyChannel [DecidableEq Y] (W : MACChannel X₁ X₂ Y) (k : ℕ) :
    MACChannel (MACFeedbackStrat k X₁ Y) (MACFeedbackStrat k X₂ Y) (Fin k → Y) where
  trans := strategyLikelihood W
  nonneg _ _ := Finset.prod_nonneg fun _ _ => W.nonneg _ _
  sum_one s := Bridge.feedbackCausalProd_sum_one k
    (fun i h y => W.trans (s.1 i h, s.2 i h) y) (fun _ _ => W.sum_one _)

section Flatten

variable {M n k : ℕ} {X : Type*}

/-- Every coordinate of an earlier strategy block precedes the current physical use. -/
private theorem earlier_block_lt (block : Fin n) (time : Fin k)
    (j : Fin block.val) (t : Fin k) :
    (finProdFinEquiv (⟨j.val, j.isLt.trans block.isLt⟩, t)).val <
      (finProdFinEquiv (block, time)).val := by
  change t.val + k * j.val < time.val + k * block.val
  calc
    t.val + k * j.val < k + k * j.val := Nat.add_lt_add_right t.isLt _
    _ = k * (j.val + 1) := by ring
    _ ≤ k * block.val := Nat.mul_le_mul_left k j.isLt
    _ ≤ time.val + k * block.val := Nat.le_add_left _ _

/-- Compose block-level feedback with the within-block causal strategies. -/
def flattenEncoder
    (enc : ∀ b : Fin n, Fin M → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X Y) :
    ∀ i : Fin (n * k), Fin M → (Fin i.val → Y) → X := fun i m h =>
  let bt := finProdFinEquiv.symm i
  let block := bt.1
  let time := bt.2
  have hbt : finProdFinEquiv (block, time) = i := finProdFinEquiv.apply_symm_apply i
  enc block m (fun j t =>
    h ⟨(finProdFinEquiv (⟨j.val, j.isLt.trans block.isLt⟩, t)).val,
      hbt ▸ earlier_block_lt block time j t⟩) time (fun j =>
        h ⟨(finProdFinEquiv (block, ⟨j.val, j.isLt.trans time.isLt⟩)).val, by
          rw [← hbt]
          exact Nat.add_lt_add_right j.isLt _⟩)

omit [Fintype Y] in
private theorem flattenEncoder_full
    (enc : ∀ b : Fin n, Fin M → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X Y)
    (m : Fin M) (y : Fin (n * k) → Y) (i : Fin (n * k)) :
    let bt := finProdFinEquiv.symm i
    flattenEncoder enc i m (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩) =
      enc bt.1 m (fun j s => y (finProdFinEquiv (⟨j.val, j.isLt.trans bt.1.isLt⟩, s))) bt.2
        (fun j => y (finProdFinEquiv (bt.1, ⟨j.val, j.isLt.trans bt.2.isLt⟩))) := rfl

omit [Fintype Y] in
theorem flattenEncoder_apply
    (enc : ∀ b : Fin n, Fin M → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X Y)
    (m : Fin M) (y : Fin (n * k) → Y) (b : Fin n) (t : Fin k) :
    flattenEncoder enc (finProdFinEquiv (b, t)) m
      (fun j => y ⟨j.val, j.isLt.trans (finProdFinEquiv (b, t)).isLt⟩) =
    enc b m (fun j s => y (finProdFinEquiv (⟨j.val, j.isLt.trans b.isLt⟩, s))) t
      (fun j => y (finProdFinEquiv (b, ⟨j.val, j.isLt.trans t.isLt⟩))) := by
  rw [flattenEncoder_full, Equiv.symm_apply_apply]

end Flatten

open Classical in
/-- The block channel driven by a super-code and the physical channel driven by the flattened
code give the same likelihood for every message pair and every output sequence. -/
theorem flatten_transition (W : MACChannel X₁ X₂ Y) {n k M₁ M₂ : ℕ}
    (enc₁ : ∀ b : Fin n, Fin M₁ → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X₁ Y)
    (enc₂ : ∀ b : Fin n, Fin M₂ → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin (n * k) → Y) :
    (∏ i : Fin (n * k), W.trans
      (flattenEncoder enc₁ i m₁ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩),
        flattenEncoder enc₂ i m₂ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩))
      (y i)) =
    ∏ b : Fin n, (strategyChannel W k).trans
      (enc₁ b m₁ (fun j t => y (finProdFinEquiv (⟨j.val, j.isLt.trans b.isLt⟩, t))),
        enc₂ b m₂ (fun j t => y (finProdFinEquiv (⟨j.val, j.isLt.trans b.isLt⟩, t))))
      (fun t => y (finProdFinEquiv (b, t))) := by
  simp only [strategyChannel, strategyLikelihood]
  let f : Fin (n * k) → ℝ := fun i => W.trans
    (flattenEncoder enc₁ i m₁ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩),
      flattenEncoder enc₂ i m₂ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)
  change (∏ i, f i) = _
  rw [← finProdFinEquiv.prod_comp f, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun t _ => ?_
  simp only [f, flattenEncoder_apply]

/-- Splitting a physical output sequence into consecutive strategy blocks is a bijection. -/
def blockOutputEquiv (n k : ℕ) : (Fin (n * k) → Y) ≃ (Fin n → Fin k → Y) where
  toFun y b t := y (finProdFinEquiv (b, t))
  invFun z i := z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv y := by
    funext i
    exact congrArg y (finProdFinEquiv.apply_symm_apply i)
  right_inv z := by
    funext b t
    change (fun p : Fin n × Fin k => z p.1 p.2) (finProdFinEquiv.symm (finProdFinEquiv (b, t))) =
      z b t
    rw [Equiv.symm_apply_apply]

open Classical in
/-- Flattening a finite block-channel code preserves every message pair's error probability. -/
theorem flatten_error (W : MACChannel X₁ X₂ Y) {n k M₁ M₂ : ℕ}
    (enc₁ : ∀ b : Fin n, Fin M₁ → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X₁ Y)
    (enc₂ : ∀ b : Fin n, Fin M₂ → (Fin b.val → (Fin k → Y)) → MACFeedbackStrat k X₂ Y)
    (dec : (Fin n → Fin k → Y) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    (∑ y : Fin (n * k) → Y,
      if dec (blockOutputEquiv n k y) ≠ (m₁, m₂) then
        ∏ i : Fin (n * k), W.trans
          (flattenEncoder enc₁ i m₁ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩),
            flattenEncoder enc₂ i m₂ (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)
      else 0) =
    ∑ z : Fin n → Fin k → Y,
      if dec z ≠ (m₁, m₂) then
        ∏ b : Fin n, (strategyChannel W k).trans
          (enc₁ b m₁ (fun j => z ⟨j.val, j.isLt.trans b.isLt⟩),
            enc₂ b m₂ (fun j => z ⟨j.val, j.isLt.trans b.isLt⟩)) (z b)
      else 0 := by
  apply Fintype.sum_equiv (blockOutputEquiv n k)
  intro y
  split_ifs with h
  · exact flatten_transition W enc₁ enc₂ m₁ m₂ y
  · rfl

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.flatten_transition,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.flatten_error] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
