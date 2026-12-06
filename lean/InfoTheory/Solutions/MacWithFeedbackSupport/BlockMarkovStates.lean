import Mathlib.Data.Fin.Tuple.Basic

namespace InfoTheory.Solutions.MacWithFeedbackSupport

def blockPrefix {X : Type*} {n : ℕ} (v : Fin n → X) (i : Fin n) : Fin i.val → X :=
  fun j => v ⟨j.val, j.isLt.trans i.isLt⟩

/-- Last value of a prefix, with a prescribed value before the first block. -/
def blockPrevious {X : Type*} (initial : X) : (n : ℕ) → (Fin n → X) → X
  | 0, _ => initial
  | n + 1, x => x (Fin.last n)

/-- Update an encoder's estimate of the previous message pair from its own previous
messages and the common feedback. Its own coordinate is preserved exactly. -/
def forwardBlockState {M L Y : Type*} (learn : M × L → M → Y → L) (initial : M × L) :
    (n : ℕ) → (Fin n → M) → (Fin n → Y) → M × L
  | 0, _, _ => initial
  | n + 1, m, y =>
    let state := forwardBlockState learn initial n (Fin.init m) (Fin.init y)
    (m (Fin.last n), learn state (m (Fin.last n)) (y (Fin.last n)))

/-- If each local encoder decoder is correct along the true message path, the causal
updates agree with that path at the end of the prefix. -/
theorem forwardBlockState_eq_of_correct {M L Y : Type*} (learn : M × L → M → Y → L)
    (initial : M × L) (n : ℕ) (m : Fin n → M) (l : Fin n → L) (y : Fin n → Y)
    (h : ∀ i, learn
      (blockPrevious initial.1 i.val (blockPrefix m i), blockPrevious initial.2 i.val (blockPrefix l i))
      (m i) (y i) = l i) :
    forwardBlockState learn initial n m y =
      (blockPrevious initial.1 n m, blockPrevious initial.2 n l) := by
  induction n with
  | zero => cases initial; rfl
  | succ n ih =>
    have hs (i : Fin n) : learn
        (blockPrevious initial.1 i.val (blockPrefix (Fin.init m) i),
          blockPrevious initial.2 i.val (blockPrefix (Fin.init l) i))
        (Fin.init m i) (Fin.init y i) = Fin.init l i :=
      h i.castSucc
    have hl := h (Fin.last n)
    change learn (blockPrevious initial.1 n (Fin.init m), blockPrevious initial.2 n (Fin.init l))
      (m (Fin.last n)) (y (Fin.last n)) = l (Fin.last n) at hl
    simp only [forwardBlockState, blockPrevious]
    rw [ih (Fin.init m) (Fin.init l) (Fin.init y) hs, hl]

/-- Decode from the known terminal message pair, stepping backward one block at a time. -/
def backwardBlockStates {M Y : Type*} (learn : M → Y → M) :
    (n : ℕ) → M → (Fin n → Y) → Fin (n + 1) → M
  | 0, last, _ => fun _ => last
  | n + 1, last, y =>
    Fin.lastCases last
      (backwardBlockStates learn n (learn last (y (Fin.last n))) (Fin.init y))

/-- Backward decoding succeeds along the entire path if the terminal value and
every local decoder call on the true path are correct. -/
theorem backwardBlockStates_eq_of_correct {M Y : Type*} (learn : M → Y → M) (n : ℕ)
    (m : Fin (n + 1) → M) (y : Fin n → Y)
    (h : ∀ i, learn (m i.succ) (y i) = m i.castSucc) :
    backwardBlockStates learn n (m (Fin.last n)) y = m := by
  induction n with
  | zero =>
    funext i
    exact congrArg m (Fin.ext (by have hi := i.isLt; omega))
  | succ n ih =>
    funext i
    induction i using Fin.lastCases with
    | last => simp [backwardBlockStates]
    | cast i =>
      have hi (j : Fin n) :
          learn (Fin.init m j.succ) (Fin.init y j) = Fin.init m j.castSucc :=
        h j.castSucc
      have hlast : learn (m (Fin.last (n + 1))) (y (Fin.last n)) =
          Fin.init m (Fin.last n) :=
        h (Fin.last n)
      simp only [backwardBlockStates, Fin.lastCases_castSucc, hlast]
      exact congrFun (ih (Fin.init m) (Fin.init y) hi) i

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.forwardBlockState_eq_of_correct,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.backwardBlockStates_eq_of_correct] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
