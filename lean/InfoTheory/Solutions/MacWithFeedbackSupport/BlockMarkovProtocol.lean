import InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovStates
import InfoTheory.Solutions.MacWithFeedbackSupport.BlockError

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open scoped BigOperators

/-- One block of the Cover–Leung protocol. Encoders share the previous pair,
each estimates the other user's current message from feedback, and the receiver
decodes the previous pair given the current pair. -/
structure BlockMarkovProtocol (M₁ M₂ X₁ X₂ Y : Type*) where
  enc₁ : M₁ × M₂ → M₁ → X₁
  enc₂ : M₁ × M₂ → M₂ → X₂
  learn₁ : M₁ × M₂ → M₂ → Y → M₁
  learn₂ : M₁ × M₂ → M₁ → Y → M₂
  decodePrevious : M₁ × M₂ → Y → M₁ × M₂

namespace BlockMarkovProtocol

variable {M₁ M₂ X₁ X₂ Y : Type*} {B : ℕ}

/-- The true pair from the block immediately before the indicated use. -/
def previousPair (initial : M₁ × M₂) (m₁ : Fin B → M₁) (m₂ : Fin B → M₂)
    (i : Fin B) : M₁ × M₂ :=
  (blockPrevious initial.1 i.val (blockPrefix m₁ i),
    blockPrevious initial.2 i.val (blockPrefix m₂ i))

/-- The ideal input pair when both local decoders have been correct. -/
def idealInput (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y) (initial : M₁ × M₂)
    (m₁ : Fin B → M₁) (m₂ : Fin B → M₂) (i : Fin B) : X₁ × X₂ :=
  let p := previousPair initial m₁ m₂ i
  (c.enc₁ p (m₁ i), c.enc₂ p (m₂ i))

/-- The three tests for one block along the true message path. -/
def good (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y) (initial : M₁ × M₂)
    (m₁ : Fin B → M₁) (m₂ : Fin B → M₂) (i : Fin B) (y : Y) : Prop :=
  let p := previousPair initial m₁ m₂ i
  c.learn₁ p (m₂ i) y = m₁ i ∧
    c.learn₂ p (m₁ i) y = m₂ i ∧ c.decodePrevious (m₁ i, m₂ i) y = p

/-- The first encoder's input from its own messages and the available feedback. -/
def firstEncoder (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y) (initial : M₁ × M₂)
    (m₁ : Fin B → M₁) (i : Fin B) (h : Fin i.val → Y) : X₁ :=
  c.enc₁ (forwardBlockState c.learn₂ initial i.val (blockPrefix m₁ i) h) (m₁ i)

/-- The second encoder's input from its own messages and the available feedback. -/
def secondEncoder (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y) (initial : M₁ × M₂)
    (m₂ : Fin B → M₂) (i : Fin B) (h : Fin i.val → Y) : X₂ :=
  let p := forwardBlockState (fun q => c.learn₁ q.swap) initial.swap i.val (blockPrefix m₂ i) h
  c.enc₂ p.swap (m₂ i)

theorem encoders_eq_ideal (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y) (initial : M₁ × M₂)
    (m₁ : Fin B → M₁) (m₂ : Fin B → M₂) (y : Fin B → Y)
    (h : ∀ i, c.good initial m₁ m₂ i (y i)) (i : Fin B) :
    (c.firstEncoder initial m₁ i (blockPrefix y i), c.secondEncoder initial m₂ i (blockPrefix y i)) =
      c.idealInput initial m₁ m₂ i := by
  have h₁ (j : Fin i.val) := (h ⟨j.val, j.isLt.trans i.isLt⟩).2.1
  have h₂ (j : Fin i.val) := (h ⟨j.val, j.isLt.trans i.isLt⟩).1
  unfold firstEncoder secondEncoder idealInput previousPair
  rw [forwardBlockState_eq_of_correct c.learn₂ initial i.val (blockPrefix m₁ i)
    (blockPrefix m₂ i) (blockPrefix y i) h₁]
  rw [forwardBlockState_eq_of_correct (fun p => c.learn₁ p.swap) initial.swap i.val
    (blockPrefix m₂ i) (blockPrefix m₁ i) (blockPrefix y i) h₂]
  rfl

private theorem previousPair_cons (initial : M₁ × M₂) (m₁ : Fin B → M₁)
    (m₂ : Fin B → M₂) (i : Fin B) :
    Fin.cons (α := fun _ => M₁ × M₂) initial (fun i => (m₁ i, m₂ i)) i.castSucc =
      previousPair initial m₁ m₂ i := by
  cases B with
  | zero => exact i.elim0
  | succ B =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- The receiver recovers every true pair when backward decoding succeeds on each
block and the terminal pair is supplied. -/
theorem receiver_eq_pairs (c : BlockMarkovProtocol M₁ M₂ X₁ X₂ Y)
    (initial terminal : M₁ × M₂) (m₁ : Fin (B + 1) → M₁) (m₂ : Fin (B + 1) → M₂)
    (y : Fin (B + 1) → Y) (hterm : (m₁ (Fin.last B), m₂ (Fin.last B)) = terminal)
    (h : ∀ i, c.good initial m₁ m₂ i (y i)) :
    backwardBlockStates c.decodePrevious (B + 1) terminal y =
      Fin.cons initial (fun i => (m₁ i, m₂ i)) := by
  let path : Fin (B + 1 + 1) → M₁ × M₂ :=
    Fin.cons initial (fun i => (m₁ i, m₂ i))
  have hlast : path (Fin.last (B + 1)) = terminal := hterm
  rw [← hlast]
  refine backwardBlockStates_eq_of_correct _ _ path y fun i => ?_
  change c.decodePrevious (m₁ i, m₂ i) (y i) = path i.castSucc
  rw [show path i.castSucc = previousPair initial m₁ m₂ i from previousPair_cons initial m₁ m₂ i]
  exact (h i).2.2

section OperationalCode

variable [Fintype X₁] [Fintype X₂] [Fintype Y]

private noncomputable def numberToWord (B M : ℕ) : Fin (M ^ B) ≃ (Fin B → Fin M) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).symm

/-- Decode a payload index as a word and append the agreed termination symbol. -/
noncomputable def withTerminal {M : ℕ} (B : ℕ) (terminal : Fin M)
    (m : Fin (M ^ B)) : Fin (B + 1) → Fin M :=
  Fin.snoc (numberToWord B M m) terminal

/-- The causal feedback code that sends (B) independent message pairs in (B+1)
blocks, including the termination block. -/
noncomputable def feedbackCode {M₁ M₂ : ℕ}
    (c : BlockMarkovProtocol (Fin M₁) (Fin M₂) X₁ X₂ Y)
    (B : ℕ) (initial terminal : Fin M₁ × Fin M₂) :
    FeedbackCode (B + 1) (M₁ ^ B) (M₂ ^ B) X₁ X₂ Y where
  enc₁ i m := c.firstEncoder initial (withTerminal B terminal.1 m) i
  enc₂ i m := c.secondEncoder initial (withTerminal B terminal.2 m) i
  dec y :=
    let q := backwardBlockStates c.decodePrevious (B + 1) terminal y
    ((numberToWord B M₁).symm (fun i => (q i.castSucc.succ).1),
      (numberToWord B M₂).symm (fun i => (q i.castSucc.succ).2))

open Classical in
/-- For each payload pair, the operational error is bounded by the sum of the
ideal local decoding error probabilities along its true path. -/
theorem feedbackCode_error_le {M₁ M₂ : ℕ}
    (c : BlockMarkovProtocol (Fin M₁) (Fin M₂) X₁ X₂ Y)
    (W : MACChannel X₁ X₂ Y) (B : ℕ) (initial terminal : Fin M₁ × Fin M₂)
    (m₁ : Fin (M₁ ^ B)) (m₂ : Fin (M₂ ^ B)) :
    let a := withTerminal B terminal.1 m₁
    let b := withTerminal B terminal.2 m₂
    (c.feedbackCode B initial terminal).errorAt W m₁ m₂ ≤
      ∑ i, (1 - ∑ y ∈ Finset.univ.filter (c.good initial a b i),
        W.trans (c.idealInput initial a b i) y) := by
  dsimp only
  apply FeedbackCode.errorAt_le_sum_block_failures
  · intro y hy
    unfold FeedbackCode.likelihood strategyLikelihood
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (fun x => W.trans x (y i))
      (c.encoders_eq_ideal initial _ _ y hy i)
  · intro y hy
    have hterm : (withTerminal B terminal.1 m₁ (Fin.last B),
        withTerminal B terminal.2 m₂ (Fin.last B)) = terminal := by
      rcases terminal with ⟨t₁, t₂⟩
      simp [withTerminal]
    have he := c.receiver_eq_pairs initial terminal _ _ y hterm hy
    simp only [feedbackCode]
    rw [he]
    simp only [Fin.cons_succ, withTerminal, Fin.snoc_castSucc]
    exact Prod.ext ((numberToWord B M₁).symm_apply_apply m₁)
      ((numberToWord B M₂).symm_apply_apply m₂)

end OperationalCode

end BlockMarkovProtocol
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol.encoders_eq_ideal,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol.receiver_eq_pairs,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol.feedbackCode_error_le] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
