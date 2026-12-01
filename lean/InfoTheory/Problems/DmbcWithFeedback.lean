import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.DmbcWithFeedback

/-! ### Two-receiver discrete memoryless broadcast channel with noiseless feedback -/

/-- A causal feedback encoder for a two-receiver DMBC `W : BroadcastChannel X Y₁ Y₂`:
    at channel use `i`, the transmitter maps the message pair `(m₁, m₂)` and all strictly past
    channel outputs `(Y₁^i, Y₂^i)` to a channel input `X`. -/
abbrev BCFbEncoder (n M₁ M₂ : ℕ) (X Y₁ Y₂ : Type*) :=
  Fin M₁ → Fin M₂ → ∀ i : Fin n, (Fin i.1 → Y₁ × Y₂) → X

/-- Probability of joint output sequence `y : Fin n → Y₁ × Y₂` given messages `(m₁, m₂)` under
    the causal feedback encoder `enc` over the memoryless broadcast channel `W`. -/
noncomputable def bcFbOutputProb {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (y : Fin n → Y₁ × Y₂) : ℝ :=
  ∏ i : Fin n, W.trans (enc m₁ m₂ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i)

/-- Average joint decoding error probability of an `(n, M₁, M₂)` feedback broadcast code. -/
noncomputable def bcFbAvgError {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
        if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
        then bcFbOutputProb W enc m₁ m₂ y else 0

/-- Operational achievability of rate pair `(R₁, R₂)` over a two-receiver DMBC `W` with noiseless
    causal output feedback `(Y₁, Y₂)` to the transmitter. -/
def IsBCFbAchievable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂)
      (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂),
      bcFbAvgError W enc dec₁ dec₂ ≤ ε

/-- Feedback capacity region `C_FB(W)` of a two-receiver DMBC with noiseless output feedback. -/
def bcFeedbackCapacityRegion {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  closure { p | IsBCFbAchievable W p.1 p.2 }

/-- Feedback sum-capacity `C_FB,sum(W) = sup_{(R₁, R₂) ∈ C_FB(W)} (R₁ + R₂)`. -/
noncomputable def bcFeedbackSumCapacity {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { s : ℝ | ∃ p ∈ bcFeedbackCapacityRegion W, s = p.1 + p.2 }

/-! ### Rational DMBC instances -/

/-- Two-receiver DMBC `W(y₁, y₂ | x) = v(x, y₁, y₂) / ∑_{y₁', y₂'} v(x, y₁', y₂')` from
    nonnegative integer weights (every rational DMBC arises this way). -/
noncomputable def dmbcOfWeights {a b c : ℕ} (v : Fin a → Fin b → Fin c → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂) : BroadcastChannel (Fin a) (Fin b) (Fin c) where
  trans := fun x y => (v x y.1 y.2 : ℝ) / ∑ y₁, ∑ y₂, (v x y₁ y₂ : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y₁, ∑ y₂, (v x y₁ y₂ : ℝ) := by exact_mod_cast hv x
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    exact div_self hpos.ne'

/-! ### Machine model (as in `InfoTheory.Problems.CorrelatedSourcesOverMac`) -/

/-- Deterministic single-tape Turing machine over `{false, true}` with halt state `0`. -/
structure TuringMachine where
  numStates : ℕ
  hpos : 1 < numStates
  trans : Fin numStates → Bool → Fin numStates × Bool × Bool

/-- Configuration `(state, head, tape)` of a Turing machine. -/
structure TMConfig (M : TuringMachine) where
  state : Fin M.numStates
  head : ℤ
  tape : ℤ → Bool

/-- Single execution step of a Turing machine. -/
def tmStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.1 = 0 then cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    let newTape : ℤ → Bool := fun p => if p = cfg.head then res.2.1 else cfg.tape p
    let newHead : ℤ := if res.2.2 then cfg.head + 1 else cfg.head - 1
    ⟨res.1, newHead, newTape⟩

/-- Run a Turing machine for `steps` steps. -/
def tmRun (M : TuringMachine) (steps : ℕ) (cfg : TMConfig M) : TMConfig M :=
  Nat.rec cfg (fun _ c => tmStep M c) steps

/-- Predicate: `M` halts on input bitstring `inp` with output bit `b` at tape cell `0`. -/
def tmOutputs (M : TuringMachine) (inp : List Bool) (b : Bool) : Prop :=
  let init : TMConfig M :=
    ⟨⟨1, M.hpos⟩, 0, fun p => if 0 ≤ p then inp.getD p.toNat false else false⟩
  ∃ steps : ℕ, (tmRun M steps init).state.1 = 0 ∧ (tmRun M steps init).tape 0 = b

/-- Prefix-free unary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Canonical binary encoding of a rational DMBC `(a, b, c, v)` and query `(p, q, prec)`. -/
def encodeQuery (a b c : ℕ) (v : Fin a → Fin b → Fin c → ℕ) (p q prec : ℕ) : List Bool :=
  encNat a ++ encNat b ++ encNat c ++
  (List.ofFn fun x : Fin a =>
    (List.ofFn fun y₁ : Fin b =>
      (List.ofFn fun y₂ : Fin c => encNat (v x y₁ y₂)).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity Region of the Discrete Memoryless Broadcast Channel with Feedback
    (Dueck 1980; Shayevitz–Wigger 2013; Cover–Thomas 1991, Ch. 14 Historical Notes):
    no single-letter (or computable) characterization of the feedback capacity region or sum-capacity
    is known for general non-physically-degraded two-receiver DMBCs. Formal proxy: is the feedback
    sum-capacity `C_FB,sum(W)` algorithmically computable from a rational description of `W`,
    i.e., does a halting Turing machine answer every rational threshold query `C_FB,sum(W) ≶ p/q`
    with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (a b c : ℕ) (v : Fin a → Fin b → Fin c → ℕ) (p q prec : ℕ)
      (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂),
      0 < a → 0 < q → 0 < prec →
      let cap := bcFeedbackSumCapacity (dmbcOfWeights v hv)
      let inp := encodeQuery a b c v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "dmbc-with-feedback"
  title := "Capacity Region of the General Discrete Memoryless Broadcast Channel with Feedback"
  category := .networkInfoTheory
  status := .open
  posedBy := "Gunter Dueck"
  posedYear := 1980
  statement := Statement

end InfoTheory.Problems.DmbcWithFeedback
