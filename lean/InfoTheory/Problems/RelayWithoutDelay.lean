import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.RelayWithoutDelay

/-! ### Discrete memoryless relay channel without delay (El Gamal–Hassanpour 2005) -/

/-- An instantaneous (zero-delay) relay strategy for blocklength `n`: at channel use `i`,
    the relay maps the current and all past received symbols `(Y₁_0, ..., Y₁_i)` to its
    transmitted symbol `X₁_i`. -/
abbrev RwdRelay (n : ℕ) (Y₁ X₁ : Type*) :=
  ∀ i : Fin n, (Fin (i.1 + 1) → Y₁) → X₁

/-- Joint probability of relay output sequence `y₁` and destination output sequence `y` given
    source codeword `x` and instantaneous relay strategy `relay` over a factorized DM-RC
    without delay `p(y₁ | x) p(y | x, x₁, y₁)` (El Gamal–Kim 2010, p. 17–69). -/
noncomputable def rwdJointProb {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : RwdRelay n Y₁ X₁)
    (y₁ : Fin n → Y₁) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n,
    W₁.trans (x i) (y₁ i) *
    W₂.trans (x i, relay i (fun j => y₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), y₁ i) (y i)

/-- Average decoding error probability of an `(n, M)` code over a factorized DM-RC without delay. -/
noncomputable def rwdAvgError {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (relay : RwdRelay n Y₁ X₁)
    (dec : (Fin n → Y) → Fin M) : ℝ :=
  if M = 0 then 0 else
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
        if dec y ≠ m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0

/-- Operational achievability of rate `R` over a factorized DM-RC without delay `(W₁, W₂)`. -/
def IsRwdAchievable {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    ∃ (enc : Fin M → Fin n → X)
      (relay : RwdRelay n Y₁ X₁)
      (dec : (Fin n → Y) → Fin M),
      rwdAvgError W₁ W₂ enc relay dec ≤ ε

/-- Capacity `C_RWD(W₁, W₂)` of a factorized discrete memoryless relay channel without delay. -/
noncomputable def rwdCapacity {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) : ℝ :=
  sSup { R : ℝ | IsRwdAchievable W₁ W₂ R }

/-! ### Rational factorized DM-RC without delay instances -/

/-- Discrete memoryless channel `W(b | a) = v(a, b) / ∑_{b'} v(a, b')` from nonnegative
    integer weights. -/
noncomputable def dmcOfWeights {α β : Type*} [Fintype α] [Fintype β]
    (v : α → β → ℕ) (hv : ∀ a, 0 < ∑ b : β, v a b) : DMC α β where
  trans := fun a b => (v a b : ℝ) / ∑ b' : β, (v a b' : ℝ)
  nonneg := fun a b => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun a => by
    have hpos : (0 : ℝ) < ∑ b' : β, (v a b' : ℝ) := by exact_mod_cast hv a
    rw [← Finset.sum_div]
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

/-- Canonical binary encoding of a rational factorized DM-RC without delay
    `(kX, kX₁, kY₁, kY, v₁, v₂)` and query `(p, q, prec)`. -/
def encodeQuery (kX kX₁ kY₁ kY : ℕ)
    (v₁ : Fin kX → Fin kY₁ → ℕ)
    (v₂ : Fin kX × Fin kX₁ × Fin kY₁ → Fin kY → ℕ) (p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kX₁ ++ encNat kY₁ ++ encNat kY ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y₁ : Fin kY₁ => encNat (v₁ x y₁)).flatten).flatten ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun x₁ : Fin kX₁ =>
      (List.ofFn fun y₁ : Fin kY₁ =>
        (List.ofFn fun y : Fin kY => encNat (v₂ (x, x₁, y₁) y)).flatten).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity of the Discrete Memoryless Relay Channel Without Delay
    (El Gamal–Hassanpour 2005; El Gamal–Kim 2010, Lecture 17, p. 17–70): no single-letter
    (or computable) characterization of the capacity `C_RWD(W₁, W₂)` is known for general
    factorized relay channels `p(y₁ | x) p(y | x, x₁, y₁)` with instantaneous relaying.
    Formal proxy: is `C_RWD(W₁, W₂)` algorithmically computable from a rational description of
    `(W₁, W₂)`, i.e., does a halting Turing machine answer every rational threshold query
    `C_RWD(W₁, W₂) ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kX₁ kY₁ kY : ℕ)
      (v₁ : Fin kX → Fin kY₁ → ℕ)
      (v₂ : Fin kX × Fin kX₁ × Fin kY₁ → Fin kY → ℕ)
      (p q prec : ℕ)
      (hv₁ : ∀ x, 0 < ∑ y₁ : Fin kY₁, v₁ x y₁)
      (hv₂ : ∀ t, 0 < ∑ y : Fin kY, v₂ t y),
      0 < kX → 0 < kX₁ → 0 < q → 0 < prec →
      let cap := rwdCapacity (dmcOfWeights v₁ hv₁) (dmcOfWeights v₂ hv₂)
      let inp := encodeQuery kX kX₁ kY₁ kY v₁ v₂ p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "relay-without-delay"
  title := "Capacity of the Discrete Memoryless Relay Channel Without Delay"
  category := .networkInfoTheory
  status := .open
  posedBy := "Abbas El Gamal and Navid Hassanpour"
  posedYear := 2005
  statement := Statement

end InfoTheory.Problems.RelayWithoutDelay
