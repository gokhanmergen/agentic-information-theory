import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.ZeroUndetectedErrorCapacity

/-! ### Zero-undetected-error (erasures-only) block codes over a DMC -/

/-- Strict zero-undetected-error condition for an erasures-only `(n, M)` block code `(enc, dec)`
    over a DMC `W`: whenever the decoder outputs `some m'`, no distinct message `m ≠ m'` can
    produce `y` with positive probability. -/
def IsZeroUndetectedErrorCode {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) : Prop :=
  ∀ (m m' : Fin M) (y : Fin n → Y),
    m ≠ m' → dec y = some m' → (W.power n).trans (enc m) y = 0

/-- Total (erasure) error probability of message `m` for an erasure-option `(n, M)` code
    `(enc, dec)` over a DMC `W`. Under `IsZeroUndetectedErrorCode`, this equals the erasure
    probability `Pr[dec(Y^n) = none | m]`. -/
noncomputable def zueMsgError {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M))
    (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if dec y ≠ some m then (W.power n).trans (enc m) y else 0

/-- Operational achievability of rate `R` over a DMC `W` with strictly zero undetected error
    and vanishing maximal erasure probability. -/
def IsZueAchievable {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)),
      IsZeroUndetectedErrorCode W n M enc dec ∧
      ∀ m : Fin M, zueMsgError W n M enc dec m ≤ ε

/-- Zero-undetected-error (erasures-only) capacity `C_{0u}(W)` of a DMC `W`. -/
noncomputable def zeroUndetectedErrorCapacity {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  sSup { R : ℝ | IsZueAchievable W R }

/-! ### Rational DMC instances -/

/-- Rational DMC `W(y | x) = v(x, y) / ∑_{y'} v(x, y')` from nonnegative integer weights
    (every rational DMC arises this way). -/
noncomputable def dmcOfWeights {kX kY : ℕ}
    (v : Fin kX → Fin kY → ℕ)
    (hv : ∀ x, 0 < ∑ y, v x y) : DMC (Fin kX) (Fin kY) where
  trans := fun x y => (v x y : ℝ) / ∑ y', (v x y' : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y', (v x y' : ℝ) := by exact_mod_cast hv x
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-! ### Machine model (as in `InfoTheory.Problems.AvcDeterministicMaximalError`) -/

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

/-- Canonical binary encoding of a rational DMC `(kX, kY, v)` and query `(p, q, prec)`. -/
def encodeQuery (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ)
    (p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kY ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y : Fin kY => encNat (v x y)).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Zero-Undetected-Error Capacity of Discrete Memoryless Channels (Forney 1968;
    Pinsker–Ševerdjaev 1970; Csiszár–Körner 1981, Ch. 2 §5, Problem 32, p. 199;
    Csiszár–Narayan 1995): while the positivity condition `C_{0u}(W) > 0` and several special
    classes are characterized, no single-letter characterization or general algorithm for
    `C_{0u}(W)` is known. Formal proxy: is `C_{0u}(W)` algorithmically computable from a
    rational description of `W`, i.e., does a halting Turing machine answer every rational
    threshold query `C_{0u}(W) ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ) (p q prec : ℕ)
      (hv : ∀ x, 0 < ∑ y, v x y),
      0 < kX → 0 < kY → 0 < q → 0 < prec →
      let cap := zeroUndetectedErrorCapacity (dmcOfWeights v hv)
      let inp := encodeQuery kX kY v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "zero-undetected-error-capacity"
  title := "Zero-Undetected-Error Capacity of Discrete Memoryless Channels"
  category := .channelCapacity
  status := .open
  posedBy := "G. David Forney Jr.; M. S. Pinsker and A. Yu. Ševerdjaev; Imre Csiszár and János Körner"
  posedYear := 1968
  statement := Statement

end InfoTheory.Problems.ZeroUndetectedErrorCapacity
