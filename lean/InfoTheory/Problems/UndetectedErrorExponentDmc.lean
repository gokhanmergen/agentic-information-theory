import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.UndetectedErrorExponentDmc

/-! ### Erasure-option block codes and undetected-error exponent over a DMC -/

/-- Maximal total (erasure + undetected) error probability of an erasure-option `(n, M)`
    block code `(enc, dec)` over a DMC `W`. -/
noncomputable def totalMaxError {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun m => ∑ y : Fin n → Y, if dec y ≠ some m then (W.power n).trans (enc m) y else 0)
  else 0

/-- Maximal undetected error probability of an erasure-option `(n, M)` block code `(enc, dec)`
    over a DMC `W`. -/
noncomputable def undetectedMaxError {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun m => ∑ y : Fin n → Y,
        if ∃ m' : Fin M, dec y = some m' ∧ m' ≠ m then (W.power n).trans (enc m) y else 0)
  else 0

/-- Achievability of undetected-error exponent `E` at rate `R` under vanishing total
    (erasure + undetected) maximal error probability over a DMC `W`. -/
def IsUndetectedExponentAchievable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : DMC X Y) (R E : ℝ) : Prop :=
  0 ≤ E ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)),
      totalMaxError W n M enc dec ≤ ε ∧
      undetectedMaxError W n M enc dec ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))

/-- Optimal undetected-error exponent `E_u(W, R)` at rate `R` under vanishing total
    error probability over a DMC `W`. -/
noncomputable def undetectedErrorExponent {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : DMC X Y) (R : ℝ) : ℝ :=
  sSup { E : ℝ | IsUndetectedExponentAchievable W R E }

/-! ### Rational DMC instances -/

/-- Rational DMC `W(y | x) = v(x, y) / ∑_{y'} v(x, y')` from nonnegative integer weights. -/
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

/-- Canonical binary encoding of a rational DMC `(kX, kY, v)`, rational rate `rNum / rDen`,
    and threshold query `(p, q, prec)`. -/
def encodeQuery (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ)
    (rNum rDen p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kY ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y : Fin kY => encNat (v x y)).flatten).flatten ++
  encNat rNum ++ encNat rDen ++ encNat p ++ encNat q ++ encNat prec

/-- Optimal Undetected-Error Exponent of Discrete Memoryless Channels (Forney 1968;
    Csiszár–Körner 1981, Ch. 2 §5, Theorem 5.11, Corollary 5.11B, Discussion p. 179,
    Problem 14(b) p. 183; Telatar 1992): even when the total (erasure + undetected) error
    probability is merely required to vanish, the optimal undetected-error exponent
    `E_u(W, R)` of a strictly positive DMC at rate `0 < R < C(W)` has no known single-letter
    characterization or general computation procedure. Restricting to strictly positive
    rational DMCs (`v x y > 0`) ensures `E_u(W, R) ≤ -log₂(min W) < ∞`.
    Formal proxy: does a halting Turing machine answer every rational threshold query
    `E_u(W, rNum / rDen) ≶ p / q` with promise gap `1 / prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ) (rNum rDen p q prec : ℕ)
      (hv : ∀ x, 0 < ∑ y, v x y),
      0 < kX → 0 < kY → (∀ x y, 0 < v x y) →
      0 < rNum → 0 < rDen → 0 < q → 0 < prec →
      let W := dmcOfWeights v hv
      let R := (rNum : ℝ) / (rDen : ℝ)
      R < W.capacity →
      let exp := undetectedErrorExponent W R
      let inp := encodeQuery kX kY v rNum rDen p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (exp ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ exp → tmOutputs M inp false)

def problem : OpenProblem where
  id := "undetected-error-exponent-dmc"
  title := "Optimal Undetected-Error Exponent of Discrete Memoryless Channels"
  category := .channelCapacity
  status := .open
  posedBy := "G. David Forney Jr.; Imre Csiszár and János Körner; Emre Telatar"
  posedYear := 1968
  statement := Statement

end InfoTheory.Problems.UndetectedErrorExponentDmc
