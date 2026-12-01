import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.AvcDeterministicMaximalError

/-! ### Arbitrarily varying channel (AVC) with deterministic codes and maximal error -/

/-- A finite-alphabet Arbitrarily Varying Channel (AVC) `W(y | x, s)`: a family of DMCs
    `X → Y` indexed by a finite state alphabet `S`. -/
abbrev AVC (S X Y : Type*) [Fintype S] [Fintype X] [Fintype Y] :=
  S → DMC X Y

/-- Error probability of a deterministic `(n, M)` block code `(enc, dec)` over an AVC `W` for
    message `m` and adversarial state sequence `s : Fin n → S`. -/
noncomputable def avcMsgStateError {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (W : AVC S X Y) (n M : ℕ) (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M)
    (m : Fin M) (s : Fin n → S) : ℝ :=
  ∑ y : Fin n → Y,
    if dec y ≠ m then (∏ i : Fin n, (W (s i)).trans (enc m i) (y i)) else 0

/-- Operational achievability of rate `R` over an AVC `W` using deterministic codes under the
    maximal-error criterion (uniformly over all messages `m` and all state sequences `s^n`). -/
def IsAvcDetMaxAchievable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (W : AVC S X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
      ∀ (m : Fin M) (s : Fin n → S), avcMsgStateError W n M enc dec m s ≤ ε

/-- Deterministic-code maximal-error capacity `C_det,max(W)` of an AVC `W`. -/
noncomputable def avcDetMaxCapacity {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (W : AVC S X Y) : ℝ :=
  sSup { R : ℝ | IsAvcDetMaxAchievable W R }

/-! ### Rational AVC instances -/

/-- Rational AVC `W(y | x, s) = v(s, x, y) / ∑_{y'} v(s, x, y')` from nonnegative integer
    weights (every rational AVC arises this way). -/
noncomputable def avcOfWeights {kS kX kY : ℕ}
    (v : Fin kS → Fin kX → Fin kY → ℕ)
    (hv : ∀ s x, 0 < ∑ y, v s x y) : AVC (Fin kS) (Fin kX) (Fin kY) :=
  fun s =>
    { trans := fun x y => (v s x y : ℝ) / ∑ y', (v s x y' : ℝ)
      nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
      sum_one := fun x => by
        have hpos : (0 : ℝ) < ∑ y', (v s x y' : ℝ) := by exact_mod_cast hv s x
        rw [← Finset.sum_div]
        exact div_self hpos.ne' }

/-! ### Machine model (as in `InfoTheory.Problems.DmbcWithFeedback`) -/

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

/-- Canonical binary encoding of a rational AVC `(kS, kX, kY, v)` and query `(p, q, prec)`. -/
def encodeQuery (kS kX kY : ℕ) (v : Fin kS → Fin kX → Fin kY → ℕ)
    (p q prec : ℕ) : List Bool :=
  encNat kS ++ encNat kX ++ encNat kY ++
  (List.ofFn fun s : Fin kS =>
    (List.ofFn fun x : Fin kX =>
      (List.ofFn fun y : Fin kY => encNat (v s x y)).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Deterministic-Code Maximal-Error Capacity of Arbitrarily Varying Channels (Ahlswede 1970;
    Csiszár–Narayan 1988; El Gamal–Kim 2010, Lecture 7, p. 7–11): while randomized-code AVC
    capacity and deterministic-code average-error AVC capacity have complete single-letter
    characterizations, the deterministic-code maximal-error capacity `C_det,max(W)` remains open
    (and subsumes Shannon's zero-error capacity of a DMC). Formal proxy: is `C_det,max(W)`
    algorithmically computable from a rational description of `W`, i.e., does a halting Turing
    machine answer every rational threshold query `C_det,max(W) ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kS kX kY : ℕ) (v : Fin kS → Fin kX → Fin kY → ℕ) (p q prec : ℕ)
      (hv : ∀ s x, 0 < ∑ y, v s x y),
      0 < kS → 0 < kX → 0 < q → 0 < prec →
      let cap := avcDetMaxCapacity (avcOfWeights v hv)
      let inp := encodeQuery kS kX kY v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "avc-deterministic-maximal-error"
  title := "Deterministic-Code Maximal-Error Capacity of Arbitrarily Varying Channels"
  category := .channelCapacity
  status := .open
  posedBy := "Rudolf Ahlswede; Imre Csiszár and Prakash Narayan"
  posedYear := 1970
  statement := Statement

end InfoTheory.Problems.AvcDeterministicMaximalError
