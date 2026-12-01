import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.BscFeedbackReliabilityFunction

/-! ### Binary symmetric channel with noiseless causal feedback -/

/-- Output-sequence probability `P(y^n | m)` for a fixed-length `(n, M)` causal-feedback block
    code over `BSC(p)`, where the `i`-th transmitted bit depends on the message `m` and all
    previous channel outputs `(y_0, ..., y_{i-1})`. -/
noncomputable def bscFeedbackProb (p : ℝ) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (m : Fin M) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n,
    if y i = enc i m (fun j : Fin i.1 => y ⟨j.1, lt_trans j.2 i.2⟩)
    then (1 - p) else p

/-- Average block decoding error probability of an `(n, M)` causal-feedback code `(enc, dec)`
    over `BSC(p)`. -/
noncomputable def bscFeedbackAvgError (p : ℝ) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M) : ℝ :=
  if M = 0 then 0 else
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, ∑ y : Fin n → Bool,
        if dec y ≠ m then bscFeedbackProb p n M enc m y else 0

/-- Optimal minimum average error probability `P_{e,f}*(p, n, M)` over all fixed-length `(n, M)`
    causal-feedback block codes for `BSC(p)`. -/
noncomputable def bscFeedbackMinError (p : ℝ) (n M : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M), e = bscFeedbackAvgError p n M enc dec }

/-- Fixed-length feedback reliability function `E_f(p, R)` (in bits) of `BSC(p)` at rate `R`. -/
noncomputable def bscFeedbackReliability (p R : ℝ) : ℝ :=
  sSup { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
      (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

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

/-- Canonical binary encoding of rational crossover probability `p = pNum / pDen`,
    rate `R = rNum / rDen`, and threshold query `(tNum, tDen, prec)`. -/
def encodeQuery (pNum pDen rNum rDen tNum tDen prec : ℕ) : List Bool :=
  encNat pNum ++ encNat pDen ++ encNat rNum ++ encNat rDen ++
  encNat tNum ++ encNat tDen ++ encNat prec

/-- Reliability Function of the Binary Symmetric Channel with Noiseless Feedback
    (Berlekamp 1964; Zigangirov 1970; Csiszár–Körner 1981, Ch. 2 §5, Problem 33(c)–(d),
    pp. 199–201): although feedback does not increase the capacity `1 - h(p)` of `BSC(p)` and
    the fixed-length feedback error exponent `E_f(p, R)` is known above a critical rate `R_crit(p)`
    (where it equals the sphere-packing exponent) and at zero rate (the Berlekamp–Zigangirov
    tangent/rubber-band exponent), its exact value for intermediate rates `0 < R < R_crit(p)`
    remains open. Formal proxy: is `E_f(p, R)` algorithmically computable for rational
    `p ∈ (0, 1/2)` and rational `R ∈ (0, 1 - h(p))`, i.e., does a halting Turing machine answer
    every rational threshold query `E_f(p, R) ≶ tNum / tDen` with promise gap `1 / prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (pNum pDen rNum rDen tNum tDen prec : ℕ),
      0 < pNum → 2 * pNum < pDen →
      0 < rNum → 0 < rDen → 0 < tDen → 0 < prec →
      let p := (pNum : ℝ) / (pDen : ℝ)
      let R := (rNum : ℝ) / (rDen : ℝ)
      R < 1 - binaryEntropy p →
      let E := bscFeedbackReliability p R
      let inp := encodeQuery pNum pDen rNum rDen tNum tDen prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (E ≤ (tNum : ℝ) / (tDen : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((tNum : ℝ) / (tDen : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ E → tmOutputs M inp false)

def problem : OpenProblem where
  id := "bsc-feedback-reliability-function"
  title := "Reliability Function of the Binary Symmetric Channel with Noiseless Feedback"
  category := .channelCapacity
  status := .open
  posedBy := "Elwyn R. Berlekamp; Kamil Sh. Zigangirov; Imre Csiszár and János Körner"
  posedYear := 1964
  statement := Statement

end InfoTheory.Problems.BscFeedbackReliabilityFunction
