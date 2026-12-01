import InfoTheory.Core

/-!
# Decidability of Linear Information Inequalities

A *linear information inequality* on `n` discrete random variables is an inequality
`∑_{S ⊆ [n]} b_S · H(X_S) ≥ 0` with integer (equivalently, rational) coefficients `b_S`. It is
*valid* if it holds for every joint distribution of `n` finite-valued random variables, i.e. on
the set `Γ*_n` of entropic vectors (equivalently, by continuity, on its closure `cl(Γ*_n)`).

Pippenger (1986) called the valid inequalities the "laws of information theory". Yeung
(*Information Theory and Network Coding*, 2008, §13.3) notes that knowing `Γ*_n` would in
principle decide every such inequality; Shannon-type inequalities are decided by a linear program
(ITIP), but Zhang and Yeung (1998) found a valid non-Shannon-type inequality for `n = 4`, and
Matúš (2007) showed that `cl(Γ*_4)` is not polyhedral.

The decision problem ("IIP"): **is there an algorithm that, given `n` and integer coefficients
`b`, decides whether the inequality is valid?** Invalidity is recursively enumerable (search
finite distributions with rational probabilities), so IIP is co-r.e. (Abo Khamis, Kolaitis, Ngo
and Suciu, ICALP 2020, Thm 7). Li (IEEE T-IT 2023) proved the *conditional* version
undecidable; the unconditional linear version remains open.

The algorithm is a deterministic single-tape Turing machine over `{false, true}` (the same model
as `InfoTheory.Problems.NetworkCodingCapacityDecidability`, copied here so that the statement is
self-contained). The instance is encoded as `n` in unary followed by the `2^n` coefficients, the
coefficient of the subset `S` whose bit mask is `m` coming in position `m`, each coefficient in
sign-magnitude unary.
-/

open scoped BigOperators

namespace InfoTheory.Problems.LinearInformationInequalityDecidability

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

/-- Single execution step of a Turing machine (no-op once in halt state `0`). -/
def tmStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.1 = 0 then cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    let newTape : ℤ → Bool := fun p => if p = cfg.head then res.2.1 else cfg.tape p
    let newHead : ℤ := if res.2.2 then cfg.head + 1 else cfg.head - 1
    ⟨res.1, newHead, newTape⟩

/-- Run a Turing machine for `steps` steps from initial configuration `cfg`. -/
def tmRun (M : TuringMachine) (steps : ℕ) (cfg : TMConfig M) : TMConfig M :=
  Nat.rec cfg (fun _ c => tmStep M c) steps

/-- Predicate: `M` halts on binary input `inp` with output bit `b` at tape cell `0`. -/
def tmOutputs (M : TuringMachine) (inp : List Bool) (b : Bool) : Prop :=
  let init : TMConfig M :=
    ⟨⟨1, M.hpos⟩, 0, fun p => if 0 ≤ p then inp.getD p.toNat false else false⟩
  ∃ steps : ℕ, (tmRun M steps init).state.1 = 0 ∧ (tmRun M steps init).tape 0 = b

/-- Prefix-free unary encoding of a natural number as a bit list. -/
def encNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The subset of `Fin n` encoded by the bits of `m`. -/
def maskSubset (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i.1

/-- Sign-magnitude unary encoding of an integer. -/
def encInt (z : ℤ) : List Bool := (if z < 0 then [true] else [false]) ++ encNat z.natAbs

/-- Encoding of the linear inequality `∑_{m < 2^n} b m · H(X_{maskSubset n m}) ≥ 0`. -/
def encodeIneq (n : ℕ) (b : Fin (2 ^ n) → ℤ) : List Bool :=
  encNat n ++ (List.ofFn fun m : Fin (2 ^ n) => encInt (b m)).flatten

/-- The inequality with integer coefficients `b` holds for every entropic vector of `n` discrete
    random variables (equivalently, on the closure `cl(Γ*_n)`). -/
def IsValidLinearInequality (n : ℕ) (b : Fin (2 ^ n) → ℤ) : Prop :=
  ∀ h : Finset (Fin n) → ℝ, IsEntropicVector n h →
    0 ≤ ∑ m : Fin (2 ^ n), (b m : ℝ) * h (maskSubset n m.1)

/-- Is there a Turing machine that halts on every encoded linear inequality and outputs `true`
    exactly on the valid ones? -/
def Statement : Prop :=
  ∃ M : TuringMachine, ∀ (n : ℕ) (b : Fin (2 ^ n) → ℤ),
    (∃ bit : Bool, tmOutputs M (encodeIneq n b) bit) ∧
    (tmOutputs M (encodeIneq n b) true ↔ IsValidLinearInequality n b)

def problem : OpenProblem where
  id := "linear-information-inequality-decidability"
  title := "Decidability of Linear Information Inequalities"
  category := .entropyInequalities
  status := .open
  posedBy := "Nicholas Pippenger"
  posedYear := 1986
  statement := Statement

end InfoTheory.Problems.LinearInformationInequalityDecidability
