import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.KornerMartonModuloSum

/-! ### Lossless distributed computation of the binary modulo-two sum (Körner–Marton 1979) -/

/-- Block error probability of a distributed lossless code for the componentwise modulo-two sum
    `X^n ⊕ Y^n` of a correlated binary memoryless source `(X, Y) ~ P`: encoder 1 sees only `X^n`,
    encoder 2 sees only `Y^n`, and the decoder must reproduce `fun i => xor (X i) (Y i)`. -/
noncomputable def moduloSumError (P : ProbDist (Bool × Bool)) (n M₁ M₂ : ℕ)
    (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → Fin n → Bool) : ℝ :=
  ∑ s : Fin n → Bool × Bool, (∏ i : Fin n, P.pmf (s i)) *
    if dec (enc₁ (fun i => (s i).1), enc₂ (fun i => (s i).2)) ≠
        (fun i => xor (s i).1 (s i).2) then 1 else 0

/-- Operational achievability of rate pair `(R₁, R₂)` for lossless distributed encoding of
    `X ⊕ Y` over a binary 2-DMS `P`: for every `ε > 0` and all sufficiently large `n`, there exist
    separate encoders of alphabet sizes `max 1 ⌊2^{n (R₁ + ε)}⌋` and `max 1 ⌊2^{n (R₂ + ε)}⌋`
    and a joint decoder with block error probability at most `ε`. -/
def IsModuloSumAchievable (P : ProbDist (Bool × Bool)) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    ∃ (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → Fin n → Bool),
      moduloSumError P n M₁ M₂ enc₁ enc₂ dec ≤ ε

/-- Minimum achievable sum-rate `R_sum*(P)` for lossless distributed computation of `X ⊕ Y`. -/
noncomputable def moduloSumMinSumRate (P : ProbDist (Bool × Bool)) : ℝ :=
  sInf { S : ℝ | ∃ R₁ R₂ : ℝ, R₁ + R₂ = S ∧ IsModuloSumAchievable P R₁ R₂ }

/-! ### Rational binary source instances -/

/-- Binary 2-DMS `P(x, y) = w(x, y) / ∑ w` from nonnegative integer weights (every rational
    distribution on `Bool × Bool` arises this way). -/
noncomputable def binSourceOfWeights (w : Bool → Bool → ℕ)
    (hw : 0 < ∑ x : Bool, ∑ y : Bool, w x y) : ProbDist (Bool × Bool) where
  pmf := fun z => (w z.1 z.2 : ℝ) / ∑ x : Bool, ∑ y : Bool, (w x y : ℝ)
  nonneg := fun z => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ x : Bool, ∑ y : Bool, (w x y : ℝ) := by exact_mod_cast hw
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

/-- Canonical binary encoding of a rational binary 2-DMS `w` and threshold query `(p, q, prec)`. -/
def encodeQuery (w : Bool → Bool → ℕ) (p q prec : ℕ) : List Bool :=
  encNat (w false false) ++ encNat (w false true) ++
  encNat (w true false) ++ encNat (w true true) ++
  encNat p ++ encNat q ++ encNat prec

/-- Körner–Marton Modulo-Two Sum Problem (Körner–Marton 1979; Ahlswede–Han 1983; Cover–Thomas
    1991, Ch. 14 Historical Notes): no single-letter (or computable) characterization of the
    optimal rate region or minimum sum-rate `R_sum*(P)` is known for general asymmetric binary
    sources `(X, Y) ~ P`. Formal proxy: is `R_sum*(P)` algorithmically computable from a rational
    description of `P`, i.e., does a halting Turing machine answer every rational threshold query
    `R_sum*(P) ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (w : Bool → Bool → ℕ) (p q prec : ℕ)
      (hw : 0 < ∑ x : Bool, ∑ y : Bool, w x y),
      0 < q → 0 < prec →
      let r := moduloSumMinSumRate (binSourceOfWeights w hw)
      let inp := encodeQuery w p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (r ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ r → tmOutputs M inp false)

def problem : OpenProblem where
  id := "korner-marton-modulo-sum"
  title := "Körner–Marton Modulo-Two Sum Problem for General Binary Sources"
  category := .sourceCoding
  status := .open
  posedBy := "János Körner and Katalin Marton"
  posedYear := 1979
  statement := Statement

end InfoTheory.Problems.KornerMartonModuloSum
