import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.LosslessSourceCodingTwoHelpers

/-! ### Lossless source coding with two coded side-information helpers (Csiszár–Körner 1981) -/

/-- Block error probability of a lossless source code for `X^n` with two coded helpers observing
    `Y₁^n` and `Y₂^n` over a 3-DMS `(X, Y₁, Y₂) ~ P`: encoder `0` compresses `X^n`, helpers `1, 2`
    compress `Y₁^n, Y₂^n` separately, and the decoder must losslessly reconstruct `X^n` only. -/
noncomputable def twoHelperError {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X]
    (P : ProbDist (X × Y₁ × Y₂)) (n M₀ M₁ M₂ : ℕ)
    (enc₀ : (Fin n → X) → Fin M₀)
    (enc₁ : (Fin n → Y₁) → Fin M₁)
    (enc₂ : (Fin n → Y₂) → Fin M₂)
    (dec : Fin M₀ × Fin M₁ × Fin M₂ → Fin n → X) : ℝ :=
  ∑ s : Fin n → X × Y₁ × Y₂, (∏ i : Fin n, P.pmf (s i)) *
    if dec (enc₀ (fun i => (s i).1), enc₁ (fun i => (s i).2.1), enc₂ (fun i => (s i).2.2)) ≠
        (fun i => (s i).1) then 1 else 0

/-- Operational achievability of rate triple `(R₀, R₁, R₂)` for lossless coding of `X` with two
    separate coded side-information helpers `Y₁` and `Y₂`. -/
def IsTwoHelperAchievable {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X]
    (P : ProbDist (X × Y₁ × Y₂)) (R₀ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₀ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₀ + ε))))
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    ∃ (enc₀ : (Fin n → X) → Fin M₀)
      (enc₁ : (Fin n → Y₁) → Fin M₁)
      (enc₂ : (Fin n → Y₂) → Fin M₂)
      (dec : Fin M₀ × Fin M₁ × Fin M₂ → Fin n → X),
      twoHelperError P n M₀ M₁ M₂ enc₀ enc₁ enc₂ dec ≤ ε

/-- Weighted minimum achievable rate `inf_{(R₀, R₁, R₂)} (α₀ R₀ + α₁ R₁ + α₂ R₂)` for lossless
    coding of `X` with two helpers `(Y₁, Y₂)`. Note that the unweighted sum `R₀ + R₁ + R₂`
    trivially equals `H(X)` (attained at `(H(X), 0, 0)`), whereas varying positive weights
    `(α₀, α₁, α₂)` traces the full support function of the unknown rate region. -/
noncomputable def twoHelperWeightedMinRate {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X]
    (P : ProbDist (X × Y₁ × Y₂)) (α₀ α₁ α₂ : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ R₀ R₁ R₂ : ℝ, α₀ * R₀ + α₁ * R₁ + α₂ * R₂ = s ∧
    IsTwoHelperAchievable P R₀ R₁ R₂ }

/-! ### Rational 3-DMS instances -/

/-- Rational 3-DMS `P(x, y₁, y₂) = w(x, y₁, y₂) / ∑ w` from nonnegative integer weights. -/
noncomputable def source3OfWeights {kX kY₁ kY₂ : ℕ}
    (w : Fin kX → Fin kY₁ → Fin kY₂ → ℕ)
    (hw : 0 < ∑ x : Fin kX, ∑ y₁ : Fin kY₁, ∑ y₂ : Fin kY₂, w x y₁ y₂) :
    ProbDist (Fin kX × Fin kY₁ × Fin kY₂) where
  pmf := fun z =>
    (w z.1 z.2.1 z.2.2 : ℝ) / ∑ x : Fin kX, ∑ y₁ : Fin kY₁, ∑ y₂ : Fin kY₂, (w x y₁ y₂ : ℝ)
  nonneg := fun z => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ x : Fin kX, ∑ y₁ : Fin kY₁, ∑ y₂ : Fin kY₂, (w x y₁ y₂ : ℝ) := by
      exact_mod_cast hw
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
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

/-- Canonical binary encoding of a rational 3-DMS `(kX, kY₁, kY₂, w)`, positive integer weights
    `(α₀, α₁, α₂)`, and threshold query `(p, q, prec)`. -/
def encodeQuery (kX kY₁ kY₂ : ℕ) (w : Fin kX → Fin kY₁ → Fin kY₂ → ℕ)
    (α₀ α₁ α₂ p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kY₁ ++ encNat kY₂ ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y₁ : Fin kY₁ =>
      (List.ofFn fun y₂ : Fin kY₂ => encNat (w x y₁ y₂)).flatten).flatten).flatten ++
  encNat α₀ ++ encNat α₁ ++ encNat α₂ ++
  encNat p ++ encNat q ++ encNat prec

/-- Lossless Source Coding with Two Coded Side-Information Helpers (Csiszár–Körner 1981;
    El Gamal–Kim 2010, Lecture 11, p. 11–33): no single-letter (or computable) characterization
    of the optimal rate region for lossless coding of `X` with two helpers `(Y₁, Y₂)` is known.
    Formal proxy: is the weighted minimum rate `inf (α₀ R₀ + α₁ R₁ + α₂ R₂)` algorithmically
    computable from a rational description of `P(x, y₁, y₂)` and positive integer weights
    `(α₀, α₁, α₂)`, i.e., does a halting Turing machine answer every rational threshold query
    with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kY₁ kY₂ : ℕ) (w : Fin kX → Fin kY₁ → Fin kY₂ → ℕ)
      (α₀ α₁ α₂ p q prec : ℕ)
      (hw : 0 < ∑ x : Fin kX, ∑ y₁ : Fin kY₁, ∑ y₂ : Fin kY₂, w x y₁ y₂),
      0 < kX → 0 < kY₁ → 0 < kY₂ → 0 < α₀ → 0 < α₁ → 0 < α₂ → 0 < q → 0 < prec →
      let r := twoHelperWeightedMinRate (source3OfWeights w hw) (α₀ : ℝ) (α₁ : ℝ) (α₂ : ℝ)
      let inp := encodeQuery kX kY₁ kY₂ w α₀ α₁ α₂ p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (r ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ r → tmOutputs M inp false)

def problem : OpenProblem where
  id := "lossless-source-coding-two-helpers"
  title := "Lossless Source Coding with Two Coded Side-Information Helpers"
  category := .sourceCoding
  status := .open
  posedBy := "Imre Csiszár and János Körner"
  posedYear := 1981
  statement := Statement

end InfoTheory.Problems.LosslessSourceCodingTwoHelpers
