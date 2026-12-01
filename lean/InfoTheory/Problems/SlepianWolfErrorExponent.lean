import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.SlepianWolfErrorExponent

/-! ### Slepian–Wolf distributed lossless source coding error exponent -/

/-- Block error probability of a Slepian–Wolf `(n, M₁, M₂)` distributed source code `(f, g, dec)`
    for a discrete memoryless correlated source `P` on `X × Y`. -/
noncomputable def swCodeError {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ)
    (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → Y,
    if dec (f x, g y) ≠ (x, y) then (∏ i : Fin n, P.pmf (x i, y i)) else 0

/-- Optimal minimum block error probability `P_e*(P, n, M₁, M₂)` over all Slepian–Wolf
    `(n, M₁, M₂)` distributed source codes for `P`. -/
noncomputable def swMinError {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
    e = swCodeError P n M₁ M₂ f g dec }

/-- Optimal Slepian–Wolf error exponent `E_SW(P, R₁, R₂)` (in bits) at rate pair `(R₁, R₂)`. -/
noncomputable def slepianWolfErrorExponent {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (R₁ R₂ : ℝ) : ℝ :=
  sSup { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

/-! ### Strictly positive rational joint sources -/

/-- Strictly positive rational joint source `P(x, y) = v(x, y) / ∑_{x', y'} v(x', y')` from
    positive integer weights. -/
noncomputable def jointDistOfPosWeights {kX kY : ℕ}
    (v : Fin kX → Fin kY → ℕ) (hv : ∀ x y, 0 < v x y)
    (hkX : 0 < kX) (hkY : 0 < kY) : ProbDist (Fin kX × Fin kY) where
  pmf := fun xy => (v xy.1 xy.2 : ℝ) / ∑ p : Fin kX × Fin kY, (v p.1 p.2 : ℝ)
  nonneg := fun xy => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ p : Fin kX × Fin kY, (v p.1 p.2 : ℝ) := by
      have h0 : (0 : ℝ) < (v ⟨0, hkX⟩ ⟨0, hkY⟩ : ℝ) := by exact_mod_cast hv ⟨0, hkX⟩ ⟨0, hkY⟩
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun p _ => Nat.cast_nonneg (v p.1 p.2))
          (Finset.mem_univ (⟨0, hkX⟩, ⟨0, hkY⟩)))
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

/-- Canonical binary encoding of a strictly positive rational joint source `(kX, kY, v)`,
    rate pair `(r1Num / r1Den, r2Num / r2Den)`, and threshold query `(p, q, prec)`. -/
def encodeQuery (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ)
    (r1Num r1Den r2Num r2Den p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kY ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y : Fin kY => encNat (v x y)).flatten).flatten ++
  encNat r1Num ++ encNat r1Den ++ encNat r2Num ++ encNat r2Den ++
  encNat p ++ encNat q ++ encNat prec

/-- Error Exponent of Slepian–Wolf Distributed Source Coding (Gallager 1976; Csiszár–Körner–Marton
    1977; Csiszár–Körner 1981, Ch. 3 §1, Problems 5–7, pp. 264–266; Csiszár 1982): while the
    Gallager random-binning lower bound and the Csiszár–Körner–Marton sphere-packing upper bound
    agree near the Slepian–Wolf rate boundary (high-rate regime), determining the exact optimal
    Slepian–Wolf error exponent `E_SW(P, R₁, R₂)` at larger rates below `(log₂ |X|, log₂ |Y|)`
    remains open (and subsumes channel-coding reliability functions for symmetric channels via
    linear coset / modulo-additive reductions). Formal proxy: is `E_SW(P, R₁, R₂)` algorithmically
    computable from a strictly positive rational joint source `P` (`2 ≤ kX, 2 ≤ kY`) and rational
    rates `0 ≤ R₁ < log₂ kX`, `0 ≤ R₂ < log₂ kY`, i.e., does a halting Turing machine answer
    every rational threshold query `E_SW(P, R₁, R₂) ≶ p / q` with promise gap `1 / prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kY : ℕ) (v : Fin kX → Fin kY → ℕ)
      (r1Num r1Den r2Num r2Den p q prec : ℕ)
      (hv : ∀ x y, 0 < v x y)
      (hkX : 2 ≤ kX) (hkY : 2 ≤ kY),
      0 < r1Den → 0 < r2Den → 0 < q → 0 < prec →
      let R₁ := (r1Num : ℝ) / (r1Den : ℝ)
      let R₂ := (r2Num : ℝ) / (r2Den : ℝ)
      R₁ < log2 (kX : ℝ) →
      R₂ < log2 (kY : ℝ) →
      let E := slepianWolfErrorExponent
        (jointDistOfPosWeights v hv (by omega) (by omega)) R₁ R₂
      let inp := encodeQuery kX kY v r1Num r1Den r2Num r2Den p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (E ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ E → tmOutputs M inp false)

def problem : OpenProblem where
  id := "slepian-wolf-error-exponent"
  title := "Error Exponent of Slepian–Wolf Distributed Source Coding"
  category := .sourceCoding
  status := .open
  posedBy := "Robert G. Gallager; Imre Csiszár, János Körner, and Katalin Marton"
  posedYear := 1976
  statement := Statement

end InfoTheory.Problems.SlepianWolfErrorExponent
