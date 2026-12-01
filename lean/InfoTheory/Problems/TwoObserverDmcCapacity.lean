import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.TwoObserverDmcCapacity

/-! ### DMC with two distributed rate-limited observers (oblivious relays / CEO-like channel) -/

/-- Average error probability of a 2-observer `(n, M, K₁, K₂)` block code `(enc, obs₁, obs₂, dec)`
    over a DMC `W : DMC X (Y₁ × Y₂)`. One transmitter sends `enc m : Fin n → X`; two distributed
    observers compress their local channel outputs `Y₁ⁿ` and `Y₂ⁿ` independently to indices in
    `Fin K₁` and `Fin K₂` over noiseless rate-limited links; a central decoder recovers `m` from
    `(obs₁ y₁ⁿ, obs₂ y₂ⁿ)`. -/
noncomputable def twoObserverAvgError {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : DMC X (Y₁ × Y₂)) (n M K₁ K₂ : ℕ)
    (enc : Fin M → Fin n → X)
    (obs₁ : (Fin n → Y₁) → Fin K₁)
    (obs₂ : (Fin n → Y₂) → Fin K₂)
    (dec : Fin K₁ × Fin K₂ → Fin M) : ℝ :=
  if M = 0 then 0 else
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) ≠ m
        then (∏ i : Fin n, W.trans (enc m i) (y i))
        else 0

/-- Operational achievability of communication rate `R_X` over `W : DMC X (Y₁ × Y₂)` with
    distributed observer link rates `(R₁, R₂)`. -/
def IsTwoObserverAchievable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : DMC X (Y₁ × Y₂)) (R₁ R₂ R_X : ℝ) : Prop :=
  0 ≤ R_X ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_X)))
    let K₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    let K₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    ∃ (enc : Fin M → Fin n → X)
      (obs₁ : (Fin n → Y₁) → Fin K₁)
      (obs₂ : (Fin n → Y₂) → Fin K₂)
      (dec : Fin K₁ × Fin K₂ → Fin M),
      twoObserverAvgError W n M K₁ K₂ enc obs₁ obs₂ dec ≤ ε

/-- Capacity `C(W, R₁, R₂)` of a DMC `W : DMC X (Y₁ × Y₂)` with two distributed rate-limited
    observers having link rates `R₁, R₂` to the central decoder. -/
noncomputable def twoObserverCapacity {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : DMC X (Y₁ × Y₂)) (R₁ R₂ : ℝ) : ℝ :=
  sSup { R_X : ℝ | IsTwoObserverAchievable W R₁ R₂ R_X }

/-! ### Rational 2-observer DMC instances -/

/-- Rational 2-output DMC `W(y₁, y₂ | x) = v(x, y₁, y₂) / ∑_{y₁', y₂'} v(x, y₁', y₂')` from
    nonnegative integer weights (every rational `DMC (Fin kX) (Fin k1 × Fin k2)` arises this way). -/
noncomputable def dmc2OfWeights {kX k1 k2 : ℕ}
    (v : Fin kX → Fin k1 → Fin k2 → ℕ)
    (hv : ∀ x, 0 < ∑ y1 : Fin k1, ∑ y2 : Fin k2, v x y1 y2) :
    DMC (Fin kX) (Fin k1 × Fin k2) where
  trans := fun x y =>
    (v x y.1 y.2 : ℝ) / ∑ y1 : Fin k1, ∑ y2 : Fin k2, (v x y1 y2 : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y1 : Fin k1, ∑ y2 : Fin k2, (v x y1 y2 : ℝ) := by
      exact_mod_cast hv x
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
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

/-- Canonical binary encoding of a rational 2-observer DMC `(kX, k1, k2, v)`, rational observer
    link rates `(r1Num / r1Den, r2Num / r2Den)`, and rational threshold query `(p, q, prec)`. -/
def encodeQuery (kX k1 k2 : ℕ) (v : Fin kX → Fin k1 → Fin k2 → ℕ)
    (r1Num r1Den r2Num r2Den p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat k1 ++ encNat k2 ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y1 : Fin k1 =>
      (List.ofFn fun y2 : Fin k2 => encNat (v x y1 y2)).flatten).flatten).flatten ++
  encNat r1Num ++ encNat r1Den ++ encNat r2Num ++ encNat r2Den ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity of a DMC with Two Distributed Rate-Limited Observers (Csiszár–Körner 1981, Ch. 3 §2,
    Problem 17, pp. 297–298; Sanderovich–Shamai–Steinberg–Kramer 2008): a single transmitter
    communicates over `W(y₁, y₂ | x)` to two non-cooperating observers who forward compressed
    descriptions at rates `(R₁, R₂)` to a joint decoder. While the one-observer case reduces to a
    single-letter formula and special cases (e.g. conditionally independent outputs `Y₁ - X - Y₂`
    under oblivious relays, or one unlimited observer) are known, a general single-letter capacity
    characterization for arbitrary `W(y₁, y₂ | x)` and `(R₁, R₂)` remains open. Formal proxy: is
    `twoObserverCapacity W R₁ R₂` algorithmically computable from rational descriptions of `W`,
    `R₁`, and `R₂` (i.e., does a halting Turing machine answer every rational threshold query
    `C(W, R₁, R₂) ≶ p/q` with promise gap `1/prec`)? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX k1 k2 : ℕ) (v : Fin kX → Fin k1 → Fin k2 → ℕ)
      (r1Num r1Den r2Num r2Den p q prec : ℕ)
      (hv : ∀ x, 0 < ∑ y1 : Fin k1, ∑ y2 : Fin k2, v x y1 y2),
      0 < kX → 0 < k1 → 0 < k2 → 0 < r1Den → 0 < r2Den → 0 < q → 0 < prec →
      let cap := twoObserverCapacity (dmc2OfWeights v hv)
        ((r1Num : ℝ) / (r1Den : ℝ)) ((r2Num : ℝ) / (r2Den : ℝ))
      let inp := encodeQuery kX k1 k2 v r1Num r1Den r2Num r2Den p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "two-observer-dmc-capacity"
  title := "Capacity of a DMC with Two Distributed Rate-Limited Observers"
  category := .networkInfoTheory
  status := .open
  posedBy := "Imre Csiszár and János Körner; Amir Sanderovich, Shlomo Shamai (Shitz), Yossef Steinberg, and Gerhard Kramer"
  posedYear := 1981
  statement := Statement

end InfoTheory.Problems.TwoObserverDmcCapacity
