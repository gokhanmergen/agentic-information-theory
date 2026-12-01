import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.CorrelatedSourcesOverBc

/-! ### Lossless transmission of a 2-DMS over a two-receiver DMBC (Han–Costa 1987) -/

/-- Joint decoding error probability of a lossless joint source–channel code mapping `k` symbols
    of the i.i.d. correlated source `(U, V) ~ P` onto `n` uses of the two-receiver DMBC `W`:
    the transmitter sees `(U^k, V^k)`, receiver 1 must reproduce `U^k` from `Y₁^n`, and
    receiver 2 must reproduce `V^k` from `Y₂^n`. -/
noncomputable def bcJsccError {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (k n : ℕ)
    (enc : (Fin k → U × V) → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) : ℝ :=
  ∑ s : Fin k → U × V, (∏ i : Fin k, P.pmf (s i)) *
    ∑ y : Fin n → Y₁ × Y₂,
      if dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) ∨
         dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2) then
        (W.power n).trans (enc s) y
      else 0

/-- The correlated source `P` is losslessly transmissible over the DMBC `W` at `ρ ≥ 0` source
    symbols per channel use: for every `δ > 0` and all large `n`, there exist codes sending
    `⌊ρ n⌋` source pairs in `n` channel uses with joint error probability at most `δ`.
    (`ρ = 1` is the matched-bandwidth setting of Han–Costa 1987.) -/
def IsBcTransmissibleAtRatio {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧
  ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (enc : (Fin (Nat.floor (ρ * n)) → U × V) → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin (Nat.floor (ρ * n)) → U)
      (dec₂ : (Fin n → Y₂) → Fin (Nat.floor (ρ * n)) → V),
      bcJsccError P W (Nat.floor (ρ * n)) n enc dec₁ dec₂ ≤ δ

/-- Optimal source–channel rate `ρ_BC*(P, W)`: supremum of ratios (source pairs per channel use)
    at which `P` is losslessly transmissible over the DMBC `W`. -/
noncomputable def optimalBcTransmissionRatio {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { ρ : ℝ | IsBcTransmissibleAtRatio P W ρ }

/-! ### Rational instances -/

/-- Source pmf `P(u, v) = w(u, v) / ∑ w` from nonnegative integer weights. -/
noncomputable def sourceOfWeights {a b : ℕ} (w : Fin a → Fin b → ℕ)
    (hw : 0 < ∑ u, ∑ t, w u t) : ProbDist (Fin a × Fin b) where
  pmf := fun z => (w z.1 z.2 : ℝ) / ∑ u, ∑ t, (w u t : ℝ)
  nonneg := fun z => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ u, ∑ t, (w u t : ℝ) := by exact_mod_cast hw
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    exact div_self hpos.ne'

/-- DMBC `W(y₁, y₂ | x) = v(x, y₁, y₂) / ∑_{y₁', y₂'} v(x, y₁', y₂')` from nonnegative integer
    weights. -/
noncomputable def dmbcOfWeights {c d e : ℕ} (v : Fin c → Fin d → Fin e → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂) : BroadcastChannel (Fin c) (Fin d) (Fin e) where
  trans := fun x y => (v x y.1 y.2 : ℝ) / ∑ y₁, ∑ y₂, (v x y₁ y₂ : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y₁, ∑ y₂, (v x y₁ y₂ : ℝ) := by exact_mod_cast hv x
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

/-- Canonical binary encoding of a rational source–DMBC instance `(a, b, c, d, e, w, v)` and
    threshold query `(p, q, prec)`. -/
def encodeQuery (a b c d e : ℕ) (w : Fin a → Fin b → ℕ) (v : Fin c → Fin d → Fin e → ℕ)
    (p q prec : ℕ) : List Bool :=
  encNat a ++ encNat b ++ encNat c ++ encNat d ++ encNat e ++
  (List.ofFn fun u : Fin a => (List.ofFn fun t : Fin b => encNat (w u t)).flatten).flatten ++
  (List.ofFn fun x : Fin c =>
    (List.ofFn fun y₁ : Fin d =>
      (List.ofFn fun y₂ : Fin e => encNat (v x y₁ y₂)).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Lossless Transmission of Correlated Sources over a Broadcast Channel
    (Han–Costa 1987; Kramer–Nair 2009; Cover–Thomas 1991, §14.10): no single-letter necessary and
    sufficient condition is known for general two-receiver DMBCs. Formal proxy: is the optimal
    source–channel rate `ρ_BC*(P, W)` algorithmically computable from rational descriptions of
    `P` and `W`, i.e., does a halting Turing machine answer every rational threshold query
    `ρ_BC* ≶ p/q` with promise gap `1/prec`? Degenerate sources concentrated on a single pair
    (where `ρ_BC* = +∞`) are excluded. -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (a b c d e : ℕ) (w : Fin a → Fin b → ℕ) (v : Fin c → Fin d → Fin e → ℕ) (p q prec : ℕ)
      (hw : 0 < ∑ u, ∑ t, w u t) (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂),
      0 < c → 0 < q → 0 < prec →
      (∀ u t, w u t < ∑ u', ∑ t', w u' t') →
      let ρ := optimalBcTransmissionRatio (sourceOfWeights w hw) (dmbcOfWeights v hv)
      let inp := encodeQuery a b c d e w v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (ρ ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ ρ → tmOutputs M inp false)

def problem : OpenProblem where
  id := "correlated-sources-over-bc"
  title := "Lossless Transmission of Correlated Sources over a Broadcast Channel"
  category := .networkInfoTheory
  status := .open
  posedBy := "Te Sun Han and Max H. M. Costa"
  posedYear := 1987
  statement := Statement

end InfoTheory.Problems.CorrelatedSourcesOverBc
