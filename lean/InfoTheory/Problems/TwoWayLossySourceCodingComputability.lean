import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.TwoWayLossySourceCodingComputability

/-! ### Interactive two-way lossy source coding with arbitrarily many rounds -/

/-- Full `q`-round transcript space for round alphabet sizes `M : Fin q → ℕ`. -/
abbrev ProtocolTranscript (q : ℕ) (M : Fin q → ℕ) :=
  ∀ r : Fin q, Fin (M r)

/-- Prefix of the first `k ≤ q` messages of a `q`-round interactive transcript. -/
abbrev PrefixTranscript (q : ℕ) (M : Fin q → ℕ) (k : ℕ) (hk : k ≤ q) :=
  ∀ j : Fin k, Fin (M ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)

/-- Execute the first `k ≤ q` rounds of an alternating interactive protocol on inputs `(x₁, x₂)`:
    even rounds (`r % 2 = 0`) are sent by terminal 1 (`stepA`) and odd rounds (`r % 2 = 1`)
    are sent by terminal 2 (`stepB`). -/
def runPrefix {X₁ X₂ : Type*} {n q : ℕ} {M : Fin q → ℕ}
    (stepA : ∀ r : Fin q, (Fin n → X₁) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (stepB : ∀ r : Fin q, (Fin n → X₂) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    ∀ (k : ℕ) (hk : k ≤ q), PrefixTranscript q M k hk
  | 0, _ => fun j => Fin.elim0 j
  | k + 1, hk =>
    let prev := runPrefix stepA stepB x₁ x₂ k (Nat.le_of_succ_le hk)
    let r : Fin q := ⟨k, hk⟩
    let nextMsg : Fin (M r) :=
      if k % 2 = 0 then stepA r x₁ prev else stepB r x₂ prev
    fun j =>
      if hj : j.1 < k then
        prev ⟨j.1, hj⟩
      else
        have hjeq : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin q) = r := by
          ext
          dsimp [r]
          omega
        hjeq ▸ nextMsg

/-- Full `q`-round interactive transcript produced on source blocks `(x₁, x₂)`. -/
def runTranscript {X₁ X₂ : Type*} {n q : ℕ} {M : Fin q → ℕ}
    (stepA : ∀ r : Fin q, (Fin n → X₁) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (stepB : ∀ r : Fin q, (Fin n → X₂) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) : ProtocolTranscript q M :=
  runPrefix stepA stepB x₁ x₂ q le_rfl

/-- Average per-letter distortion of terminal 2's reconstruction `dec₁` of `X₁^n` from `(X₂^n, t)`. -/
noncomputable def twoWayAvgDist₁ {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) {n q : ℕ} {M : Fin q → ℕ}
    (stepA : ∀ r : Fin q, (Fin n → X₁) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (stepB : ∀ r : Fin q, (Fin n → X₂) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (dec₁ : (Fin n → X₂) → ProtocolTranscript q M → (Fin n → X₁)) : ℝ :=
  ∑ x : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (x i)) *
    ((1 / (n : ℝ)) * ∑ i : Fin n,
      d₁.dist (x i).1
        (dec₁ (fun j => (x j).2)
          (runTranscript stepA stepB (fun j => (x j).1) (fun j => (x j).2)) i))

/-- Average per-letter distortion of terminal 1's reconstruction `dec₂` of `X₂^n` from `(X₁^n, t)`. -/
noncomputable def twoWayAvgDist₂ {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (P : ProbDist (X₁ × X₂)) (d₂ : Distortion X₂ X₂) {n q : ℕ} {M : Fin q → ℕ}
    (stepA : ∀ r : Fin q, (Fin n → X₁) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (stepB : ∀ r : Fin q, (Fin n → X₂) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
    (dec₂ : (Fin n → X₁) → ProtocolTranscript q M → (Fin n → X₂)) : ℝ :=
  ∑ x : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (x i)) *
    ((1 / (n : ℝ)) * ∑ i : Fin n,
      d₂.dist (x i).2
        (dec₂ (fun j => (x j).1)
          (runTranscript stepA stepB (fun j => (x j).1) (fun j => (x j).2)) i))

/-- Operational achievability of total sum-rate `R` for two-way lossy source coding of `(X₁, X₂) ~ P`
    at distortion thresholds `(D₁, D₂)` using an unrestricted finite number of interactive rounds `q`. -/
def IsTwoWayLossySumRateAchievable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (D₁ D₂ R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε > 0, ∃ q : ℕ, 1 ≤ q ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ (M : Fin q → ℕ)
      (stepA : ∀ r : Fin q, (Fin n → X₁) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
      (stepB : ∀ r : Fin q, (Fin n → X₂) → PrefixTranscript q M r.1 (Nat.le_of_lt r.2) → Fin (M r))
      (dec₁ : (Fin n → X₂) → ProtocolTranscript q M → (Fin n → X₁))
      (dec₂ : (Fin n → X₁) → ProtocolTranscript q M → (Fin n → X₂)),
      (∀ r : Fin q, 1 ≤ M r) ∧
      (∏ r : Fin q, M r) ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) ∧
      twoWayAvgDist₁ P d₁ stepA stepB dec₁ ≤ D₁ + ε ∧
      twoWayAvgDist₂ P d₂ stepA stepB dec₂ ≤ D₂ + ε

/-- Minimum interactive two-way lossy sum-rate `R_sum*(P, d₁, d₂, D₁, D₂)` over all finite
    numbers of communication rounds `q ≥ 1`. -/
noncomputable def twoWayLossyMinSumRate {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (D₁ D₂ : ℝ) : ℝ :=
  sInf { R : ℝ | IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R }

/-! ### Rational source and distortion instances -/

/-- Joint 2-DMS `P(x₁, x₂) = w(x₁, x₂) / ∑ w` from nonnegative integer weights. -/
noncomputable def sourceOfWeights {k₁ k₂ : ℕ} (w : Fin k₁ → Fin k₂ → ℕ)
    (hw : 0 < ∑ x₁, ∑ x₂, w x₁ x₂) : ProbDist (Fin k₁ × Fin k₂) where
  pmf := fun z => (w z.1 z.2 : ℝ) / ∑ x₁, ∑ x₂, (w x₁ x₂ : ℝ)
  nonneg := fun z => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ x₁, ∑ x₂, (w x₁ x₂ : ℝ) := by exact_mod_cast hw
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    exact div_self hpos.ne'

/-- Nonnegative integer-valued distortion measure `d(x, x̂) ∈ ℕ ⊆ ℝ≥0`. -/
def distOfTable {k : ℕ} (d : Fin k → Fin k → ℕ) : Distortion (Fin k) (Fin k) where
  dist := fun x y => (d x y : ℝ)
  nonneg := fun _ _ => Nat.cast_nonneg _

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

/-- Canonical binary encoding of a rational two-way lossy source coding instance
    `(k₁, k₂, w, d₁, d₂, a₁, b₁, a₂, b₂)` and rational threshold query `(p, q, prec)`. -/
def encodeQuery (k₁ k₂ : ℕ) (w : Fin k₁ → Fin k₂ → ℕ)
    (d₁ : Fin k₁ → Fin k₁ → ℕ) (d₂ : Fin k₂ → Fin k₂ → ℕ)
    (a₁ b₁ a₂ b₂ p q prec : ℕ) : List Bool :=
  encNat k₁ ++ encNat k₂ ++
  (List.ofFn fun x₁ : Fin k₁ => (List.ofFn fun x₂ : Fin k₂ => encNat (w x₁ x₂)).flatten).flatten ++
  (List.ofFn fun x : Fin k₁ => (List.ofFn fun x' : Fin k₁ => encNat (d₁ x x')).flatten).flatten ++
  (List.ofFn fun y : Fin k₂ => (List.ofFn fun y' : Fin k₂ => encNat (d₂ y y')).flatten).flatten ++
  encNat a₁ ++ encNat b₁ ++ encNat a₂ ++ encNat b₂ ++
  encNat p ++ encNat q ++ encNat prec

/-- Computability of Interactive Two-Way Lossy Source Coding (Kaspi 1985; El Gamal–Kim 2010,
    Lecture 21, pp. 21–20 to 21–22; Ma–Ishwar 2011): while Kaspi characterized the `q`-round
    rate-distortion region for every fixed `q`, no computable finite-letter characterization is
    known when arbitrarily many rounds of interaction are permitted. Formal proxy: is the
    minimum interactive sum-rate `R_sum*(P, d₁, d₂, D₁, D₂)` algorithmically computable from
    rational source weights `w`, integer distortion tables `d₁, d₂` with `d₁(x,x) = d₂(y,y) = 0`,
    and rational thresholds `D₁ = a₁/b₁, D₂ = a₂/b₂`, i.e., does a halting Turing machine answer
    every rational threshold query `R_sum* ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (k₁ k₂ : ℕ) (w : Fin k₁ → Fin k₂ → ℕ)
      (d₁ : Fin k₁ → Fin k₁ → ℕ) (d₂ : Fin k₂ → Fin k₂ → ℕ)
      (a₁ b₁ a₂ b₂ p q prec : ℕ)
      (hw : 0 < ∑ x₁, ∑ x₂, w x₁ x₂),
      (∀ x, d₁ x x = 0) → (∀ y, d₂ y y = 0) →
      0 < b₁ → 0 < b₂ → 0 < q → 0 < prec →
      let Rsum := twoWayLossyMinSumRate (sourceOfWeights w hw)
        (distOfTable d₁) (distOfTable d₂)
        ((a₁ : ℝ) / (b₁ : ℝ)) ((a₂ : ℝ) / (b₂ : ℝ))
      let inp := encodeQuery k₁ k₂ w d₁ d₂ a₁ b₁ a₂ b₂ p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (Rsum ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ Rsum → tmOutputs M inp false)

def problem : OpenProblem where
  id := "two-way-lossy-source-coding-computability"
  title := "Computability of the Interactive Two-Way Lossy Source Coding Rate-Distortion Region"
  category := .sourceCoding
  status := .open
  posedBy := "Amiram H. Kaspi; Abbas El Gamal and Young-Han Kim"
  posedYear := 1985
  statement := Statement

end InfoTheory.Problems.TwoWayLossySourceCodingComputability
