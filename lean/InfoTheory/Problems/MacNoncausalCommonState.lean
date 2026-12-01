import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.MacNoncausalCommonState

/-! ### Multiple-access channel with noncausal common state at both encoders -/

/-- Average decoding error probability of an `(n, M₁, M₂)` code for a two-sender discrete
    memoryless MAC `W(y | x₁, x₂, s)` with i.i.d. state `S ~ Ps` known noncausally to both
    encoders (`enc₁`, `enc₂` each observe the entire state sequence `s : Fin n → S`) and unknown
    to the decoder. -/
noncomputable def macStateAvgError {S X₁ X₂ Y : Type*}
    [Fintype S] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → (Fin n → S) → Fin n → X₁)
    (enc₂ : Fin M₂ → (Fin n → S) → Fin n → X₂)
    (dec : (Fin n → Y) → Fin M₁ × Fin M₂) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ s : Fin n → S,
        (∏ i : Fin n, Ps.pmf (s i)) *
          ∑ y : Fin n → Y,
            if dec y ≠ (m₁, m₂)
            then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
            else 0

/-- Operational achievability of rate pair `(R₁, R₂)` over a state-dependent DM-MAC `(Ps, W)`
    when the entire state sequence `S^n` is known noncausally at both encoders. -/
def IsMacStateAchievable {S X₁ X₂ Y : Type*}
    [Fintype S] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc₁ : Fin M₁ → (Fin n → S) → Fin n → X₁)
      (enc₂ : Fin M₂ → (Fin n → S) → Fin n → X₂)
      (dec : (Fin n → Y) → Fin M₁ × Fin M₂),
      macStateAvgError Ps W enc₁ enc₂ dec ≤ ε

/-- Capacity region `C(Ps, W)` of a DM-MAC with noncausal common state at both encoders. -/
def macCommonStateCapacityRegion {S X₁ X₂ Y : Type*}
    [Fintype S] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) : Set (ℝ × ℝ) :=
  closure { p | IsMacStateAchievable Ps W p.1 p.2 }

/-- Sum-capacity `C_sum(Ps, W) = sup_{(R₁, R₂) ∈ C(Ps, W)} (R₁ + R₂)` of a DM-MAC with
    noncausal common state at both encoders. -/
noncomputable def macCommonStateSumCapacity {S X₁ X₂ Y : Type*}
    [Fintype S] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) : ℝ :=
  sSup { s : ℝ | ∃ p ∈ macCommonStateCapacityRegion Ps W, s = p.1 + p.2 }

/-! ### Rational state-dependent DM-MAC instances -/

/-- State distribution `Ps(s) = ws(s) / ∑_{s'} ws(s')` from nonnegative integer weights. -/
noncomputable def stateOfWeights {kS : ℕ} (ws : Fin kS → ℕ)
    (hws : 0 < ∑ s : Fin kS, ws s) : ProbDist (Fin kS) where
  pmf := fun s => (ws s : ℝ) / ∑ s' : Fin kS, (ws s' : ℝ)
  nonneg := fun s => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) < ∑ s' : Fin kS, (ws s' : ℝ) := by exact_mod_cast hws
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-- State-dependent DM-MAC `W(y | x₁, x₂, s) = v(s, x₁, x₂, y) / ∑_{y'} v(s, x₁, x₂, y')`
    from nonnegative integer weights (every rational instance arises this way). -/
noncomputable def macStateOfWeights {kS kX₁ kX₂ kY : ℕ}
    (v : Fin kS → Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
    (hv : ∀ s x₁ x₂, 0 < ∑ y : Fin kY, v s x₁ x₂ y) :
    Fin kS → MACChannel (Fin kX₁) (Fin kX₂) (Fin kY) :=
  fun s =>
    { trans := fun x y => (v s x.1 x.2 y : ℝ) / ∑ y' : Fin kY, (v s x.1 x.2 y' : ℝ)
      nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
      sum_one := fun x => by
        have hpos : (0 : ℝ) < ∑ y' : Fin kY, (v s x.1 x.2 y' : ℝ) := by
          exact_mod_cast hv s x.1 x.2
        rw [← Finset.sum_div]
        exact div_self hpos.ne' }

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

/-- Canonical binary encoding of a rational state-dependent DM-MAC `(kS, kX₁, kX₂, kY, ws, v)`
    and query `(p, q, prec)`. -/
def encodeQuery (kS kX₁ kX₂ kY : ℕ) (ws : Fin kS → ℕ)
    (v : Fin kS → Fin kX₁ → Fin kX₂ → Fin kY → ℕ) (p q prec : ℕ) : List Bool :=
  encNat kS ++ encNat kX₁ ++ encNat kX₂ ++ encNat kY ++
  (List.ofFn fun s : Fin kS => encNat (ws s)).flatten ++
  (List.ofFn fun s : Fin kS =>
    (List.ofFn fun x₁ : Fin kX₁ =>
      (List.ofFn fun x₂ : Fin kX₂ =>
        (List.ofFn fun y : Fin kY => encNat (v s x₁ x₂ y)).flatten).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity Region of the Multiple-Access Channel with Noncausal Common State at Both Encoders
    (El Gamal–Kim 2010, Lecture 7, p. 7–50): no single-letter (or computable) characterization
    of the capacity region or sum-capacity is known for a general DM-MAC with i.i.d. channel state
    available noncausally to both encoders. Formal proxy: is the sum-capacity `C_sum(Ps, W)`
    algorithmically computable from a rational description of `(Ps, W)`, i.e., does a halting
    Turing machine answer every rational threshold query `C_sum(Ps, W) ≶ p/q` with promise gap
    `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kS kX₁ kX₂ kY : ℕ) (ws : Fin kS → ℕ)
      (v : Fin kS → Fin kX₁ → Fin kX₂ → Fin kY → ℕ) (p q prec : ℕ)
      (hws : 0 < ∑ s : Fin kS, ws s)
      (hv : ∀ s x₁ x₂, 0 < ∑ y : Fin kY, v s x₁ x₂ y),
      0 < kX₁ → 0 < kX₂ → 0 < q → 0 < prec →
      let cap := macCommonStateSumCapacity (stateOfWeights ws hws) (macStateOfWeights v hv)
      let inp := encodeQuery kS kX₁ kX₂ kY ws v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "mac-noncausal-common-state"
  title := "Capacity Region of the Multiple-Access Channel with Noncausal Common State at Both Encoders"
  category := .networkInfoTheory
  status := .open
  posedBy := "Abbas El Gamal and Young-Han Kim"
  posedYear := 2010
  statement := Statement

end InfoTheory.Problems.MacNoncausalCommonState
