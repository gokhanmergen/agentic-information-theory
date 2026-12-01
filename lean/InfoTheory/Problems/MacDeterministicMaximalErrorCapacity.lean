import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

/-! ### Two-user DM-MAC with deterministic codes and maximal probability of error -/

/-- Message-pair error probability of a deterministic `(n, M₁, M₂)` MAC block code
    `(f₁, f₂, dec)` over a two-user DM-MAC `W : DMC (X₁ × X₂) Y` at message pair `(m₁, m₂)`. -/
noncomputable def macMsgPairError {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DMC (X₁ × X₂) Y) (n M₁ M₂ : ℕ)
    (f₁ : Fin M₁ → Fin n → X₁) (f₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin n → Y) → Fin M₁ × Fin M₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  ∑ y : Fin n → Y,
    if dec y ≠ (m₁, m₂) then (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) else 0

/-- Operational achievability of rate pair `(R₁, R₂)` over a two-user DM-MAC `W` using
    deterministic block codes under the maximal-error criterion (uniformly over all
    message pairs `(m₁, m₂)`). -/
def IsMacMaxErrorAchievable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DMC (X₁ × X₂) Y) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (f₁ : Fin M₁ → Fin n → X₁) (f₂ : Fin M₂ → Fin n → X₂)
      (dec : (Fin n → Y) → Fin M₁ × Fin M₂),
      ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ ≤ ε

/-- Directional ray capacity `C_{max,ray}(W, α, β) = sup { t ≥ 0 | (t α, t β) achievable }`
    along a nonnegative ray `(α, β) ≠ (0, 0)`. Unlike linear weighted sum-rates (whose supremum
    could miss non-convexity), ray capacities uniquely determine the entire downward-closed
    maximal-error capacity region. -/
noncomputable def macMaxErrorRayCapacity {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DMC (X₁ × X₂) Y) (α β : ℝ) : ℝ :=
  sSup { t : ℝ | 0 ≤ t ∧ IsMacMaxErrorAchievable W (t * α) (t * β) }

/-! ### Rational DM-MAC instances -/

/-- Rational two-user DM-MAC `W(y | x₁, x₂) = v(x₁, x₂, y) / ∑_{y'} v(x₁, x₂, y')` from
    nonnegative integer weights. -/
noncomputable def macOfWeights {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y) : DMC (Fin k₁ × Fin k₂) (Fin kY) where
  trans := fun x y => (v x.1 x.2 y : ℝ) / ∑ y', (v x.1 x.2 y' : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y', (v x.1 x.2 y' : ℝ) := by exact_mod_cast hv x.1 x.2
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

/-- Canonical binary encoding of a rational two-user DM-MAC `(k₁, k₂, kY, v)`, rational ray
    direction `(aNum / aDen, bNum / bDen)`, and threshold query `(p, q, prec)`. -/
def encodeQuery (k₁ k₂ kY : ℕ) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (aNum aDen bNum bDen p q prec : ℕ) : List Bool :=
  encNat k₁ ++ encNat k₂ ++ encNat kY ++
  (List.ofFn fun x₁ : Fin k₁ =>
    (List.ofFn fun x₂ : Fin k₂ =>
      (List.ofFn fun y : Fin kY => encNat (v x₁ x₂ y)).flatten).flatten).flatten ++
  encNat aNum ++ encNat aDen ++ encNat bNum ++ encNat bDen ++
  encNat p ++ encNat q ++ encNat prec

/-- Maximal-Error Capacity Region of the Discrete Memoryless Multiple-Access Channel
    (Dueck 1978; Csiszár–Körner 1981, Ch. 3 §2, Remark after Def. 2.1 pp. 271–272, Discussion
    p. 283, Problem 3* p. 284): unlike single-user DMCs where average-error and maximal-error
    capacities coincide, Dueck (1978) proved that for deterministic codes over a two-user DM-MAC
    the maximal-error capacity region can be strictly smaller than the Ahlswede–Liao average-error
    capacity region. No computable single-letter characterization of the deterministic
    maximal-error capacity region is known (and it subsumes zero-error / AVC maximal-error
    combinatorial difficulties). Formal proxy: is the directional ray capacity
    `macMaxErrorRayCapacity W α β` algorithmically computable from a rational DM-MAC `W` and
    rational ray `(α, β) ∈ ℚ_≥0² \ {(0, 0)}`, i.e., does a halting Turing machine answer every
    rational threshold query `C_{max,ray}(W, α, β) ≶ p / q` with promise gap `1 / prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (k₁ k₂ kY : ℕ) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
      (aNum aDen bNum bDen p q prec : ℕ)
      (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y),
      0 < k₁ → 0 < k₂ → 0 < kY →
      0 < aNum + bNum → 0 < aDen → 0 < bDen → 0 < q → 0 < prec →
      let cap := macMaxErrorRayCapacity (macOfWeights v hv)
        ((aNum : ℝ) / (aDen : ℝ)) ((bNum : ℝ) / (bDen : ℝ))
      let inp := encodeQuery k₁ k₂ kY v aNum aDen bNum bDen p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "mac-deterministic-maximal-error-capacity"
  title := "Maximal-Error Capacity Region of the Discrete Memoryless Multiple-Access Channel"
  category := .networkInfoTheory
  status := .open
  posedBy := "Gunter Dueck; Imre Csiszár and János Körner"
  posedYear := 1978
  statement := Statement

end InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
