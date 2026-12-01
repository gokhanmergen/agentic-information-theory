import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.PartiallyAsynchronousMac

/-! ### Partially asynchronous two-sender discrete memoryless multiple-access channel -/

/-- Symbol transmitted at position `i ∈ {0, ..., n + d - 1}` of the receiver's observation window
    when a repeated block code `enc` transmits consecutive messages `(m_prev, m_curr, m_next)` with
    frame offset `δ ≤ d < n` (El Gamal–Kim 2010, Lecture 24, p. 24–8). -/
def shiftedSym {X : Type*} {n d M : ℕ} (hd : d < n)
    (enc : Fin M → Fin n → X) (m_prev m_curr m_next : Fin M)
    (δ : ℕ) (hδ : δ ≤ d) (i : Fin (n + d)) : X :=
  if h1 : i.1 < δ then
    enc m_prev ⟨n - δ + i.1, by omega⟩
  else if h2 : i.1 < δ + n then
    enc m_curr ⟨i.1 - δ, by omega⟩
  else
    enc m_next ⟨i.1 - δ - n, by omega⟩

/-- Average block decoding error probability for the current message pair `(m₁c, m₂c)` over
    uniform independent triples `(m₁p, m₁c, m₁n)` and `(m₂p, m₂c, m₂n)` at sender delays
    `(d₁, d₂)` with `d₁ ≤ d, d₂ ≤ d < n`. -/
noncomputable def asyncMacBlockError {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ} (hd : d < n)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
      ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
          ∑ y : Fin (n + d) → Y,
            if dec y ≠ (m₁c, m₂c) then
              (W.power (n + d)).trans
                (fun i => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i,
                           shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
            else 0

/-- Operational achievability of rate pair `(R₁, R₂)` over a partially asynchronous DM-MAC `W`
    with maximum delay fraction `α` (`0 < α < 1`, where `min ⌊α n⌋ (n - 1) = ⌊α n⌋ < n` for
    all `n ≥ 1`): the same code `(enc₁, enc₂, dec)` must achieve error probability at most `ε`
    simultaneously for all unknown delays `d₁, d₂ ≤ ⌊α n⌋`. -/
def IsPartAsyncMacAchievable {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∃ hN : 1 ≤ N, ∀ (n : ℕ) (hn : N ≤ n),
    let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
      (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂),
      ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
        asyncMacBlockError W
          (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))
          enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ ≤ ε

/-- Closed capacity region `C_α(W)` of a partially asynchronous DM-MAC with delay fraction `α`. -/
def partAsyncMacCapacityRegion {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α : ℝ) : Set (ℝ × ℝ) :=
  closure { p | IsPartAsyncMacAchievable W α p.1 p.2 }

/-- Ray capacity `C_ray(W, α, w₁, w₂) = sup { R ≥ 0 | (w₁ R, w₂ R) ∈ C_α(W) }` along a positive
    ray `(w₁, w₂)`. Unlike linear functionals (`w₁ R₁ + w₂ R₂`), whose supremum over any set
    equals its supremum over the convex hull and thus collapses to the known synchronous MAC
    weighted sum-capacity, ray capacities distinguish the non-convex region `C_α(W)` from both
    the synchronous and totally asynchronous regions and uniquely determine `C_α(W)`. -/
noncomputable def partAsyncMacRayCapacity {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ) : ℝ :=
  sSup { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α }

/-! ### Rational DM-MAC instances -/

/-- DM-MAC `W(y | x₁, x₂) = v(x₁, x₂, y) / ∑_{y'} v(x₁, x₂, y')` from nonnegative integer weights. -/
noncomputable def macOfWeights {kX₁ kX₂ kY : ℕ} (v : Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y) : MACChannel (Fin kX₁) (Fin kX₂) (Fin kY) where
  trans := fun x y => (v x.1 x.2 y : ℝ) / ∑ y', (v x.1 x.2 y' : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y', (v x.1 x.2 y' : ℝ) := by exact_mod_cast hv x.1 x.2
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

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

/-- Canonical binary encoding of a rational partially asynchronous DM-MAC instance
    `(kX₁, kX₂, kY, v, a, b, w₁, w₂)` and rational threshold query `(p, q, prec)`. -/
def encodeQuery (kX₁ kX₂ kY : ℕ) (v : Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
    (a b w₁ w₂ p q prec : ℕ) : List Bool :=
  encNat kX₁ ++ encNat kX₂ ++ encNat kY ++
  (List.ofFn fun x₁ : Fin kX₁ =>
    (List.ofFn fun x₂ : Fin kX₂ =>
      (List.ofFn fun y : Fin kY => encNat (v x₁ x₂ y)).flatten).flatten).flatten ++
  encNat a ++ encNat b ++ encNat w₁ ++ encNat w₂ ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity Region of the Partially Asynchronous Discrete Memoryless Multiple-Access Channel
    (El Gamal–Kim 2010, Lecture 24, pp. 24–7 to 24–10 and p. 24–23 Open Problem): when two
    senders have unknown frame delays bounded by `⌊α n⌋` (`0 < α < 1`), no computable
    single-letter characterization of the capacity region `C_α(W)` is known. Formal proxy:
    is the ray capacity `C_ray(W, α, w₁, w₂)` algorithmically computable from a rational
    description of `W`, rational `α = a / b ∈ (0, 1)`, and positive integer ray weights
    `(w₁, w₂)`, i.e., does a halting Turing machine answer every rational threshold query
    `C_ray ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX₁ kX₂ kY : ℕ) (v : Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
      (a b w₁ w₂ p q prec : ℕ)
      (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y),
      0 < kX₁ → 0 < kX₂ → 0 < a → a < b → 0 < w₁ → 0 < w₂ → 0 < q → 0 < prec →
      let cap := partAsyncMacRayCapacity (macOfWeights v hv)
        ((a : ℝ) / (b : ℝ)) (w₁ : ℝ) (w₂ : ℝ)
      let inp := encodeQuery kX₁ kX₂ kY v a b w₁ w₂ p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "partially-asynchronous-mac"
  title := "Capacity Region of the Partially Asynchronous Multiple-Access Channel"
  category := .networkInfoTheory
  status := .open
  posedBy := "Abbas El Gamal and Young-Han Kim"
  posedYear := 2010
  statement := Statement

end InfoTheory.Problems.PartiallyAsynchronousMac
