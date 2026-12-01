import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.MoreCapableBcThreeReceivers

/-! ### Three-receiver discrete memoryless broadcast channel and more-capable ordering -/

/-- Three-receiver Discrete Memoryless Broadcast Channel `p(y₁, y₂, y₃ | x)`. -/
abbrev BroadcastChannel3 (X Y₁ Y₂ Y₃ : Type*)
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] :=
  DMC X (Y₁ × Y₂ × Y₃)

/-- First marginal channel `p(y₁ | x)` of a 3-receiver DMBC. -/
def bc3Marg1 {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : DMC X Y₁ where
  trans := fun x y₁ => ∑ y₂ : Y₂, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃)
  nonneg := fun x y₁ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    simpa [Fintype.sum_prod_type] using h

/-- Second marginal channel `p(y₂ | x)` of a 3-receiver DMBC. -/
def bc3Marg2 {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : DMC X Y₂ where
  trans := fun x y₂ => ∑ y₁ : Y₁, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃)
  nonneg := fun x y₂ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using h

/-- Third marginal channel `p(y₃ | x)` of a 3-receiver DMBC. -/
def bc3Marg3 {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : DMC X Y₃ where
  trans := fun x y₃ => ∑ y₁ : Y₁, ∑ y₂ : Y₂, W.trans x (y₁, y₂, y₃)
  nonneg := fun x y₃ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    calc ∑ y₃ : Y₃, ∑ y₁ : Y₁, ∑ y₂ : Y₂, W.trans x (y₁, y₂, y₃)
        = ∑ y₁ : Y₁, ∑ y₃ : Y₃, ∑ y₂ : Y₂, W.trans x (y₁, y₂, y₃) := Finset.sum_comm
      _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := by simpa [Fintype.sum_prod_type] using h

/-- Three-receiver more-capable chain condition: for every input distribution `P` on `X`,
    `I(X; Y₁) ≥ I(X; Y₂) ≥ I(X; Y₃)`. -/
def IsMoreCapableChain3 {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : Prop :=
  ∀ P : ProbDist X,
    (bc3Marg2 W).mutualInfo P ≤ (bc3Marg1 W).mutualInfo P ∧
    (bc3Marg3 W).mutualInfo P ≤ (bc3Marg2 W).mutualInfo P

/-! ### Operational 3-receiver private-message capacity region and weighted sum-capacity -/

/-- Operational achievability of private-message rate triple `(R₁, R₂, R₃)` over a
    3-receiver DMBC `W` under average joint decoding error probability. -/
def IsBC3Achievable {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) (R₁ R₂ R₃ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    let M₃ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₃)))
    ∃ (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₁)
      (dec₂ : (Fin n → Y₂) → Fin M₂)
      (dec₃ : (Fin n → Y₃) → Fin M₃),
      let err := ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨
               dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
               dec₃ (fun i => (y i).2.2) ≠ m₃
            then (W.power n).trans (enc m₁ m₂ m₃) y else 0
      err ≤ ε

/-- Capacity region (closed) of a 3-receiver DMBC with three independent private messages. -/
def bc3CapacityRegion {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : Set (ℝ × ℝ × ℝ) :=
  closure { r | IsBC3Achievable W r.1 r.2.1 r.2.2 }

/-- Weighted sum-capacity `sup_{(R₁, R₂, R₃) ∈ C(W)} (α₁ R₁ + α₂ R₂ + α₃ R₃)`.
    Note: for a 3-receiver more-capable BC, the unweighted sum-capacity trivially equals
    `C₁ = max_p I(X; Y₁)`, whereas the weighted sum-capacity over positive weights
    characterizes the entire convex capacity region via supporting hyperplanes. -/
noncomputable def bc3WeightedSumCapacity {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) (α₁ α₂ α₃ : ℝ) : ℝ :=
  sSup { s : ℝ | ∃ r ∈ bc3CapacityRegion W, s = α₁ * r.1 + α₂ * r.2.1 + α₃ * r.2.2 }

/-! ### Rational 3-DMBC instances -/

/-- Three-receiver DMBC `W(y₁, y₂, y₃ | x) = v(x, y₁, y₂, y₃) / ∑ v(x, ·)` from nonnegative
    integer weights (every rational 3-DMBC arises this way). -/
noncomputable def dmbc3OfWeights {a b c d : ℕ}
    (v : Fin a → Fin b → Fin c → Fin d → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ y₃, v x y₁ y₂ y₃) :
    BroadcastChannel3 (Fin a) (Fin b) (Fin c) (Fin d) where
  trans := fun x y => (v x y.1 y.2.1 y.2.2 : ℝ) / ∑ y₁, ∑ y₂, ∑ y₃, (v x y₁ y₂ y₃ : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y₁, ∑ y₂, ∑ y₃, (v x y₁ y₂ y₃ : ℝ) := by exact_mod_cast hv x
    rw [← Finset.sum_div]
    have hsum : ∑ y : Fin b × Fin c × Fin d, (v x y.1 y.2.1 y.2.2 : ℝ) =
        ∑ y₁, ∑ y₂, ∑ y₃, (v x y₁ y₂ y₃ : ℝ) := by
      simp [Fintype.sum_prod_type]
    rw [hsum]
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

/-- Canonical binary encoding of a rational 3-DMBC `(a, b, c, d, v)`, positive integer weights
    `(α₁, α₂, α₃)`, and rational threshold query `(p, q, prec)`. -/
def encodeQuery (a b c d : ℕ) (v : Fin a → Fin b → Fin c → Fin d → ℕ)
    (α₁ α₂ α₃ p q prec : ℕ) : List Bool :=
  encNat a ++ encNat b ++ encNat c ++ encNat d ++
  (List.ofFn fun x : Fin a =>
    (List.ofFn fun y₁ : Fin b =>
      (List.ofFn fun y₂ : Fin c =>
        (List.ofFn fun y₃ : Fin d => encNat (v x y₁ y₂ y₃)).flatten).flatten).flatten).flatten ++
  encNat α₁ ++ encNat α₂ ++ encNat α₃ ++
  encNat p ++ encNat q ++ encNat prec

/-- Capacity Region of the Three-Receiver More-Capable Broadcast Channel (El Gamal–Kim 2010,
    Lecture 5, pp. 5–47–5–48, Open Problem #2; Nair–Xia 2012): unlike two-receiver more-capable
    BCs (El Gamal 1979) and three-receiver less-noisy BCs (Nair–Wang 2011), superposition coding is
    strictly suboptimal for three-receiver more-capable BCs (Nair–Xia 2012), and no computable
    single-letter characterization of the capacity region is known. Formal proxy: is the weighted
    sum-capacity `sup_{(R₁, R₂, R₃) ∈ C(W)} (α₁ R₁ + α₂ R₂ + α₃ R₃)` algorithmically computable
    for rational 3-receiver more-capable BCs and positive integer weights `(α₁, α₂, α₃)`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (a b c d : ℕ) (v : Fin a → Fin b → Fin c → Fin d → ℕ)
      (α₁ α₂ α₃ p q prec : ℕ)
      (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ y₃, v x y₁ y₂ y₃),
      0 < a → 0 < α₁ → 0 < α₂ → 0 < α₃ → 0 < q → 0 < prec →
      IsMoreCapableChain3 (dmbc3OfWeights v hv) →
      let cap := bc3WeightedSumCapacity (dmbc3OfWeights v hv) (α₁ : ℝ) (α₂ : ℝ) (α₃ : ℝ)
      let inp := encodeQuery a b c d v α₁ α₂ α₃ p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "more-capable-bc-three-receivers"
  title := "Capacity Region of the Three-Receiver More-Capable Broadcast Channel"
  category := .networkInfoTheory
  status := .open
  posedBy := "Abbas El Gamal and Young-Han Kim; Chandra Nair"
  posedYear := 2010
  statement := Statement

end InfoTheory.Problems.MoreCapableBcThreeReceivers
