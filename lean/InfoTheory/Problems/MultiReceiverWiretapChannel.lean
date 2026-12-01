import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.MultiReceiverWiretapChannel

/-! ### Three-receiver (two legitimate receivers + one eavesdropper) DM wiretap channel -/

/-- Three-receiver discrete memoryless wiretap channel `p(y₁, y₂, z | x)` with two legitimate
    receivers `(Y₁, Y₂)` and one eavesdropper `Z`. -/
abbrev MRWiretapChannel (X Y₁ Y₂ Z : Type*)
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z] :=
  DMC X (Y₁ × Y₂ × Z)

/-- Joint distribution of a uniformly chosen message `M ∈ Fin M` and the `n`-symbol channel outputs
    `(Y₁^n, Y₂^n, Z^n)` under a stochastic encoder `enc : Fin M → ProbDist (Fin n → X)`. -/
noncomputable def mrwtJoint {X Y₁ Y₂ Z : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]
    (W : MRWiretapChannel X Y₁ Y₂ Z) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → ProbDist (Fin n → X)) :
    ProbDist (Fin M × (Fin n → Y₁ × Y₂ × Z)) where
  pmf := fun my =>
    ((1 : ℝ) / (M : ℝ)) *
      ∑ x : Fin n → X, (enc my.1).pmf x * (W.power n).trans x my.2
  nonneg := fun my =>
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ =>
        mul_nonneg ((enc my.1).nonneg x) ((W.power n).nonneg x my.2))
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ m : Fin M,
        ∑ y : Fin n → Y₁ × Y₂ × Z,
          ∑ x : Fin n → X, (enc m).pmf x * (W.power n).trans x y = 1 := by
      intro m
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, (enc m).sum_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp [hMpos]

/-- Joint average decoding error probability across both legitimate receivers `Y₁` and `Y₂`. -/
noncomputable def mrwtAvgError {X Y₁ Y₂ Z : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]
    (W : MRWiretapChannel X Y₁ Y₂ Z) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → ProbDist (Fin n → X))
    (dec₁ : (Fin n → Y₁) → Fin M) (dec₂ : (Fin n → Y₂) → Fin M) : ℝ :=
  ∑ my : Fin M × (Fin n → Y₁ × Y₂ × Z),
    if dec₁ (fun i => (my.2 i).1) ≠ my.1 ∨ dec₂ (fun i => (my.2 i).2.1) ≠ my.1
    then (mrwtJoint W hM enc).pmf my else 0

/-- Normalized eavesdropper information leakage `(1 / n) I(M; Z^n)` (weak secrecy). -/
noncomputable def mrwtLeakage {X Y₁ Y₂ Z : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]
    (W : MRWiretapChannel X Y₁ Y₂ Z) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → ProbDist (Fin n → X)) : ℝ :=
  (1 / (n : ℝ)) *
    mutualInfo ((mrwtJoint W hM enc).map (fun t => (t.1, fun i => (t.2 i).2.2)))

/-- Operational achievability of common secrecy rate `R` over a three-receiver wiretap channel `W`:
    both legitimate receivers reliably decode `M` while the eavesdropper leakage `(1/n) I(M; Z^n)`
    vanishes. -/
def IsMRWTAchievable {X Y₁ Y₂ Z : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]
    (W : MRWiretapChannel X Y₁ Y₂ Z) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    ∃ (enc : Fin M → ProbDist (Fin n → X))
      (dec₁ : (Fin n → Y₁) → Fin M) (dec₂ : (Fin n → Y₂) → Fin M),
      mrwtAvgError W (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) enc dec₁ dec₂ ≤ ε ∧
      mrwtLeakage W (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) enc ≤ ε

/-- Common secrecy capacity `C_s(W)` of a three-receiver discrete memoryless wiretap channel. -/
noncomputable def mrWiretapCapacity {X Y₁ Y₂ Z : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]
    (W : MRWiretapChannel X Y₁ Y₂ Z) : ℝ :=
  sSup { R : ℝ | IsMRWTAchievable W R }

/-! ### Rational multi-receiver wiretap channel instances -/

/-- Three-receiver wiretap channel `W(y₁, y₂, z | x) = v(x, y₁, y₂, z) / ∑ v(x, ·, ·, ·)` from
    nonnegative integer weights (every rational instance arises this way). -/
noncomputable def mrwtOfWeights {kX kY₁ kY₂ kZ : ℕ}
    (v : Fin kX → Fin kY₁ → Fin kY₂ → Fin kZ → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ z, v x y₁ y₂ z) :
    MRWiretapChannel (Fin kX) (Fin kY₁) (Fin kY₂) (Fin kZ) where
  trans := fun x y =>
    (v x y.1 y.2.1 y.2.2 : ℝ) / ∑ y₁, ∑ y₂, ∑ z, (v x y₁ y₂ z : ℝ)
  nonneg := fun x y => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := fun x => by
    have hpos : (0 : ℝ) < ∑ y₁, ∑ y₂, ∑ z, (v x y₁ y₂ z : ℝ) := by exact_mod_cast hv x
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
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

/-- Canonical binary encoding of a rational three-receiver wiretap channel `(kX, kY₁, kY₂, kZ, v)`
    and rational threshold query `(p, q, prec)`. -/
def encodeQuery (kX kY₁ kY₂ kZ : ℕ) (v : Fin kX → Fin kY₁ → Fin kY₂ → Fin kZ → ℕ)
    (p q prec : ℕ) : List Bool :=
  encNat kX ++ encNat kY₁ ++ encNat kY₂ ++ encNat kZ ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y₁ : Fin kY₁ =>
      (List.ofFn fun y₂ : Fin kY₂ =>
        (List.ofFn fun z : Fin kZ => encNat (v x y₁ y₂ z)).flatten).flatten).flatten).flatten ++
  encNat p ++ encNat q ++ encNat prec

/-- Secrecy Capacity of the Multi-Receiver Wiretap Channel (Chia–El Gamal 2010; El Gamal–Kim 2010,
    Lecture 23, pp. 23–21 to 23–25): no computable single-letter characterization of the common
    secrecy capacity `C_s(W)` is known for general three-receiver DM wiretap channels
    `p(y₁, y₂, z | x)` with two legitimate receivers and one eavesdropper. Formal proxy: is
    `C_s(W)` algorithmically computable from a rational description of `W`, i.e., does a halting
    Turing machine answer every rational threshold query `C_s(W) ≶ p/q` with promise gap `1/prec`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX kY₁ kY₂ kZ : ℕ) (v : Fin kX → Fin kY₁ → Fin kY₂ → Fin kZ → ℕ)
      (p q prec : ℕ) (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ z, v x y₁ y₂ z),
      0 < kX → 0 < q → 0 < prec →
      let cap := mrWiretapCapacity (mrwtOfWeights v hv)
      let inp := encodeQuery kX kY₁ kY₂ kZ v p q prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (cap ≤ (p : ℝ) / (q : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((p : ℝ) / (q : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ cap → tmOutputs M inp false)

def problem : OpenProblem where
  id := "multi-receiver-wiretap-channel"
  title := "Secrecy Capacity of the Multi-Receiver Discrete Memoryless Wiretap Channel"
  category := .securityPrivacy
  status := .open
  posedBy := "Yeow-Khiang Chia and Abbas El Gamal"
  posedYear := 2010
  statement := Statement

end InfoTheory.Problems.MultiReceiverWiretapChannel
