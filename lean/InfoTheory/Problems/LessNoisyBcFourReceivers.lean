import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.LessNoisyBcFourReceivers

/-! ### Four-receiver discrete memoryless broadcast channel and less-noisy ordering -/

/-- Four-receiver Discrete Memoryless Broadcast Channel `p(y₁, y₂, y₃, y₄ | x)`. -/
abbrev BroadcastChannel4 (X Y₁ Y₂ Y₃ Y₄ : Type*)
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] :=
  DMC X (Y₁ × Y₂ × Y₃ × Y₄)

/-- Joint distribution of `(U, Y)` induced by a joint input law `P` on `U × X` passed through
    a DMC `W : DMC X Y` (so `U — X — Y` is a Markov chain). -/
def auxOutputJoint {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist (U × X)) : ProbDist (U × Y) where
  pmf := fun uy => ∑ x : X, P.pmf (uy.1, x) * W.trans x uy.2
  nonneg := fun uy =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg (uy.1, x)) (W.nonneg x uy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h : ∀ u : U, ∑ y : Y, ∑ x : X, P.pmf (u, x) * W.trans x y = ∑ x : X, P.pmf (u, x) := by
      intro u
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
    simp_rw [h]
    rw [← Fintype.sum_prod_type]
    exact P.sum_one

/-- Körner–Marton less-noisy preorder on channels with a common input alphabet:
    `W₁` is *less noisy* than `W₂` (`Y₁ ≽ Y₂`) iff `I(U; Y₂) ≤ I(U; Y₁)` for every
    finite auxiliary random variable `U` and every joint distribution `p(u, x)`
    with `U — X — (Y₁, Y₂)`. -/
def IsLessNoisy {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) : Prop :=
  ∀ (kU : ℕ) (P : ProbDist (Fin kU × X)),
    mutualInfo (auxOutputJoint W₂ P) ≤ mutualInfo (auxOutputJoint W₁ P)

/-- First marginal channel `p(y₁ | x)` of a 4-receiver DMBC. -/
def bc4Marg1 {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : DMC X Y₁ where
  trans := fun x y₁ => ∑ y₂ : Y₂, ∑ y₃ : Y₃, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄)
  nonneg := fun x y₁ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    simpa [Fintype.sum_prod_type] using h

/-- Second marginal channel `p(y₂ | x)` of a 4-receiver DMBC. -/
def bc4Marg2 {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : DMC X Y₂ where
  trans := fun x y₂ => ∑ y₁ : Y₁, ∑ y₃ : Y₃, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄)
  nonneg := fun x y₂ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using h

/-- Third marginal channel `p(y₃ | x)` of a 4-receiver DMBC. -/
def bc4Marg3 {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : DMC X Y₃ where
  trans := fun x y₃ => ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄)
  nonneg := fun x y₃ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    calc ∑ y₃ : Y₃, ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄)
        = ∑ y₁ : Y₁, ∑ y₃ : Y₃, ∑ y₂ : Y₂, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄) :=
          Finset.sum_comm
      _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₃ : Y₃, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := by simpa [Fintype.sum_prod_type] using h

/-- Fourth marginal channel `p(y₄ | x)` of a 4-receiver DMBC. -/
def bc4Marg4 {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : DMC X Y₄ where
  trans := fun x y₄ => ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃, y₄)
  nonneg := fun x y₄ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => W.nonneg x _
  sum_one := fun x => by
    have h := W.sum_one x
    calc ∑ y₄ : Y₄, ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃, y₄)
        = ∑ y₁ : Y₁, ∑ y₄ : Y₄, ∑ y₂ : Y₂, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃, y₄) :=
          Finset.sum_comm
      _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₄ : Y₄, ∑ y₃ : Y₃, W.trans x (y₁, y₂, y₃, y₄) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ y₃ : Y₃, ∑ y₄ : Y₄, W.trans x (y₁, y₂, y₃, y₄) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := by simpa [Fintype.sum_prod_type] using h

/-- Four-receiver less-noisy chain condition `Y₁ ≽ Y₂ ≽ Y₃ ≽ Y₄`. -/
def IsLessNoisyChain4 {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : Prop :=
  IsLessNoisy (bc4Marg1 W) (bc4Marg2 W) ∧
  IsLessNoisy (bc4Marg2 W) (bc4Marg3 W) ∧
  IsLessNoisy (bc4Marg3 W) (bc4Marg4 W)

/-! ### Operational 4-receiver private-message capacity region -/

/-- Operational achievability of private-message rate tuple `(R₁, R₂, R₃, R₄)` over a
    4-receiver DMBC `W` under average joint decoding error probability. -/
def IsBC4Achievable {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (R₁ R₂ R₃ R₄ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 ≤ R₄ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    let M₃ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₃)))
    let M₄ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₄)))
    ∃ (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin M₄ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₁)
      (dec₂ : (Fin n → Y₂) → Fin M₂)
      (dec₃ : (Fin n → Y₃) → Fin M₃)
      (dec₄ : (Fin n → Y₄) → Fin M₄),
      let err := ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨
               dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
               dec₃ (fun i => (y i).2.2.1) ≠ m₃ ∨
               dec₄ (fun i => (y i).2.2.2) ≠ m₄
            then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0
      err ≤ ε

/-- Capacity region (closed) of a 4-receiver DMBC with four independent private messages. -/
def bc4CapacityRegion {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closure { r | IsBC4Achievable W r.1 r.2.1 r.2.2.1 r.2.2.2 }

/-! ### Four-level superposition coding inner bound -/

/-- Four-level superposition coding achievable region (closed) for a 4-receiver DMBC ordered as
    `Y₁ ≽ Y₂ ≽ Y₃ ≽ Y₄`: the set of nonnegative `(R₁, R₂, R₃, R₄)` satisfying
    `R₄ ≤ I(U₄; Y₄ | Q)`,
    `R₃ ≤ I(U₃; Y₃ | Q, U₄)`,
    `R₂ ≤ I(U₂; Y₂ | Q, U₄, U₃)`,
    `R₁ ≤ I(X; Y₁ | Q, U₄, U₃, U₂)`
    for some joint law `p(q, u₄, u₃, u₂, x)`. The nested conditioning tuples automatically enforce
    the Markov chain `U'₄ — U'₃ — U'₂ — X` given `Q` (with `U'₄ = U₄`, `U'₃ = (U₄, U₃)`,
    `U'₂ = (U₄, U₃, U₂)`), and `Q` provides time-sharing. -/
def supCoding4Region {X Y₁ Y₂ Y₃ Y₄ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closure { r | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2 ∧
    ∃ (kQ k₄ k₃ k₂ : ℕ) (P : ProbDist (Fin kQ × Fin k₄ × Fin k₃ × Fin k₂ × X)),
      let J : ProbDist ((Fin kQ × Fin k₄ × Fin k₃ × Fin k₂ × X) × (Y₁ × Y₂ × Y₃ × Y₄)) :=
        { pmf := fun z => P.pmf z.1 * W.trans z.1.2.2.2.2 z.2
          nonneg := fun z => mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2.2.2 z.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] }
      r.2.2.2 ≤ condMutualInfo (J.map (fun z => (z.1.2.1, z.2.2.2.2, z.1.1))) ∧
      r.2.2.1 ≤ condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2.2.1, (z.1.1, z.1.2.1)))) ∧
      r.2.1 ≤ condMutualInfo
        (J.map (fun z => (z.1.2.2.2.1, z.2.2.1, (z.1.1, z.1.2.1, z.1.2.2.1)))) ∧
      r.1 ≤ condMutualInfo
        (J.map (fun z => (z.1.2.2.2.2, z.2.1, (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1)))) }

/-- Capacity Region of the Four-Receiver Less-Noisy Broadcast Channel (El Gamal–Kim 2010,
    Lecture 5, pp. 5–47–5–48, Open Problem #1; Nair–Wang 2011): for every finite-alphabet
    4-receiver DMBC satisfying the less-noisy chain `Y₁ ≽ Y₂ ≽ Y₃ ≽ Y₄`, does the 4-level
    superposition coding region equal the private-message capacity region? -/
def Statement : Prop :=
  ∀ (kX kY₁ kY₂ kY₃ kY₄ : ℕ)
    (W : BroadcastChannel4 (Fin kX) (Fin kY₁) (Fin kY₂) (Fin kY₃) (Fin kY₄)),
    0 < kX → 0 < kY₁ → 0 < kY₂ → 0 < kY₃ → 0 < kY₄ →
    IsLessNoisyChain4 W →
    bc4CapacityRegion W = supCoding4Region W

def problem : OpenProblem where
  id := "less-noisy-bc-four-receivers"
  title := "Capacity Region of the Four-Receiver Less-Noisy Broadcast Channel"
  category := .networkInfoTheory
  status := .open
  posedBy := "Abbas El Gamal and Young-Han Kim; Chandra Nair and Zizhou Vincent Wang"
  posedYear := 2010
  statement := Statement

end InfoTheory.Problems.LessNoisyBcFourReceivers
