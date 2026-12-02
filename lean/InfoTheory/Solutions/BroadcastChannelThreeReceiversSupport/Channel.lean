import InfoTheory.Problems.BroadcastChannelThreeReceivers
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers

/-!
# Counterexample 3-DMBC `W3` and Basic Entropy/Conditioning Toolkit

Defines the explicit 4-input, 3-binary-output, cost-free three-receiver broadcast channel
`W3 : BroadcastChannel3 (Fin 4) (Fin 2) (Fin 2) (Fin 2)` with parameters `δ₁ = 3/100`, `δ₂ = 13/100`:
- Input `x = (x₂, x₃) ∈ Bool × Bool ≃ Fin 4`,
- `Y₁ = (x₂ ⊕ x₃) ⊕ N₁` with `N₁ ~ Bern(δ₁)`,
- `Y₂ = x₂ ⊕ N₂` with `N₂ ~ Bern(δ₂)`,
- `Y₃ = x₃ ⊕ N₃` with `N₃ ~ Bern(δ₂)`,
independent noises.

Also provides:
- `jointW3`: joint distribution `(A, Y₁, Y₂, Y₃)` induced by `P : ProbDist A`, `x : A → Fin 4`, `W3`,
- `condDist`: conditional distribution `P(· | Z = z)` on finite types,
- `condEntropy_eq_sum_condDist` and `condMutualInfo_eq_sum_condDist`,
- `condEntropy_bsc_of_pmf`: exact `H(Y | A) = h(δ)` when `Y = BSC(δ)(s(A))`,
- Definition of the 3-auxiliary functional `PhiM`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BroadcastChannelThreeReceivers
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (ent_congr map_pair_fst map_pair_snd
  condMutualInfo_swap)

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

lemma probDist_ext' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma map_fst_eq' {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.fst = P.fst := by
  classical
  refine probDist_ext' fun a => ?_
  unfold ProbDist.map ProbDist.fst; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b _ => by simp [ha']
  · simp

lemma map_snd_eq' {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.snd = P.snd := by
  classical
  refine probDist_ext' fun b => ?_
  unfold ProbDist.map ProbDist.snd; dsimp only
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun a _ => by simp [hb']
  · simp

lemma map_id_eq' {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map (fun a => a) = P := by
  classical
  refine probDist_ext' fun a => ?_
  unfold ProbDist.map; dsimp only
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp

/-! ### 1. Parameters and Channel `W3` -/

/-- Noise crossover probability `δ₁ = 3/100` for Receiver 1. -/
noncomputable def δ₁ : ℝ := 3 / 100

/-- Noise crossover probability `δ₂ = 13/100` for Receivers 2 and 3. -/
noncomputable def δ₂ : ℝ := 13 / 100

/-- Perturbation Bernoulli parameter `τ = 1/10` for the nested linear coset code. -/
noncomputable def τ : ℝ := 1 / 10

/-- Weight `M = 10` on Receiver 2's normalized rate in the separating linear functional. -/
def M_wt : ℝ := 10

lemma δ₁_pos : 0 < δ₁ := by unfold δ₁; norm_num
lemma δ₁_lt_half : δ₁ < 1 / 2 := by unfold δ₁; norm_num
lemma δ₂_pos : 0 < δ₂ := by unfold δ₂; norm_num
lemma δ₂_lt_half : δ₂ < 1 / 2 := by unfold δ₂; norm_num
lemma τ_pos : 0 < τ := by unfold τ; norm_num
lemma τ_lt_half : τ < 1 / 2 := by unfold τ; norm_num

/-- Point-to-point capacity `C₁ = 1 - h(δ₁)` of Receiver 1's marginal channel. -/
noncomputable def C₁ : ℝ := 1 - binaryEntropy δ₁

/-- Point-to-point capacity `C₂ = 1 - h(δ₂)` of Receivers 2 and 3's marginal channels. -/
noncomputable def C₂ : ℝ := 1 - binaryEntropy δ₂

/-- Coset-code achievable rate triple `(R₁*, R₂*, R₃*)`. -/
noncomputable def R₁star : ℝ := binaryEntropy (binaryConv τ δ₁) - binaryEntropy δ₁
noncomputable def R₂star : ℝ := C₂
noncomputable def R₃star : ℝ := 1 - binaryEntropy (binaryConv τ δ₂)

/-- Separating linear functional `J(R₁, R₂, R₃) = R₁ / C₁ + 10 * (R₂ / C₂) + R₃ / C₂`. -/
noncomputable def sepFun (r : ℝ × ℝ × ℝ) : ℝ :=
  r.1 / C₁ + M_wt * (r.2.1 / C₂) + r.2.2 / C₂

/-- Equivalence `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- First input bit `X₂` extracted from `x : Fin 4`. -/
def bit2 (x : Fin 4) : Bool := decide (2 ≤ x.val)

/-- Second input bit `X₃` extracted from `x : Fin 4`. -/
def bit3 (x : Fin 4) : Bool := decide (x.val % 2 = 1)

/-- Pack `(x₂, x₃) : Bool × Bool` into `Fin 4`. -/
def packBits (x₂ x₃ : Bool) : Fin 4 :=
  ⟨(if x₂ then 2 else 0) + (if x₃ then 1 else 0), by cases x₂ <;> cases x₃ <;> decide⟩

/-- Equivalence `Fin 4 ≃ Bool × Bool`. -/
def fin4EquivBoolProd : Fin 4 ≃ Bool × Bool where
  toFun x := (bit2 x, bit3 x)
  invFun p := packBits p.1 p.2
  left_inv x := by fin_cases x <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

@[simp] lemma bit2_packBits (a b : Bool) : bit2 (packBits a b) = a := by
  cases a <;> cases b <;> decide

@[simp] lemma bit3_packBits (a b : Bool) : bit3 (packBits a b) = b := by
  cases a <;> cases b <;> decide

/-- Single-bit BSC transition probability. -/
def bscProb (δ : ℝ) (x y : Bool) : ℝ :=
  if x = y then 1 - δ else δ

lemma bscProb_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x y : Bool) :
    0 ≤ bscProb δ x y := by
  unfold bscProb; split_ifs <;> linarith

lemma sum_bscProb (δ : ℝ) (x : Bool) : ∑ y : Bool, bscProb δ x y = 1 := by
  rw [Fintype.sum_bool]
  cases x <;> simp [bscProb]

lemma sum_bscProb_fin2 (δ : ℝ) (x : Bool) :
    ∑ y : Fin 2, bscProb δ x (boolEquivFin2.symm y) = 1 := by
  rw [Fintype.sum_equiv boolEquivFin2.symm _ (fun b => bscProb δ x b) (fun _ => rfl)]
  exact sum_bscProb δ x

/-- The 4-input, 3-binary-output, cost-free 3-DMBC `W3`. -/
noncomputable def W3 : BroadcastChannel3 (Fin 4) (Fin 2) (Fin 2) (Fin 2) where
  trans x y :=
    bscProb δ₁ (xor (bit2 x) (bit3 x)) (boolEquivFin2.symm y.1) *
    bscProb δ₂ (bit2 x) (boolEquivFin2.symm y.2.1) *
    bscProb δ₂ (bit3 x) (boolEquivFin2.symm y.2.2)
  nonneg x y :=
    mul_nonneg
      (mul_nonneg (bscProb_nonneg δ₁_pos.le (by linarith [δ₁_lt_half]) _ _)
        (bscProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) _ _))
      (bscProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
    simp_rw [← Finset.mul_sum, sum_bscProb_fin2, mul_one]
    exact sum_bscProb_fin2 δ₁ _

/-- Joint distribution `(a, y)` induced by `P : ProbDist α`, `f : α → Fin 4`, and `W3`. -/
noncomputable def jointW3 {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4) :
    ProbDist (α × (Fin 2 × Fin 2 × Fin 2)) where
  pmf z := P.pmf z.1 * W3.trans (f z.1) z.2
  nonneg z := mul_nonneg (P.nonneg z.1) (W3.nonneg (f z.1) z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W3.sum_one, mul_one, P.sum_one]

/-- Marginal of `jointW3` on `(a, y₁)`. -/
lemma jointW3_map_y1_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4)
    (a : α) (y₁ : Fin 2) :
    ((jointW3 P f).map fun z => (z.1, z.2.1)).pmf (a, y₁) =
      P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) := by
  classical
  unfold ProbDist.map jointW3 W3
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have h1 : ∀ y₂ : Fin 2,
          ∑ y₃ : Fin 2, P.pmf a *
            (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) *
              bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃)) =
          P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
            bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) := fun y₂ => by
        have hrew : ∀ y₃ : Fin 2, P.pmf a *
            (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) *
              bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃)) =
            (P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂)) *
            bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
      simp_rw [h1, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
    · intro y₁' _ hy₁'
      exact Finset.sum_eq_zero fun _ _ => by simp [hy₁']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

/-- Marginal of `jointW3` on `(a, y₂)`. -/
lemma jointW3_map_y2_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4)
    (a : α) (y₂ : Fin 2) :
    ((jointW3 P f).map fun z => (z.1, z.2.2.1)).pmf (a, y₂) =
      P.pmf a * bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) := by
  classical
  unfold ProbDist.map jointW3 W3
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ y₁ : Fin 2,
        ∑ y₂₃ : Fin 2 × Fin 2,
          (if (a, y₂₃.1) = (a, y₂) then
            P.pmf a * (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂₃.1) *
              bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₂₃.2))
           else 0) =
        P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
          bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) := fun y₁ => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y₂]
      · simp only [↓reduceIte]
        have hrew : ∀ y₃ : Fin 2, P.pmf a *
            (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) *
              bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃)) =
            (P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂)) *
            bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
      · intro y₂' _ hy₂'
        exact Finset.sum_eq_zero fun _ _ => by simp [hy₂']
      · simp
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

/-- Marginal of `jointW3` on `(a, y₃)`. -/
lemma jointW3_map_y3_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4)
    (a : α) (y₃ : Fin 2) :
    ((jointW3 P f).map fun z => (z.1, z.2.2.2)).pmf (a, y₃) =
      P.pmf a * bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) := by
  classical
  unfold ProbDist.map jointW3 W3
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ y₁ : Fin 2,
        ∑ y₂₃ : Fin 2 × Fin 2,
          (if (a, y₂₃.2) = (a, y₃) then
            P.pmf a * (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
              bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂₃.1) *
              bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₂₃.2))
           else 0) =
        P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
          bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) := fun y₁ => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ y₂ : Fin 2,
          ∑ y₃' : Fin 2,
            (if (a, y₃') = (a, y₃) then
              P.pmf a * (bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
                bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) *
                bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃'))
             else 0) =
          (P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) *
            bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃)) *
          bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) := fun y₂ => by
        rw [Finset.sum_eq_single y₃]
        · simp only [↓reduceIte]; ring
        · intro y₃' _ hy₃'; simp [hy₃']
        · simp
      simp_rw [h2, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

/-! ### 2. Conditioning and BSC Entropy Helpers -/

lemma negPLogP_mul_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    negPLogP (s * t) = s * negPLogP t + t * negPLogP s := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [negPLogP]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [negPLogP]
  have hst : 0 < s * t := mul_pos hs' ht'
  simp only [negPLogP, not_le.mpr hs', not_le.mpr ht', not_le.mpr hst, ↓reduceIte]
  rw [log2_mul_pos hs' ht']
  ring

/-- Conditional entropy of a BSC(`δ`) output given any variable `A` that determines the binary input
    `s(A)` is exactly `h(δ)`. -/
lemma condEntropy_bsc_of_pmf {α : Type*} [Fintype α] (P : ProbDist α)
    (s : α → Bool) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (Q : ProbDist (Fin 2 × α))
    (hQ : ∀ y a, Q.pmf (y, a) = P.pmf a * bscProb δ (s a) (boolEquivFin2.symm y)) :
    condEntropy Q = binaryEntropy δ := by
  have hsnd : ∀ a, Q.snd.pmf a = P.pmf a := fun a => by
    unfold ProbDist.snd
    simp_rw [hQ, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right]
  simp_rw [hQ, hsnd]
  have hterm : ∀ a : α,
      (∑ y : Fin 2, negPLogP (P.pmf a * bscProb δ (s a) (boolEquivFin2.symm y))) -
        negPLogP (P.pmf a) = P.pmf a * binaryEntropy δ := fun a => by
    have hsum : ∑ y : Fin 2, negPLogP (P.pmf a * bscProb δ (s a) (boolEquivFin2.symm y)) =
        P.pmf a * (∑ y : Fin 2, negPLogP (bscProb δ (s a) (boolEquivFin2.symm y))) +
        (∑ y : Fin 2, bscProb δ (s a) (boolEquivFin2.symm y)) * negPLogP (P.pmf a) := by
      simp_rw [negPLogP_mul_of_nonneg (P.nonneg a) (bscProb_nonneg h0 h1 _ _),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, sum_bscProb_fin2, one_mul]
    have hbin : ∑ y : Fin 2, negPLogP (bscProb δ (s a) (boolEquivFin2.symm y)) = binaryEntropy δ := by
      rw [Fintype.sum_equiv boolEquivFin2.symm _ (fun b => negPLogP (bscProb δ (s a) b))
        (fun _ => rfl), Fintype.sum_bool]
      cases s a <;> simp [bscProb, binaryEntropy, add_comm]
    rw [hbin]
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.sum_mul, P.sum_one, one_mul]

/-- Conditional distribution `P(· | Z = z)` on `α` given `P : ProbDist (α × γ)` and `z : γ`
    with `P.snd.pmf z ≠ 0` (falls back to `P.fst` if `P.snd.pmf z = 0`). -/
noncomputable def condDist {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist (α × γ)) (z : γ) : ProbDist α :=
  if hz : P.snd.pmf z = 0 then P.fst
  else
    { pmf := fun a => P.pmf (a, z) / P.snd.pmf z
      nonneg := fun a => div_nonneg (P.nonneg (a, z)) (P.snd.nonneg z)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self hz }

lemma condDist_pmf_of_ne_zero {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist (α × γ)) {z : γ} (hz : P.snd.pmf z ≠ 0) (a : α) :
    (condDist P z).pmf a = P.pmf (a, z) / P.snd.pmf z := by
  simp [condDist, hz]

lemma condDist_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × γ)) (f : α → β) {z : γ} (hz : P.snd.pmf z ≠ 0) :
    condDist (P.map fun t => (f t.1, t.2)) z = (condDist P z).map f := by
  classical
  have hsnd : (P.map fun t => (f t.1, t.2)).snd = P.snd := by
    rw [map_pair_snd, map_snd_eq']
  have hz' : (P.map fun t => (f t.1, t.2)).snd.pmf z ≠ 0 := by rw [hsnd]; exact hz
  refine probDist_ext' fun b => ?_
  rw [condDist_pmf_of_ne_zero _ hz', hsnd]
  simp only [ProbDist.map, condDist_pmf_of_ne_zero _ hz]
  have hdiv : ∀ a : α, (if f a = b then P.pmf (a, z) / P.snd.pmf z else 0) =
      (if f a = b then P.pmf (a, z) else 0) / P.snd.pmf z := fun a => by
    split_ifs <;> simp
  simp_rw [hdiv, ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz''; simp [hz'']
  · simp

/-- Conditional entropy equals the weighted sum of conditional-distribution entropies:
    `H(A | Z) = ∑ z, P_Z(z) * H(A | Z = z)`. -/
theorem condEntropy_eq_sum_condDist {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist (α × γ)) :
    condEntropy P = ∑ z : γ, P.snd.pmf z * shannonEntropy (condDist P z) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : P.snd.pmf z = 0
  · have hall : ∀ a : α, P.pmf (a, z) = 0 := fun a => by
      have hle : P.pmf (a, z) ≤ P.snd.pmf z :=
        Finset.single_le_sum (fun a' _ => P.nonneg (a', z)) (Finset.mem_univ a)
      linarith [P.nonneg (a, z)]
    simp [hz, hall, negPLogP]
  · have hzpos : 0 < P.snd.pmf z := lt_of_le_of_ne (P.snd.nonneg z) (Ne.symm hz)
    simp_rw [condDist_pmf_of_ne_zero P hz]
    have hterm : ∀ a : α,
        negPLogP (P.pmf (a, z)) =
          P.snd.pmf z * negPLogP (P.pmf (a, z) / P.snd.pmf z) +
          (P.pmf (a, z) / P.snd.pmf z) * negPLogP (P.snd.pmf z) := fun a => by
      have hmul : P.pmf (a, z) = P.snd.pmf z * (P.pmf (a, z) / P.snd.pmf z) := by
        field_simp [hz]
      conv_lhs => rw [hmul]
      exact negPLogP_mul_of_nonneg hzpos.le (div_nonneg (P.nonneg (a, z)) hzpos.le)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div]
    have hdiv : (∑ a : α, P.pmf (a, z)) / P.snd.pmf z = 1 := div_self hz
    rw [hdiv, one_mul]
    ring

/-- Conditional mutual information equals the weighted sum of conditional mutual informations:
    `I(A; B | Z) = ∑ z, P_Z(z) * I(A; B | Z = z)`. -/
theorem condMutualInfo_eq_sum_condDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P =
      ∑ z : γ, (P.map fun t => t.2.2).pmf z *
        mutualInfo (condDist (P.map fun t => ((t.1, t.2.1), t.2.2)) z) := by
  let Q : ProbDist ((α × β) × γ) := P.map fun t => ((t.1, t.2.1), t.2.2)
  have hQsnd : Q.snd = P.map fun t => t.2.2 := map_pair_snd P _ _
  have hA : Q.map (fun t => (t.1.1, t.2)) = P.map (fun t => (t.1, t.2.2)) := by
    rw [map_comp_eq]; rfl
  have hB : Q.map (fun t => (t.1.2, t.2)) = P.map (fun t => (t.2.1, t.2.2)) := by
    rw [map_comp_eq]; rfl
  have hQent : shannonEntropy Q = shannonEntropy P := by
    have h := ent_congr P (fun t => t) (fun t => ((t.1, t.2.1), t.2.2))
      (Equiv.prodAssoc α β γ).symm (fun _ => rfl)
    rwa [map_id_eq'] at h
  have hAsnd : (Q.map fun t => (t.1.1, t.2)).snd = P.map fun t => t.2.2 := by
    rw [hA, map_pair_snd]
  have hBsnd : (Q.map fun t => (t.1.2, t.2)).snd = P.map fun t => t.2.2 := by
    rw [hB, map_pair_snd]
  have hcmi : condMutualInfo P =
      condEntropy (Q.map fun t => (t.1.1, t.2)) +
      condEntropy (Q.map fun t => (t.1.2, t.2)) -
      condEntropy Q := by
    unfold condMutualInfo condEntropy
    dsimp only
    rw [hAsnd, hBsnd, hA, hB, hQsnd, hQent]
    ring
  rw [hcmi, condEntropy_eq_sum_condDist (Q.map fun t => (t.1.1, t.2)),
      condEntropy_eq_sum_condDist (Q.map fun t => (t.1.2, t.2)),
      condEntropy_eq_sum_condDist Q, hAsnd, hBsnd, hQsnd,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (P.map fun t => t.2.2).pmf z = 0
  · simp [hz]
  · have hzQ : Q.snd.pmf z ≠ 0 := by rw [hQsnd]; exact hz
    have h1 : condDist (Q.map fun t => (t.1.1, t.2)) z = (condDist Q z).fst := by
      rw [condDist_map Q Prod.fst hzQ, map_fst_eq']
    have h2 : condDist (Q.map fun t => (t.1.2, t.2)) z = (condDist Q z).snd := by
      rw [condDist_map Q Prod.snd hzQ, map_snd_eq']
    rw [h1, h2]
    unfold mutualInfo
    ring

/-- Conditioning `jointW3 P f` on `g : α → γ` commutes with forming `jointW3`. -/
lemma condDist_jointW3 {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (f : α → Fin 4) (g : α → γ) {z : γ}
    (hz : (P.map g).pmf z ≠ 0) :
    condDist ((jointW3 P f).map fun t => ((t.1, t.2), g t.1)) z =
      jointW3 (condDist (P.map fun a => (a, g a)) z) f := by
  classical
  have hsnd_P : (P.map fun a => (a, g a)).snd = P.map g := map_pair_snd P _ _
  have hfst : (jointW3 P f).map Prod.fst = P := by
    refine probDist_ext' fun a => ?_
    simp only [ProbDist.map, jointW3]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [← Finset.mul_sum, W3.sum_one]
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · simp
  have hsnd_J : ((jointW3 P f).map fun t => ((t.1, t.2), g t.1)).snd = P.map g := by
    rw [map_pair_snd]
    have hcomp : (jointW3 P f).map (fun t => g t.1) = ((jointW3 P f).map Prod.fst).map g := by
      rw [map_comp_eq]; rfl
    rw [hcomp, hfst]
  have hzJ : ((jointW3 P f).map fun t => ((t.1, t.2), g t.1)).snd.pmf z ≠ 0 := by
    rw [hsnd_J]; exact hz
  have hzP : (P.map fun a => (a, g a)).snd.pmf z ≠ 0 := by
    rw [hsnd_P]; exact hz
  refine probDist_ext' fun ⟨a, y⟩ => ?_
  rw [condDist_pmf_of_ne_zero _ hzJ, hsnd_J]
  have hrhs : (jointW3 (condDist (P.map fun a => (a, g a)) z) f).pmf (a, y) =
      (condDist (P.map fun a => (a, g a)) z).pmf a * W3.trans (f a) y := rfl
  rw [hrhs, condDist_pmf_of_ne_zero _ hzP, hsnd_P]
  have hnum1 : ((jointW3 P f).map fun t => ((t.1, t.2), g t.1)).pmf ((a, y), z) =
      if g a = z then P.pmf a * W3.trans (f a) y else 0 := by
    unfold ProbDist.map jointW3
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single y]
      · by_cases h : g a = z <;> simp [h]
      · intro y' _ hy'; simp [hy']
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · simp
  have hnum2 : (P.map fun a' => (a', g a')).pmf (a, z) = if g a = z then P.pmf a else 0 := by
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single a]
    · by_cases h : g a = z <;> simp [h]
    · intro a' _ ha'; simp [ha']
    · simp
  rw [hnum1, hnum2]
  by_cases h : g a = z <;> simp [h, mul_div_right_comm]

/-- Entropy of any `Fin 2`-valued random variable is at most `1` bit. -/
lemma shannonEntropy_fin2_le_one (P : ProbDist (Fin 2)) : shannonEntropy P ≤ 1 := by
  have h := shannonEntropy_le_log2_card P
  rw [Fintype.card_fin] at h
  have hlog : log2 ((2 : ℕ) : ℝ) = 1 := by
    unfold log2; norm_num
  linarith

/-- Conditional entropy of any `Fin 2`-valued random variable is at most `1` bit. -/
lemma condEntropy_fin2_le_one {γ : Type*} [Fintype γ] (P : ProbDist (Fin 2 × γ)) :
    condEntropy P ≤ 1 :=
  le_trans (condEntropy_le_shannonEntropy P) (shannonEntropy_fin2_le_one P.fst)

/-! ### 3. The 3-Auxiliary Functional `PhiM` -/

/-- The 3-auxiliary functional `Φ_M(P₃)` from Claim 3 for any finite alphabets `V₁, V₂, V₃` and
    joint distribution `P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)`. -/
noncomputable def PhiM {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) : ℝ :=
  let J := jointW3 P₃ (fun t => t.2.2.2)
  (1 + C₁ / (2 * C₂))
  + (1 / C₁) * (mutualInfo (J.map fun z => (z.1.1, z.2.1)) -
                mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))))
  - (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.1) - binaryEntropy δ₁)
  + (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.2.1) - binaryEntropy δ₂)
  - (M_wt / C₂) * (condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂)
  + (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.2.2) - binaryEntropy δ₂)
  + (1 / C₂) * (binaryEntropy δ₂ - condEntropy (J.map fun z => (z.2.2.2, z.1.2.2.1)))
  - (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1))

end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
