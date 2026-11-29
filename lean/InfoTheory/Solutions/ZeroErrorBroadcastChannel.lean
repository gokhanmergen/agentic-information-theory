import InfoTheory.Problems.ZeroErrorBroadcastChannel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Disproof: the pentagon has no free lunch, `ρ*(C₅) = 0`

`InfoTheory.Problems.ZeroErrorBroadcastChannel.Statement` asks (Hu–Shayevitz 2017,
Problems 1(ii) and 2, for `G = C₅`) whether some `ρ > 0` has `(ρ, ½ log₂ 5)` in the closed
zero-error capacity region of the broadcast channel with a noiseless receiver and a `C₅`
receiver. We prove that no such `ρ` exists.

**Idea.** This is a sharpened form of Hu–Shayevitz's Lovász-type bound (their Theorem 4).
Take Lovász's orthonormal representation of `C₅`, realised here by explicit vectors
`u₀, …, u₄ ∈ ℝ³` (a Cholesky factor of `I + g·A(C₅)`, with `g = (√5 - 1)/2`). Its Gram matrix
`γ` is `1` on the diagonal, `g` on edges and `0` on non-edges, and every row sums to `√5`.
Tensor powers `U_x = ⊗ᵢ u_{xᵢ}` have Gram kernel `Γ(x, y) = ∏ᵢ γ(xᵢ, yᵢ)`.

* **Key inequality** (`key_ineq`). Cauchy–Schwarz between `∑_{codewords} U_x` and
  `∑_{all x} U_x` gives `(M₁M₂)² ≤ √5ⁿ ∑_{x,y codewords} Γ(x, y)`. Codewords in different
  clusters (different `w₂`) are distinguishable, so `Γ(x, y) = 0` for them, and only the
  within-cluster sums remain.
* **Bound A** (`boundA`). Distinct words have `Γ ≤ g`, so `M₁M₂ ≤ √5ⁿ (1 + (M₁ - 1) g)`.
  With `M₁ ≥ 2` this gives `M₂ ≤ √5ⁿ (1 + g)/2`.
* **Bound B** (`boundB`). `a ≤ t + aᴾ/tᴾ⁻¹`, together with `∑_y Γ(x, y)ᴾ ≤ (1 + 5gᴾ)ⁿ`, gives
  `M₁M₂ ≤ √5ⁿ (M₁ t + (1 + 5gᴾ)ⁿ/tᴾ⁻¹)`. Choose `P` so large that `1 + 5gᴾ < 2^{ρ/2}`, and
  `t = cⁿ` with `c < 1`. Then `M₁ ≥ 2^{ρn/2}` forces `M₂ ≤ 2 √5ⁿ cⁿ`. This is the per-codeword
  count that replaces the global pair count in Hu–Shayevitz's Lemma 3(1).
* **Disproof** (`disproof`). Bound B rules out codes with `R₂ ≥ ½ log₂ 5 - δ` for large `n`,
  and Bound A rules them out for small `n`.

Quantitatively the argument gives `C_ρ(C₅) ≤ ½ log₂ 5 - Ω(ρ / log(1/ρ))` as `ρ → 0`. In
particular `C_ρ(C₅) < C₀(C₅)` for every `ρ > 0`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.ZeroErrorBroadcastChannel

namespace InfoTheory.Solutions.ZeroErrorBroadcastChannel

noncomputable section

instance cycleGraph5_decAdj : DecidableRel (cycleGraph 5).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x - y = 1 ∨ y - x = 1)))

/-- `g = (√5 - 1)/2 = 1/φ`, the inner product of umbrella vectors of adjacent vertices. -/
def gg : ℝ := (Real.sqrt 5 - 1) / 2

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma two_lt_sqrt5 : 2 < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma gg_pos : 0 < gg := by unfold gg; linarith [two_lt_sqrt5]

lemma gg_lt_one : gg < 1 := by unfold gg; linarith [sqrt5_lt_three]

/-- `g² = 1 - g`. -/
lemma gg_sq : gg ^ 2 = 1 - gg := by
  unfold gg; nlinarith [sqrt5_sq]

/-- `√g`. -/
def sg : ℝ := Real.sqrt gg

lemma sg_sq : sg ^ 2 = gg := Real.sq_sqrt gg_pos.le

/-- A rank-3 orthonormal representation of `C₅` (a Cholesky factor of `I + g·A(C₅)`):
`u₀ = (1,0,0)`, `u₁ = (g,√g,0)`, `u₂ = (0,√g,g)`, `u₃ = (0,0,1)`, `u₄ = (g,-g√g,g)`. -/
def uu : ZMod 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![gg, sg, 0], ![0, sg, gg], ![0, 0, 1], ![gg, -(gg * sg), gg]]

/-- The Gram matrix of `uu`: `1` on the diagonal, `g` on edges of `C₅`, `0` on non-edges. -/
def γ : ZMod 5 → ZMod 5 → ℝ :=
  ![![1, gg, 0, 0, gg], ![gg, 1, gg, 0, 0], ![0, gg, 1, gg, 0], ![0, 0, gg, 1, gg],
    ![gg, 0, 0, gg, 1]]

lemma gram_uu (a b : ZMod 5) : ∑ i, uu a i * uu b i = γ a b := by
  have h1 := gg_sq
  have h2 := sg_sq
  fin_cases a <;> fin_cases b <;>
    simp [uu, γ, Fin.sum_univ_three] <;>
    first
    | linear_combination h2
    | linear_combination h1 + h2
    | linear_combination (-gg) * h2
    | linear_combination (gg + 1) * h1 + gg ^ 2 * h2

lemma γ_self (a : ZMod 5) : γ a a = 1 := by
  fin_cases a <;> simp [γ]

lemma γ_nonadj (a b : ZMod 5) (hab : a ≠ b) (hadj : ¬ (cycleGraph 5).Adj a b) : γ a b = 0 := by
  have key : ∀ a b : ZMod 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
      (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨
      (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨
      (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 2) := by decide
  rcases key a b hab hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma γ_nonneg (a b : ZMod 5) : 0 ≤ γ a b := by
  have := gg_pos
  fin_cases a <;> fin_cases b <;> simp [γ] <;> linarith

lemma γ_le (a b : ZMod 5) (hab : a ≠ b) : γ a b ≤ gg := by
  have := gg_pos
  fin_cases a <;> fin_cases b <;>
    first
    | exact (hab rfl).elim
    | (simp [γ]; done)
    | (simp [γ]; linarith)

lemma γ_le_one (a b : ZMod 5) : γ a b ≤ 1 := by
  by_cases h : a = b
  · rw [h, γ_self]
  · exact (γ_le a b h).trans gg_lt_one.le

lemma γ_rowsum (a : ZMod 5) : ∑ b, γ a b = Real.sqrt 5 := by
  show ∑ b : Fin 5, γ a b = Real.sqrt 5
  fin_cases a <;> simp [γ, Fin.sum_univ_five, gg] <;> ring

lemma γ_pow_rowsum_le (a : ZMod 5) (P : ℕ) : ∑ b, γ a b ^ P ≤ 1 + 5 * gg ^ P := by
  calc ∑ b, γ a b ^ P ≤ ∑ b, (gg ^ P + if b = a then 1 else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases h : b = a
        · subst h
          have : 0 ≤ gg ^ P := pow_nonneg gg_pos.le P
          simp [γ_self]; linarith
        · simp only [h, ite_false, add_zero]
          exact pow_le_pow_left₀ (γ_nonneg _ _) (γ_le _ _ (Ne.symm h)) _
    _ = 1 + 5 * gg ^ P := by
        rw [Finset.sum_add_distrib]
        simp [ZMod.card]
        ring

/-! ## Tensor powers -/

variable {n : ℕ}

/-- `∑_{z : Fin n → α} ∏ᵢ fᵢ(zᵢ) = ∏ᵢ ∑_a fᵢ(a)`. -/
lemma sum_pi_prod {α : Type*} [Fintype α] [DecidableEq α] (f : Fin n → α → ℝ) :
    ∑ z : Fin n → α, ∏ i, f i (z i) = ∏ i, ∑ a, f i a := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Tensor-power vectors `U_x(z) = ∏ᵢ u_{xᵢ}(zᵢ)` in `ℝ^{3ⁿ}`. -/
def UU (x : Fin n → ZMod 5) (z : Fin n → Fin 3) : ℝ := ∏ i, uu (x i) (z i)

/-- The product kernel `Γ(x, y) = ∏ᵢ γ(xᵢ, yᵢ) = ⟨U_x, U_y⟩`. -/
def Γ (x y : Fin n → ZMod 5) : ℝ := ∏ i, γ (x i) (y i)

lemma inner_UU (x y : Fin n → ZMod 5) : ∑ z, UU x z * UU y z = Γ x y := by
  simp only [UU, Γ, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun i l => uu (x i) l * uu (y i) l)]
  exact Finset.prod_congr rfl fun i _ => gram_uu _ _

lemma Γ_nonneg (x y : Fin n → ZMod 5) : 0 ≤ Γ x y :=
  Finset.prod_nonneg fun _ _ => γ_nonneg _ _

lemma Γ_self (x : Fin n → ZMod 5) : Γ x x = 1 := by
  simp [Γ, γ_self]

lemma Γ_le {x y : Fin n → ZMod 5} (h : x ≠ y) : Γ x y ≤ gg := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  rw [Γ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc γ (x i) (y i) * ∏ j ∈ Finset.univ.erase i, γ (x j) (y j) ≤ gg * 1 :=
        mul_le_mul (γ_le _ _ hi)
          (Finset.prod_le_one₀ (fun j _ => γ_nonneg _ _) (fun j _ => γ_le_one _ _))
          (Finset.prod_nonneg fun j _ => γ_nonneg _ _) gg_pos.le
    _ = gg := mul_one _

lemma Γ_eq_zero {x y : Fin n → ZMod 5} (h : Distinguishable n x y) : Γ x y = 0 := by
  obtain ⟨hne, hnadj⟩ := h
  have : ∃ i, x i ≠ y i ∧ ¬ (cycleGraph 5).Adj (x i) (y i) := by
    by_contra hc
    push Not at hc
    exact hnadj ⟨hne, fun i => by
      by_cases h : x i = y i
      · exact Or.inl h
      · exact Or.inr (hc i h)⟩
  obtain ⟨i, hi, hni⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ i) (γ_nonadj _ _ hi hni)

lemma Γ_rowsum (x : Fin n → ZMod 5) : ∑ y, Γ x y = Real.sqrt 5 ^ n := by
  simp only [Γ]
  rw [sum_pi_prod (fun i b => γ (x i) b)]
  simp [γ_rowsum]

lemma Γ_pow_rowsum_le (x : Fin n → ZMod 5) (P : ℕ) :
    ∑ y, Γ x y ^ P ≤ (1 + 5 * gg ^ P) ^ n := by
  simp only [Γ, ← Finset.prod_pow]
  rw [sum_pi_prod (fun i b => γ (x i) b ^ P)]
  calc ∏ i, ∑ b, γ (x i) b ^ P ≤ ∏ _i : Fin n, (1 + 5 * gg ^ P) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun b _ => pow_nonneg (γ_nonneg _ _) _)
          (fun i _ => γ_pow_rowsum_le (x i) P)
    _ = (1 + 5 * gg ^ P) ^ n := by simp

/-! ## The Lovász-type inequality for broadcast codes -/

/-- `∑_z (∑_i A_i(z)) (∑_k B_k(z)) = ∑_i ∑_k ∑_z A_i(z) B_k(z)`. -/
lemma sum_mul_sum_swap {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
    (A : ι → ζ → ℝ) (B : κ → ζ → ℝ) :
    ∑ z, (∑ i, A i z) * (∑ k, B k z) = ∑ i, ∑ k, ∑ z, A i z * B k z := by
  calc ∑ z, (∑ i, A i z) * (∑ k, B k z) = ∑ z, ∑ i, ∑ k, A i z * B k z := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ i, ∑ z, ∑ k, A i z * B k z := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ z, A i z * B k z := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **Key inequality.** For a zero-error `(n, M₁, M₂)` code,
`(M₁ M₂)² ≤ √5ⁿ · ∑_{(w₁,w₂)} ∑_{w₁'} Γ(enc w₁ w₂, enc w₁' w₂)`.
Proof: Cauchy–Schwarz between `X = ∑_{codewords} U_x` and `Y = ∑_{all x} U_x`
(`⟨U_x, Y⟩ = √5ⁿ`, `‖Y‖² = 5ⁿ √5ⁿ`); cross-cluster Gram entries vanish. -/
theorem key_ineq {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) :
    ((M₁ : ℝ) * M₂) ^ 2 ≤
      Real.sqrt 5 ^ n * ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2) := by
  classical
  have hXY : ∑ z, (∑ p : Fin M₁ × Fin M₂, UU (enc p.1 p.2) z) * (∑ x : Fin n → ZMod 5, UU x z)
      = ((M₁ : ℝ) * M₂) * Real.sqrt 5 ^ n := by
    rw [sum_mul_sum_swap]
    calc ∑ p : Fin M₁ × Fin M₂, ∑ x : Fin n → ZMod 5, ∑ z, UU (enc p.1 p.2) z * UU x z
        = ∑ p : Fin M₁ × Fin M₂, Real.sqrt 5 ^ n := by
          simp only [inner_UU, Γ_rowsum]
      _ = ((M₁ : ℝ) * M₂) * Real.sqrt 5 ^ n := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hYY : ∑ z, (∑ x : Fin n → ZMod 5, UU x z) ^ 2 = (5 : ℝ) ^ n * Real.sqrt 5 ^ n := by
    simp only [sq]
    rw [sum_mul_sum_swap]
    calc ∑ x : Fin n → ZMod 5, ∑ y : Fin n → ZMod 5, ∑ z, UU x z * UU y z
        = ∑ x : Fin n → ZMod 5, Real.sqrt 5 ^ n := by
          simp only [inner_UU, Γ_rowsum]
      _ = (5 : ℝ) ^ n * Real.sqrt 5 ^ n := by
          simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  have hXX : ∑ z, (∑ p : Fin M₁ × Fin M₂, UU (enc p.1 p.2) z) ^ 2 =
      ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2) := by
    simp only [sq]
    rw [sum_mul_sum_swap]
    calc ∑ p : Fin M₁ × Fin M₂, ∑ q : Fin M₁ × Fin M₂,
          ∑ z, UU (enc p.1 p.2) z * UU (enc q.1 q.2) z
        = ∑ p : Fin M₁ × Fin M₂, ∑ q : Fin M₁ × Fin M₂, Γ (enc p.1 p.2) (enc q.1 q.2) := by
          simp only [inner_UU]
      _ = ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single p.2]
          · intro w₂ _ hw₂
            exact Γ_eq_zero (h.2 p.1 w p.2 w₂ (Ne.symm hw₂))
          · intro hp; exact absurd (Finset.mem_univ _) hp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => ∑ p : Fin M₁ × Fin M₂, UU (enc p.1 p.2) z) (fun z => ∑ x : Fin n → ZMod 5, UU x z)
  rw [hXY, hXX, hYY] at hcs
  have h5 : (0 : ℝ) < 5 ^ n := by positivity
  have hsq : (Real.sqrt 5 ^ n) ^ 2 = (5 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, sqrt5_sq]
  have : (5 : ℝ) ^ n * ((M₁ : ℝ) * M₂) ^ 2 ≤ (5 : ℝ) ^ n *
      (Real.sqrt 5 ^ n * ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2)) := by
    calc (5 : ℝ) ^ n * ((M₁ : ℝ) * M₂) ^ 2 = (((M₁ : ℝ) * M₂) * Real.sqrt 5 ^ n) ^ 2 := by
          rw [mul_pow ((M₁ : ℝ) * M₂) (Real.sqrt 5 ^ n) 2, hsq]; ring
      _ ≤ _ := hcs
      _ = _ := by ring
  exact le_of_mul_le_mul_left this h5

/-- From the key inequality and a uniform bound `R` on the cluster row sums. -/
lemma card_le_of_rowsum {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (R : ℝ)
    (hR : ∀ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2) ≤ R) :
    (M₁ : ℝ) * M₂ ≤ Real.sqrt 5 ^ n * R := by
  have hk := key_ineq h
  have hN : (0 : ℝ) < (M₁ : ℝ) * M₂ := by positivity
  have hsum : ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2) ≤
      ((M₁ : ℝ) * M₂) * R := by
    calc _ ≤ ∑ _p : Fin M₁ × Fin M₂, R := Finset.sum_le_sum fun p _ => hR p
      _ = ((M₁ : ℝ) * M₂) * R := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h5 : (0 : ℝ) ≤ Real.sqrt 5 ^ n := by positivity
  have : ((M₁ : ℝ) * M₂) * ((M₁ : ℝ) * M₂) ≤ ((M₁ : ℝ) * M₂) * (Real.sqrt 5 ^ n * R) := by
    calc ((M₁ : ℝ) * M₂) * ((M₁ : ℝ) * M₂) = ((M₁ : ℝ) * M₂) ^ 2 := by ring
      _ ≤ _ := hk
      _ ≤ Real.sqrt 5 ^ n * (((M₁ : ℝ) * M₂) * R) := mul_le_mul_of_nonneg_left hsum h5
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hN

/-- **Bound A** (one extra codeword per cluster already costs a constant factor):
`M₁ M₂ ≤ √5ⁿ (1 + (M₁ - 1) g)`. -/
theorem boundA {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (M₁ : ℝ) * M₂ ≤ Real.sqrt 5 ^ n * (1 + ((M₁ : ℝ) - 1) * gg) := by
  classical
  refine card_le_of_rowsum h hM₁ hM₂ _ fun p => ?_
  calc ∑ w : Fin M₁, Γ (enc p.1 p.2) (enc w p.2)
      ≤ ∑ w : Fin M₁, (gg + if w = p.1 then 1 - gg else 0) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w = p.1
        · subst hw; simp [Γ_self]
        · simp only [hw, ite_false, add_zero]
          refine Γ_le fun heq => hw ?_
          exact (h.1 p.1 w p.2 p.2 heq).symm
    _ = 1 + ((M₁ : ℝ) - 1) * gg := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- `a ≤ t + aᴾ / tᴾ⁻¹` for `a ≥ 0`, `t > 0`, `P ≥ 1`. -/
lemma le_add_pow_div {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {P : ℕ} (hP : 1 ≤ P) :
    a ≤ t + a ^ P / t ^ (P - 1) := by
  rcases le_or_gt a t with hat | hat
  · have : 0 ≤ a ^ P / t ^ (P - 1) := by positivity
    linarith
  · have : a ≤ a ^ P / t ^ (P - 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc a * t ^ (P - 1) ≤ a * a ^ (P - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hat.le _) ha
        _ = a ^ P := by
            rw [← pow_succ']; congr 1; omega
    linarith

/-- **Bound B** (exponential penalty for exponentially large clusters): for every `P ≥ 1`
and `t > 0`, `M₁ M₂ ≤ √5ⁿ (M₁ t + (1 + 5gᴾ)ⁿ / tᴾ⁻¹)`. -/
theorem boundB {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P : ℕ} (hP : 1 ≤ P) {t : ℝ} (ht : 0 < t) :
    (M₁ : ℝ) * M₂ ≤
      Real.sqrt 5 ^ n * ((M₁ : ℝ) * t + (1 + 5 * gg ^ P) ^ n / t ^ (P - 1)) := by
  classical
  refine card_le_of_rowsum h hM₁ hM₂ _ fun p => ?_
  set x := enc p.1 p.2
  have hinj : ∀ w ∈ (Finset.univ : Finset (Fin M₁)), ∀ w' ∈ (Finset.univ : Finset (Fin M₁)),
      enc w p.2 = enc w' p.2 → w = w' := fun w _ w' _ heq => h.1 w w' p.2 p.2 heq
  have hpow : ∑ w : Fin M₁, Γ x (enc w p.2) ^ P ≤ (1 + 5 * gg ^ P) ^ n := by
    calc ∑ w : Fin M₁, Γ x (enc w p.2) ^ P
        = ∑ y ∈ Finset.univ.image (fun w => enc w p.2), Γ x y ^ P :=
          (Finset.sum_image (f := fun y => Γ x y ^ P) hinj).symm
      _ ≤ ∑ y, Γ x y ^ P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => pow_nonneg (Γ_nonneg _ _) _
      _ ≤ _ := Γ_pow_rowsum_le x P
  calc ∑ w : Fin M₁, Γ x (enc w p.2)
      ≤ ∑ w : Fin M₁, (t + Γ x (enc w p.2) ^ P / t ^ (P - 1)) :=
        Finset.sum_le_sum fun w _ => le_add_pow_div (Γ_nonneg _ _) ht hP
    _ = (M₁ : ℝ) * t + (∑ w : Fin M₁, Γ x (enc w p.2) ^ P) / t ^ (P - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (M₁ : ℝ) * t + (1 + 5 * gg ^ P) ^ n / t ^ (P - 1) := by
        gcongr

/-- Bound A in the form used below: if `M₁ ≥ 2` then `M₂ ≤ √5ⁿ (1 + g)/2`. -/
lemma boundA' {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) (hM₁ : 2 ≤ M₁) (hM₂ : 0 < M₂) :
    (M₂ : ℝ) ≤ Real.sqrt 5 ^ n * ((1 + gg) / 2) := by
  have hA := boundA h (by omega) hM₂
  have hM₁r : (2 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hs : 0 ≤ Real.sqrt 5 ^ n := by positivity
  have hg1 := gg_lt_one
  have h2 : 1 + ((M₁ : ℝ) - 1) * gg ≤ M₁ * ((1 + gg) / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hM₁r) (sub_nonneg.2 hg1.le)]
  have : (M₁ : ℝ) * M₂ ≤ M₁ * (Real.sqrt 5 ^ n * ((1 + gg) / 2)) := by
    calc (M₁ : ℝ) * M₂ ≤ Real.sqrt 5 ^ n * (1 + ((M₁ : ℝ) - 1) * gg) := hA
      _ ≤ Real.sqrt 5 ^ n * (M₁ * ((1 + gg) / 2)) := mul_le_mul_of_nonneg_left h2 hs
      _ = M₁ * (Real.sqrt 5 ^ n * ((1 + gg) / 2)) := by ring
  exact le_of_mul_le_mul_left this (by linarith)

/-- Bound B in the form used below: if `1 + 5gᴾ ≤ A cᴾ` and `M₁ ≥ Aⁿ` then `M₂ ≤ 2 √5ⁿ cⁿ`. -/
lemma boundB' {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)}
    (h : IsPentagonBroadcastCode n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P : ℕ} (hP : 1 ≤ P) {A c : ℝ} (hc0 : 0 < c)
    (hZ : 1 + 5 * gg ^ P ≤ A * c ^ P) (hM₁A : A ^ n ≤ M₁) :
    (M₂ : ℝ) ≤ 2 * (Real.sqrt 5 ^ n * c ^ n) := by
  have ht : 0 < c ^ n := pow_pos hc0 n
  have hM₁r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hZn : (1 + 5 * gg ^ P) ^ n ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) := by
    calc (1 + 5 * gg ^ P) ^ n ≤ (A * c ^ P) ^ n :=
          pow_le_pow_left₀ (by have := pow_nonneg gg_pos.le P; linarith) hZ n
      _ = A ^ n * ((c ^ n) ^ (P - 1) * c ^ n) := by
          rw [mul_pow]
          congr 1
          rw [← pow_succ, Nat.sub_add_cancel hP, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) :=
          mul_le_mul_of_nonneg_right hM₁A (by positivity)
  have hdiv : (1 + 5 * gg ^ P) ^ n / (c ^ n) ^ (P - 1) ≤ M₁ * c ^ n := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 + 5 * gg ^ P) ^ n ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) := hZn
      _ = M₁ * c ^ n * (c ^ n) ^ (P - 1) := by ring
  have hB := boundB h hM₁ hM₂ hP ht
  have : (M₁ : ℝ) * M₂ ≤ M₁ * (2 * (Real.sqrt 5 ^ n * c ^ n)) := by
    calc (M₁ : ℝ) * M₂
        ≤ Real.sqrt 5 ^ n * ((M₁ : ℝ) * c ^ n + (1 + 5 * gg ^ P) ^ n / (c ^ n) ^ (P - 1)) := hB
      _ ≤ Real.sqrt 5 ^ n * ((M₁ : ℝ) * c ^ n + M₁ * c ^ n) := by gcongr
      _ = M₁ * (2 * (Real.sqrt 5 ^ n * c ^ n)) := by ring
  exact le_of_mul_le_mul_left this hM₁r

/-! ## The disproof -/

/-- **`ρ*(C₅) = 0`: the pentagon has no free lunch.** For every `ρ > 0` the rate pair
`(ρ, ½ log₂ 5)` lies outside the zero-error capacity region `C(K̄₅, C₅)`. -/
theorem disproof : ¬ Statement := by
  rintro ⟨ρ, hρ, hreg⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- constants
  set A := Real.exp (ρ * Real.log 2 / 2) with hAdef
  have hA1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
  have hA0 : 0 < A := by linarith
  obtain ⟨P₀, hP₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (A - 1) / 5 by linarith) gg_lt_one
  set P := P₀ + 1 with hPdef
  have hP : 1 ≤ P := by omega
  have hgP : gg ^ P < (A - 1) / 5 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one gg_pos.le gg_lt_one.le (by omega)) hP₀
  set Z := 1 + 5 * gg ^ P with hZdef
  have hZA : Z < A := by linarith
  have hZ1 : 1 ≤ Z := by have := pow_nonneg gg_pos.le P; linarith
  set q := Z / A with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one hA0).mpr hZA
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set a := -(1 - q) / P with hadef
  have ha1 : -1 < a := by
    have : (1 - q) / P ≤ 1 - q := div_le_self (by linarith) hPr
    rw [hadef, neg_div]; linarith
  have ha0 : a < 0 := by
    rw [hadef, neg_div]
    have : 0 < (1 - q) / P := div_pos (by linarith) (by linarith)
    linarith
  set c := 1 + a with hcdef
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hcP : q ≤ c ^ P := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) P
    have : (1 : ℝ) + (P : ℝ) * a = q := by
      rw [hadef]; field_simp; ring
    linarith
  have hZc : Z ≤ A * c ^ P := by
    have h1 := mul_le_mul_of_nonneg_left hcP hA0.le
    have hAq : A * q = Z := by rw [hqdef]; field_simp
    linarith
  set κ := -Real.log ((1 + gg) / 2) with hκdef
  have hκ : 0 < κ := by
    have := Real.log_neg (by linarith [gg_pos] : (0 : ℝ) < (1 + gg) / 2)
      (by linarith [gg_lt_one])
    linarith
  set lam := -Real.log c with hlamdef
  have hlam : 0 < lam := by have := Real.log_neg hc0 hc1; linarith
  set D := min (ρ * Real.log 2 / 2) (min (lam / 2) (κ * lam / (4 * Real.log 2))) with hDdef
  have hD0 : 0 < D := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hD1 : D ≤ ρ * Real.log 2 / 2 := min_le_left _ _
  have hD2 : D ≤ lam / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hD3 : D ≤ κ * lam / (4 * Real.log 2) := (min_le_right _ _).trans (min_le_right _ _)
  -- a code with slack `δ = D / log 2`
  obtain ⟨n, M₁, M₂, enc, hn, hM₁, hM₂, hcode, h1, h2⟩ := hreg (D / Real.log 2) (by positivity)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hM₁r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂r : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have h1' : (ρ * Real.log 2 - D) * n ≤ Real.log M₁ := by
    have h1c := h1
    unfold log2 at h1c
    rw [le_div_iff₀ hl2] at h1c
    have e : (ρ - D / Real.log 2) * n * Real.log 2 = (ρ * Real.log 2 - D) * n := by
      field_simp
    linarith
  have h2' : (Real.log 5 / 2 - D) * n ≤ Real.log M₂ := by
    have h2c := h2
    unfold log2 at h2c
    rw [le_div_iff₀ hl2] at h2c
    have e : (Real.log 5 / Real.log 2 / 2 - D / Real.log 2) * n * Real.log 2 =
        (Real.log 5 / 2 - D) * n := by
      field_simp
    linarith
  have hlogs : Real.log (Real.sqrt 5) = Real.log 5 / 2 := Real.log_sqrt (by norm_num)
  -- `M₁ ≥ Aⁿ` and `M₁ ≥ 2`
  have hlogA : Real.log (A ^ n) = n * (ρ * Real.log 2 / 2) := by
    rw [Real.log_pow, hAdef, Real.log_exp]
  have hM₁A : A ^ n ≤ M₁ := by
    have : Real.log (A ^ n) ≤ Real.log M₁ := by
      rw [hlogA]
      linear_combination h1' + mul_le_mul_of_nonneg_right hD1 hnr.le
    exact (Real.log_le_log_iff (by positivity) hM₁r).mp this
  have hM₁2 : 2 ≤ M₁ := by
    have hρl : 0 < ρ * Real.log 2 := mul_pos hρ hl2
    have hpos' : 0 < (ρ * Real.log 2 - D) * n := mul_pos (by linarith) hnr
    have hpos : 0 < Real.log M₁ := lt_of_lt_of_le hpos' h1'
    have h1lt : (1 : ℝ) < M₁ := by
      by_contra hle
      push Not at hle
      have := Real.log_nonpos hM₁r.le hle
      linarith
    have : 1 < M₁ := by exact_mod_cast h1lt
    omega
  -- the two upper bounds, in logarithms
  have hlogBA : Real.log M₂ ≤ n * (Real.log 5 / 2) - κ := by
    have := Real.log_le_log hM₂r (boundA' hcode hM₁2 hM₂)
    rw [Real.log_mul (by positivity) (by linarith [gg_pos]), Real.log_pow, hlogs] at this
    linarith
  have hlogBB : Real.log M₂ ≤ Real.log 2 + n * (Real.log 5 / 2) - n * lam := by
    have := Real.log_le_log hM₂r (boundB' hcode hM₁ hM₂ hP hc0 hZc hM₁A)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hlogs] at this
    linarith
  -- combine: `κ ≤ D n`, `n λ ≤ log 2 + D n`, which contradict the choice of `D`
  have e1 : κ ≤ D * n := by linear_combination h2'.trans hlogBA
  have e2 : n * lam ≤ Real.log 2 + D * n := by linear_combination h2'.trans hlogBB
  have e3 : n * lam ≤ 2 * Real.log 2 := by
    linear_combination 2 * e2 + 2 * mul_le_mul_of_nonneg_right hD2 hnr.le
  have e4 : κ ≤ κ * lam / (4 * Real.log 2) * n :=
    le_trans e1 (mul_le_mul_of_nonneg_right hD3 hnr.le)
  have e5 : 4 * Real.log 2 ≤ lam * n := by
    have h4 : κ * (4 * Real.log 2) ≤ κ * (lam * n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at e4
      linarith
    exact le_of_mul_le_mul_left h4 hκ
  have : 4 * Real.log 2 ≤ 2 * Real.log 2 := by linear_combination e5 + e3
  linarith

end

end InfoTheory.Solutions.ZeroErrorBroadcastChannel
