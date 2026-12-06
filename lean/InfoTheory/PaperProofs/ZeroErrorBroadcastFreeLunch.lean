import InfoTheory.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# No free lunch from a separating orthonormal representation (general graphs)

Zero-error broadcast channel with a noiseless receiver and a receiver with confusability
graph `G` on a finite alphabet `V` (Hu–Shayevitz, *The ρ-capacity of a graph*, 2017).
A code `enc : Fin M₁ → Fin M₂ → (Fin n → V)` is injective (receiver 1 is noiseless) and
codewords with different `w₂` are distinguishable in `G^{⊠n}`.

**Hypothesis** (`OrthoRep G ι σ β`): unit vectors `u_a ∈ ℝ^ι` with `u_a ⊥ u_b` for distinct
non-adjacent `a, b`, a handle `c` with `‖c‖ ≤ 1` and `⟨u_a, c⟩ ≥ σ > 0` for every `a`, and
**separation** `|⟨u_a, u_b⟩| ≤ β < 1` for all `a ≠ b`. Put `θ = σ⁻²` (`θ ≥ ϑ(G)`).

**Results.**
* `key_ineq`: `(M₁M₂)² σ^{2n} ≤ ∑_{codewords x} ∑_{y in the cluster of x} Γ(x, y)`.
* `card_le_theta_pow`: `M₂ ≤ θⁿ` for every code (Lovász-type bound, so `Θ(G) ≤ θ`).
* `boundA`: `M₁M₂ σ^{2n} ≤ 1 + (M₁ - 1)β`.
* `boundB`: `M₁M₂ σ^{2n} ≤ M₁ t + (1 + |V| βᴾ)ⁿ / tᴾ⁻¹` for all `P ≥ 1`, `t > 0`.
* `rate_gap`: for every `ρ > 0` there is `μ > 0` such that every point `(R₁, R₂)` of the
  closed region with `R₁ ≥ ρ` has `R₂ ≤ log₂ θ - μ`.
* `no_free_lunch`: `(ρ, log₂ θ)` is outside the region for every `ρ > 0`.

When `θ = Θ(G)` this says `C_ρ(G) < C₀(G)` for all `ρ > 0`, i.e. `ρ*(G) = 0`.
It generalizes the pentagon disproof in `Solutions/ZeroErrorBroadcastChannel.lean`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Words that can never produce a common output at the `G`-receiver. -/
def Dist (G : SimpleGraph V) (n : ℕ) (x y : Fin n → V) : Prop :=
  x ≠ y ∧ ¬ (strongPower G n).Adj x y

/-- A zero-error code for the broadcast channel `(K̄_V, G)` with private messages. -/
def IsBroadcastCode (G : SimpleGraph V) (n M₁ M₂ : ℕ) (enc : Fin M₁ → Fin M₂ → (Fin n → V)) :
    Prop :=
  (∀ w₁ w₁' : Fin M₁, ∀ w₂ w₂' : Fin M₂, enc w₁ w₂ = enc w₁' w₂' → w₁ = w₁') ∧
  (∀ w₁ w₁' : Fin M₁, ∀ w₂ w₂' : Fin M₂, w₂ ≠ w₂' → Dist G n (enc w₁ w₂) (enc w₁' w₂'))

/-- `(R₁, R₂)` lies in the closed zero-error capacity region `C(K̄_V, G)`. -/
def InRegion (G : SimpleGraph V) (R₁ R₂ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (n M₁ M₂ : ℕ) (enc : Fin M₁ → Fin M₂ → (Fin n → V)),
    0 < n ∧ 0 < M₁ ∧ 0 < M₂ ∧ IsBroadcastCode G n M₁ M₂ enc ∧
    (R₁ - δ) * (n : ℝ) ≤ log2 (M₁ : ℝ) ∧ (R₂ - δ) * (n : ℝ) ≤ log2 (M₂ : ℝ)

/-- An orthonormal representation of `G` (non-adjacent ⇒ orthogonal) with a handle `c`,
handle overlaps at least `σ`, and pairwise separation `|⟨u_a,u_b⟩| ≤ β` for `a ≠ b`. -/
structure OrthoRep (G : SimpleGraph V) (ι : Type*) [Fintype ι] (σ β : ℝ) where
  u : V → ι → ℝ
  c : ι → ℝ
  unit : ∀ a, ∑ i, u a i * u a i = 1
  orth : ∀ a b, a ≠ b → ¬ G.Adj a b → ∑ i, u a i * u b i = 0
  sep : ∀ a b, a ≠ b → |∑ i, u a i * u b i| ≤ β
  handle_norm : ∑ i, c i * c i ≤ 1
  handle : ∀ a, σ ≤ ∑ i, u a i * c i

variable {G : SimpleGraph V} {ι : Type*} [Fintype ι] [DecidableEq ι] {σ β : ℝ}

namespace OrthoRep

variable (R : OrthoRep G ι σ β)

/-- Single-letter Gram kernel. -/
def γ (a b : V) : ℝ := ∑ i, R.u a i * R.u b i

lemma γ_self (a : V) : R.γ a a = 1 := R.unit a

lemma abs_γ_le_one (hβ1 : β ≤ 1) (a b : V) : |R.γ a b| ≤ 1 := by
  by_cases h : a = b
  · subst h; rw [R.γ_self]; simp
  · exact (R.sep a b h).trans hβ1

lemma abs_γ_pow_rowsum_le (hβ0 : 0 ≤ β) (a : V) (P : ℕ) :
    ∑ b, |R.γ a b| ^ P ≤ 1 + (Fintype.card V : ℝ) * β ^ P := by
  calc ∑ b, |R.γ a b| ^ P ≤ ∑ b, (β ^ P + if b = a then 1 else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases h : b = a
        · subst h
          have : 0 ≤ β ^ P := pow_nonneg hβ0 P
          simp only [R.γ_self, abs_one, one_pow, ite_true]; linarith
        · simp only [h, ite_false, add_zero]
          exact pow_le_pow_left₀ (abs_nonneg _) (R.sep a b (Ne.symm h)) _
    _ = 1 + (Fintype.card V : ℝ) * β ^ P := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- `∑_{z : Fin n → α} ∏ᵢ fᵢ(zᵢ) = ∏ᵢ ∑_a fᵢ(a)`. -/
lemma sum_pi_prod {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (f : Fin n → α → ℝ) :
    ∑ z : Fin n → α, ∏ i, f i (z i) = ∏ i, ∑ a, f i a := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

variable {n : ℕ}

/-- Tensor-power vectors. -/
def UU (x : Fin n → V) (z : Fin n → ι) : ℝ := ∏ i, R.u (x i) (z i)

/-- Tensor-power handle. -/
def CC (z : Fin n → ι) : ℝ := ∏ i, R.c (z i)

/-- Product kernel `Γ(x,y) = ∏ᵢ γ(xᵢ,yᵢ)`. -/
def Γ (x y : Fin n → V) : ℝ := ∏ i, R.γ (x i) (y i)

lemma inner_UU (x y : Fin n → V) : ∑ z, R.UU x z * R.UU y z = R.Γ x y := by
  simp only [UU, Γ, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun i l => R.u (x i) l * R.u (y i) l)]
  rfl

lemma inner_UC (x : Fin n → V) : ∑ z, R.UU x z * R.CC z = ∏ i, ∑ l, R.u (x i) l * R.c l := by
  simp only [UU, CC, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun i l => R.u (x i) l * R.c l)]

lemma CC_sq : ∑ z : Fin n → ι, R.CC z * R.CC z ≤ 1 := by
  simp only [CC, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun _ l => R.c l * R.c l)]
  exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _)
    (fun _ _ => R.handle_norm)

lemma inner_UC_ge (hσ : 0 < σ) (x : Fin n → V) : σ ^ n ≤ ∑ z, R.UU x z * R.CC z := by
  rw [inner_UC]
  calc σ ^ n = ∏ _i : Fin n, σ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hσ.le) (fun i _ => R.handle (x i))

lemma Γ_self (x : Fin n → V) : R.Γ x x = 1 := by
  simp [Γ, R.γ_self]

lemma abs_Γ_le_one (hβ1 : β ≤ 1) (x y : Fin n → V) : |R.Γ x y| ≤ 1 := by
  rw [Γ, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => R.abs_γ_le_one hβ1 _ _)

lemma abs_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {x y : Fin n → V} (h : x ≠ y) : |R.Γ x y| ≤ β := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  rw [Γ, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc |R.γ (x i) (y i)| * ∏ j ∈ Finset.univ.erase i, |R.γ (x j) (y j)| ≤ β * 1 :=
        mul_le_mul (R.sep _ _ hi)
          (Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => R.abs_γ_le_one hβ1 _ _))
          (Finset.prod_nonneg fun j _ => abs_nonneg _) hβ0
    _ = β := mul_one _

lemma Γ_eq_zero {x y : Fin n → V} (h : Dist G n x y) : R.Γ x y = 0 := by
  obtain ⟨hne, hnadj⟩ := h
  have : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
    by_contra hc
    push Not at hc
    exact hnadj ⟨hne, fun i => by
      by_cases h : x i = y i
      · exact Or.inl h
      · exact Or.inr (hc i h)⟩
  obtain ⟨i, hi, hni⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ i) (R.orth _ _ hi hni)

lemma abs_Γ_pow_rowsum_le (hβ0 : 0 ≤ β) (x : Fin n → V) (P : ℕ) :
    ∑ y, |R.Γ x y| ^ P ≤ (1 + (Fintype.card V : ℝ) * β ^ P) ^ n := by
  simp only [Γ, Finset.abs_prod, ← Finset.prod_pow]
  rw [sum_pi_prod (fun i b => |R.γ (x i) b| ^ P)]
  calc ∏ i, ∑ b, |R.γ (x i) b| ^ P ≤ ∏ _i : Fin n, (1 + (Fintype.card V : ℝ) * β ^ P) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun b _ => pow_nonneg (abs_nonneg _) _)
          (fun i _ => R.abs_γ_pow_rowsum_le hβ0 (x i) P)
    _ = _ := by simp

/-- `∑_z (∑_i A_i(z)) (∑_k B_k(z)) = ∑_i ∑_k ∑_z A_i(z) B_k(z)`. -/
lemma sum_mul_sum_swap {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
    (A : ι → ζ → ℝ) (B : κ → ζ → ℝ) :
    ∑ z, (∑ i, A i z) * (∑ k, B k z) = ∑ i, ∑ k, ∑ z, A i z * B k z := by
  calc ∑ z, (∑ i, A i z) * (∑ k, B k z) = ∑ z, ∑ i, ∑ k, A i z * B k z := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ i, ∑ z, ∑ k, A i z * B k z := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ z, A i z * B k z := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **Key inequality.** `(M₁M₂ σⁿ)² ≤ ∑_{codewords} ∑_{same cluster} Γ`. -/
theorem key_ineq (hσ : 0 < σ) {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → V)}
    (h : IsBroadcastCode G n M₁ M₂ enc) :
    ((M₁ : ℝ) * M₂ * σ ^ n) ^ 2 ≤
      ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2) := by
  classical
  set X : (Fin n → ι) → ℝ := fun z => ∑ p : Fin M₁ × Fin M₂, R.UU (enc p.1 p.2) z
  have hXC : (M₁ : ℝ) * M₂ * σ ^ n ≤ ∑ z, X z * R.CC z := by
    simp only [X, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc (M₁ : ℝ) * M₂ * σ ^ n = ∑ _p : Fin M₁ × Fin M₂, σ ^ n := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum fun p _ => R.inner_UC_ge hσ _
  have hXX : ∑ z, X z * X z =
      ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2) := by
    simp only [X]
    rw [sum_mul_sum_swap]
    calc ∑ p : Fin M₁ × Fin M₂, ∑ q : Fin M₁ × Fin M₂,
          ∑ z, R.UU (enc p.1 p.2) z * R.UU (enc q.1 q.2) z
        = ∑ p : Fin M₁ × Fin M₂, ∑ q : Fin M₁ × Fin M₂, R.Γ (enc p.1 p.2) (enc q.1 q.2) := by
          simp only [inner_UU]
      _ = ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single p.2]
          · intro w₂ _ hw₂
            exact R.Γ_eq_zero (h.2 p.1 w p.2 w₂ (Ne.symm hw₂))
          · intro hp; exact absurd (Finset.mem_univ _) hp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X R.CC
  have hX0 : 0 ≤ ∑ z, X z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hC1 : ∑ z : Fin n → ι, R.CC z ^ 2 ≤ 1 := by simpa [sq] using R.CC_sq (n := n)
  have h0 : 0 ≤ (M₁ : ℝ) * M₂ * σ ^ n := by positivity
  calc ((M₁ : ℝ) * M₂ * σ ^ n) ^ 2 ≤ (∑ z, X z * R.CC z) ^ 2 := pow_le_pow_left₀ h0 hXC 2
    _ ≤ (∑ z, X z ^ 2) * (∑ z, R.CC z ^ 2) := hcs
    _ ≤ (∑ z, X z ^ 2) * 1 := mul_le_mul_of_nonneg_left hC1 hX0
    _ = _ := by rw [mul_one, ← hXX]; simp [sq]

/-- From the key inequality and a uniform bound `B` on the cluster row sums. -/
lemma mul_le_of_rowsum (hσ : 0 < σ) {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → V)}
    (h : IsBroadcastCode G n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (B : ℝ)
    (hB : ∀ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2) ≤ B) :
    (M₁ : ℝ) * M₂ * (σ ^ 2) ^ n ≤ B := by
  have hk := R.key_ineq hσ h
  have hN : (0 : ℝ) < (M₁ : ℝ) * M₂ := by positivity
  have hsum : ∑ p : Fin M₁ × Fin M₂, ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2) ≤
      ((M₁ : ℝ) * M₂) * B := by
    calc _ ≤ ∑ _p : Fin M₁ × Fin M₂, B := Finset.sum_le_sum fun p _ => hB p
      _ = ((M₁ : ℝ) * M₂) * B := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have : ((M₁ : ℝ) * M₂) * ((M₁ : ℝ) * M₂ * (σ ^ 2) ^ n) ≤ ((M₁ : ℝ) * M₂) * B := by
    calc ((M₁ : ℝ) * M₂) * ((M₁ : ℝ) * M₂ * (σ ^ 2) ^ n) = ((M₁ : ℝ) * M₂ * σ ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
      _ ≤ _ := hk
      _ ≤ _ := hsum
  exact le_of_mul_le_mul_left this hN

include R in
/-- **Bound A.** `M₁M₂ σ^{2n} ≤ 1 + (M₁ - 1)β`. -/
theorem boundA (hσ : 0 < σ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {M₁ M₂ : ℕ}
    {enc : Fin M₁ → Fin M₂ → (Fin n → V)}
    (h : IsBroadcastCode G n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (M₁ : ℝ) * M₂ * (σ ^ 2) ^ n ≤ 1 + ((M₁ : ℝ) - 1) * β := by
  classical
  refine R.mul_le_of_rowsum hσ h hM₁ hM₂ _ fun p => ?_
  calc ∑ w : Fin M₁, R.Γ (enc p.1 p.2) (enc w p.2)
      ≤ ∑ w : Fin M₁, (β + if w = p.1 then 1 - β else 0) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w = p.1
        · subst hw; simp [R.Γ_self]
        · simp only [hw, ite_false, add_zero]
          refine (le_abs_self _).trans (R.abs_Γ_le hβ0 hβ1 fun heq => hw ?_)
          exact (h.1 p.1 w p.2 p.2 heq).symm
    _ = 1 + ((M₁ : ℝ) - 1) * β := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

include R in
/-- **Lovász-type single-user bound.** Every code has `M₂ σ^{2n} ≤ 1`, i.e. `M₂ ≤ θⁿ`. -/
theorem card_le_theta_pow (hσ : 0 < σ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {M₁ M₂ : ℕ}
    {enc : Fin M₁ → Fin M₂ → (Fin n → V)}
    (h : IsBroadcastCode G n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (M₂ : ℝ) * (σ ^ 2) ^ n ≤ 1 := by
  have hA := R.boundA hσ hβ0 hβ1 h hM₁ hM₂
  have hM₁r : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have : 1 + ((M₁ : ℝ) - 1) * β ≤ M₁ * 1 := by nlinarith
  have h' : (M₁ : ℝ) * ((M₂ : ℝ) * (σ ^ 2) ^ n) ≤ M₁ * 1 := by linarith
  exact le_of_mul_le_mul_left h' (by linarith)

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

include R in
/-- **Bound B** (per-codeword moment bound). -/
theorem boundB (hσ : 0 < σ) (hβ0 : 0 ≤ β) {M₁ M₂ : ℕ} {enc : Fin M₁ → Fin M₂ → (Fin n → V)}
    (h : IsBroadcastCode G n M₁ M₂ enc) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P : ℕ} (hP : 1 ≤ P) {t : ℝ} (ht : 0 < t) :
    (M₁ : ℝ) * M₂ * (σ ^ 2) ^ n ≤
      (M₁ : ℝ) * t + (1 + (Fintype.card V : ℝ) * β ^ P) ^ n / t ^ (P - 1) := by
  classical
  refine R.mul_le_of_rowsum hσ h hM₁ hM₂ _ fun p => ?_
  set x := enc p.1 p.2
  have hinj : ∀ w ∈ (Finset.univ : Finset (Fin M₁)), ∀ w' ∈ (Finset.univ : Finset (Fin M₁)),
      enc w p.2 = enc w' p.2 → w = w' := fun w _ w' _ heq => h.1 w w' p.2 p.2 heq
  have hpow : ∑ w : Fin M₁, |R.Γ x (enc w p.2)| ^ P ≤
      (1 + (Fintype.card V : ℝ) * β ^ P) ^ n := by
    calc ∑ w : Fin M₁, |R.Γ x (enc w p.2)| ^ P
        = ∑ y ∈ Finset.univ.image (fun w => enc w p.2), |R.Γ x y| ^ P :=
          (Finset.sum_image (f := fun y => |R.Γ x y| ^ P) hinj).symm
      _ ≤ ∑ y, |R.Γ x y| ^ P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => pow_nonneg (abs_nonneg _) _
      _ ≤ _ := R.abs_Γ_pow_rowsum_le hβ0 x P
  calc ∑ w : Fin M₁, R.Γ x (enc w p.2)
      ≤ ∑ w : Fin M₁, (t + |R.Γ x (enc w p.2)| ^ P / t ^ (P - 1)) :=
        Finset.sum_le_sum fun w _ => (le_abs_self _).trans (le_add_pow_div (abs_nonneg _) ht hP)
    _ = (M₁ : ℝ) * t + (∑ w : Fin M₁, |R.Γ x (enc w p.2)| ^ P) / t ^ (P - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by gcongr

end OrthoRep

/-! ## Asymptotic consequence -/

/-- For every `ρ > 0` there is `μ > 0` such that every code with `n ≥ 1` and
`M₁ ≥ exp(ρ n log 2 / 2)` has `log M₂ ≤ n (-log σ² - μ)`. -/
lemma OrthoRep.log_card_le (R : OrthoRep G ι σ β) (hσ : 0 < σ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n M₁ M₂ : ℕ) (enc : Fin M₁ → Fin M₂ → (Fin n → V)),
      0 < n → 0 < M₁ → 0 < M₂ → IsBroadcastCode G n M₁ M₂ enc →
      Real.exp (ρ * Real.log 2 / 2) ^ n ≤ (M₁ : ℝ) →
      Real.log M₂ ≤ n * (-Real.log (σ ^ 2) - μ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := Real.exp (ρ * Real.log 2 / 2) with hAdef
  have hA1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
  have hA0 : 0 < A := by linarith
  set K : ℝ := (Fintype.card V : ℝ) with hKdef
  have hK : 0 ≤ K := by positivity
  obtain ⟨P₀, hP₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (A - 1) / (K + 1) by
    apply div_pos <;> linarith) hβ1
  set P := P₀ + 1 with hPdef
  have hP : 1 ≤ P := by omega
  have hbP : β ^ P < (A - 1) / (K + 1) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hβ0 hβ1.le (by omega)) hP₀
  set Z := 1 + K * β ^ P with hZdef
  have hbP0 : 0 ≤ β ^ P := pow_nonneg hβ0 P
  have hZA : Z < A := by
    have h1 : K * β ^ P ≤ K * ((A - 1) / (K + 1)) := mul_le_mul_of_nonneg_left hbP.le hK
    have h2 : K * ((A - 1) / (K + 1)) < A - 1 := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hZ1 : 1 ≤ Z := by have := mul_nonneg hK hbP0; linarith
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
  set κ := -Real.log ((1 + β) / 2) with hκdef
  have hκ : 0 < κ := by
    have := Real.log_neg (by linarith : (0 : ℝ) < (1 + β) / 2) (by linarith)
    linarith
  set lam := -Real.log c with hlamdef
  have hlam : 0 < lam := by have := Real.log_neg hc0 hc1; linarith
  refine ⟨lam * κ / (Real.log 2 + κ), by positivity, ?_⟩
  intro n M₁ M₂ enc hn hM₁ hM₂ hcode hM₁A
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hM₁r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂r : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hs2 : 0 < σ ^ 2 := by positivity
  have hs2n : 0 < (σ ^ 2) ^ n := by positivity
  have hlogs : Real.log ((σ ^ 2) ^ n) = n * Real.log (σ ^ 2) := Real.log_pow _ _
  -- `M₁ ≥ 2`
  have hM₁2 : (2 : ℝ) ≤ M₁ := by
    have hAn : 1 < A ^ n := one_lt_pow₀ hA1 (by omega)
    have : 1 < M₁ := by exact_mod_cast (lt_of_lt_of_le hAn hM₁A)
    exact_mod_cast this
  -- Bound A: `M₂ σ^{2n} ≤ (1 + β)/2`
  have hA' : (M₂ : ℝ) * (σ ^ 2) ^ n ≤ (1 + β) / 2 := by
    have hA := R.boundA hσ hβ0 hβ1.le hcode hM₁ hM₂
    have h2 : 1 + ((M₁ : ℝ) - 1) * β ≤ M₁ * ((1 + β) / 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hM₁2) (sub_nonneg.2 hβ1.le)]
    have : (M₁ : ℝ) * ((M₂ : ℝ) * (σ ^ 2) ^ n) ≤ M₁ * ((1 + β) / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hM₁r
  -- Bound B with `t = cⁿ`: `M₂ σ^{2n} ≤ 2 cⁿ`
  have hB' : (M₂ : ℝ) * (σ ^ 2) ^ n ≤ 2 * c ^ n := by
    have ht : 0 < c ^ n := pow_pos hc0 n
    have hZn : Z ^ n ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) := by
      calc Z ^ n ≤ (A * c ^ P) ^ n := pow_le_pow_left₀ (by linarith) hZc n
        _ = A ^ n * ((c ^ n) ^ (P - 1) * c ^ n) := by
            rw [mul_pow]
            congr 1
            rw [← pow_succ, Nat.sub_add_cancel hP, ← pow_mul, ← pow_mul, mul_comm]
        _ ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) :=
            mul_le_mul_of_nonneg_right hM₁A (by positivity)
    have hdiv : Z ^ n / (c ^ n) ^ (P - 1) ≤ M₁ * c ^ n := by
      rw [div_le_iff₀ (by positivity)]
      calc Z ^ n ≤ M₁ * ((c ^ n) ^ (P - 1) * c ^ n) := hZn
        _ = M₁ * c ^ n * (c ^ n) ^ (P - 1) := by ring
    have hB := R.boundB hσ hβ0 hcode hM₁ hM₂ hP ht
    have : (M₁ : ℝ) * ((M₂ : ℝ) * (σ ^ 2) ^ n) ≤ M₁ * (2 * c ^ n) := by
      calc (M₁ : ℝ) * ((M₂ : ℝ) * (σ ^ 2) ^ n) = (M₁ : ℝ) * M₂ * (σ ^ 2) ^ n := by ring
        _ ≤ (M₁ : ℝ) * c ^ n + Z ^ n / (c ^ n) ^ (P - 1) := hB
        _ ≤ (M₁ : ℝ) * c ^ n + M₁ * c ^ n := by gcongr
        _ = M₁ * (2 * c ^ n) := by ring
    exact le_of_mul_le_mul_left this hM₁r
  -- logarithms
  have e1 : Real.log ((M₂ : ℝ) * (σ ^ 2) ^ n) = Real.log M₂ + n * Real.log (σ ^ 2) := by
    rw [Real.log_mul hM₂r.ne' hs2n.ne', Real.log_pow]
  have e2 : Real.log (2 * c ^ n) = Real.log 2 + n * Real.log c := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos hc0 n).ne', Real.log_pow]
  set S := -(Real.log M₂ + n * Real.log (σ ^ 2)) with hSdef
  have hLA : κ ≤ S := by
    have := Real.log_le_log (by positivity) hA'
    rw [e1] at this
    rw [hκdef, hSdef]; linarith
  have hLB : n * lam - Real.log 2 ≤ S := by
    have := Real.log_le_log (by positivity) hB'
    rw [e1, e2] at this
    rw [hlamdef, hSdef]; linarith
  -- `S ≥ max(κ, n λ - log 2) ≥ n λ κ / (log 2 + κ)`
  have hden : 0 < Real.log 2 + κ := by positivity
  have key : n * (lam * κ / (Real.log 2 + κ)) ≤ S := by
    rw [show n * (lam * κ / (Real.log 2 + κ)) = (n * lam * κ) / (Real.log 2 + κ) by ring,
      div_le_iff₀ hden]
    have m1 : Real.log 2 * κ ≤ Real.log 2 * S := mul_le_mul_of_nonneg_left hLA hl2.le
    have m2 : κ * (n * lam - Real.log 2) ≤ κ * S := mul_le_mul_of_nonneg_left hLB hκ.le
    linarith
  have : Real.log M₂ = -S - n * Real.log (σ ^ 2) := by rw [hSdef]; ring
  rw [this]
  linarith

/-- **Rate gap.** For every `ρ > 0` there is `μ > 0` such that every point `(R₁, R₂)` of the
closed region `C(K̄_V, G)` with `R₁ ≥ ρ` satisfies `R₂ ≤ log₂ σ⁻² - μ`. -/
theorem OrthoRep.rate_gap (R : OrthoRep G ι σ β) (hσ : 0 < σ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ R₁ R₂ : ℝ, ρ ≤ R₁ → InRegion G R₁ R₂ →
      R₂ ≤ log2 ((σ ^ 2)⁻¹) - μ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨μ, hμ, hbound⟩ := R.log_card_le hσ hβ0 hβ1 hρ
  refine ⟨μ / Real.log 2, div_pos hμ hl2, ?_⟩
  intro R₁ R₂ hR₁ hreg
  -- show `R₂ log 2 ≤ -log σ² - μ`
  have hmain : R₂ * Real.log 2 ≤ -Real.log (σ ^ 2) - μ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min (ε / Real.log 2) (ρ / 2) with hδdef
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ1 : δ ≤ ε / Real.log 2 := min_le_left _ _
    have hδ2 : δ ≤ ρ / 2 := min_le_right _ _
    obtain ⟨n, M₁, M₂, enc, hn, hM₁, hM₂, hcode, h1, h2⟩ := hreg δ hδ0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hM₁r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
    have h1' : (R₁ - δ) * n * Real.log 2 ≤ Real.log M₁ := by
      have h1c := h1
      unfold log2 at h1c
      rwa [le_div_iff₀ hl2] at h1c
    have h2' : (R₂ - δ) * n * Real.log 2 ≤ Real.log M₂ := by
      have h2c := h2
      unfold log2 at h2c
      rwa [le_div_iff₀ hl2] at h2c
    have hM₁A : Real.exp (ρ * Real.log 2 / 2) ^ n ≤ (M₁ : ℝ) := by
      rw [← Real.exp_nat_mul]
      calc Real.exp (n * (ρ * Real.log 2 / 2)) ≤ Real.exp (Real.log M₁) := by
            apply Real.exp_le_exp.mpr
            have hh : ρ / 2 ≤ R₁ - δ := by linarith
            have := mul_le_mul_of_nonneg_right hh (mul_nonneg hnr.le hl2.le)
            have e : (n : ℝ) * (ρ * Real.log 2 / 2) = ρ / 2 * (n * Real.log 2) := by ring
            have e' : (R₁ - δ) * n * Real.log 2 = (R₁ - δ) * (n * Real.log 2) := by ring
            linarith
        _ = M₁ := Real.exp_log hM₁r
    have hb := hbound n M₁ M₂ enc hn hM₁ hM₂ hcode hM₁A
    have : (R₂ - δ) * Real.log 2 ≤ -Real.log (σ ^ 2) - μ := by
      have := h2'.trans hb
      have h' : n * ((R₂ - δ) * Real.log 2) ≤ n * (-Real.log (σ ^ 2) - μ) := by
        have e : (R₂ - δ) * n * Real.log 2 = n * ((R₂ - δ) * Real.log 2) := by ring
        linarith
      exact le_of_mul_le_mul_left h' hnr
    have hδl : δ * Real.log 2 ≤ ε := by
      have := mul_le_mul_of_nonneg_right hδ1 hl2.le
      rwa [div_mul_cancel₀ _ hl2.ne'] at this
    linarith
  have hlog : log2 ((σ ^ 2)⁻¹) = -Real.log (σ ^ 2) / Real.log 2 := by
    unfold log2; rw [Real.log_inv]
  rw [hlog, div_sub_div_same, le_div_iff₀ hl2]
  exact hmain

/-- **No free lunch.** If `G` has a separating orthonormal representation with handle
overlaps `≥ σ`, then `(ρ, log₂ σ⁻²)` is outside `C(K̄_V, G)` for every `ρ > 0`. When
`σ⁻² = Θ(G)` this is `ρ*(G) = 0`. -/
theorem OrthoRep.no_free_lunch (R : OrthoRep G ι σ β) (hσ : 0 < σ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {ρ : ℝ} (hρ : 0 < ρ) : ¬ InRegion G ρ (log2 ((σ ^ 2)⁻¹)) := by
  intro hreg
  obtain ⟨μ, hμ, h⟩ := R.rate_gap hσ hβ0 hβ1 hρ
  have := h ρ _ le_rfl hreg
  linarith


/-! ## Corollary: separating families of minimum clique partitions -/

section CliqueCover

variable (k r : ℕ) (f : Fin r → V → Fin k)

/-- Representation from `r` clique partitions `f j : V → Fin k`: `u_a` is the normalized
concatenation of the indicator vectors of the clique of `a` in each partition. -/
def ccU (a : V) (p : Fin r × Fin k) : ℝ := if f p.1 a = p.2 then (Real.sqrt r)⁻¹ else 0

lemma ccU_inner (hr : 0 < r) (a b : V) :
    ∑ p, ccU k r f a p * ccU k r f b p = ∑ j, if f j a = f j b then (r : ℝ)⁻¹ else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = (r : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg r)]
  simp only [ccU, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases h : f j a = f j b
  · simp [h, hs]
  · have h' : ¬ f j b = f j a := fun e => h e.symm
    simp [h, h']

/-- The clique-partition representation as an `OrthoRep` with `σ = 1/√k`, `β = (r-1)/r`. -/
def cliqueCoverRep (hk : 0 < k) (hr : 0 < r)
    (hcl : ∀ j a b, a ≠ b → f j a = f j b → G.Adj a b)
    (hsep : ∀ a b, a ≠ b → ∃ j, f j a ≠ f j b) :
    OrthoRep G (Fin r × Fin k) (Real.sqrt k)⁻¹ (((r : ℝ) - 1) / r) where
  u := ccU k r f
  c _ := (Real.sqrt ((r : ℝ) * k))⁻¹
  unit a := by
    rw [ccU_inner k r f hr]
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  orth a b hab hnadj := by
    rw [ccU_inner k r f hr]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : f j a ≠ f j b := fun h => hnadj (hcl j a b hab h)
    simp [this]
  sep a b hab := by
    rw [ccU_inner k r f hr]
    obtain ⟨j₀, hj₀⟩ := hsep a b hab
    have hnn : 0 ≤ ∑ j, if f j a = f j b then (r : ℝ)⁻¹ else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    calc ∑ j, (if f j a = f j b then (r : ℝ)⁻¹ else 0)
        ≤ ∑ j, ((r : ℝ)⁻¹ - if j = j₀ then (r : ℝ)⁻¹ else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · simp only [hj, ite_false, sub_zero]
            split_ifs
            · exact le_rfl
            · positivity
      _ = ((r : ℝ) - 1) / r := by
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
          field_simp
  handle_norm := by
    have hrk : (0 : ℝ) < (r : ℝ) * k := by
      have : (0 : ℝ) < r := by exact_mod_cast hr
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hrk.le]
    push_cast
    rw [mul_inv_cancel₀ hrk.ne']
  handle a := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Fintype.sum_prod_type]
    have hj : ∀ j : Fin r, ∑ i : Fin k, ccU k r f a (j, i) * (Real.sqrt ((r : ℝ) * k))⁻¹ =
        (Real.sqrt r)⁻¹ * (Real.sqrt ((r : ℝ) * k))⁻¹ := by
      intro j
      simp only [ccU, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl fun j _ => hj j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul hr'.le]
    have hsr : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hr'.le
    have hsr0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr'
    have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk'
    field_simp
    nlinarith [hsr]

/-- **Clique-cover criterion.** Suppose `V` can be partitioned into `k` cliques of `G` in `r ≥ 1`
ways `f j : V → Fin k`, and every two distinct vertices lie in different cliques of at least one
of these partitions. Then for every `ρ > 0` there is `μ > 0` such that every point `(R₁, R₂)`
of `C(K̄_V, G)` with `R₁ ≥ ρ` has `R₂ ≤ log₂ k - μ`. If moreover `G` has an independent set of
size `k` (so `α(G) = Θ(G) = k`), this says `ρ*(G) = 0`. -/
theorem rate_gap_of_clique_covers (hk : 0 < k) (hr : 0 < r)
    (hcl : ∀ j a b, a ≠ b → f j a = f j b → G.Adj a b)
    (hsep : ∀ a b, a ≠ b → ∃ j, f j a ≠ f j b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ R₁ R₂ : ℝ, ρ ≤ R₁ → InRegion G R₁ R₂ → R₂ ≤ log2 k - μ := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hσ : 0 < (Real.sqrt k)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hk')
  have hβ0 : 0 ≤ ((r : ℝ) - 1) / r := div_nonneg (by linarith) (by linarith)
  have hβ1 : ((r : ℝ) - 1) / r < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨μ, hμ, h⟩ := (cliqueCoverRep k r f hk hr hcl hsep).rate_gap hσ hβ0 hβ1 hρ
  have hθ : ((Real.sqrt k)⁻¹ ^ 2)⁻¹ = (k : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hk'.le, inv_inv]
  exact ⟨μ, hμ, fun R₁ R₂ h1 h2 => hθ ▸ h R₁ R₂ h1 h2⟩

end CliqueCover

end

end InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.key_ineq,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.boundA,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.boundB,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.card_le_theta_pow,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.log_card_le,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.rate_gap,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.OrthoRep.no_free_lunch,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.cliqueCoverRep,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch.rate_gap_of_clique_covers] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
