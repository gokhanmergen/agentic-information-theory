import InfoTheory.Core.ZeroError
import Mathlib

/-!
# Rigidity of maximum independent sets of the strong powers of the pentagon

Formalizes the claims of
`attempts/zero-undetected-error-capacity/2026-12-11-claude-opus-5-5-pentagon-rigidity.md`
about the graph `C₅^{⊠n} = strongPower (cycleGraph 5) n` (Core definitions) and the noisy
pentagon `W_{ε,5}` (`W(x|x) = 1-ε`, `W(x±1|x) = ε/2`).

Method: the umbrella circulant `M` (`M 0 = 1`, `M ±1 = μ = 1/φ`, `M ±2 = 0`) is written as an
explicit real Gram matrix of three-dimensional umbrella vectors (`gram`), so the product kernel
`K(a,b) = ∏ M(aᵢ - bᵢ)` is a sum of rank-one squares (`kernel_gram`, `quad_form_split`).

* `card_le_of_isIndep` — Lovász: `|A| ≤ 5^{n/2}` for independent `A`.
* `sum_K_eq_one`, `rigidity_identity` — **Claim 2**: for a maximum independent set `A`
  (`IsMaxIndep A`: independent, `|A| = √5^n`), `∑_{a ∈ A ∩ N[y]} φ^{-d(a,y)} = 1` for all `y`.
* `isMaxIndep_iff_identity` — the identity characterizes maximum independent sets.
* `isMaxIndep_iff_fourier` — **Claim 1 / Theorem A**: `A` is a maximum independent set iff
  `|A| = 5^{n/2}` and `∑_{a ∈ A} ω^{k·a} = 0` for all nonzero `k ∈ {-1,0,1}^n`.
* `even_of_isMaxIndep` — such sets exist only for even `n`.
* `two_le_NA` — **Claim 2(a)**: every `y ∉ A` is compatible with at least two codewords.
* `forney_le_of_isMaxIndep` — **Claim 3**: `F_n(A,ε) ≤ (n/2) log 5 - (1 - (1-ε)^n)`.
* `sumInv_le`, `forney_zero_le`, `forney_zero_lt` — **Claim 4**:
  `F_n(A,0) ≤ log ∑_{a ∈ A} 1/N_A(a) ≤ (n/2) log 5`, strict unless `A` is maximum
  (a weighted Lovász bound replaces the Caro–Wei step of the paper proof).
* `slope_barrier` — **Claim 5**: for each `n ≥ 1`, eventually as `ε → 0⁺`, every code
  satisfies `F_n(A,ε)/n ≤ ½ log 5 - ε + ((n-1)/2) ε²`.
* `output_uniform_εstar`, `posterior_εstar` — **Claim 6** (first two items): at
  `ε* = 1 - 1/√5` the output law of a maximum code is uniform and the posterior is `φ^{-d}`.

`F_n(A,ε)` is `forney ε A`: Forney's bound at the uniform law on `A`, logs base 2.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.PentagonFourierRigidity

open InfoTheory

/-- `μ = 1/φ = (√5 - 1)/2`. -/
noncomputable def μ : ℝ := (√5 - 1) / 2

lemma μ_eq_inv_goldenRatio : μ = Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, Real.goldenConj, μ]; ring

/-- The pentagon graph `C₅` and its `n`-th strong power. -/
abbrev G (n : ℕ) : SimpleGraph (Fin n → ZMod 5) := strongPower (cycleGraph 5) n

/-- The umbrella Gram circulant: `M 0 = 1`, `M (±1) = μ`, `M (±2) = 0`. -/
noncomputable def M (x : ZMod 5) : ℝ := if x = 0 then 1 else if x = 1 ∨ x = -1 then μ else 0

/-- The product kernel `K_n(a,b) = ∏ᵢ M(aᵢ - bᵢ)`. -/
noncomputable def K {n : ℕ} (a b : Fin n → ZMod 5) : ℝ := ∏ i, M (a i - b i)

/-- Angle of `x ∈ ℤ/5`. -/
noncomputable def θ (x : ZMod 5) : ℝ := 2 * π * (x.val : ℝ) / 5

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_pos : 0 < √5 := by positivity
lemma two_lt_sqrt5 : 2 < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma sqrt5_lt_three : √5 < 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma μ_pos : 0 < μ := by unfold μ; linarith [two_lt_sqrt5]
lemma μ_lt_one : μ < 1 := by unfold μ; linarith [sqrt5_lt_three]

lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

lemma cos_theta (x : ZMod 5) :
    Real.cos (θ x) = if x = 0 then 1 else if x = 1 ∨ x = 4 then (√5 - 1) / 4
      else -(1 + √5) / 4 := by
  have h1 : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [sqrt5_sq]
  have h2 : Real.cos (4 * π / 5) = -(1 + √5) / 4 := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
  have h3 : Real.cos (6 * π / 5) = -(1 + √5) / 4 := by
    rw [show 6 * π / 5 = π / 5 + π by ring, Real.cos_add_pi, Real.cos_pi_div_five]; ring
  have h4 : Real.cos (8 * π / 5) = (√5 - 1) / 4 := by
    rw [show 8 * π / 5 = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub, h1]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp [θ]
  · rw [show θ 1 = 2 * π / 5 by simp [θ, show (1 : ZMod 5).val = 1 from rfl], h1]
    simp (config := {decide := true})
  · rw [show θ 2 = 4 * π / 5 by simp [θ, show (2 : ZMod 5).val = 2 from rfl]; ring, h2]
    simp (config := {decide := true})
  · rw [show θ 3 = 6 * π / 5 by simp [θ, show (3 : ZMod 5).val = 3 from rfl]; ring, h3]
    simp (config := {decide := true})
  · rw [show θ 4 = 8 * π / 5 by simp [θ, show (4 : ZMod 5).val = 4 from rfl]; ring, h4]
    simp (config := {decide := true})


/-! ### The umbrella Gram factorization -/

lemma M_zero : M 0 = 1 := by simp [M]

lemma M_values (x : ZMod 5) : M x = √5 / 5 + (5 - √5) / 5 * Real.cos (θ x) := by
  rw [cos_theta]
  have h5 := sqrt5_sq
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [M, μ] <;> nlinarith [h5]

lemma M_nonneg (x : ZMod 5) : 0 ≤ M x := by
  unfold M; split_ifs <;> linarith [μ_pos]

lemma M_le_one (x : ZMod 5) : M x ≤ 1 := by
  unfold M; split_ifs <;> linarith [μ_lt_one]

lemma M_le_μ {x : ZMod 5} (hx : x ≠ 0) : M x ≤ μ := by
  unfold M; split_ifs <;> first | contradiction | linarith [μ_pos]

lemma M_pos_iff (x : ZMod 5) : 0 < M x ↔ (x = 0 ∨ x = 1 ∨ x = -1) := by
  unfold M; split_ifs with h0 h1
  · simp [h0]
  · simp [h0, h1, μ_pos]
  · simp only [lt_self_iff_false, false_iff]; tauto

lemma M_neg (x : ZMod 5) : M (-x) = M x := by
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [M]

lemma M_sum (c : ZMod 5) : ∑ t : ZMod 5, M (c - t) = √5 := by
  have h : ∑ t : ZMod 5, M (c - t) = ∑ t : ZMod 5, M t :=
    Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)
  rw [h]
  have : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [this]
  simp (config := {decide := true}) [M, μ]

lemma theta_sub (u v : ZMod 5) : Real.cos (θ u - θ v) = Real.cos (θ (u - v)) := by
  have key : (u - v).val + v.val = u.val ∨ (u - v).val + v.val = u.val + 5 := by
    revert u v; decide
  rcases key with h | h
  · have h' : ((u - v).val : ℝ) + v.val = u.val := by exact_mod_cast h
    congr 1; simp only [θ]; rw [← h']; ring
  · have h' : ((u - v).val : ℝ) + v.val = u.val + 5 := by exact_mod_cast h
    rw [show θ u - θ v = θ (u - v) - 2 * π by simp only [θ]; linear_combination (-(2 * π / 5)) * h',
      Real.cos_sub_two_pi]

/-- Constant ("handle") coordinate of the umbrella vectors. -/
noncomputable def s0 : ℝ := √(√5 / 5)
/-- Radius of the two rotating coordinates of the umbrella vectors. -/
noncomputable def r : ℝ := √((5 - √5) / 5)

lemma s0_sq : s0 ^ 2 = √5 / 5 := Real.sq_sqrt (by positivity)
lemma r_sq : r ^ 2 = (5 - √5) / 5 := Real.sq_sqrt (by linarith [sqrt5_lt_three])

/-- The Lovász umbrella of `C₅`, as three real coordinates. -/
noncomputable def feat (j : Fin 3) (x : ZMod 5) : ℝ :=
  ![s0, r * Real.cos (θ x), r * Real.sin (θ x)] j

lemma gram (u v : ZMod 5) : ∑ j : Fin 3, feat j u * feat j v = M (u - v) := by
  rw [M_values, ← theta_sub, Real.cos_sub, Fin.sum_univ_three]
  simp only [feat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show s0 * s0 = s0 ^ 2 by ring, s0_sq]
  linear_combination (Real.cos (θ u) * Real.cos (θ v) + Real.sin (θ u) * Real.sin (θ v)) * r_sq

/-- Tensor-power umbrella coordinates, indexed by `σ : Fin n → Fin 3`. -/
noncomputable def F {n : ℕ} (σ : Fin n → Fin 3) (x : Fin n → ZMod 5) : ℝ :=
  ∏ i, feat (σ i) (x i)

lemma kernel_gram {n : ℕ} (a b : Fin n → ZMod 5) :
    K a b = ∑ σ : Fin n → Fin 3, F σ a * F σ b := by
  unfold K F
  simp_rw [← gram]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]

lemma F_zero {n : ℕ} (x : Fin n → ZMod 5) : F (fun _ => (0 : Fin 3)) x = s0 ^ n := by
  simp [F, feat]

/-- Weighted quadratic form of `K` as a sum of squares. -/
lemma quad_form {n : ℕ} (A : Finset (Fin n → ZMod 5)) (p : (Fin n → ZMod 5) → ℝ) :
    ∑ a ∈ A, ∑ b ∈ A, p a * p b * K a b =
      ∑ σ : Fin n → Fin 3, (∑ a ∈ A, p a * F σ a) ^ 2 := by
  calc ∑ a ∈ A, ∑ b ∈ A, p a * p b * K a b
      = ∑ a ∈ A, ∑ b ∈ A, ∑ σ : Fin n → Fin 3, (p a * F σ a) * (p b * F σ b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [kernel_gram, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
    _ = ∑ a ∈ A, ∑ σ : Fin n → Fin 3, ∑ b ∈ A, (p a * F σ a) * (p b * F σ b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ σ : Fin n → Fin 3, ∑ a ∈ A, ∑ b ∈ A, (p a * F σ a) * (p b * F σ b) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun σ _ => by rw [sq, Finset.sum_mul_sum]

lemma c_pow_mul {n : ℕ} : (√5 / 5) ^ n * √5 ^ n = 1 := by
  rw [← mul_pow, show √5 / 5 * √5 = 1 by rw [div_mul_eq_mul_div, ← sq, sqrt5_sq]; norm_num,
    one_pow]

/-- The split of the quadratic form into the handle term and a nonnegative remainder. -/
lemma quad_form_split {n : ℕ} (A : Finset (Fin n → ZMod 5)) (p : (Fin n → ZMod 5) → ℝ) :
    ∑ a ∈ A, ∑ b ∈ A, p a * p b * K a b =
      (∑ a ∈ A, p a) ^ 2 * (√5 / 5) ^ n +
        ∑ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)), (∑ a ∈ A, p a * F σ a) ^ 2 := by
  rw [quad_form, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (0 : Fin 3)))]
  congr 1
  simp_rw [F_zero, ← Finset.sum_mul, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, s0_sq]

/-! ### Kernel facts -/

section Kernel

variable {n : ℕ}

lemma K_self (a : Fin n → ZMod 5) : K a a = 1 := by simp [K, M_zero]

lemma K_nonneg (a b : Fin n → ZMod 5) : 0 ≤ K a b :=
  Finset.prod_nonneg fun _ _ => M_nonneg _

lemma K_le_one (a b : Fin n → ZMod 5) : K a b ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => M_nonneg _) (fun _ _ => M_le_one _)

lemma K_comm (a b : Fin n → ZMod 5) : K a b = K b a := by
  unfold K; refine Finset.prod_congr rfl fun i _ => ?_; rw [← M_neg, neg_sub]

lemma K_le_μ {a b : Fin n → ZMod 5} (h : a ≠ b) : K a b ≤ μ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold K
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 := M_le_μ (sub_ne_zero.mpr hi)
  have h2 : ∏ j ∈ Finset.univ.erase i, M (a j - b j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => M_nonneg _) (fun j _ => M_le_one _)
  have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase i, M (a j - b j) :=
    Finset.prod_nonneg fun j _ => M_nonneg _
  nlinarith [M_nonneg (a i - b i), μ_pos]

lemma C5_compat_iff (s t : ZMod 5) :
    (s = t ∨ (cycleGraph 5).Adj s t) ↔ (s - t = 0 ∨ s - t = 1 ∨ s - t = -1) := by
  simp only [cycleGraph]
  revert s t; decide

/-- `a` and `y` are compatible (`a ∈ N[y]`): equal or adjacent in the strong power. -/
def Compat (y a : Fin n → ZMod 5) : Prop := a = y ∨ (G n).Adj a y

noncomputable instance (y a : Fin n → ZMod 5) : Decidable (Compat y a) := Classical.dec _

lemma compat_iff (y a : Fin n → ZMod 5) :
    Compat y a ↔ ∀ i, (a i - y i = 0 ∨ a i - y i = 1 ∨ a i - y i = -1) := by
  simp_rw [← C5_compat_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact fun i => Or.inl rfl
    · exact h
  · intro h
    by_cases hay : a = y
    · exact Or.inl hay
    · exact Or.inr ⟨hay, h⟩

lemma K_pos_iff (y a : Fin n → ZMod 5) : 0 < K a y ↔ Compat y a := by
  rw [compat_iff]
  simp_rw [← M_pos_iff]
  constructor
  · intro h i
    by_contra hi
    have : M (a i - y i) = 0 := le_antisymm (not_lt.mp hi) (M_nonneg _)
    have : K a y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) this
    linarith
  · intro h
    exact Finset.prod_pos fun i _ => h i

lemma K_eq_zero_of_not_compat {y a : Fin n → ZMod 5} (h : ¬ Compat y a) : K a y = 0 :=
  le_antisymm (not_lt.mp (mt (K_pos_iff y a).mp h)) (K_nonneg _ _)

/-- On compatible pairs the kernel is `φ^{-d} = μ^d`. -/
lemma K_eq_pow {y a : Fin n → ZMod 5} (h : Compat y a) : K a y = μ ^ hammingDist a y := by
  rw [compat_iff] at h
  unfold K hammingDist
  rw [← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h i with h0 | h1 | h1
  · rw [sub_eq_zero] at h0; simp [h0, M_zero]
  · have : a i ≠ y i := fun he => by rw [he, sub_self] at h1; exact absurd h1 (by decide)
    simp (config := {decide := true}) [this, M, h1]
  · have : a i ≠ y i := fun he => by rw [he, sub_self] at h1; exact absurd h1 (by decide)
    simp (config := {decide := true}) [this, M, h1]

lemma K_row_sum (a : Fin n → ZMod 5) : ∑ y, K a y = √5 ^ n := by
  unfold K
  rw [← Fintype.prod_sum (fun i t => M (a i - t))]
  simp [M_sum]

lemma isIndep_iff_K (A : Finset (Fin n → ZMod 5)) :
    IsIndepSet (G n) A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → K a b = 0 := by
  constructor
  · intro h a ha b hb hab
    apply K_eq_zero_of_not_compat
    rintro (rfl | hadj)
    · exact hab rfl
    · exact h a ha b hb hadj
  · intro h a ha b hb hadj
    have := (K_pos_iff b a).mpr (Or.inr hadj)
    rw [h a ha b hb hadj.ne] at this
    exact lt_irrefl _ this

end Kernel

/-! ### Lovász bound and the rigidity identity (Claim 2) -/

section Rigidity

variable {n : ℕ}

lemma indep_sum_K {A : Finset (Fin n → ZMod 5)} (hA : IsIndepSet (G n) A) (a : Fin n → ZMod 5)
    (ha : a ∈ A) : ∑ b ∈ A, K a b = 1 := by
  rw [← Finset.add_sum_erase _ _ ha, K_self]
  have : ∑ b ∈ A.erase a, K a b = 0 :=
    Finset.sum_eq_zero fun b hb =>
      (isIndep_iff_K A).mp hA a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
  rw [this, add_zero]

lemma indep_quad {A : Finset (Fin n → ZMod 5)} (hA : IsIndepSet (G n) A) :
    ∑ a ∈ A, ∑ b ∈ A, (1 : ℝ) * 1 * K a b = A.card := by
  simp only [one_mul]
  rw [Finset.sum_congr rfl fun a ha => indep_sum_K hA a ha]
  simp

/-- Lovász's bound `|A| ≤ 5^{n/2}` for independent sets of `C₅^{⊠n}` (via the umbrella). -/
theorem card_le_of_isIndep {A : Finset (Fin n → ZMod 5)} (hA : IsIndepSet (G n) A) :
    (A.card : ℝ) ≤ √5 ^ n := by
  have h := quad_form_split A (fun _ => 1)
  rw [indep_quad hA] at h
  have hrest : 0 ≤ ∑ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)),
      (∑ a ∈ A, (1 : ℝ) * F σ a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h hrest
  have hc := c_pow_mul (n := n)
  have hpos : 0 < √5 ^ n := pow_pos sqrt5_pos n
  have hcpos : 0 < (√5 / 5) ^ n := pow_pos (by positivity) n
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have : (A.card : ℝ) * ((A.card : ℝ) * (√5 / 5) ^ n) ≤ A.card * 1 := by nlinarith
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hpos.le
  · have h1 : (A.card : ℝ) * (√5 / 5) ^ n ≤ 1 := le_of_mul_le_mul_left this h0
    nlinarith

/-- A maximum independent set: independent with `|A| = 5^{n/2}`. -/
def IsMaxIndep (A : Finset (Fin n → ZMod 5)) : Prop :=
  IsIndepSet (G n) A ∧ (A.card : ℝ) = √5 ^ n

/-- **Claim 2 (rigidity identity), kernel form.** For a maximum independent set `A`,
`∑_{a ∈ A} K(a, y) = 1` for every word `y`. -/
theorem sum_K_eq_one {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A) (y : Fin n → ZMod 5) :
    ∑ a ∈ A, K a y = 1 := by
  obtain ⟨hind, hcard⟩ := hA
  have h := quad_form_split A (fun _ => 1)
  rw [indep_quad hind] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hc := c_pow_mul (n := n)
  have hmain : (A.card : ℝ) ^ 2 * (√5 / 5) ^ n = A.card := by
    rw [hcard]; linear_combination (√5 ^ n) * hc
  have hzero : ∑ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)), (∑ a ∈ A, F σ a) ^ 2 = 0 := by
    linarith
  have hS : ∀ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)), ∑ a ∈ A, F σ a = 0 := by
    intro σ hσ
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero σ hσ)
  simp_rw [kernel_gram]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (0 : Fin 3)))]
  have hrest : ∑ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)), ∑ a ∈ A, F σ a * F σ y = 0 :=
    Finset.sum_eq_zero fun σ hσ => by rw [← Finset.sum_mul, hS σ hσ, zero_mul]
  rw [hrest, add_zero]
  simp_rw [F_zero]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_pow,
    show s0 * s0 = √5 / 5 by rw [← sq, s0_sq], mul_comm]
  exact hc

/-- **Claim 2 (rigidity identity), paper form.** For a maximum independent set `A` of
`C₅^{⊠n}` and every `y`, `∑_{a ∈ A ∩ N[y]} φ^{-d(a,y)} = 1`, where `μ = φ⁻¹`. -/
theorem rigidity_identity {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A)
    (y : Fin n → ZMod 5) :
    ∑ a ∈ A.filter (Compat y), μ ^ hammingDist a y = 1 := by
  rw [← sum_K_eq_one hA y, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact (K_eq_pow h).symm
  · exact (K_eq_zero_of_not_compat h).symm

/-- **Converse of Claim 2.** If `∑_{a ∈ A} K(a,y) = 1` for every `y`, then `A` is a maximum
independent set. -/
theorem isMaxIndep_of_sum_K {A : Finset (Fin n → ZMod 5)}
    (h : ∀ y, ∑ a ∈ A, K a y = 1) : IsMaxIndep A := by
  constructor
  · rw [isIndep_iff_K]
    intro a ha b hb hab
    have h1 := h b
    rw [← Finset.add_sum_erase _ _ hb, K_self] at h1
    have h2 : ∑ x ∈ A.erase b, K x b = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => K_nonneg _ _).mp h2 a
      (Finset.mem_erase.mpr ⟨hab, ha⟩)
  · have h1 : ∑ y, ∑ a ∈ A, K a y = (5 : ℝ) ^ n := by
      simp [h, Finset.card_univ, ZMod.card]
    rw [Finset.sum_comm] at h1
    simp_rw [K_row_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h5 : (5 : ℝ) ^ n = √5 ^ n * √5 ^ n := by rw [← mul_pow, ← sq, sqrt5_sq]
    have hpos : 0 < √5 ^ n := pow_pos sqrt5_pos n
    rw [h5] at h1
    exact mul_right_cancel₀ hpos.ne' h1

/-- **Theorem A (kernel form).** `A` is a maximum independent set of `C₅^{⊠n}` iff
`∑_{a ∈ A ∩ N[y]} φ^{-d(a,y)} = 1` for every `y`. -/
theorem isMaxIndep_iff_identity (A : Finset (Fin n → ZMod 5)) :
    IsMaxIndep A ↔ ∀ y, ∑ a ∈ A.filter (Compat y), μ ^ hammingDist a y = 1 := by
  refine ⟨fun hA y => rigidity_identity hA y, fun h => isMaxIndep_of_sum_K fun y => ?_⟩
  rw [← h y, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hc
  · exact K_eq_pow hc
  · exact K_eq_zero_of_not_compat hc

/-- Maximum independent sets of size `5^{n/2}` exist only for even `n`. -/
theorem even_of_isMaxIndep {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A) : Even n := by
  have h : ((A.card ^ 2 : ℕ) : ℝ) = ((5 ^ n : ℕ) : ℝ) := by
    push_cast; rw [hA.2, ← pow_mul, mul_comm, pow_mul, sqrt5_sq]
  have h' : A.card ^ 2 = 5 ^ n := by exact_mod_cast h
  have hf := congrArg (fun m => Nat.factorization m 5) h'
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
  rw [Nat.Prime.factorization_self (by norm_num : Nat.Prime 5)] at hf
  exact ⟨A.card.factorization 5, by omega⟩

/-! ### Claim 2(a): ambiguity -/

/-- Number of codewords compatible with the output `y`. -/
noncomputable def NA (A : Finset (Fin n → ZMod 5)) (y : Fin n → ZMod 5) : ℕ :=
  (A.filter (Compat y)).card

/-- **Claim 2(a) (ambiguity lemma).** For a maximum independent set `A`, every word `y ∉ A` is
compatible with at least two codewords. -/
theorem two_le_NA {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A) {y : Fin n → ZMod 5}
    (hy : y ∉ A) : 2 ≤ NA A y := by
  have h := sum_K_eq_one hA y
  rw [← Finset.sum_filter_add_sum_filter_not A (Compat y)] at h
  have h0 : ∑ a ∈ A.filter (fun a => ¬ Compat y a), K a y = 0 :=
    Finset.sum_eq_zero fun a ha => K_eq_zero_of_not_compat (Finset.mem_filter.mp ha).2
  rw [h0, add_zero] at h
  by_contra hlt
  push Not at hlt
  have hle : ∑ a ∈ A.filter (Compat y), K a y ≤ (NA A y : ℝ) * μ := by
    rw [NA, ← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro a ha
    exact K_le_μ (fun hay => hy (hay ▸ (Finset.mem_filter.mp ha).1))
  have : (NA A y : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
  nlinarith [μ_lt_one, μ_pos]

end Rigidity

/-! ### Claim 1: the Fourier characterization -/

section Fourier

open Complex

variable {n : ℕ}

/-- The standard character `t ↦ ω^t`, `ω = e^{2πi/5}`. -/
noncomputable abbrev ψ : AddChar (ZMod 5) ℂ := ZMod.stdAddChar

/-- The pairing `k · x = ∑ᵢ kᵢ xᵢ` on `(ℤ/5)^n`. -/
def dot (k x : Fin n → ZMod 5) : ZMod 5 := ∑ i, k i * x i

/-- Fourier coefficient `\hat{1_A}(k) = ∑_{a ∈ A} ω^{k·a}`. -/
noncomputable def fhat (A : Finset (Fin n → ZMod 5)) (k : Fin n → ZMod 5) : ℂ :=
  ∑ a ∈ A, ψ (dot k a)

lemma fhat_eq_exp (A : Finset (Fin n → ZMod 5)) (k : Fin n → ZMod 5) :
    fhat A k = ∑ a ∈ A, Complex.exp (2 * π * I * ((dot k a).val : ℂ) / 5) := by
  unfold fhat
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  norm_num

lemma ψ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 5) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

lemma dot_comm (k x : Fin n → ZMod 5) : dot k x = dot x k := by
  unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_zero_left (x : Fin n → ZMod 5) : dot 0 x = 0 := by simp [dot]

/-- Orthogonality of characters on `(ℤ/5)^n`. -/
lemma char_sum (z : Fin n → ZMod 5) :
    ∑ k : Fin n → ZMod 5, ψ (dot k z) = if z = 0 then (5 : ℂ) ^ n else 0 := by
  have hprim := ZMod.isPrimitive_stdAddChar 5
  simp_rw [dot, ψ_sum]
  rw [← Fintype.prod_sum (fun i t => ψ (t * z i))]
  simp_rw [AddChar.sum_mulShift _ hprim, ZMod.card]
  split_ifs with hz
  · simp [hz]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    simp only [Pi.zero_apply] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The eigenvalue of the umbrella circulant at frequency `c`. -/
noncomputable def lamC (c : ZMod 5) : ℂ := 1 + (μ : ℂ) * (ψ c + ψ (-c))

lemma shift_sum (b c : ZMod 5) :
    ∑ t : ZMod 5, (M (b - t) : ℂ) * ψ (c * t) = ψ (c * b) * lamC c := by
  have h : ∑ t : ZMod 5, (M (b - t) : ℂ) * ψ (c * t) =
      ∑ u : ZMod 5, (M u : ℂ) * ψ (c * (b - u)) :=
    (Fintype.sum_equiv (Equiv.subLeft b) _ _ (fun u => by simp [Equiv.subLeft])).symm
  have h4 : c * (b - 4) = c * b + c := by
    have key : ∀ b c : ZMod 5, c * (b - 4) = c * b + c := by decide
    exact key b c
  rw [h]
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have h1 : c * (b - 1) = c * b + -c := by ring
  rw [hu]
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, not_false_eq_true, M]
  rw [h4, h1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, lamC]
  simp (config := {decide := true})
  ring

lemma ψ_add_neg (c : ZMod 5) : ψ c + ψ (-c) = ((2 * Real.cos (θ c) : ℝ) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]
  simp only [θ]
  push_cast
  ring_nf

lemma lamC_eq (c : ZMod 5) : lamC c = ((1 + 2 * μ * Real.cos (θ c) : ℝ) : ℂ) := by
  rw [lamC, ψ_add_neg]; push_cast; ring

lemma lamC_zero : lamC 0 = (√5 : ℂ) := by
  rw [lamC_eq, cos_theta]; simp [μ]; ring

lemma lamC_ne_zero {c : ZMod 5} (hc : c = 0 ∨ c = 1 ∨ c = -1) : lamC c ≠ 0 := by
  rw [lamC_eq, Complex.ofReal_ne_zero, cos_theta]
  have h5 := sqrt5_sq
  have hμ := μ_pos
  rcases hc with rfl | rfl | h
  · simp; unfold μ; linarith [sqrt5_pos]
  · have hp : 0 < μ * (√5 - 1) := mul_pos hμ (by linarith [two_lt_sqrt5])
    simp (config := {decide := true}); intro h; nlinarith
  · have : c = 4 := by rw [h]; decide
    subst this
    have hp : 0 < μ * (√5 - 1) := mul_pos hμ (by linarith [two_lt_sqrt5])
    simp (config := {decide := true}); intro h; nlinarith

lemma lamC_eq_zero {c : ZMod 5} (hc : ¬ (c = 0 ∨ c = 1 ∨ c = -1)) : lamC c = 0 := by
  rw [lamC_eq, Complex.ofReal_eq_zero, cos_theta]
  have h5 := sqrt5_sq
  rcases zmod5_cases c with rfl | rfl | rfl | rfl | rfl
  · exact absurd (Or.inl rfl) hc
  · exact absurd (Or.inr (Or.inl rfl)) hc
  · simp (config := {decide := true}); unfold μ; nlinarith
  · simp (config := {decide := true}); unfold μ; nlinarith
  · exact absurd (Or.inr (Or.inr (by decide))) hc

/-- Fourier transform of `y ↦ K(a,y)`. -/
lemma K_transform (a k : Fin n → ZMod 5) :
    ∑ y, (K a y : ℂ) * ψ (dot k y) = ψ (dot k a) * ∏ i, lamC (k i) := by
  unfold K dot
  simp_rw [Complex.ofReal_prod, ψ_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => (M (a i - t) : ℂ) * ψ (k i * t))]
  simp_rw [shift_sum]

/-- Fourier transform of `s_A(y) = ∑_{a ∈ A} K(a,y)`: `\hat s(k) = λ(k) \hat{1_A}(k)`. -/
lemma s_transform (A : Finset (Fin n → ZMod 5)) (k : Fin n → ZMod 5) :
    ∑ y, ((∑ a ∈ A, K a y : ℝ) : ℂ) * ψ (dot k y) = fhat A k * ∏ i, lamC (k i) := by
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [K_transform, fhat, Finset.sum_mul]

/-- `k ∈ {-1,0,1}^n`. -/
def IsLow (k : Fin n → ZMod 5) : Prop := ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1

/-- **Theorem A / Claim 1 (Fourier characterization).** A set `A ⊆ (ℤ/5)^n` is an independent
set of `C₅^{⊠n}` of size `5^{n/2}` iff `|A| = 5^{n/2}` and the Fourier coefficients
`∑_{a ∈ A} ω^{k·a}` vanish at every nonzero `k ∈ {-1,0,1}^n`. -/
theorem isMaxIndep_iff_fourier (A : Finset (Fin n → ZMod 5)) :
    IsMaxIndep A ↔
      (A.card : ℝ) = √5 ^ n ∧ ∀ k : Fin n → ZMod 5, k ≠ 0 → IsLow k → fhat A k = 0 := by
  constructor
  · intro hA
    refine ⟨hA.2, fun k hk hlow => ?_⟩
    have h := s_transform A k
    simp_rw [sum_K_eq_one hA, Complex.ofReal_one, one_mul] at h
    simp_rw [dot_comm k] at h
    rw [char_sum, ite_eq_right_iff.mpr (fun h => absurd h hk)] at h
    have hl : ∏ i, lamC (k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => lamC_ne_zero (hlow i)
    exact (mul_eq_zero.mp h.symm).resolve_right hl
  · rintro ⟨hcard, hf⟩
    apply isMaxIndep_of_sum_K
    -- g = s - 1 has vanishing Fourier transform
    set g : (Fin n → ZMod 5) → ℂ := fun y => ((∑ a ∈ A, K a y : ℝ) : ℂ) - 1 with hg
    have hT : ∀ k, ∑ y, g y * ψ (dot k y) = 0 := by
      intro k
      simp_rw [hg, sub_mul, one_mul, Finset.sum_sub_distrib, s_transform]
      simp_rw [dot_comm k]
      rw [char_sum]
      split_ifs with hk
      · subst hk
        have h0 : fhat A 0 = A.card := by simp [fhat, dot_zero_left]
        rw [h0]
        simp_rw [Pi.zero_apply, lamC_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have : ((A.card : ℝ) : ℂ) = ((√5 ^ n : ℝ) : ℂ) := by rw [hcard]
        push_cast at this
        rw [this, ← mul_pow]
        have h5 : (√5 : ℂ) * √5 = 5 := by
          rw [← Complex.ofReal_mul, ← sq, sqrt5_sq]; norm_num
        rw [h5, sub_self]
      · rw [sub_zero]
        by_cases hlow : IsLow k
        · rw [hf k hk hlow, zero_mul]
        · unfold IsLow at hlow
          push Not at hlow
          obtain ⟨i, hi⟩ := hlow
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (lamC_eq_zero (by tauto)), mul_zero]
    -- Fourier inversion
    intro x
    have hinv : ∑ k : Fin n → ZMod 5, ψ (dot k (-x)) * ∑ y, g y * ψ (dot k y) =
        (5 : ℂ) ^ n * g x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ y, ∑ k : Fin n → ZMod 5, ψ (dot k (-x)) * (g y * ψ (dot k y)) =
          g y * if y - x = 0 then (5 : ℂ) ^ n else 0 := by
        intro y
        rw [← char_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, ← AddChar.map_add_eq_mul]
        congr 2
        simp only [dot, Pi.neg_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this, mul_ite, mul_zero, sub_eq_zero]
      rw [Finset.sum_ite_eq' Finset.univ x]; simp [mul_comm]
    simp_rw [hT, mul_zero, Finset.sum_const_zero] at hinv
    have hgx : g x = 0 :=
      (mul_eq_zero.mp hinv.symm).resolve_left (pow_ne_zero _ (by norm_num))
    simp only [hg, sub_eq_zero] at hgx
    exact_mod_cast hgx

end Fourier


/-! ### Claims 3–5: Forney values of codes for the noisy pentagon -/

section Forney

variable {n : ℕ}

/-- The noisy pentagon `W_{ε,5}`: `W(x|x) = 1-ε`, `W(x±1|x) = ε/2`, as a function of `y - x`. -/
noncomputable def chan (ε : ℝ) (d : ZMod 5) : ℝ :=
  if d = 0 then 1 - ε else if d = 1 ∨ d = -1 then ε / 2 else 0

/-- The memoryless extension `W^n(y|x)`. -/
noncomputable def Wn (ε : ℝ) (x y : Fin n → ZMod 5) : ℝ := ∏ i, chan ε (y i - x i)

/-- Forney's lower bound at the uniform law on `A`:
`F_n(A,ε) = log|A| - E log N_A(Y)` (logs base 2), with `X` uniform on `A` and `Y ~ W^n(·|X)`. -/
noncomputable def forney (ε : ℝ) (A : Finset (Fin n → ZMod 5)) : ℝ :=
  Real.logb 2 A.card - (∑ x ∈ A, ∑ y, Wn ε x y * Real.logb 2 (NA A y)) / A.card

lemma chan_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (d : ZMod 5) : 0 ≤ chan ε d := by
  unfold chan; split_ifs <;> linarith

lemma chan_sum (ε : ℝ) (c : ZMod 5) : ∑ t : ZMod 5, chan ε (t - c) = 1 := by
  have h : ∑ t : ZMod 5, chan ε (t - c) = ∑ t : ZMod 5, chan ε t :=
    Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)
  rw [h]
  have : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [this]
  simp (config := {decide := true}) [chan]

lemma Wn_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x y : Fin n → ZMod 5) : 0 ≤ Wn ε x y :=
  Finset.prod_nonneg fun _ _ => chan_nonneg h0 h1 _

lemma Wn_sum (ε : ℝ) (x : Fin n → ZMod 5) : ∑ y, Wn ε x y = 1 := by
  unfold Wn
  rw [← Fintype.prod_sum (fun i t => chan ε (t - x i))]
  simp [chan_sum]

lemma Wn_self (ε : ℝ) (x : Fin n → ZMod 5) : Wn ε x x = (1 - ε) ^ n := by
  simp [Wn, chan]

lemma compat_symm (y a : Fin n → ZMod 5) : Compat y a ↔ Compat a y := by
  unfold Compat
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

lemma compat_of_Wn_ne_zero {ε : ℝ} {x y : Fin n → ZMod 5} (h : Wn ε x y ≠ 0) : Compat y x := by
  rw [compat_iff]
  intro i
  have hi : chan ε (y i - x i) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  unfold chan at hi
  have key : ∀ d : ZMod 5, (d = 0 ∨ d = 1 ∨ d = -1) → (-d = 0 ∨ -d = 1 ∨ -d = -1) := by decide
  rw [show x i - y i = -(y i - x i) by ring]
  apply key
  by_contra hd
  push Not at hd
  have hd2 : ¬ (y i - x i = 1 ∨ y i - x i = -1) := by tauto
  exact hi (by simp only [hd.1, hd2, ↓reduceIte])

lemma NA_pos {A : Finset (Fin n → ZMod 5)} {x : Fin n → ZMod 5} (hx : x ∈ A) {y}
    (h : Compat y x) : 1 ≤ NA A y :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩

lemma logb_sqrt5_pow : Real.logb 2 (√5 ^ n) = n / 2 * Real.logb 2 5 := by
  rw [Real.logb_pow]
  have : Real.logb 2 (√5 ^ 2) = Real.logb 2 5 := by rw [sqrt5_sq]
  rw [Real.logb_pow] at this
  push_cast at this
  rw [← this]; ring

/-- **Claim 3 (Forney ceiling for maximum codes).** For a maximum independent set `A` of
`C₅^{⊠n}` and `0 ≤ ε ≤ 1`, `F_n(A,ε) ≤ (n/2) log 5 - (1 - (1-ε)^n)`. -/
theorem forney_le_of_isMaxIndep {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    forney ε A ≤ n / 2 * Real.logb 2 5 - (1 - (1 - ε) ^ n) := by
  have hcpos : (0 : ℝ) < A.card := by rw [hA.2]; exact pow_pos sqrt5_pos n
  have hrow : ∀ x ∈ A, 1 - (1 - ε) ^ n ≤ ∑ y, Wn ε x y * Real.logb 2 (NA A y) := by
    intro x hx
    have hpt : ∀ y, Wn ε x y * (if y = x then 0 else 1) ≤ Wn ε x y * Real.logb 2 (NA A y) := by
      intro y
      by_cases hW : Wn ε x y = 0
      · simp [hW]
      have hc := compat_of_Wn_ne_zero hW
      split_ifs with hyx
      · rw [mul_zero]
        exact mul_nonneg (Wn_nonneg h0 h1 x y)
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast NA_pos hx hc))
      · have hyA : y ∉ A := by
          intro hyA
          rcases hc with h | h
          · exact hyx h.symm
          · exact hA.1 x hx y hyA h
        have h2 : (2 : ℝ) ≤ NA A y := by exact_mod_cast two_le_NA hA hyA
        rw [mul_one]
        refine le_mul_of_one_le_right (Wn_nonneg h0 h1 x y) ?_
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
        simpa using h2
    calc 1 - (1 - ε) ^ n = ∑ y, Wn ε x y * (if y = x then 0 else 1) := by
          simp_rw [mul_ite, mul_zero, mul_one]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne',
            Finset.sum_erase_eq_sub (Finset.mem_univ x), Wn_sum, Wn_self]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hpt y
  have hsum : (A.card : ℝ) * (1 - (1 - ε) ^ n) ≤
      ∑ x ∈ A, ∑ y, Wn ε x y * Real.logb 2 (NA A y) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hrow
  unfold forney
  rw [hA.2, logb_sqrt5_pow]
  rw [hA.2] at hsum hcpos
  have : 1 - (1 - ε) ^ n ≤ (∑ x ∈ A, ∑ y, Wn ε x y * Real.logb 2 (NA A y)) / √5 ^ n := by
    rw [le_div_iff₀ hcpos]; linarith
  linarith

/-! #### Claim 4: closure at `ε = 0` -/

lemma Wn_zero (x y : Fin n → ZMod 5) : Wn 0 x y = if y = x then 1 else 0 := by
  split_ifs with h
  · subst h; simp [Wn, chan]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [chan, sub_ne_zero.mpr hi])

lemma forney_zero (A : Finset (Fin n → ZMod 5)) :
    forney 0 A = Real.logb 2 A.card - (∑ x ∈ A, Real.logb 2 (NA A x)) / A.card := by
  unfold forney
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Wn_zero]

/-- Weighted Lovász bound: `∑_{a ∈ A} 1/N_A(a) ≤ 5^{n/2}` for every `A`, strictly when `A`
is not independent. -/
lemma sumInv_le (A : Finset (Fin n → ZMod 5)) :
    ∑ a ∈ A, (1 / (NA A a : ℝ)) ≤ √5 ^ n ∧
      (¬ IsIndepSet (G n) A → ∑ a ∈ A, (1 / (NA A a : ℝ)) < √5 ^ n) := by
  set p : (Fin n → ZMod 5) → ℝ := fun a => 1 / (NA A a : ℝ) with hp
  set S := ∑ a ∈ A, p a with hS
  have hNpos : ∀ a ∈ A, (1 : ℝ) ≤ NA A a := fun a ha => by
    exact_mod_cast NA_pos ha (Or.inl rfl)
  have hp_pos : ∀ a ∈ A, 0 < p a := fun a ha => by
    simp only [hp]; exact one_div_pos.mpr (by linarith [hNpos a ha])
  have hpN : ∀ a ∈ A, p a * NA A a = 1 := fun a ha => by
    simp only [hp]; field_simp [show (NA A a : ℝ) ≠ 0 by linarith [hNpos a ha]]
  -- pointwise bound
  have hpt : ∀ a ∈ A, ∀ b ∈ A, p a * p b * K a b ≤
      (if Compat a b then (p a ^ 2 + p b ^ 2) / 2 else 0) := by
    intro a ha b hb
    split_ifs with hc
    · have hK := K_le_one a b
      have := mul_pos (hp_pos a ha) (hp_pos b hb)
      nlinarith [sq_nonneg (p a - p b), K_nonneg a b]
    · rw [K_comm, K_eq_zero_of_not_compat hc, mul_zero]
  have hsplit : ∑ a ∈ A, ∑ b ∈ A, (if Compat a b then (p a ^ 2 + p b ^ 2) / 2 else 0) = S := by
    have e1 : ∀ a ∈ A, ∑ b ∈ A, (if Compat a b then p a ^ 2 else 0) = p a := fun a ha => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← NA, sq, ← mul_assoc,
        mul_comm (NA A a : ℝ) (p a), hpN a ha, one_mul]
    have e2 : ∀ b ∈ A, ∑ a ∈ A, (if Compat a b then p b ^ 2 else 0) = p b := fun b hb => by
      simp_rw [compat_symm _ b]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← NA, sq, ← mul_assoc,
        mul_comm (NA A b : ℝ) (p b), hpN b hb, one_mul]
    have : ∀ a b, (if Compat a b then (p a ^ 2 + p b ^ 2) / 2 else 0) =
        ((if Compat a b then p a ^ 2 else 0) + (if Compat a b then p b ^ 2 else 0)) / 2 := by
      intro a b; split_ifs <;> ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_congr rfl e2]
    ring
  have hQ := quad_form_split A p
  have hrest : 0 ≤ ∑ σ ∈ Finset.univ.erase (fun _ => (0 : Fin 3)),
      (∑ a ∈ A, p a * F σ a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := c_pow_mul (n := n)
  have hcpos : 0 < (√5 / 5) ^ n := pow_pos (by positivity) n
  have h5pos : 0 < √5 ^ n := pow_pos sqrt5_pos n
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a ha => (hp_pos a ha).le
  -- from `S^2 c^n ≤ Q ≤ S` (or `< S`) conclude
  have conclude : ∀ (Q : ℝ), Q = S ^ 2 * (√5 / 5) ^ n + (∑ σ ∈ Finset.univ.erase
      (fun _ => (0 : Fin 3)), (∑ a ∈ A, p a * F σ a) ^ 2) →
      (Q ≤ S → S ≤ √5 ^ n) ∧ (Q < S → S < √5 ^ n) := by
    intro Q hQ'
    constructor
    · intro hle
      rcases hS0.eq_or_lt with h0 | h0
      · rw [← h0]; exact h5pos.le
      · have : S * (√5 / 5) ^ n ≤ 1 := by nlinarith
        nlinarith
    · intro hlt
      have hSpos : 0 < S := by nlinarith
      have : S * (√5 / 5) ^ n < 1 := by nlinarith
      nlinarith
  have hle : ∑ a ∈ A, ∑ b ∈ A, p a * p b * K a b ≤ S := by
    rw [← hsplit]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
  refine ⟨(conclude _ hQ).1 hle, fun hnot => (conclude _ hQ).2 ?_⟩
  -- strictness: an adjacent pair inside `A`
  unfold IsIndepSet at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  rw [← hsplit]
  refine Finset.sum_lt_sum (fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb)
    ⟨a, ha, Finset.sum_lt_sum (fun b hb => hpt a ha b hb) ⟨b, hb, ?_⟩⟩
  have hcab : Compat a b := Or.inr hab.symm
  simp only [hcab, ↓reduceIte]
  have hK := K_le_μ hab.ne
  have hpp := mul_pos (hp_pos a ha) (hp_pos b hb)
  nlinarith [sq_nonneg (p a - p b), μ_lt_one, K_nonneg a b]

/-- **Claim 4 (closure).** `F_n(A,0) ≤ (n/2) log 5` for every nonempty `A`, with strict
inequality unless `A` is a maximum independent set. -/
theorem forney_zero_le (A : Finset (Fin n → ZMod 5)) (hne : A.Nonempty) :
    forney 0 A ≤ Real.logb 2 (∑ a ∈ A, (1 / (NA A a : ℝ))) := by
  rw [forney_zero]
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hNpos : ∀ a ∈ A, (0 : ℝ) < NA A a := fun a ha => by
    exact_mod_cast NA_pos ha (Or.inl rfl)
  set S := ∑ a ∈ A, (1 / (NA A a : ℝ)) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun a ha => one_div_pos.mpr (hNpos a ha)) hne
  -- `∑_a log(|A| / (N_a S)) ≤ ∑_a (|A|/(N_a S) - 1) = 0`
  have key : ∑ a ∈ A, Real.log (A.card / (NA A a * S)) ≤ 0 := by
    calc ∑ a ∈ A, Real.log (A.card / (NA A a * S))
        ≤ ∑ a ∈ A, (A.card / (NA A a * S) - 1) :=
          Finset.sum_le_sum fun a ha => Real.log_le_sub_one_of_pos
            (div_pos hcard (mul_pos (hNpos a ha) hSpos))
      _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ∑ a ∈ A, (A.card : ℝ) / (NA A a * S) = A.card / S * S := by
            rw [hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            field_simp [(hNpos a ha).ne', hSpos.ne']
          rw [this, div_mul_cancel₀ _ hSpos.ne', sub_self]
  have hexp : ∑ a ∈ A, Real.log (A.card / (NA A a * S)) =
      A.card * Real.log A.card - ∑ a ∈ A, Real.log (NA A a) - A.card * Real.log S := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Real.log_div hcard.ne' (mul_pos (hNpos a ha) hSpos).ne',
      Real.log_mul (hNpos a ha).ne' hSpos.ne']
    ring
  have hmain : Real.log A.card - (∑ a ∈ A, Real.log (NA A a)) / A.card ≤ Real.log S := by
    have h2 : Real.log A.card - Real.log S ≤ (∑ a ∈ A, Real.log (NA A a)) / A.card := by
      rw [le_div_iff₀ hcard]; nlinarith [key, hexp]
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.logb 2 A.card - (∑ a ∈ A, Real.logb 2 (NA A a)) / A.card =
      (Real.log A.card - (∑ a ∈ A, Real.log (NA A a)) / A.card) / Real.log 2 := by
    simp only [Real.logb, ← Finset.sum_div]
    ring
  rw [e, Real.logb]
  exact div_le_div_of_nonneg_right hmain hl2.le

theorem forney_zero_lt {A : Finset (Fin n → ZMod 5)} (hne : A.Nonempty ∨ 0 < n)
    (hA : ¬ IsMaxIndep A) : forney 0 A < n / 2 * Real.logb 2 5 := by
  have hl5 : 0 < Real.logb 2 5 := Real.logb_pos (by norm_num) (by norm_num)
  rcases A.eq_empty_or_nonempty with rfl | hne'
  · have hn : 0 < n := by simpa using hne
    simp [forney]
    positivity
  have hS : ∑ a ∈ A, (1 / (NA A a : ℝ)) < √5 ^ n := by
    by_cases hind : IsIndepSet (G n) A
    · have hN1 : ∀ a ∈ A, NA A a = 1 := by
        intro a ha
        rw [NA, Finset.card_eq_one]
        refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩,
          fun b hb => ?_⟩⟩
        obtain ⟨hbA, hc⟩ := Finset.mem_filter.mp hb
        rcases hc with h | h
        · exact h
        · exact absurd h (hind b hbA a ha)
      rw [Finset.sum_congr rfl fun a ha => by rw [hN1 a ha]]
      simp only [Nat.cast_one, div_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact lt_of_le_of_ne (card_le_of_isIndep hind) (fun h => hA ⟨hind, h⟩)
    · exact (sumInv_le A).2 hind
  have hSpos : 0 < ∑ a ∈ A, (1 / (NA A a : ℝ)) :=
    Finset.sum_pos (fun a ha => one_div_pos.mpr (by exact_mod_cast NA_pos ha (Or.inl rfl))) hne'
  calc forney 0 A ≤ Real.logb 2 (∑ a ∈ A, (1 / (NA A a : ℝ))) := forney_zero_le A hne'
    _ < Real.logb 2 (√5 ^ n) := Real.logb_lt_logb (by norm_num) hSpos hS
    _ = _ := logb_sqrt5_pow

/-! #### Claim 5: the fixed-blocklength slope barrier -/

lemma continuous_chan (d : ZMod 5) : Continuous fun ε => chan ε d := by
  unfold chan; split_ifs <;> fun_prop

lemma continuous_forney (A : Finset (Fin n → ZMod 5)) : Continuous fun ε => forney ε A := by
  unfold forney Wn
  refine continuous_const.sub (Continuous.div_const ?_ _)
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact (continuous_finsetProd _ fun i _ => continuous_chan _).mul continuous_const

lemma one_sub_pow_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    (1 - ε) ^ n ≤ 1 - n * ε + (n * (n - 1) / 2) * ε ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hq : 0 ≤ 1 - ε := by linarith
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (1 - ε) ^ m * (1 - ε) ≤ (1 - m * ε + (m * (m - 1) / 2) * ε ^ 2) * (1 - ε) :=
          mul_le_mul_of_nonneg_right ih hq
      _ ≤ _ := by
          push_cast
          have : 0 ≤ (m * (m - 1) / 2) * ε ^ 3 := by
            rcases Nat.eq_zero_or_pos m with rfl | hm1
            · simp
            · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
              positivity
          nlinarith

/-- **Claim 5 (fixed-blocklength slope barrier).** For every blocklength `n ≥ 1`, for all
sufficiently small `ε > 0`, every code `A ⊆ (ℤ/5)^n` (used with the uniform law) satisfies
`F_n(A,ε)/n ≤ ½ log 5 - ε + K_n ε²` with `K_n = (n-1)/2`.  The threshold on `ε` is not
explicit: it comes from the gap `n·½log 5 - F_n(A,0) > 0` of the finitely many non-maximum
codes (Claim 4) and continuity. -/
theorem slope_barrier (hn : 0 < n) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ A : Finset (Fin n → ZMod 5),
      forney ε A / n ≤ Real.logb 2 5 / 2 - ε + ((n - 1) / 2) * ε ^ 2 := by
  rw [Filter.eventually_all]
  intro A
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hA : IsMaxIndep A
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have h := forney_le_of_isMaxIndep hA hε.1.le hε.2
    have hb := one_sub_pow_le hε.1.le hε.2 n
    rw [div_le_iff₀ hnR]
    nlinarith
  · have h0 := forney_zero_lt (Or.inr hn) hA
    have hcont : Continuous fun ε => forney ε A / n + ε :=
      ((continuous_forney A).div_const _).add continuous_id
    have hlt : forney 0 A / n + 0 < Real.logb 2 5 / 2 := by
      rw [add_zero, div_lt_iff₀ hnR]; linarith
    have hev : ∀ᶠ ε in nhds (0 : ℝ), forney ε A / n + ε < Real.logb 2 5 / 2 :=
      (hcont.tendsto 0).eventually (gt_mem_nhds hlt)
    filter_upwards [nhdsWithin_le_nhds hev] with ε hε
    have : 0 ≤ ((n : ℝ) - 1) / 2 * ε ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _); linarith
    linarith

end Forney


/-! ### Claim 6 (first two items): the endpoint `ε* = 1 - 1/√5` -/

section Endpoint

variable {n : ℕ}

/-- The endpoint `ε* = 1 - 1/√5` of the theta converse. -/
noncomputable def εstar : ℝ := 1 - 1 / √5

lemma chan_εstar (d : ZMod 5) : chan εstar d = (1 / √5) * M d := by
  have h5 := sqrt5_sq
  have hne : √5 ≠ 0 := sqrt5_pos.ne'
  unfold chan M εstar μ
  split_ifs <;> field_simp <;> nlinarith

lemma Wn_εstar (a y : Fin n → ZMod 5) : Wn εstar a y = (1 / √5) ^ n * K a y := by
  unfold Wn
  simp_rw [chan_εstar]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, K_comm]
  rfl

/-- At `ε*`, a maximum code induces the exactly uniform output law. -/
theorem output_uniform_εstar {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A)
    (y : Fin n → ZMod 5) : (∑ a ∈ A, Wn εstar a y) / A.card = 1 / 5 ^ n := by
  simp_rw [Wn_εstar]
  rw [← Finset.mul_sum, sum_K_eq_one hA, hA.2, mul_one, div_pow, one_pow, div_div, ← mul_pow,
    ← sq, sqrt5_sq]

/-- At `ε*`, the posterior of a maximum code is `P(a | y) = φ^{-d(a,y)}` on `A ∩ N[y]`. -/
theorem posterior_εstar {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A)
    {a y : Fin n → ZMod 5} (hc : Compat y a) :
    Wn εstar a y / ∑ b ∈ A, Wn εstar b y = μ ^ hammingDist a y := by
  simp_rw [Wn_εstar]
  rw [← Finset.mul_sum, sum_K_eq_one hA, mul_one, mul_div_cancel_left₀ _
    (pow_ne_zero _ (one_div_pos.mpr sqrt5_pos).ne'), K_eq_pow hc]

end Endpoint


run_cmd do
  for result in #[``gram, ``kernel_gram, ``quad_form_split, ``card_le_of_isIndep,
      ``sum_K_eq_one, ``rigidity_identity, ``isMaxIndep_of_sum_K, ``isMaxIndep_iff_identity,
      ``even_of_isMaxIndep, ``two_le_NA, ``fhat_eq_exp, ``char_sum, ``s_transform,
      ``isMaxIndep_iff_fourier, ``μ_eq_inv_goldenRatio, ``forney_le_of_isMaxIndep, ``sumInv_le,
      ``forney_zero_le, ``forney_zero_lt, ``slope_barrier, ``output_uniform_εstar,
      ``posterior_εstar] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PentagonFourierRigidity
