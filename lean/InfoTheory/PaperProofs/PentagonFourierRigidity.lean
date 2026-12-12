import InfoTheory.Core.ZeroError
import Mathlib

/-!
# Rigidity of maximum independent sets of the strong powers of the pentagon

Test chunk.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.PentagonFourierRigidity

open InfoTheory

/-- `μ = 1/φ = (√5 - 1)/2`. -/
noncomputable def μ : ℝ := (√5 - 1) / 2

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

run_cmd do
  for result in #[``gram, ``kernel_gram, ``quad_form_split, ``card_le_of_isIndep,
      ``sum_K_eq_one, ``rigidity_identity, ``isMaxIndep_of_sum_K, ``isMaxIndep_iff_identity,
      ``even_of_isMaxIndep, ``two_le_NA] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PentagonFourierRigidity
