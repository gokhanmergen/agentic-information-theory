import InfoTheory.Core

/-! # The expurgated exponent of a binary-input DMC is single-letter

For a binary-input DMC `W : DMC Bool β` with Bhattacharyya coefficient
`z = ∑_y √(W(y|1) W(y|0))`, this module proves, about the exact Core object
`InfoTheory.expurgatedExponent` used in the frozen statement
`InfoTheory.Problems.DmcZeroRateErrorExponent.Statement`:

* `expurgatedExponent_binary_eq`: Gallager's single-letter expurgated exponent has the closed
  form `E_ex(W, R) = sup_{ρ ≥ 1} (-ρ log₂((1 + z^{1/ρ})/2) - ρ R)` (uniform input optimal);
* `expurgatedExponent_power`: for every block length `n`,
  `E_ex(W^{⊗n}, nR) = n · E_ex(W, R)`, i.e. the `n`-letter (block) expurgated bound coincides
  with the single-letter one.  This is the binary-input instance of Jelinek's (1968) positive
  semidefinite criterion; it justifies using the single-letter `E_ex` in the frozen statement,
  whereas Shannon–Gallager–Berlekamp and Dalai–Polyanskiy phrase the conjecture with the
  multi-letter bound.

The combinatorial core is `hamming_kernel_psd`: for every real weight vector `μ` on `{0,1}^n`
and `0 ≤ t ≤ 1`, `∑_{x,x'} μ(x) μ(x') t^{d_H(x,x')} ≥ ((1+t)/2)^n (∑_x μ(x))²`.  With
`t = z` and `μ` the counting measure of an indexed codebook, this is also the energy bound
`M + 2 ∑_{i<j} z^{d_ij} ≥ M² ((1+z)/2)^n` used in the attempts on this problem.
-/

namespace InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

open scoped BigOperators
open InfoTheory Finset

/-! ### The binary Hamming kernel -/

/-- Single-letter kernel: `1` on agreement, `t` on disagreement. -/
noncomputable def agree (t : ℝ) (b b' : Bool) : ℝ := if b = b' then 1 else t

/-- `n`-letter kernel `t^{d_H(x,x')}`, written as a product. -/
noncomputable def kern (t : ℝ) (n : ℕ) (x x' : Fin n → Bool) : ℝ :=
  ∏ i, agree t (x i) (x' i)

/-- Quadratic form of the kernel. -/
noncomputable def qform {n : ℕ} (t : ℝ) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ u, ∑ u', f u * g u' * kern t n u u'

theorem kern_cons (t : ℝ) (n : ℕ) (b b' : Bool) (u u' : Fin n → Bool) :
    kern t (n + 1) (Fin.cons b u) (Fin.cons b' u') = agree t b b' * kern t n u u' := by
  unfold kern
  rw [Fin.prod_univ_succ]
  simp

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ u : Fin n → Bool, F (Fin.cons true u) + ∑ u : Fin n → Bool, F (Fin.cons false u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem qform_add {n : ℕ} (t : ℝ) (f g : (Fin n → Bool) → ℝ) :
    qform t (f + g) (f + g) = qform t f f + qform t f g + qform t g f + qform t g g := by
  unfold qform
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem qform_sub {n : ℕ} (t : ℝ) (f g : (Fin n → Bool) → ℝ) :
    qform t (f - g) (f - g) = qform t f f - qform t f g - qform t g f + qform t g g := by
  unfold qform
  simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Positive semidefiniteness with the constant eigenvector** (Jelinek; Delsarte):
for every real weight vector `μ` on `{0,1}^n` and `0 ≤ t ≤ 1`,
`∑_{x,x'} μ(x) μ(x') t^{d_H(x,x')} ≥ ((1+t)/2)^n (∑_x μ(x))²`. -/
theorem hamming_kernel_psd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (n : ℕ) (μ : (Fin n → Bool) → ℝ),
      ((1 + t) / 2) ^ n * (∑ x, μ x) ^ 2 ≤ qform t μ μ := by
  intro n
  induction n with
  | zero =>
    intro μ
    unfold qform kern
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [sq, Finset.sum_mul_sum]
  | succ n ih =>
    intro μ
    set f : (Fin n → Bool) → ℝ := fun u => μ (Fin.cons true u) with hf
    set g : (Fin n → Bool) → ℝ := fun u => μ (Fin.cons false u) with hg
    have hsum : ∑ x, μ x = ∑ u, f u + ∑ u, g u := sum_cons μ
    have hq : qform t μ μ = qform t f f + qform t g g + t * (qform t f g + qform t g f) := by
      unfold qform
      rw [sum_cons]
      simp only [sum_cons (fun x' => μ (Fin.cons _ _) * μ x' * kern t (n + 1) _ x'), kern_cons]
      simp only [agree, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
        one_mul, Finset.sum_add_distrib]
      simp only [hf, hg]
      have e1 : ∀ (a b : Fin n → Bool) (c d : ℝ), c * d * (t * kern t n a b) =
          t * (c * d * kern t n a b) := fun _ _ _ _ => by ring
      simp only [e1, ← Finset.mul_sum]
      ring
    have h1 := ih (f + g)
    have h2 := ih (f - g)
    rw [qform_add] at h1
    rw [qform_sub] at h2
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    rw [hq, hsum, pow_succ]
    have hc : 0 ≤ ((1 + t) / 2) ^ n := by positivity
    have h3 : 0 ≤ ((1 + t) / 2) ^ n * (∑ u, f u - ∑ u, g u) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (1 + t) / 2),
      mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (1 - t) / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - t) / 2) h3]

/-- Fibre-count weights of an indexed codebook turn weighted sums into sums over indices. -/
theorem sum_count_mul {n M : ℕ} (c : Fin M → Fin n → Bool) (F : (Fin n → Bool) → ℝ) :
    ∑ x, (∑ i, if c i = x then (1 : ℝ) else 0) * F x = ∑ i, F (c i) := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Codebook energy bound.** For every indexed binary codebook `c : Fin M → {0,1}^n`
(repetitions allowed) and `0 ≤ t ≤ 1`, `∑_{i,j} t^{d_H(c_i, c_j)} ≥ M² ((1+t)/2)^n`;
equivalently `M + 2 ∑_{i<j} t^{d_ij} ≥ M² ((1+t)/2)^n`. -/
theorem codebook_energy {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n M : ℕ}
    (c : Fin M → Fin n → Bool) :
    ((1 + t) / 2) ^ n * (M : ℝ) ^ 2 ≤ ∑ i, ∑ j, kern t n (c i) (c j) := by
  set μ : (Fin n → Bool) → ℝ := fun x => ∑ i, if c i = x then (1 : ℝ) else 0 with hμ
  have hM : ∑ x, μ x = M := by
    have := sum_count_mul c (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [hμ, this]; simp
  have hq : qform t μ μ = ∑ i, ∑ j, kern t n (c i) (c j) := by
    unfold qform
    have h1 : ∀ x, ∑ x', μ x * μ x' * kern t n x x' = μ x * ∑ j, kern t n x (c j) := by
      intro x
      rw [← sum_count_mul c (fun x' => kern t n x x'), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ => by ring
    simp only [h1]
    exact sum_count_mul c (fun x => ∑ j, kern t n x (c j))
  have := hamming_kernel_psd ht0 ht1 n μ
  rw [hM, hq] at this
  exact this

/-- The uniform weight attains the bound: `∑_{x,x'} 4^{-n} t^{d_H(x,x')} = ((1+t)/2)^n`. -/
theorem qform_uniform (t : ℝ) (n : ℕ) :
    qform t (fun _ : Fin n → Bool => ((1 : ℝ) / 2) ^ n) (fun _ => ((1 : ℝ) / 2) ^ n) =
      ((1 + t) / 2) ^ n := by
  unfold qform kern
  have hfac : ∀ u u' : Fin n → Bool, ((1 : ℝ) / 2) ^ n * ((1 : ℝ) / 2) ^ n *
      ∏ i, agree t (u i) (u' i) = ∏ i, ((1 : ℝ) / 4 * agree t (u i) (u' i)) := by
    intro u u'
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow]
    norm_num
  simp only [hfac]
  have hinner : ∀ u : Fin n → Bool, ∑ u' : Fin n → Bool, ∏ i, ((1 : ℝ) / 4 * agree t (u i) (u' i)) =
      ∏ i, ∑ b' : Bool, ((1 : ℝ) / 4 * agree t (u i) b') := by
    intro u
    rw [Fintype.prod_sum]
  simp only [hinner]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => ∑ b' : Bool, ((1 : ℝ) / 4 * agree t b b'))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp [agree]
  ring

/-! ### Bhattacharyya coefficients of `W` and `W^{⊗n}` -/

variable {β : Type*} [Fintype β]

/-- The Bhattacharyya coefficient `z = ∑_y √(W(y|1) W(y|0))` of a binary-input DMC. -/
noncomputable def bhatt (W : DMC Bool β) : ℝ :=
  ∑ y, Real.sqrt (W.trans true y * W.trans false y)

theorem bhatt_nonneg (W : DMC Bool β) : 0 ≤ bhatt W :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem bhatt_le_one (W : DMC Bool β) : bhatt W ≤ 1 := by
  have h : ∀ y, Real.sqrt (W.trans true y * W.trans false y) ≤
      (W.trans true y + W.trans false y) / 2 := by
    intro y
    have h0 := W.nonneg true y
    have h1 := W.nonneg false y
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (W.trans true y - W.trans false y)]
  calc bhatt W ≤ ∑ y, (W.trans true y + W.trans false y) / 2 := Finset.sum_le_sum fun y _ => h y
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num

/-- Pairwise Bhattacharyya sums of a binary-input DMC. -/
theorem pair_bhatt (W : DMC Bool β) (b b' : Bool) :
    ∑ y, Real.sqrt (W.trans b y * W.trans b' y) = agree (bhatt W) b b' := by
  unfold agree bhatt
  have hd : ∀ c : Bool, ∑ y, Real.sqrt (W.trans c y * W.trans c y) = 1 := fun c => by
    simp only [Real.sqrt_mul_self (W.nonneg _ _), W.sum_one]
  cases b <;> cases b'
  · simpa using hd false
  · simp only [Bool.false_eq_true, ite_false, mul_comm]
  · simp
  · simpa using hd true

/-- Pairwise Bhattacharyya sums of `W^{⊗n}` are `z^{d_H(x,x')}`. -/
theorem power_pair_bhatt (W : DMC Bool β) (n : ℕ) (x x' : Fin n → Bool) :
    ∑ y, Real.sqrt ((W.power n).trans x y * (W.power n).trans x' y) = kern (bhatt W) n x x' := by
  unfold DMC.power kern
  dsimp only
  have h : ∀ y : Fin n → β, Real.sqrt ((∏ i, W.trans (x i) (y i)) * ∏ i, W.trans (x' i) (y i)) =
      ∏ i, Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i)) := by
    intro y
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod]
    intro i _
    exact mul_nonneg (W.nonneg _ _) (W.nonneg _ _)
  simp only [h]
  rw [← Fintype.prod_sum (fun i (c : β) => Real.sqrt (W.trans (x i) c * W.trans (x' i) c))]
  exact Finset.prod_congr rfl fun i _ => pair_bhatt W (x i) (x' i)

theorem prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a) (Finset.prod_nonneg fun i _ => hf i), ih]

theorem agree_rpow {z : ℝ} (_hz : 0 ≤ z) (r : ℝ) (b b' : Bool) :
    agree z b b' ^ r = agree (z ^ r) b b' := by
  unfold agree; split_ifs <;> simp

theorem kern_rpow {z : ℝ} (hz : 0 ≤ z) (r : ℝ) (n : ℕ) (x x' : Fin n → Bool) :
    kern z n x x' ^ r = kern (z ^ r) n x x' := by
  unfold kern
  rw [prod_rpow' _ _ (fun i => by unfold agree; split_ifs <;> linarith)]
  exact Finset.prod_congr rfl fun i _ => agree_rpow hz r _ _

/-! ### The expurgation objectives -/

/-- The `n`-letter expurgation objective of `W^{⊗n}` at input law `P` is
`∑ P(x) P(x') (z^{1/ρ})^{d_H(x,x')}`, which is at least `((1 + z^{1/ρ})/2)^n`. -/
theorem power_objective_ge (W : DMC Bool β) (n : ℕ) (P : ProbDist (Fin n → Bool)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((1 + bhatt W ^ (1 / ρ)) / 2) ^ n ≤
      ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, P.pmf x₁ * P.pmf x₂ *
        (∑ y, Real.sqrt ((W.power n).trans x₁ y * (W.power n).trans x₂ y)) ^ (1 / ρ) := by
  have hz := bhatt_nonneg W
  have ht0 : 0 ≤ bhatt W ^ (1 / ρ) := Real.rpow_nonneg hz _
  have ht1 : bhatt W ^ (1 / ρ) ≤ 1 := Real.rpow_le_one hz (bhatt_le_one W) (by positivity)
  have key := hamming_kernel_psd ht0 ht1 n P.pmf
  rw [P.sum_one, one_pow, mul_one] at key
  unfold qform at key
  simp only [power_pair_bhatt, kern_rpow hz]
  exact key

theorem power_objective_uniform (W : DMC Bool β) (n : ℕ) (ρ : ℝ) :
    ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
      (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x₁ *
      (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x₂ *
        (∑ y, Real.sqrt ((W.power n).trans x₁ y * (W.power n).trans x₂ y)) ^ (1 / ρ) =
      ((1 + bhatt W ^ (1 / ρ)) / 2) ^ n := by
  have hz := bhatt_nonneg W
  simp only [power_pair_bhatt, kern_rpow hz]
  have hu : (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf = fun _ => ((1 : ℝ) / 2) ^ n := by
    funext x
    show (1 : ℝ) / (Fintype.card (Fin n → Bool) : ℝ) = _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [div_pow, one_pow]
  rw [hu]
  exact qform_uniform _ n

/-- Single-letter objective: `q² + (1-q)² + 2q(1-q) t ≥ (1+t)/2`, with equality at `q = 1/2`. -/
theorem objective_ge (W : DMC Bool β) (P : ProbDist Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (1 + bhatt W ^ (1 / ρ)) / 2 ≤
      ∑ x₁ : Bool, ∑ x₂ : Bool, P.pmf x₁ * P.pmf x₂ *
        (∑ y, Real.sqrt (W.trans x₁ y * W.trans x₂ y)) ^ (1 / ρ) := by
  have hz := bhatt_nonneg W
  have ht1 : bhatt W ^ (1 / ρ) ≤ 1 := Real.rpow_le_one hz (bhatt_le_one W) (by positivity)
  simp only [pair_bhatt, agree, Fintype.sum_bool, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Real.one_rpow]
  have hs : P.pmf true + P.pmf false = 1 := by
    have := P.sum_one; rw [Fintype.sum_bool] at this; exact this
  have hq : P.pmf false = 1 - P.pmf true := by linarith
  rw [hq]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - bhatt W ^ (1 / ρ))
    (sq_nonneg (2 * P.pmf true - 1))]

theorem objective_uniform (W : DMC Bool β) (ρ : ℝ) :
    ∑ x₁ : Bool, ∑ x₂ : Bool, (ProbDist.uniform : ProbDist Bool).pmf x₁ *
      (ProbDist.uniform : ProbDist Bool).pmf x₂ *
        (∑ y, Real.sqrt (W.trans x₁ y * W.trans x₂ y)) ^ (1 / ρ) =
      (1 + bhatt W ^ (1 / ρ)) / 2 := by
  have hu : ∀ b, (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := fun b => by
    show (1 : ℝ) / (Fintype.card Bool : ℝ) = 1 / 2
    simp
  simp only [pair_bhatt, agree, Fintype.sum_bool, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Real.one_rpow, hu]
  ring

/-! ### Supremum bookkeeping -/

/-- If `A ⊆ S` is nonempty and dominates `S`, then `sSup S = sSup A` (in `ℝ`, including the
unbounded case where both are `0`). -/
theorem sSup_eq_of_dominated {A S : Set ℝ} (hA : A.Nonempty) (hsub : A ⊆ S)
    (hdom : ∀ v ∈ S, ∃ a ∈ A, v ≤ a) : sSup S = sSup A := by
  by_cases hb : BddAbove A
  · have hbS : BddAbove S := by
      obtain ⟨m, hm⟩ := hb
      exact ⟨m, fun v hv => by obtain ⟨a, ha, hva⟩ := hdom v hv; exact hva.trans (hm ha)⟩
    apply le_antisymm
    · apply csSup_le (hA.mono hsub)
      intro v hv
      obtain ⟨a, ha, hva⟩ := hdom v hv
      exact hva.trans (le_csSup hb ha)
    · exact csSup_le_csSup hbS hA hsub
  · have hbS : ¬ BddAbove S := fun h => hb (h.mono hsub)
    rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hbS]

/-- The closed-form expurgated values `e(ρ) - ρR = -ρ log₂((1+z^{1/ρ})/2) - ρR`, `ρ ≥ 1`. -/
abbrev exSet (z R : ℝ) : Set ℝ :=
  { v | ∃ ρ : ℝ, 1 ≤ ρ ∧ v = -ρ * log2 ((1 + z ^ (1 / ρ)) / 2) - ρ * R }

theorem log2_le_log2' {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos one_lt_two).le

theorem half_pos' (W : DMC Bool β) (ρ : ℝ) : 0 < (1 + bhatt W ^ (1 / ρ)) / 2 := by
  have := Real.rpow_nonneg (bhatt_nonneg W) (1 / ρ); linarith

/-- **Closed form for binary inputs.** Gallager's expurgated exponent of a binary-input DMC
depends on `W` only through its Bhattacharyya coefficient `z`:
`E_ex(W, R) = sup_{ρ ≥ 1} (-ρ log₂((1 + z^{1/ρ})/2) - ρR)`. -/
theorem expurgatedExponent_binary_eq (W : DMC Bool β) (R : ℝ) :
    expurgatedExponent W R = sSup (exSet (bhatt W) R) := by
  unfold expurgatedExponent
  refine sSup_eq_of_dominated ?_ ?_ ?_
  · exact ⟨_, ⟨1, le_rfl, rfl⟩⟩
  · rintro v ⟨ρ, hρ, rfl⟩
    refine ⟨ρ, ProbDist.uniform, hρ, ?_⟩
    dsimp only
    rw [objective_uniform]
  · rintro v ⟨ρ, P, hρ, rfl⟩
    refine ⟨_, ⟨ρ, hρ, rfl⟩, ?_⟩
    have hρ0 : 0 < ρ := by linarith
    have := log2_le_log2' (half_pos' W ρ) (objective_ge W P hρ0)
    nlinarith

/-- **Block expurgation is single-letter for binary inputs.** For every block length `n`,
`E_ex(W^{⊗n}, nR) = n · E_ex(W, R)`. -/
theorem expurgatedExponent_power (W : DMC Bool β) (n : ℕ) (R : ℝ) :
    expurgatedExponent (W.power n) ((n : ℝ) * R) = (n : ℝ) * expurgatedExponent W R := by
  have hsm := Real.sSup_smul_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (exSet (bhatt W) R)
  rw [smul_eq_mul] at hsm
  rw [expurgatedExponent_binary_eq, ← hsm]
  unfold expurgatedExponent
  have hlogpow : ∀ ρ : ℝ, log2 (((1 + bhatt W ^ (1 / ρ)) / 2) ^ n) =
      (n : ℝ) * log2 ((1 + bhatt W ^ (1 / ρ)) / 2) := by
    intro ρ; unfold log2; rw [Real.log_pow]; ring
  apply sSup_eq_of_dominated
  · exact ⟨_, ⟨_, ⟨1, le_rfl, rfl⟩, rfl⟩⟩
  · rintro v ⟨a, ⟨ρ, hρ, rfl⟩, rfl⟩
    refine ⟨ρ, ProbDist.uniform, hρ, ?_⟩
    dsimp only
    rw [power_objective_uniform, hlogpow, smul_eq_mul]
    ring
  · rintro v ⟨ρ, P, hρ, rfl⟩
    refine ⟨_, ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    have hρ0 : 0 < ρ := by linarith
    have := log2_le_log2' (pow_pos (half_pos' W ρ) n) (power_objective_ge W n P hρ0)
    rw [hlogpow] at this
    rw [smul_eq_mul]
    nlinarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
