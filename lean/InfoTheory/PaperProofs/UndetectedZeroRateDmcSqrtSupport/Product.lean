import InfoTheory.Problems.UndetectedErrorExponentDmc
import Mathlib

/-! # Finite product laws with coordinate-dependent marginals

Expectations under `∏ₖ q k (y k)` on `Fin n → Y`, a coordinate split through
`Fin.insertNth`, and an elementary Chernoff bound for bounded centred sums. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators

section Product

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- `q` is a family of probability vectors on `Y`, one per coordinate. -/
def IsLaw (q : Fin n → Y → ℝ) : Prop := (∀ k y, 0 ≤ q k y) ∧ ∀ k, ∑ y, q k y = 1

/-- Product mass of an output word. -/
def pmass (q : Fin n → Y → ℝ) (y : Fin n → Y) : ℝ := ∏ k, q k (y k)

/-- Expectation under the product law. -/
def pmean (q : Fin n → Y → ℝ) (f : (Fin n → Y) → ℝ) : ℝ := ∑ y, pmass q y * f y

open scoped Classical in
/-- Probability of an event under the product law. -/
noncomputable def pprob (q : Fin n → Y → ℝ) (A : (Fin n → Y) → Prop) : ℝ :=
  pmean q (fun y => if A y then 1 else 0)

variable {q : Fin n → Y → ℝ}

theorem pmass_nonneg (hq : IsLaw q) (y : Fin n → Y) : 0 ≤ pmass q y :=
  Finset.prod_nonneg fun k _ => hq.1 k (y k)

theorem pmass_sum (hq : IsLaw q) : ∑ y, pmass q y = 1 := by
  unfold pmass
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun k _ => hq.2 k

theorem pmean_mono (hq : IsLaw q) {f g : (Fin n → Y) → ℝ} (h : ∀ y, f y ≤ g y) :
    pmean q f ≤ pmean q g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (pmass_nonneg hq y)

theorem pmean_const (hq : IsLaw q) (c : ℝ) : pmean q (fun _ => c) = c := by
  unfold pmean
  rw [← Finset.sum_mul, pmass_sum hq, one_mul]

theorem pmean_add (f g : (Fin n → Y) → ℝ) :
    pmean q (fun y => f y + g y) = pmean q f + pmean q g := by
  simp [pmean, mul_add, Finset.sum_add_distrib]

theorem pmean_sub (f g : (Fin n → Y) → ℝ) :
    pmean q (fun y => f y - g y) = pmean q f - pmean q g := by
  simp [pmean, mul_sub, Finset.sum_sub_distrib]

theorem pmean_smul (c : ℝ) (f : (Fin n → Y) → ℝ) :
    pmean q (fun y => c * f y) = c * pmean q f := by
  simp [pmean, Finset.mul_sum, mul_left_comm]

theorem pmean_sum {I : Type*} (s : Finset I) (f : I → (Fin n → Y) → ℝ) :
    pmean q (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, pmean q (f i) := by
  simp only [pmean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pmean_nonneg (hq : IsLaw q) {f : (Fin n → Y) → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ pmean q f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (pmass_nonneg hq y) (h y)

theorem pprob_nonneg (hq : IsLaw q) (A : (Fin n → Y) → Prop) : 0 ≤ pprob q A := by
  classical
  exact pmean_nonneg hq fun y => by split_ifs <;> norm_num

theorem pprob_le_one (hq : IsLaw q) (A : (Fin n → Y) → Prop) : pprob q A ≤ 1 := by
  classical
  rw [← pmean_const hq (1 : ℝ)]
  exact pmean_mono hq fun y => by split_ifs <;> norm_num

theorem pprob_mono (hq : IsLaw q) {A B : (Fin n → Y) → Prop} (h : ∀ y, A y → B y) :
    pprob q A ≤ pprob q B := by
  classical
  apply pmean_mono hq
  intro y
  by_cases ha : A y
  · simp [ha, h y ha]
  · by_cases hb : B y <;> simp [ha, hb]

theorem pprob_compl (hq : IsLaw q) (A : (Fin n → Y) → Prop) :
    pprob q (fun y => ¬ A y) = 1 - pprob q A := by
  classical
  unfold pprob
  rw [eq_sub_iff_add_eq, ← pmean_add]
  convert pmean_const hq (1 : ℝ) using 2
  funext y
  by_cases h : A y <;> simp [h]

theorem pprob_union_le (hq : IsLaw q) {I : Type*} (s : Finset I)
    (A : I → (Fin n → Y) → Prop) :
    pprob q (fun y => ∃ i ∈ s, A i y) ≤ ∑ i ∈ s, pprob q (A i) := by
  classical
  simp only [pprob]
  rw [← pmean_sum]
  apply pmean_mono hq
  intro y
  split_ifs with h
  · obtain ⟨i, hi, ha⟩ := h
    simpa [ha] using
      (Finset.single_le_sum (f := fun j => if A j y then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hi)
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem pprob_inter_ge (hq : IsLaw q) (A B : (Fin n → Y) → Prop) :
    pprob q A - pprob q (fun y => ¬ B y) ≤ pprob q (fun y => A y ∧ B y) := by
  classical
  unfold pprob
  rw [← pmean_sub]
  exact pmean_mono hq fun y => by
    by_cases ha : A y <;> by_cases hb : B y <;> simp [ha, hb]

/-- Markov's inequality. -/
theorem mul_pprob_le_pmean (hq : IsLaw q) {A : (Fin n → Y) → Prop}
    {f : (Fin n → Y) → ℝ} {a : ℝ} (hf : ∀ y, 0 ≤ f y) (hA : ∀ y, A y → a ≤ f y) :
    a * pprob q A ≤ pmean q f := by
  classical
  rw [pprob, ← pmean_smul]
  apply pmean_mono hq
  intro y
  by_cases hy : A y
  · simpa [hy] using hA y hy
  · simpa [hy] using hf y

/-- Expectation of a product of coordinate functions. -/
theorem pmean_prod (g : Fin n → Y → ℝ) :
    pmean q (fun y => ∏ k, g k (y k)) = ∏ k, ∑ b, q k b * g k b := by
  unfold pmean pmass
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k b => q k b * g k b)]

/-- Splitting off coordinate `k`. -/
theorem pmean_split {q : Fin (n + 1) → Y → ℝ} (k : Fin (n + 1))
    (f : (Fin (n + 1) → Y) → ℝ) :
    pmean q f = ∑ z : Fin n → Y, (∏ j, q (k.succAbove j) (z j)) *
      ∑ c, q k c * f (Fin.insertNth k c z) := by
  unfold pmean pmass
  rw [← (Fin.insertNthEquiv (fun _ => Y) k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fin.insertNthEquiv_apply]
  rw [Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

/-- One-sided Chernoff bound for centred sums with bounded coordinates. -/
theorem pprob_sum_ge_le (hq : IsLaw q) (Z : Fin n → Y → ℝ) {A s a : ℝ}
    (hA : ∀ k y, |Z k y| ≤ A) (hc : ∀ k, ∑ y, q k y * Z k y = 0)
    (hs : 0 ≤ s) (hsA : s * A ≤ 1) :
    pprob q (fun y => a ≤ ∑ k, Z k (y k)) ≤ Real.exp (n * (s ^ 2 * A ^ 2) - s * a) := by
  classical
  have hA0 : ∀ k y, 0 ≤ A := fun k y => (abs_nonneg _).trans (hA k y)
  have hind : ∀ y : Fin n → Y, (if a ≤ ∑ k, Z k (y k) then (1 : ℝ) else 0) ≤
      Real.exp (-(s * a)) * ∏ k, Real.exp (s * Z k (y k)) := by
    intro y
    rw [← Real.exp_sum, ← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      rw [← Finset.mul_sum]
      nlinarith
    · exact (Real.exp_pos _).le
  have hfac : ∀ k, ∑ b, q k b * Real.exp (s * Z k b) ≤ Real.exp (s ^ 2 * A ^ 2) := by
    intro k
    have hpt : ∀ b, q k b * Real.exp (s * Z k b) ≤
        q k b * (1 + s * Z k b + s ^ 2 * A ^ 2) := by
      intro b
      apply mul_le_mul_of_nonneg_left _ (hq.1 k b)
      have hu : |s * Z k b| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hs]
        exact (mul_le_mul_of_nonneg_left (hA k b) hs).trans hsA
      have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
      have h2 : (s * Z k b) ^ 2 ≤ s ^ 2 * A ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        have := hA k b
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      linarith
    calc
      _ ≤ ∑ b, q k b * (1 + s * Z k b + s ^ 2 * A ^ 2) := Finset.sum_le_sum fun b _ => hpt b
      _ = 1 + s ^ 2 * A ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2 k, one_mul]
        rw [show (∑ b, q k b * (s * Z k b)) = s * ∑ b, q k b * Z k b by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring, hc k]
        ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (s ^ 2 * A ^ 2)]
  calc
    pprob q (fun y => a ≤ ∑ k, Z k (y k)) ≤
        pmean q (fun y => Real.exp (-(s * a)) * ∏ k, Real.exp (s * Z k (y k))) :=
      pmean_mono hq hind
    _ = Real.exp (-(s * a)) * ∏ k, ∑ b, q k b * Real.exp (s * Z k b) := by
      rw [pmean_smul, pmean_prod (fun k b => Real.exp (s * Z k b))]
    _ ≤ Real.exp (-(s * a)) * ∏ _k : Fin n, Real.exp (s ^ 2 * A ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hq.1 k b) (Real.exp_pos _).le) fun k _ => hfac k
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1
      ring

/-- The Chernoff bound at the optimizing tilt: deviation `a ∈ [0, 2nA]` above the mean has
probability at most `exp(-a²/(4nA²))`. -/
theorem pprob_sum_ge_le_exp (hq : IsLaw q) (Z : Fin n → Y → ℝ) {A a : ℝ}
    (hn : 0 < n) (hApos : 0 < A)
    (hA : ∀ k y, |Z k y| ≤ A) (hc : ∀ k, ∑ y, q k y * Z k y = 0)
    (ha : 0 ≤ a) (ha₁ : a ≤ 2 * n * A) :
    pprob q (fun y => a ≤ ∑ k, Z k (y k)) ≤ Real.exp (-(a ^ 2 / (4 * n * A ^ 2))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let s := a / (2 * n * A ^ 2)
  have hs : 0 ≤ s := by positivity
  have hsA : s * A ≤ 1 := by
    dsimp [s]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  refine (pprob_sum_ge_le hq Z hA hc hs hsA).trans_eq ?_
  congr 1
  dsimp [s]
  field_simp
  ring

/-- Lower-tail form of the Chernoff bound. -/
theorem pprob_sum_le_le_exp (hq : IsLaw q) (Z : Fin n → Y → ℝ) {A a : ℝ}
    (hn : 0 < n) (hApos : 0 < A)
    (hA : ∀ k y, |Z k y| ≤ A) (hc : ∀ k, ∑ y, q k y * Z k y = 0)
    (ha : 0 ≤ a) (ha₁ : a ≤ 2 * n * A) :
    pprob q (fun y => ∑ k, Z k (y k) ≤ -a) ≤ Real.exp (-(a ^ 2 / (4 * n * A ^ 2))) := by
  have h := pprob_sum_ge_le_exp hq (fun k y => -Z k y) hn hApos
    (fun k y => by rw [abs_neg]; exact hA k y)
    (fun k => by simp only [mul_neg, Finset.sum_neg_distrib, hc k, neg_zero]) ha ha₁
  refine le_trans (pprob_mono hq fun y hy => ?_) h
  rw [Finset.sum_neg_distrib]
  linarith

end Product

/-! ### Channel outputs as product laws -/

section Channel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Output law of a DMC on input word `x`. -/
def outLaw (W : DMC X Y) {n : ℕ} (x : Fin n → X) : Fin n → Y → ℝ := fun k => W.trans (x k)

theorem outLaw_isLaw (W : DMC X Y) {n : ℕ} (x : Fin n → X) : IsLaw (outLaw W x) :=
  ⟨fun _ _ => W.nonneg _ _, fun _ => W.sum_one _⟩

theorem power_trans_eq (W : DMC X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    (W.power n).trans x y = pmass (outLaw W x) y := rfl

open scoped Classical in
theorem outputSum_eq_pprob (W : DMC X Y) {n : ℕ} (x : Fin n → X)
    (A : (Fin n → Y) → Prop) :
    (∑ y, if A y then (W.power n).trans x y else 0) = pprob (outLaw W x) A := by
  unfold pprob pmean
  apply Finset.sum_congr rfl
  intro y _
  rw [power_trans_eq]
  by_cases h : A y <;> simp [h]

end Channel

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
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

end InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
