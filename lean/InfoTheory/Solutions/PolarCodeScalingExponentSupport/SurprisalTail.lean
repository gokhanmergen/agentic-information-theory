import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Surprisal

/-! # Finite two-sided concentration for conditionally binary noise -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- The two-sided Chernoff bound for the sum of independent binary
surprisals with independent reliability labels. The unoptimized parameter
form includes the range constraint needed for the uniform moment bound. -/
theorem binary_surprisal_iid_tail_card_two {L B : Type*} [Fintype L] [Fintype B]
    (hB : Fintype.card B = 2) (Q : ProbDist L)
    (P : L → ProbDist B) (n : ℕ) {μ t w : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    let s := fun (z : Fin n → L × B) =>
      ∑ i, (-Real.log ((P (z i).1).pmf (z i).2) - μ)
    let mass := fun (z : Fin n → L × B) => ∏ i, Q.pmf (z i).1 * (P (z i).1).pmf (z i).2
    (∑ z, if w ≤ |s z| then mass z else 0) ≤
      2 * Real.exp ((n : ℝ) * ((68 * Real.exp (1 / 2)) * t ^ 2) - t * w) := by
  classical
  let f (v : L × B) := -Real.log ((P v.1).pmf v.2) - μ
  let q (v : L × B) := Q.pmf v.1 * (P v.1).pmf v.2
  let s (z : Fin n → L × B) := ∑ i, f (z i)
  let mass (z : Fin n → L × B) := ∏ i, q (z i)
  let C : ℝ := 68 * Real.exp (1 / 2)
  have hmass (z : Fin n → L × B) : 0 ≤ mass z :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Q.nonneg _) ((P _).nonneg _)
  have hmoment (a : ℝ) (ha : |a| ≤ 1 / 2) :
      (∑ z, mass z * Real.exp (a * s z)) ≤ Real.exp ((n : ℝ) * (C * a ^ 2)) := by
    have hsingle : (∑ v, q v * Real.exp (a * f v)) ≤ Real.exp (C * a ^ 2) := by
      rw [Fintype.sum_prod_type]
      change (∑ l, ∑ b, (Q.pmf l * (P l).pmf b) *
        Real.exp (a * (-Real.log ((P l).pmf b) - μ))) ≤ _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact binary_surprisal_mgf_card_two hB Q P hμ₀ hμ₁ hmean ha
    have heq (z : Fin n → L × B) :
        mass z * Real.exp (a * s z) = ∏ i, q (z i) * Real.exp (a * f (z i)) := by
      simp only [s, Finset.mul_sum, Real.exp_sum, mass, Finset.prod_mul_distrib]
    simp_rw [heq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (v : L × B) => q v * Real.exp (a * f v))]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (C * a ^ 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg ?_) (fun _ _ => hsingle)
        intro v _
        exact mul_nonneg (mul_nonneg (Q.nonneg v.1) ((P v.1).nonneg v.2)) (Real.exp_nonneg _)
      _ = _ := by simp [← Real.exp_nat_mul]
  have hupper (z : Fin n → L × B) : (if w ≤ |s z| then mass z else 0) ≤
      Real.exp (-t * w) * (mass z * Real.exp (t * s z) + mass z * Real.exp (-t * s z)) := by
    have hpos : 0 ≤ mass z * Real.exp (t * s z) := mul_nonneg (hmass z) (Real.exp_nonneg _)
    have hneg : 0 ≤ mass z * Real.exp (-t * s z) := mul_nonneg (hmass z) (Real.exp_nonneg _)
    by_cases hw : w ≤ |s z|
    · rw [ite_eq_left hw]
      by_cases hz : 0 ≤ s z
      · rw [abs_of_nonneg hz] at hw
        have h : 1 ≤ Real.exp (-t * w + t * s z) :=
          Real.one_le_exp (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hw)])
        have hfirst : mass z ≤ Real.exp (-t * w) * (mass z * Real.exp (t * s z)) := by
          rw [← mul_left_comm, ← Real.exp_add]
          exact le_mul_of_one_le_right (hmass z) h
        exact hfirst.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hneg) (Real.exp_nonneg _))
      · rw [abs_of_neg (lt_of_not_ge hz)] at hw
        have h : 1 ≤ Real.exp (-t * w + -t * s z) :=
          Real.one_le_exp (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hw)])
        have hsecond : mass z ≤ Real.exp (-t * w) * (mass z * Real.exp (-t * s z)) := by
          rw [← mul_left_comm, ← Real.exp_add]
          exact le_mul_of_one_le_right (hmass z) h
        exact hsecond.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpos) (Real.exp_nonneg _))
    · rw [ite_eq_right hw]
      exact mul_nonneg (Real.exp_nonneg _) (add_nonneg hpos hneg)
  change (∑ z, if w ≤ |s z| then mass z else 0) ≤ _
  refine (Finset.sum_le_sum fun z _ => hupper z).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have ht : |t| ≤ 1 / 2 := by simpa [abs_of_nonneg ht₀] using ht₁
  have hp := hmoment t ht
  have hn := hmoment (-t) (by simpa only [abs_neg] using ht)
  rw [neg_sq] at hn
  refine (mul_le_mul_of_nonneg_left (add_le_add hp hn) (Real.exp_nonneg _)).trans_eq ?_
  rw [← two_mul, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The quadratic two-sided bound for deviations up to the length times
the universal moment constant. -/
theorem binary_surprisal_iid_tail_quadratic_card_two {L B : Type*} [Fintype L] [Fintype B]
    (hB : Fintype.card B = 2) (Q : ProbDist L)
    (P : L → ProbDist B) {n : ℕ} (hn : 0 < n) {μ w : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ (n : ℝ) * (68 * Real.exp (1 / 2))) :
    let C : ℝ := 68 * Real.exp (1 / 2)
    let s := fun (z : Fin n → L × B) =>
      ∑ i, (-Real.log ((P (z i).1).pmf (z i).2) - μ)
    let mass := fun (z : Fin n → L × B) => ∏ i, Q.pmf (z i).1 * (P (z i).1).pmf (z i).2
    (∑ z, if w ≤ |s z| then mass z else 0) ≤ 2 * Real.exp (-(w ^ 2) / (4 * n * C)) := by
  let C : ℝ := 68 * Real.exp (1 / 2)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < C := by dsimp [C]; positivity
  let t := w / (2 * n * C)
  have ht₀ : 0 ≤ t := div_nonneg hw₀ (by positivity)
  have ht₁ : t ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * n * C)).mpr
    linarith only [hw₁]
  refine (binary_surprisal_iid_tail_card_two hB Q P n hμ₀ hμ₁ hmean ht₀ ht₁).trans_eq ?_
  change 2 * Real.exp ((n : ℝ) * (C * t ^ 2) - t * w) =
    2 * Real.exp (-(w ^ 2) / (4 * n * C))
  congr 2
  dsimp only [t]
  field_simp
  ring

theorem binary_surprisal_iid_tail {L : Type*} [Fintype L] (Q : ProbDist L)
    (P : L → ProbDist Bool) (n : ℕ) {μ t w : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    let s := fun (z : Fin n → L × Bool) =>
      ∑ i, (-Real.log ((P (z i).1).pmf (z i).2) - μ)
    let mass := fun (z : Fin n → L × Bool) => ∏ i, Q.pmf (z i).1 * (P (z i).1).pmf (z i).2
    (∑ z, if w ≤ |s z| then mass z else 0) ≤
      2 * Real.exp ((n : ℝ) * ((68 * Real.exp (1 / 2)) * t ^ 2) - t * w) :=
  binary_surprisal_iid_tail_card_two Fintype.card_bool Q P n hμ₀ hμ₁ hmean ht₀ ht₁

theorem binary_surprisal_iid_tail_quadratic {L : Type*} [Fintype L] (Q : ProbDist L)
    (P : L → ProbDist Bool) {n : ℕ} (hn : 0 < n) {μ w : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hmean : (∑ l, Q.pmf l * ∑ b, (P l).pmf b * -Real.log ((P l).pmf b)) = μ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ (n : ℝ) * (68 * Real.exp (1 / 2))) :
    let C : ℝ := 68 * Real.exp (1 / 2)
    let s := fun (z : Fin n → L × Bool) =>
      ∑ i, (-Real.log ((P (z i).1).pmf (z i).2) - μ)
    let mass := fun (z : Fin n → L × Bool) => ∏ i, Q.pmf (z i).1 * (P (z i).1).pmf (z i).2
    (∑ z, if w ≤ |s z| then mass z else 0) ≤ 2 * Real.exp (-(w ^ 2) / (4 * n * C)) :=
  binary_surprisal_iid_tail_quadratic_card_two Fintype.card_bool Q P hn hμ₀ hμ₁ hmean hw₀ hw₁

run_cmd do
  for decl in [``binary_surprisal_iid_tail_card_two, ``binary_surprisal_iid_tail_quadratic_card_two,
      ``binary_surprisal_iid_tail, ``binary_surprisal_iid_tail_quadratic] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
