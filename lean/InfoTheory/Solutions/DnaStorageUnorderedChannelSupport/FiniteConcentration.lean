import InfoTheory.Core

/-!
# Concentration for finite product rows

The exponential moment is estimated separately in each coordinate and then
factored over the tagged product output. The estimate allows different finite
alphabets in the coordinates, including singleton remainder alphabets.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private theorem exp_le_one_add_self_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (n := 2) hx (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num [sq_abs] at h
  nlinarith [(abs_le.mp h).2, sq_nonneg x]

/-- A one-coordinate moment bound for a bounded centered score. -/
theorem finite_centered_exp_moment {Ω : Type*} [Fintype Ω] (P : ProbDist Ω)
    (f : Ω → ℝ) {t B : ℝ} (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hf : ∀ x, |f x| ≤ B) (hmean : (∑ x, P.pmf x * f x) = 0) :
    (∑ x, P.pmf x * Real.exp (t * f x)) ≤ Real.exp ((t * B) ^ 2) := by
  have hone : (∑ x, P.pmf x * (1 + t * f x + (t * B) ^ 2)) =
      1 + (t * B) ^ 2 := by
    have hcross : (∑ x, P.pmf x * (t * f x)) = 0 := by
      calc
        _ = ∑ x, t * (P.pmf x * f x) := Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by rw [← Finset.mul_sum, hmean, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib, mul_one, hcross, add_zero]
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  calc
    _ ≤ ∑ x, P.pmf x * (1 + t * f x + (t * B) ^ 2) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg x)
      have hbound : |t * f x| ≤ t * B := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hf x) ht
      have hsq : (t * f x) ^ 2 ≤ (t * B) ^ 2 := by
        rw [← sq_abs (t * f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbound _
      exact (exp_le_one_add_self_add_sq (hbound.trans htB)).trans (by linarith)
    _ = 1 + (t * B) ^ 2 := hone
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp ((t * B) ^ 2)

/-- Finite-product exponential tail bound with an explicit Chernoff parameter. -/
theorem finite_product_chernoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (P : ∀ i, ProbDist (Ω i))
    (f : ∀ i, Ω i → ℝ) {B t : ℝ} (s : ℝ)
    (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hf : ∀ i x, |f i x| ≤ B)
    (hmean : ∀ i, (∑ x, (P i).pmf x * f i x) = 0) :
    (∑ y : ∀ i, Ω i, if s ≤ ∑ i, f i (y i) then ∏ i, (P i).pmf (y i) else 0) ≤
      Real.exp ((Fintype.card ι : ℝ) * (t * B) ^ 2 - t * s) := by
  classical
  let weight : (∀ i, Ω i) → ℝ := fun y => ∏ i, (P i).pmf (y i)
  have hweight (y : ∀ i, Ω i) : 0 ≤ weight y :=
    Finset.prod_nonneg fun i _ => (P i).nonneg (y i)
  have hmoment :
      (∑ y : ∀ i, Ω i, weight y * Real.exp (t * ∑ i, f i (y i))) ≤
        Real.exp ((Fintype.card ι : ℝ) * (t * B) ^ 2) := by
    simp_rw [weight, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (P i).pmf x * Real.exp (t * f i x))]
    calc
      _ ≤ ∏ _i : ι, Real.exp ((t * B) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ => ?_)
          (fun i _ => finite_centered_exp_moment (P i) (f i) ht htB (hf i) (hmean i))
        exact mul_nonneg ((P i).nonneg x) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_sum]; simp
  have hfactor :
      Real.exp (-(t * s)) * Real.exp ((Fintype.card ι : ℝ) * (t * B) ^ 2) =
        Real.exp ((Fintype.card ι : ℝ) * (t * B) ^ 2 - t * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-(t * s)) * ∑ y : ∀ i, Ω i,
        weight y * Real.exp (t * ∑ i, f i (y i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      change (if s ≤ ∑ i, f i (y i) then weight y else 0) ≤ weight y * _
      split_ifs with hy
      · have he : 0 ≤ -(t * s) + t * ∑ i, f i (y i) := by
          linarith [mul_le_mul_of_nonneg_left hy ht]
        simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp he) (hweight y)
      · exact mul_nonneg (hweight y) (Real.exp_pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmoment (Real.exp_pos _).le).trans_eq hfactor

run_cmd do
  for decl in [``finite_centered_exp_moment, ``finite_product_chernoff] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
