import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixHash

/-!
# Averaging truncated hashing estimates over reliability labels

These estimates keep the discarded probability outside the cost assigned
to a candidate kernel.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {X Y K L : Type*} [Fintype X] [Fintype Y] [Fintype K] [Fintype L]

/-- The mean (\ell^1) deviation of the retained prefix mass from its
matched uniform mass. The only source parameter is the common mass cap. -/
theorem truncated_hash_average_deviation_le [Nonempty Y] (P : ProbDist K) (Q : ProbDist L)
    (f : K → X → Y) (q : L → X → ℝ) {cap : ℝ} (hcap : 0 ≤ cap)
    (hq : ∀ l x, 0 ≤ q l x) (hqcap : ∀ l x, q l x ≤ cap)
    (hmass : ∀ l, ∑ x, q l x ≤ 1)
    (hcollision : ∀ x x', x ≠ x' → hashCollision P f x x' ≤ 1 / (Fintype.card Y : ℝ)) :
    let gap := fun k l y => hashMass (f k) (q l) y - (∑ x, q l x) / (Fintype.card Y : ℝ)
    (∑ k, P.pmf k * ∑ l, Q.pmf l * ∑ y, |gap k l y|) ≤
      Real.sqrt ((Fintype.card Y : ℝ) * cap) := by
  let gap : K → L → Y → ℝ := fun k l y =>
    hashMass (f k) (q l) y - (∑ x, q l x) / (Fintype.card Y : ℝ)
  let w (z : K × L × Y) := P.pmf z.1 * Q.pmf z.2.1
  let d (z : K × L × Y) := gap z.1 z.2.1 z.2.2
  have hw (z) : 0 ≤ w z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  have hsq₁ (z) : Real.sqrt (w z) ^ 2 = w z := Real.sq_sqrt (hw z)
  have hmul (z : K × L × Y) :
      Real.sqrt (w z) * (Real.sqrt (w z) * |d z|) = w z * |d z| := by
    rw [← mul_assoc, ← pow_two, hsq₁]
  have hsq₂ (z : K × L × Y) : (Real.sqrt (w z) * |d z|) ^ 2 = w z * d z ^ 2 := by
    rw [mul_pow, hsq₁, sq_abs]
  have hweight : (∑ z, w z) = (Fintype.card Y : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr (g := fun k => P.pmf k * (Fintype.card Y : ℝ))
      rfl fun k _ => ?_) ?_
    · rw [Fintype.sum_prod_type]
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ← Finset.mul_sum, Q.sum_one, mul_one]
      exact mul_comm _ _
    · rw [← Finset.sum_mul (f := P.pmf)]
      simp [P.sum_one, mul_comm]
  have hsecond (l : L) : (∑ k, P.pmf k * ∑ y, gap k l y ^ 2) ≤ cap := by
    refine (truncated_hash_centered_squares_le P f (q l) (hq l) hcollision).trans ?_
    calc
      _ ≤ ∑ x, cap * q l x := Finset.sum_le_sum fun x _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hqcap l x) (hq l x)
      _ ≤ cap := by
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left (hmass l) hcap
  have hsquared : (∑ z, w z * d z ^ 2) ≤ cap := by
    have hflat : (∑ z, w z * d z ^ 2) =
        ∑ k, ∑ l, ∑ y, (P.pmf k * Q.pmf l) * gap k l y ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => by rw [Fintype.sum_prod_type]
    rw [hflat]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heq (l : L) : (∑ k, ∑ y, P.pmf k * (Q.pmf l * gap k l y ^ 2)) =
        Q.pmf l * ∑ k, P.pmf k * (∑ y, gap k l y ^ 2) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [heq]
    refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hsecond l) (Q.nonneg l)).trans_eq ?_
    rw [← Finset.sum_mul, Q.sum_one, one_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : K × L × Y => Real.sqrt (w z)) (fun z => Real.sqrt (w z) * |d z|)
  simp only [hmul, hsq₁, hsq₂, hweight] at h
  have hnon : 0 ≤ ∑ z, w z * |d z| := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (abs_nonneg _)
  have hcs := (Real.le_sqrt hnon (by positivity :
    0 ≤ (Fintype.card Y : ℝ) * cap)).mpr (h.trans
      (mul_le_mul_of_nonneg_left hsquared (by positivity)))
  change (∑ k, P.pmf k * ∑ l, Q.pmf l * ∑ y, |gap k l y|) ≤ _
  have hflat : (∑ z, w z * |d z|) =
      ∑ k, ∑ l, ∑ y, (P.pmf k * Q.pmf l) * |gap k l y| := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => by rw [Fintype.sum_prod_type]
  simpa only [hflat, mul_assoc, ← Finset.mul_sum] using hcs

/-- Averaging the high-surprisal list-conflict bound over labels leaves a
single expected test on the hash family. -/
theorem listedHashConflict_average_le (P : ProbDist K) (Q : ProbDist L)
    (f : K → X → Y) (q : L → X → ℝ) (hq : ∀ l x, 0 ≤ q l x)
    (S : L → Finset X) (B : ℝ) (hcard : ∀ l, ((S l).card : ℝ) ≤ B)
    (hmass : ∀ l, ∑ x ∈ S l, q l x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcollision : ∀ x x', x ≠ x' → hashCollision P f x x' ≤ δ) :
    (∑ k, P.pmf k * ∑ l, Q.pmf l * listedHashConflict (f k) (q l) (S l)) ≤ B * δ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap (l : L) :
      (∑ k, P.pmf k * (Q.pmf l * listedHashConflict (f k) (q l) (S l))) =
        Q.pmf l * ∑ k, P.pmf k * listedHashConflict (f k) (q l) (S l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hswap]
  have htest (l : L) : (∑ k, P.pmf k * listedHashConflict (f k) (q l) (S l)) ≤ B * δ :=
    (listedHashConflict_expectation_le P f (q l) (hq l) (S l) hδ hcollision).trans
      ((mul_le_mul_of_nonneg_left (hmass l) (by positivity)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_right (hcard l) hδ))
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (htest l) (Q.nonneg l)).trans_eq ?_
  rw [← Finset.sum_mul, Q.sum_one, one_mul]

run_cmd do
  for decl in [``truncated_hash_average_deviation_le, ``listedHashConflict_average_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
