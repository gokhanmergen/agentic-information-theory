import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.Normalization
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Fixed-sample transfer for scalar KL count rules

The exact one-symbol reduction uses the generating polynomial of the
multinomial sample. The resulting scalar expectations use binomial weights.
-/

open scoped BigOperators Topology

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Problems.MinimaxKlLargeAlphabet
open InfoTheory Polynomial Filter

/-- Binomial mass written with a real probability parameter. -/
noncomputable def binomialCountMass (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p^j * (1 - p)^(n - j)

/-- A finite binomial expectation. -/
noncomputable def binomialCountAverage (n : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), binomialCountMass n p j * g j

private theorem countOcc_le {k n : ℕ} (x : Fin n → Fin k) (a : Fin k) :
    countOcc x a ≤ n := by
  unfold countOcc
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (fun i => x i = a)

private theorem countOcc_generating_polynomial {k n : ℕ} (P : ProbDist (Fin k)) (a : Fin k) :
    (∑ x : Fin n → Fin k, C (∏ i, P.pmf (x i)) * X ^ countOcc x a : Polynomial ℝ) =
      ∑ j ∈ Finset.range (n + 1), C (binomialCountMass n (P.pmf a) j) * X ^ j := by
  let F (b : Fin k) : Polynomial ℝ := C (P.pmf b) * (if b = a then X else 1)
  have hsum : (∑ b, F b) = C (P.pmf a) * X + C (1 - P.pmf a) := by
    have hpt (b : Fin k) :
        F b = C (P.pmf b) + if b = a then C (P.pmf a) * (X - 1) else 0 := by
      by_cases h : b = a
      · subst b
        simp [F]
        ring
      · simp [F, h]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← map_sum, P.sum_one, Fintype.sum_ite_eq', map_sub, map_one]
    ring
  calc
    _ = ∑ x : Fin n → Fin k, ∏ i : Fin n, F (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [F, Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_filter, Finset.prod_const,
        countOcc]
    _ = (∑ b, F b) ^ n := (Fintype.sum_pow F n).symm
    _ = _ := by
      rw [hsum, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [binomialCountMass, mul_pow, map_mul, map_pow, map_natCast]
      ring

/-- The marginal count of a symbol in the frozen sample sum is exactly binomial. -/
theorem countOcc_average_eq_binomial {k n : ℕ} (P : ProbDist (Fin k)) (a : Fin k)
    (g : ℕ → ℝ) :
    (∑ x : Fin n → Fin k, (∏ i : Fin n, P.pmf (x i)) * g (countOcc x a)) =
      binomialCountAverage n (P.pmf a) g := by
  have hmass (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (∑ x : Fin n → Fin k, if j = countOcc x a then ∏ i : Fin n, P.pmf (x i) else 0) =
        binomialCountMass n (P.pmf a) j := by
    have h := congrArg (fun q : Polynomial ℝ => q.coeff j)
      (countOcc_generating_polynomial (n := n) P a)
    simp only [finsetSum_coeff, coeff_C_mul_X_pow] at h
    rwa [Finset.sum_ite_eq, ite_eq_left hj] at h
  calc
    _ = ∑ x : Fin n → Fin k, ∑ j ∈ Finset.range (n + 1),
        (if j = countOcc x a then ∏ i : Fin n, P.pmf (x i) else 0) * g j := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (countOcc_le x a)))]
    _ = ∑ j ∈ Finset.range (n + 1),
        (∑ x : Fin n → Fin k, if j = countOcc x a then ∏ i : Fin n, P.pmf (x i) else 0) * g j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun j hj => by rw [hmass j hj]

theorem binomialCountMass_nonneg {n j : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ binomialCountMass n p j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem binomialCountMass_sum (n : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range (n + 1), binomialCountMass n p j) = 1 := by
  calc
    _ = (p + (1 - p)) ^ n := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun _ _ => by unfold binomialCountMass; ring
    _ = _ := by ring_nf

theorem binomialCountMass_le_one {n j : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    binomialCountMass n p j ≤ 1 := by
  by_cases hj : j ≤ n
  · rw [← binomialCountMass_sum n p]
    exact Finset.single_le_sum (fun _ _ => binomialCountMass_nonneg hp₀ hp₁)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · simp [binomialCountMass, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

private theorem binomialCountMass_successor (n j : ℕ) (p : ℝ) :
    ((j : ℝ) + 1) * binomialCountMass (n + 1) p (j + 1) =
      ((n : ℝ) + 1) * p * binomialCountMass n p j := by
  have h :
      (((n + 1).choose (j + 1)) : ℝ) * ((j : ℝ) + 1) =
        ((n : ℝ) + 1) * (n.choose j : ℝ) :=
    by exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  unfold binomialCountMass
  rw [Nat.add_sub_add_right, pow_succ]
  calc
    _ = (((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * p) * (1 - p) ^ (n - j) := by ring
    _ = _ := by rw [h]; ring

/-- First moment of the count. -/
theorem binomialCountAverage_mean (n : ℕ) (p : ℝ) :
    binomialCountAverage n p (fun j => (j : ℝ)) = (n : ℝ) * p := by
  cases n with
  | zero => simp [binomialCountAverage]
  | succ n =>
    unfold binomialCountAverage
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_succ]
    simp_rw [mul_comm (binomialCountMass (n + 1) p _), binomialCountMass_successor,
      ← Finset.mul_sum, binomialCountMass_sum, mul_one]

/-- An exact inverse-count moment, with no division by the probability. -/
theorem binomialCountAverage_inv_succ (n : ℕ) (p : ℝ) :
    (((n : ℝ) + 1) * p) * binomialCountAverage n p (fun j => 1 / ((j : ℝ) + 1)) =
      1 - (1 - p) ^ (n + 1) := by
  have hs := binomialCountMass_sum (n + 1) p
  rw [Finset.sum_range_succ'] at hs
  unfold binomialCountAverage
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (n + 1), binomialCountMass (n + 1) p (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← binomialCountMass_successor]
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ = _ := by
      have hzero : binomialCountMass (n + 1) p 0 = (1 - p) ^ (n + 1) := by
        simp [binomialCountMass]
      linarith only [hs, hzero]

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
