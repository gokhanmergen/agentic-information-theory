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

/-- Scalar Poisson count mass and associated scalar risk in nats. -/
noncomputable def poissonCountMass (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-x) * x ^ j / (j.factorial : ℝ)

noncomputable def poissonScalarRisk (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j, poissonCountMass x j * scalarLoss x (f j)

private theorem poissonCountMass_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ poissonCountMass x j := by unfold poissonCountMass; positivity

private theorem poissonCountMass_hasSum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (poissonCountMass x) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨x, hx⟩

private theorem poissonCountMass_succ (x : ℝ) (j : ℕ) :
    poissonCountMass x (j + 1) * ((j : ℝ) + 1) = x * poissonCountMass x j := by
  unfold poissonCountMass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private theorem poissonCountMass_hasSum_mean {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun j => poissonCountMass x j * (j : ℝ)) x := by
  have hs : HasSum (fun j => poissonCountMass x (j + 1) * ((j : ℝ) + 1)) x := by
    simpa only [poissonCountMass_succ, mul_one] using (poissonCountMass_hasSum hx).mul_left x
  have hs' : Summable (fun j => poissonCountMass x j * (j : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hs.summable)
  have hval : (∑' j, poissonCountMass x j * (j : ℝ)) = x := by
    rw [hs'.tsum_eq_zero_add]
    simpa only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one] using hs.tsum_eq
  exact Eq.mp (congrArg (fun z : ℝ => HasSum (fun j => poissonCountMass x j * (j : ℝ)) z) hval)
    hs'.hasSum

private theorem scalarLoss_le_inv {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    scalarLoss x a ≤ x * x * (1 / a) + a - 2 * x := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [scalarLoss]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx' ha)) hx
  have hm : x * (x / a - 1) = x * x * (1 / a) - x := by ring
  rw [hm] at h
  unfold scalarLoss
  linarith only [h]

private theorem poissonAddOne_summable_and_le {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j => poissonCountMass x j * scalarLoss x ((j : ℝ) + 1)) ∧
      poissonScalarRisk (fun j => (j : ℝ) + 1) x ≤ 1 := by
  let p := poissonCountMass x
  have hp : HasSum p 1 := poissonCountMass_hasSum hx
  have hmean : HasSum (fun j => p j * (j : ℝ)) x := poissonCountMass_hasSum_mean hx
  have htail : HasSum (fun j => p (j + 1)) (1 - p 0) := by
    have hs := hp.summable.comp_injective (show Function.Injective (fun j : ℕ => j + 1) from
      Nat.succ_injective)
    have h := hp.summable.tsum_eq_zero_add
    rw [hp.tsum_eq] at h
    have heq : (∑' j, p (j + 1)) = 1 - p 0 := by linarith only [h]
    exact heq ▸ hs.hasSum
  have hmajor : HasSum (fun j => x * p (j + 1) + (p j * (j : ℝ) + p j) - (2 * x) * p j)
      (x * (1 - p 0) + (x + 1) - (2 * x) * 1) :=
    ((htail.mul_left x).add (hmean.add hp)).sub (hp.mul_left (2 * x))
  have hle (j : ℕ) : p j * scalarLoss x ((j : ℝ) + 1) ≤
      x * p (j + 1) + (p j * (j : ℝ) + p j) - (2 * x) * p j := by
    have h := mul_le_mul_of_nonneg_left (scalarLoss_le_inv hx (by positivity : 0 < (j : ℝ) + 1))
      (poissonCountMass_nonneg hx j)
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have heq : p j * (x * x * (1 / ((j : ℝ) + 1))) = x * p (j + 1) := by
      have hs : p (j + 1) * ((j : ℝ) + 1) = x * p j := poissonCountMass_succ x j
      apply (mul_right_cancel₀ hj) ∘ Eq.symm
      rw [mul_assoc, hs]
      field_simp
    nlinarith only [h, heq]
  have hsum : Summable (fun j => p j * scalarLoss x ((j : ℝ) + 1)) :=
    hmajor.summable.of_nonneg_of_le (fun j => mul_nonneg (poissonCountMass_nonneg hx j)
      (scalarLoss_nonneg hx (by positivity))) hle
  refine ⟨hsum, ?_⟩
  exact (hsum.tsum_le_tsum hle hmajor.summable).trans
    (hmajor.tsum_eq.le.trans (by nlinarith only [mul_nonneg hx (poissonCountMass_nonneg hx 0)]))

theorem poissonScalarRisk_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    poissonScalarRisk (fun j => (j : ℝ) + 1) x ≤ 1 :=
  (poissonAddOne_summable_and_le hx).2

private noncomputable def actionChange (f : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  f j - ((j : ℝ) + 1) + x * Real.log (((j : ℝ) + 1) / f j)

private theorem actionChange_eq_zero {f : ℕ → ℝ} {x : ℝ} {j : ℕ}
    (hj : f j = (j : ℝ) + 1) : actionChange f x j = 0 := by
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  simp [actionChange, hj, hj']

private theorem scalarLoss_eq_add_one_add_change {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ j, 0 < f j) (hx : 0 ≤ x) (j : ℕ) :
    scalarLoss x (f j) = scalarLoss x ((j : ℝ) + 1) + actionChange f x j := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [scalarLoss, actionChange]
  · have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [scalarLoss, actionChange, Real.log_div hx'.ne' (hf j).ne',
      Real.log_div hx'.ne' hj, Real.log_div hj (hf j).ne']
    ring

/-- Scalar Poisson risk is exactly add-one risk plus the finite
correction for the modified counts. -/
private theorem poissonScalarRisk_eq_add_one_add {M : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 < f j)
    (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1) {x : ℝ} (hx : 0 ≤ x) :
    poissonScalarRisk f x =
      poissonScalarRisk (fun j => (j : ℝ) + 1) x +
        ∑ j ∈ Finset.range M, poissonCountMass x j * actionChange f x j := by
  have hz (j : ℕ) (hj : j ∉ Finset.range M) :
      poissonCountMass x j * actionChange f x j = 0 := by
    rw [actionChange_eq_zero (hmod j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))),
      mul_zero]
  unfold poissonScalarRisk
  simp_rw [scalarLoss_eq_add_one_add_change hf hx, mul_add]
  rw [(poissonAddOne_summable_and_le hx).1.tsum_add (summable_of_ne_finset_zero hz),
    tsum_eq_sum hz]

/-- Above its mode, an intensity times one Poisson count probability decreases. -/
theorem mul_poissonCountMass_le {x r : ℝ} (hr : 0 < r) (hx : r ≤ x)
    (j : ℕ) (hj : (j : ℝ) + 1 ≤ r) :
    x * poissonCountMass x j ≤ r * poissonCountMass r j := by
  have hx₀ := hr.trans_le hx
  have hratio : 0 < x / r := div_pos hx₀ hr
  have hratio1 : 1 ≤ x / r := (le_div_iff₀ hr).2 (by simpa)
  have hlog : Real.log ((x / r)^(j + 1)) ≤ x - r := by
    rw [Real.log_pow, Nat.cast_succ]
    calc
      _ ≤ ((j : ℝ) + 1) * (x / r - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio) (by positivity)
      _ ≤ r * (x / r - 1) := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hratio1)
      _ = _ := by field_simp
  have hpow := (Real.log_le_iff_le_exp (pow_pos hratio _)).mp hlog
  rw [div_pow] at hpow
  have hbound : x^(j + 1) ≤ r^(j + 1) * Real.exp (x - r) := by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hr _)).mp hpow
  calc
    _ = Real.exp (-x) * x^(j + 1) / (j.factorial : ℝ) := by
      unfold poissonCountMass
      rw [pow_succ]
      ring
    _ ≤ Real.exp (-x) * (r^(j + 1) * Real.exp (x - r)) / (j.factorial : ℝ) := by gcongr
    _ = _ := by
      have hExp : Real.exp (-x) * Real.exp (x - r) = Real.exp (-r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_left_comm, hExp]
      unfold poissonCountMass
      rw [pow_succ]
      ring

/-- A finite cutoff check of the Poisson tail suffices for finite modifications
that only lower the shifted count actions. -/
theorem poissonScalarRisk_le_from_cutoff {M : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 < f j)
    (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1)
    {c r x : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hMr : (M : ℝ) ≤ r) (hx : r ≤ x)
    (hlower : ∀ j < M, f j ≤ (j : ℝ) + 1)
    (hlog : ∀ j < M, Real.log (((j : ℝ) + 1) / f j) ≤ c) :
    poissonScalarRisk f x ≤ 1 + c * r * ∑ j ∈ Finset.range M, poissonCountMass r j := by
  have hx₀ : 0 ≤ x := (hr.trans_le hx).le
  rw [poissonScalarRisk_eq_add_one_add hf hmod hx₀, Finset.mul_sum]
  apply add_le_add (poissonScalarRisk_add_one_le hx₀)
  refine Finset.sum_le_sum fun j hj => ?_
  have hjM := Finset.mem_range.mp hj
  have hjr : (j : ℝ) + 1 ≤ r := (by exact_mod_cast hjM : (j : ℝ) + 1 ≤ M).trans hMr
  have hchange : actionChange f x j ≤ c * x := by
    unfold actionChange
    nlinarith only [hlower j hjM, mul_le_mul_of_nonneg_left (hlog j hjM) hx₀]
  calc
    _ ≤ poissonCountMass x j * (c * x) := mul_le_mul_of_nonneg_left hchange
      (poissonCountMass_nonneg hx₀ j)
    _ = c * (x * poissonCountMass x j) := by ring
    _ ≤ c * (r * poissonCountMass r j) := mul_le_mul_of_nonneg_left
      (mul_poissonCountMass_le hr hx j hjr) hc
    _ = _ := by ring

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
