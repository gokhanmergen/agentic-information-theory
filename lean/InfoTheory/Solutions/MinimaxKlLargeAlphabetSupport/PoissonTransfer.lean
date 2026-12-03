import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.Normalization
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Fixed-sample transfer for scalar KL count rules

The exact one-symbol reduction uses the generating polynomial of the
multinomial sample. On bounded intensity intervals, one-sided exponential
tilting compares binomial and Poisson scalar risk. For large intensities, a
uniform bound on finite modifications of add-one is sufficient.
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

theorem poissonCountMass_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ poissonCountMass x j := by unfold poissonCountMass; positivity

theorem poissonCountMass_hasSum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (poissonCountMass x) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨x, hx⟩

private theorem poissonCountMass_succ (x : ℝ) (j : ℕ) :
    poissonCountMass x (j + 1) * ((j : ℝ) + 1) = x * poissonCountMass x j := by
  unfold poissonCountMass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem poissonCountMass_hasSum_mean {x : ℝ} (hx : 0 ≤ x) :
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

/-- The fixed-sample binomial count risk at intensity `x = n * p`. -/
noncomputable def binomialScalarRisk (f : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  binomialCountAverage n (x / n) (fun j => scalarLoss x (f j))

/-- A one-sided Poisson comparison valid even at (x=0) and (x=n). -/
theorem binomialCountMass_le_exp_mul_poisson {n j : ℕ} {x : ℝ}
    (hn : 0 < n) (hj : j ≤ n) (hx : 0 ≤ x) (hxn : x ≤ n) :
    binomialCountMass n (x / n) j ≤
      Real.exp ((j : ℝ) * (x / n)) * poissonCountMass x j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ x / (n : ℝ) := div_nonneg hx hn'.le
  have hp' : x / (n : ℝ) ≤ 1 := (div_le_iff₀ hn').2 (by simpa)
  have hchoose : (n.choose j : ℝ) * (x / n)^j ≤ x^j / (j.factorial : ℝ) := by
    calc
      _ ≤ ((n : ℝ)^j / (j.factorial : ℝ)) * (x / n)^j :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (pow_nonneg hp _)
      _ = _ := by
        rw [div_pow]
        field_simp
  have hbase : 1 - x / (n : ℝ) ≤ Real.exp (-(x / n)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(x / (n : ℝ)))
  have hpower : (1 - x / (n : ℝ))^(n - j) ≤ Real.exp ((j : ℝ) * (x / n) - x) := by
    calc
      _ ≤ Real.exp (-(x / (n : ℝ)))^(n - j) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp') hbase _
      _ = _ := by
        rw [← Real.exp_nat_mul, Nat.cast_sub hj]
        congr 1
        field_simp
        ring
  unfold binomialCountMass poissonCountMass
  calc
    _ ≤ (x^j / (j.factorial : ℝ)) * Real.exp ((j : ℝ) * (x / n) - x) :=
      mul_le_mul hchoose hpower (pow_nonneg (sub_nonneg.mpr hp') _) (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

private theorem poissonCountMass_tilt (x t : ℝ) (j : ℕ) :
    Real.exp ((j : ℝ) * t) * poissonCountMass x j =
      Real.exp (x * Real.exp t - x) * poissonCountMass (x * Real.exp t) j := by
  have hexp : Real.exp (x * Real.exp t - x) * Real.exp (-(x * Real.exp t)) =
      Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold poissonCountMass
  rw [mul_pow, ← Real.exp_nat_mul]
  calc
    _ = (Real.exp (-x) * x ^ j * Real.exp ((j : ℝ) * t)) / (j.factorial : ℝ) := by ring
    _ = _ := by rw [← hexp]; ring

private theorem scalarLoss_mul_intensity_le {t y a : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hy : 0 ≤ y) (ha : 0 < a) :
    scalarLoss (t * y) a ≤ scalarLoss y a + (1 - t) * a := by
  rcases eq_or_lt_of_le hy with rfl | hy'
  · simpa only [mul_zero, scalarLoss, zero_mul, zero_add, sub_zero] using
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht') ha.le)
  have heq : scalarLoss (t * y) a =
      t * scalarLoss y a + (1 - t) * a + (t * y) * Real.log t := by
    unfold scalarLoss
    rw [show t * y / a = t * (y / a) by ring,
      Real.log_mul ht.ne' (div_pos hy' ha).ne']
    ring
  rw [heq]
  have h1 := mul_le_of_le_one_left (scalarLoss_nonneg hy ha) ht'
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hy)
    (Real.log_nonpos ht.le ht')
  linarith only [h1, h2]

theorem poissonScalarRisk_summable {M : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 < f j)
    (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j => poissonCountMass x j * scalarLoss x (f j)) := by
  have hs : Summable (fun j => poissonCountMass x j * actionChange f x j) :=
    summable_of_ne_finset_zero (s := Finset.range M) fun j hj => by
      rw [actionChange_eq_zero (hmod j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))),
        mul_zero]
  exact ((poissonAddOne_summable_and_le hx).1.add hs).congr fun j => by
    rw [scalarLoss_eq_add_one_add_change hf hx, mul_add]

private theorem finite_add_one_action_bound {M : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, 0 < f j) (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, f j ≤ (j : ℝ) + C := by
  let C := 1 + ∑ i ∈ Finset.range M, f i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hf i).le)
  refine ⟨C, by linarith, fun j => ?_⟩
  by_cases hj : j < M
  · have hh := Finset.single_le_sum (fun i _ => (hf i).le) (Finset.mem_range.mpr hj)
    dsimp [C]
    linarith only [hh, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · rw [hmod j (Nat.le_of_not_gt hj)]
    exact add_le_add le_rfl hC

private theorem poissonAverage_action_le {f : ℕ → ℝ} {x C : ℝ} (hx : 0 ≤ x)
    (hf : ∀ j, 0 < f j) (hC : ∀ j, f j ≤ (j : ℝ) + C) :
    Summable (fun j => poissonCountMass x j * f j) ∧
      (∑' j, poissonCountMass x j * f j) ≤ x + C := by
  have hmajor : HasSum (fun j => poissonCountMass x j * ((j : ℝ) + C)) (x + C) := by
    simpa only [mul_add, one_mul] using
      (poissonCountMass_hasSum_mean hx).add ((poissonCountMass_hasSum hx).mul_right C)
  have hle (j : ℕ) : poissonCountMass x j * f j ≤
      poissonCountMass x j * ((j : ℝ) + C) :=
    mul_le_mul_of_nonneg_left (hC j) (poissonCountMass_nonneg hx j)
  have hs := hmajor.summable.of_nonneg_of_le
    (fun j => mul_nonneg (poissonCountMass_nonneg hx j) (hf j).le) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hmajor.summable).trans_eq hmajor.tsum_eq⟩

/-- A Poisson bound transfers to a fixed sample after a small upward shift of
the intensity, plus an explicit action-moment correction. -/
theorem binomialScalarRisk_le_tilt {M n : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 < f j)
    (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1) {x C : ℝ} (hC : ∀ j, f j ≤ (j : ℝ) + C)
    (hn : 0 < n) (hx : 0 ≤ x) (hxn : x ≤ n) :
    let y := x * Real.exp (x / n)
    binomialScalarRisk f n x ≤ Real.exp (y - x) *
      (poissonScalarRisk f y + (1 - Real.exp (-(x / n))) * (y + C)) := by
  let y := x * Real.exp (x / n)
  let t := Real.exp (-(x / n))
  change binomialScalarRisk f n x ≤ Real.exp (y - x) *
    (poissonScalarRisk f y + (1 - t) * (y + C))
  have hy : 0 ≤ y := mul_nonneg hx (Real.exp_nonneg _)
  have ht : 0 < t := Real.exp_pos _
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx (Nat.cast_nonneg _)))
  have heq : t * y = x := by
    dsimp only [t, y]
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsumLoss := poissonScalarRisk_summable hf hmod hy
  obtain ⟨hsumAction, hAction⟩ := poissonAverage_action_le hy hf hC
  have hsum : Summable (fun j => poissonCountMass y j *
      (scalarLoss y (f j) + (1 - t) * f j)) := by
    simpa only [mul_add, mul_left_comm] using hsumLoss.add (hsumAction.mul_left (1 - t))
  unfold binomialScalarRisk binomialCountAverage
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (Real.exp (y - x) * poissonCountMass y j) *
        (scalarLoss y (f j) + (1 - t) * f j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hmass := binomialCountMass_le_exp_mul_poisson hn
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx hxn
      rw [poissonCountMass_tilt] at hmass
      have hsc := scalarLoss_mul_intensity_le ht ht' hy (hf j)
      rw [heq] at hsc
      exact mul_le_mul hmass hsc (scalarLoss_nonneg hx (hf j))
        (mul_nonneg (Real.exp_nonneg _) (poissonCountMass_nonneg hy j))
    _ ≤ Real.exp (y - x) * ∑' j, poissonCountMass y j *
        (scalarLoss y (f j) + (1 - t) * f j) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ =>
        mul_nonneg (poissonCountMass_nonneg hy j) (add_nonneg (scalarLoss_nonneg hy (hf j))
          (mul_nonneg (sub_nonneg.mpr ht') (hf j).le)))) (Real.exp_nonneg _)
    _ = Real.exp (y - x) * (poissonScalarRisk f y +
        (1 - t) * (∑' j, poissonCountMass y j * f j)) := by
      congr 1
      simp_rw [mul_add, mul_left_comm (poissonCountMass y _)]
      rw [hsumLoss.tsum_add (hsumAction.mul_left (1 - t)), tsum_mul_left]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAction (sub_nonneg.mpr ht')))
      (Real.exp_nonneg _)

/-- The add-one fixed-sample scalar risk is bounded at all intensities. -/
theorem binomialScalarRisk_add_one_le {n : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 ≤ x) (hxn : x ≤ n) :
    binomialScalarRisk (fun j => (j : ℝ) + 1) n x ≤ 1 := by
  let p := x / (n : ℝ)
  let E := binomialCountAverage n p (fun j => 1 / ((j : ℝ) + 1))
  have hp₀ : 0 ≤ p := div_nonneg hx (Nat.cast_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp₁ : p ≤ 1 := (div_le_iff₀ hn').2 (by simpa)
  have hxp : (n : ℝ) * p = x := by dsimp [p]; field_simp
  have hE₀ : 0 ≤ E := Finset.sum_nonneg fun j _ =>
    mul_nonneg (binomialCountMass_nonneg hp₀ hp₁) (by positivity)
  have hE : x * E ≤ 1 := by
    calc
      _ ≤ ((n : ℝ) + 1) * p * E := by
        apply mul_le_mul_of_nonneg_right _ hE₀
        linarith only [hxp, hp₀]
      _ = 1 - (1 - p)^(n + 1) := binomialCountAverage_inv_succ n p
      _ ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp₁) _)
  have hmean := binomialCountAverage_mean n p
  rw [hxp] at hmean
  have hcalc :
      (∑ j ∈ Finset.range (n+1), binomialCountMass n p j *
        (x*x*(1/((j:ℝ)+1)) + ((j:ℝ)+1) - 2*x)) =
          x*x*E + binomialCountAverage n p (fun j => (j : ℝ)) + 1 - 2*x := by
    calc
      _ = ∑ j ∈ Finset.range (n+1), ((x*x) * (binomialCountMass n p j * (1/((j:ℝ)+1))) +
          binomialCountMass n p j * (j : ℝ) + binomialCountMass n p j -
          (2*x) * binomialCountMass n p j) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          binomialCountMass_sum, mul_one, E, binomialCountAverage]
  unfold binomialScalarRisk binomialCountAverage
  refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (scalarLoss_le_inv hx (by positivity)) (binomialCountMass_nonneg hp₀ hp₁))).trans ?_
  rw [hcalc, hmean]
  nlinarith only [mul_le_mul_of_nonneg_left hE hx]

private theorem binomialScalarRisk_bounded {M : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, 0 < f j) (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1) :
    ∃ D : ℝ, ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 ≤ x → x ≤ n → binomialScalarRisk f n x ≤ D := by
  let cap (j : ℕ) : ℝ := |f j - ((j : ℝ) + 1)| +
    |Real.log (((j : ℝ) + 1) / f j)| * (Real.exp j * ((j : ℝ) + 1))
  refine ⟨1 + ∑ j ∈ Finset.range M, cap j, fun n hn x hx hxn => ?_⟩
  let p : ℝ := x / n
  have hp₀ : 0 ≤ p := div_nonneg hx (Nat.cast_nonneg _)
  have hp₁ : p ≤ 1 := (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).2 (by simpa)
  have hCap₀ (j : ℕ) : 0 ≤ cap j := by dsimp [cap]; positivity
  have hP (j : ℕ) : poissonCountMass x j ≤ 1 := by
    have h := poissonCountMass_hasSum hx
    exact (h.summable.le_tsum j (fun i _ => poissonCountMass_nonneg hx i)).trans_eq h.tsum_eq
  have hW (j : ℕ) (hj : j ≤ n) :
      x * binomialCountMass n p j ≤ Real.exp j * ((j : ℝ) + 1) := by
    calc
      _ ≤ x * (Real.exp ((j : ℝ) * p) * poissonCountMass x j) :=
        mul_le_mul_of_nonneg_left (binomialCountMass_le_exp_mul_poisson hn hj hx hxn) hx
      _ = Real.exp ((j : ℝ) * p) * (poissonCountMass x (j+1) * ((j : ℝ) + 1)) := by
        rw [poissonCountMass_succ]
        ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hp₁))
        (mul_le_of_le_one_left (by positivity) (hP _))
        (mul_nonneg (poissonCountMass_nonneg hx _) (by positivity)) (Real.exp_nonneg _)
  have hBound (j : ℕ) (hj : j ≤ n) :
      binomialCountMass n p j * actionChange f x j ≤ if j < M then cap j else 0 := by
    split_ifs with h
    · have hm₀ : 0 ≤ binomialCountMass n p j := binomialCountMass_nonneg hp₀ hp₁
      have h1 : binomialCountMass n p j * (f j - ((j : ℝ) + 1)) ≤ |f j - ((j : ℝ) + 1)| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hm₀).trans
          (mul_le_of_le_one_left (abs_nonneg _) (binomialCountMass_le_one hp₀ hp₁))
      have h2 : (x * binomialCountMass n p j) * Real.log (((j : ℝ) + 1) / f j) ≤
          (Real.exp j * ((j : ℝ) + 1)) * |Real.log (((j : ℝ) + 1) / f j)| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hx hm₀)).trans
          (mul_le_mul_of_nonneg_right (hW j hj) (abs_nonneg _))
      dsimp only [actionChange, cap]
      nlinarith only [h1, h2]
    · rw [actionChange_eq_zero (hmod j (Nat.le_of_not_gt h)), mul_zero]
  have hRest :
      (∑ j ∈ Finset.range (n+1), binomialCountMass n p j * actionChange f x j) ≤
        ∑ j ∈ Finset.range M, cap j := by
    refine (Finset.sum_le_sum (fun j hj => hBound j (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj)))).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun j _ _ => hCap₀ j)
  have hBase := binomialScalarRisk_add_one_le hn hx hxn
  unfold binomialScalarRisk binomialCountAverage at hBase ⊢
  simp_rw [scalarLoss_eq_add_one_add_change hf hx, mul_add]
  rw [Finset.sum_add_distrib]
  exact add_le_add hBase hRest

/-- A Poisson affine bound gives arbitrarily small additive slack on each
bounded intensity interval for all sufficiently large fixed sample sizes. -/
theorem eventually_binomialScalarRisk_le_on_bounded {M : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, 0 < f j) (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1)
    {A B R ε : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hε : 0 < ε)
    (hPo : ∀ x : ℝ, 0 ≤ x → poissonScalarRisk f x ≤ A + B*x) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x : ℝ, 0 ≤ x → x ≤ n → x ≤ R →
      binomialScalarRisk f n x ≤ A + B*x + ε := by
  obtain ⟨C, hC, hfC⟩ := finite_add_one_action_bound hf hmod
  let q (n : ℕ) : ℝ := R / n
  let d (n : ℕ) : ℝ := R * (Real.exp (q n) - 1)
  let err (n : ℕ) : ℝ :=
    (Real.exp (d n) - 1) * (A + B*R) +
      Real.exp (d n) * (B*d n + q n*(R+d n+C))
  have hq_lim : Tendsto q atTop (𝓝 0) := by
    simpa only [q, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp hq_lim
    simpa only [d, Function.comp_def, Real.exp_zero, sub_self, mul_zero] using
      (hExp.sub_const 1).const_mul R
  have hed_lim : Tendsto (fun n => Real.exp (d n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hd_lim
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1 := (hed_lim.sub_const 1).mul_const (A + B*R)
    have h2 := hed_lim.mul ((hd_lim.const_mul B).add
      (hq_lim.mul ((hd_lim.const_add R).add_const C)))
    simpa only [err, sub_self, zero_mul, mul_zero, zero_add, add_zero] using h1.add h2
  filter_upwards [eventually_gt_atTop (0 : ℕ), herr_lim.eventually (gt_mem_nhds hε)]
    with n hn herr
  refine ⟨hn, fun x hx hxn hxR => ?_⟩
  let y := x * Real.exp (x / n)
  let t := Real.exp (-(x / n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 ≤ y := mul_nonneg hx (Real.exp_nonneg _)
  have hp : 0 ≤ x / (n : ℝ) := div_nonneg hx hn'.le
  have hpq : x / (n : ℝ) ≤ q n := div_le_div_of_nonneg_right hxR hn'.le
  have hd0 : 0 ≤ d n := mul_nonneg hR
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hp.trans hpq)))
  have hyx : y - x ≤ d n := by
    have hxp := mul_le_mul hxR
      (sub_le_sub_right (Real.exp_le_exp.mpr hpq) 1)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hp)) hR
    dsimp only [y, d]
    nlinarith only [hxp]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have htq : 1 - t ≤ q n := by
    have h := Real.add_one_le_exp (-(x / (n : ℝ)))
    dsimp only [t]
    linarith only [h, hpq]
  have hLoss0 : 0 ≤ poissonScalarRisk f y := by
    unfold poissonScalarRisk
    exact tsum_nonneg fun j => mul_nonneg (poissonCountMass_nonneg hy j)
      (scalarLoss_nonneg hy (hf j))
  have hbnd : poissonScalarRisk f y + (1-t)*(y+C) ≤
      (A+B*x) + (B*d n + q n*(R+d n+C)) := by
    have h1 := hPo y hy
    have h2 := mul_le_mul_of_nonneg_left hyx hB
    have h3 : (1-t)*(y+C) ≤ q n*(R+d n+C) :=
      mul_le_mul htq (by linarith only [hyx, hxR]) (by linarith) (hp.trans hpq)
    linarith only [h1, h2, h3]
  have hErr : err n < ε := herr
  calc
    _ ≤ Real.exp (y-x) * (poissonScalarRisk f y + (1-t)*(y+C)) :=
      binomialScalarRisk_le_tilt hf hmod hfC hn hx hxn
    _ ≤ Real.exp (d n) * ((A+B*x) + (B*d n + q n*(R+d n+C))) :=
      mul_le_mul (Real.exp_le_exp.mpr hyx) hbnd
        (add_nonneg hLoss0 (mul_nonneg ht0 (add_nonneg hy hC))) (Real.exp_nonneg _)
    _ = A+B*x + ((Real.exp (d n)-1)*(A+B*x) +
          Real.exp (d n)*(B*d n + q n*(R+d n+C))) := by ring
    _ ≤ A+B*x + err n := by
      unfold err
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxR hB))
          (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd0))) le_rfl)
    _ ≤ _ := add_le_add le_rfl hErr.le

/-- Transfer the affine majorant on the whole fixed-sample intensity range.
Positive slack in the slope absorbs the bounded high-intensity risk. -/
theorem eventually_binomialScalarRisk_le_of_poisson_affine {M : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, 0 < f j) (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1)
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hPo : ∀ x : ℝ, 0 ≤ x → poissonScalarRisk f x ≤ A+B*x) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x : ℝ, 0 ≤ x → x ≤ n →
      binomialScalarRisk f n x ≤ (A+ε) + (B+ε)*x := by
  obtain ⟨D, hD⟩ := binomialScalarRisk_bounded hf hmod
  let R := 1 + max D 0 / ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDR : D ≤ ε * R := by
    have h : ε * R = ε + max D 0 := by dsimp [R]; field_simp
    rw [h]
    linarith only [le_max_left D (0 : ℝ), hε]
  filter_upwards [eventually_binomialScalarRisk_le_on_bounded hf hmod hB hR hε hPo]
    with n hn
  refine ⟨hn.1, fun x hx hxn => ?_⟩
  by_cases hxR : x ≤ R
  · have hp := hn.2 x hx hxn hxR
    nlinarith only [hp, mul_nonneg hε.le hx]
  · have h := hD n hn.1 x hx hxn
    nlinarith only [h, hDR, mul_le_mul_of_nonneg_left (le_of_not_ge hxR) hε.le,
      hA, hε.le, mul_nonneg hB hx]

/-- Transfer an affine Poisson scalar-risk majorant to the exact frozen minimax
risk for 2n letters, with arbitrary slack in nats. -/
theorem eventually_minimaxKLRisk_two_le_of_poisson_affine {M : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, 0 < f j) (hmod : ∀ j, M ≤ j → f j = (j : ℝ) + 1)
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hPo : ∀ x : ℝ, 0 ≤ x → poissonScalarRisk f x ≤ A+B*x) :
    ∀ᶠ n : ℕ in atTop, minimaxKLRisk (2*n) n ≤ (2*A+B+ε) / Real.log 2 := by
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_binomialScalarRisk_le_of_poisson_affine hf hmod hA hB he hPo]
    with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hmin := minimaxKLRisk_le_of_affine_count_risk (k := 2*n)
    (Nat.mul_pos (by decide) hn.1) hn.1 f hf (A+e) (B+e) fun P a => by
      have hp := P.nonneg a
      have hp1 := InfoTheory.Bridge.pmf_le_one P a
      rw [countOcc_average_eq_binomial P a (fun j => scalarLoss ((n : ℝ) * P.pmf a) (f j))]
      have h := hn.2 ((n : ℝ) * P.pmf a) (mul_nonneg hn'.le hp)
        (mul_le_of_le_one_right hn'.le hp1)
      have hs : (n : ℝ) * P.pmf a / n = P.pmf a := by field_simp
      simpa only [binomialScalarRisk, hs] using h
  refine hmin.trans_eq ?_
  push_cast
  dsimp [e]
  field_simp
  ring

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
