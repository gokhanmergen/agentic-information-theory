import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

private noncomputable def logLower (x : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ range n, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1)

private noncomputable def logUpper (x : ℝ) (n : ℕ) : ℝ :=
  logLower x n + 2 * ((x - 1) / (x + 1)) ^ (2 * n + 1) / (1 - ((x - 1) / (x + 1)) ^ 2)

private lemma log_interval {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    logLower x n ≤ Real.log x ∧ Real.log x ≤ logUpper x n := by
  let y := (x - 1) / (x + 1)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx) (by linarith)
  have hy' : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 + y) / (1 - y) = x := by
    dsimp [y]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hy hy' n
  have hupp := Real.log_div_le_sum_range_add hy hy' n
  rw [he] at hlow hupp
  change 2 * (∑ i ∈ range n, y ^ (2 * i + 1) / (2 * i + 1)) ≤ _ ∧
    _ ≤ 2 * (∑ i ∈ range n, y ^ (2 * i + 1) / (2 * i + 1)) +
      2 * y ^ (2 * n + 1) / (1 - y ^ 2)
  constructor
  · linarith
  · rw [mul_div_assoc 2 (y ^ (2 * n + 1))]
    linarith

private lemma log_two_interval :
    (69314718055 : ℝ) / 10 ^ 11 < Real.log 2 ∧ Real.log 2 < 69314718057 / 10 ^ 11 := by
  obtain ⟨hl, hu⟩ := log_interval (x := 2) (by norm_num) 12
  norm_num [logLower, logUpper, sum_range_succ] at hl hu
  constructor <;> linarith

private lemma log_three_interval :
    (109861228865 : ℝ) / 10 ^ 11 < Real.log 3 ∧ Real.log 3 < 109861228868 / 10 ^ 11 := by
  obtain ⟨hl, hu⟩ := log_interval (x := 3 / 2) (by norm_num) 9
  have he : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  norm_num [logLower, logUpper, sum_range_succ] at hl hu
  constructor <;> linarith [log_two_interval.1, log_two_interval.2]

private lemma entropy_lt_cert {b R u v : ℝ} (hb : 0 < b) (hb' : b < 1)
    (Rpos : 0 < R) (hu : Real.log (2 / b) ≤ u) (hv : Real.log (1 / (1 - b)) ≤ v)
    (hexact : b * u + (1 - b) * v < R * (109861228865 / 10 ^ 11)) :
    ternaryEntropy b < R := by
  unfold ternaryEntropy
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have he : Real.log (b / 2) = -Real.log (2 / b) := by rw [← Real.log_inv, inv_div]
  have he' : Real.log (1 - b) = -Real.log (1 / (1 - b)) := by rw [one_div, Real.log_inv, neg_neg]
  rw [he, he']
  linarith [mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hb'.le),
    mul_lt_mul_of_pos_left log_three_interval.1 Rpos]

private lemma profile_margin_cert {b δ : ℝ} (hb : 0 < b) (hb' : b < 1)
    (h : (2 - 3 * δ - b) ^ 2 < 4 * (2 * (1 - b) * b)) :
    2 - 3 * δ < ballProfile b := by
  unfold ballProfile
  have hnon : 0 ≤ 2 * (1 - b) * b := by
    have : 0 ≤ 1 - b := sub_nonneg.mpr hb'.le
    positivity
  have hh := Real.sq_sqrt hnon
  have hs := Real.sqrt_nonneg (2 * (1 - b) * b)
  by_contra! hle
  have hn := sq_le_sq₀ (show 0 ≤ 2 * Real.sqrt (2 * (1 - b) * b) by positivity)
    (show 0 ≤ 2 - 3 * δ - b by linarith) |>.mpr (show 2 * Real.sqrt (2 * (1 - b) * b) ≤
      2 - 3 * δ - b by linarith)
  nlinarith

private lemma log_scaled_upper {x y : ℝ} (k n : ℕ) (hx : x = (2 : ℝ) ^ k * y) (hy : 1 ≤ y) :
    Real.log x ≤ (k : ℝ) * (69314718057 / 10 ^ 11) + logUpper y n := by
  rw [hx, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left log_two_interval.2.le (by positivity))
    (log_interval hy n).2

/-- Exact scalar inequalities for the half rate certificate. -/
theorem half_certificate :
    2 - 3 * (3497 / 10000 : ℝ) < ballProfile (201 / 2000) ∧
    ternaryEntropy (201 / 2000) < (901 / 2500) ∧
    (3497 / 10000 : ℝ) * Real.log 2 < (2 * (901 / 2500) - (1 / 2)) * Real.log 3 ∧
    (901 / 2500 : ℝ) * (Real.log 3 / Real.log 2) < (5713 / 10000) := by
  have hx : Real.log (2 / (201 / 2000 : ℝ)) ≤ (299074475 : ℝ) / 10 ^ 8 := by
    have h := log_scaled_upper (x := 2 / (201 / 2000 : ℝ)) (y := 250 / 201) 4 10
      (by norm_num) (by norm_num)
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  have hy : Real.log (1 / (1 - (201 / 2000 : ℝ))) ≤ (10591624 : ℝ) / 10 ^ 8 := by
    have h := (log_interval (x := 1 / (1 - (201 / 2000 : ℝ))) (by norm_num) 8).2
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  refine ⟨profile_margin_cert (by norm_num) (by norm_num) (by norm_num),
    entropy_lt_cert (by norm_num) (by norm_num) (by norm_num) hx hy (by norm_num), ?_, ?_⟩
  · linarith [log_three_interval.1, log_two_interval.2]
  · rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [log_three_interval.2, log_two_interval.1]

/-- Exact scalar inequalities for the dimension 052 rate certificate. -/
theorem dimension_052_certificate :
    2 - 3 * (3447 / 10000 : ℝ) < ballProfile (324 / 3125) ∧
    ternaryEntropy (324 / 3125) < (461 / 1250) ∧
    (3447 / 10000 : ℝ) * Real.log 2 < (2 * (461 / 1250) - (13 / 25)) * Real.log 3 ∧
    (461 / 1250 : ℝ) * (Real.log 3 / Real.log 2) < (2923 / 5000) := by
  have hx : Real.log (2 / (324 / 3125 : ℝ)) ≤ (295959324 : ℝ) / 10 ^ 8 := by
    have h := log_scaled_upper (x := 2 / (324 / 3125 : ℝ)) (y := 3125 / 2592) 4 10
      (by norm_num) (by norm_num)
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  have hy : Real.log (1 / (1 - (324 / 3125 : ℝ))) ≤ (10945780 : ℝ) / 10 ^ 8 := by
    have h := (log_interval (x := 1 / (1 - (324 / 3125 : ℝ))) (by norm_num) 8).2
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  refine ⟨profile_margin_cert (by norm_num) (by norm_num) (by norm_num),
    entropy_lt_cert (by norm_num) (by norm_num) (by norm_num) hx hy (by norm_num), ?_, ?_⟩
  · linarith [log_three_interval.1, log_two_interval.2]
  · rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [log_three_interval.2, log_two_interval.1]

/-- Exact scalar inequalities for the density one sixth rate certificate. -/
theorem density_one_sixth_certificate :
    2 - 3 * (6889 / 20000 : ℝ) < ballProfile (649 / 6250) ∧
    ternaryEntropy (649 / 6250) < (7381 / 20000) ∧
    (6889 / 20000 : ℝ) * Real.log 2 < (7381 / 20000) * Real.log 3 - (1 / 6) ∧
    (7381 / 20000 : ℝ) * (Real.log 3 / Real.log 2) < (11699 / 20000) := by
  have hx : Real.log (2 / (649 / 6250 : ℝ)) ≤ (295805122 : ℝ) / 10 ^ 8 := by
    have h := log_scaled_upper (x := 2 / (649 / 6250 : ℝ)) (y := 3125 / 2596) 4 10
      (by norm_num) (by norm_num)
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  have hy : Real.log (1 / (1 - (649 / 6250 : ℝ))) ≤ (10963633 : ℝ) / 10 ^ 8 := by
    have h := (log_interval (x := 1 / (1 - (649 / 6250 : ℝ))) (by norm_num) 8).2
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  refine ⟨profile_margin_cert (by norm_num) (by norm_num) (by norm_num),
    entropy_lt_cert (by norm_num) (by norm_num) (by norm_num) hx hy (by norm_num), ?_, ?_⟩
  · linarith [log_three_interval.1, log_two_interval.2]
  · rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [log_three_interval.2, log_two_interval.1]

/-- Exact scalar inequalities for the density one twentieth rate certificate. -/
theorem density_one_twentieth_certificate :
    2 - 3 * (19579 / 50000 : ℝ) < ballProfile (1899 / 25000) ∧
    ternaryEntropy (1899 / 25000) < (1463 / 5000) ∧
    (19579 / 50000 : ℝ) * Real.log 2 < (1463 / 5000) * Real.log 3 - (1 / 20) ∧
    (1463 / 5000 : ℝ) * (Real.log 3 / Real.log 2) < (2319 / 5000) := by
  have hx : Real.log (2 / (1899 / 25000 : ℝ)) ≤ (327069559 : ℝ) / 10 ^ 8 := by
    have h := log_scaled_upper (x := 2 / (1899 / 25000 : ℝ)) (y := 3125 / 1899) 4 10
      (by norm_num) (by norm_num)
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  have hy : Real.log (1 / (1 - (1899 / 25000 : ℝ))) ≤ (7899993 : ℝ) / 10 ^ 8 := by
    have h := (log_interval (x := 1 / (1 - (1899 / 25000 : ℝ))) (by norm_num) 8).2
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  refine ⟨profile_margin_cert (by norm_num) (by norm_num) (by norm_num),
    entropy_lt_cert (by norm_num) (by norm_num) (by norm_num) hx hy (by norm_num), ?_, ?_⟩
  · linarith [log_three_interval.1, log_two_interval.2]
  · rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [log_three_interval.2, log_two_interval.1]

/-- Exact scalar inequalities for the dense rate certificate. -/
theorem dense_certificate :
    2 - 3 * (439407 / 1000000 : ℝ) < ballProfile (20907 / 400000) ∧
    ternaryEntropy (20907 / 400000) < (439407 / 2000000) ∧
    (439407 / 2000000 : ℝ) * (Real.log 3 / Real.log 2) < (174111 / 500000) := by
  have hx : Real.log (2 / (20907 / 400000 : ℝ)) ≤ (364452771 : ℝ) / 10 ^ 8 := by
    have h := log_scaled_upper (x := 2 / (20907 / 400000 : ℝ)) (y := 25000 / 20907) 5 10
      (by norm_num) (by norm_num)
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  have hy : Real.log (1 / (1 - (20907 / 400000 : ℝ))) ≤ (5368300 : ℝ) / 10 ^ 8 := by
    have h := (log_interval (x := 1 / (1 - (20907 / 400000 : ℝ))) (by norm_num) 8).2
    norm_num [logUpper, logLower, sum_range_succ] at h
    linarith
  refine ⟨profile_margin_cert (by norm_num) (by norm_num) (by norm_num),
    entropy_lt_cert (by norm_num) (by norm_num) (by norm_num) hx hy (by norm_num), ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith [log_three_interval.2, log_two_interval.1]

/-- The largest of the four sparse bounds is strictly below the Elias rate. -/
theorem sparse_threshold_lt_elias :
    (58495 : ℝ) / 100000 < Real.log (3 / 2) / Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num),
    lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith [log_two_interval.2, log_three_interval.1]

end InfoTheory.PaperProofs.TrifferentFourierLP
