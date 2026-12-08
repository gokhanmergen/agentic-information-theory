import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open scoped BigOperators

noncomputable def planeOrder (q : ℝ) : ℝ := q^2 + q + 1

/-- Argument of the logarithm in the spectral entropy estimate. -/
noncomputable def spectralTerm (q c : ℝ) : ℝ :=
  (q + 1) * (planeOrder q) ^ (1 - 2 * c) + q ^ (1 - c)

noncomputable def spectralDenominator (q l : ℝ) : ℝ :=
  (1 + l) * (Real.log (planeOrder q * (q + 1)) -
    Real.log (spectralTerm q (1 / (1 + l))))

/-- Scalar upper bound of Claim 5. The change from base two to natural logs cancels. -/
noncomputable def spectralBound (q l : ℝ) : ℝ :=
  ((1 + l) * Real.log (planeOrder q) + Real.log (spectralTerm q ((1 + l) / 2))) /
    spectralDenominator q l

private theorem rpow_lt_of_pow_lt {x y a : ℝ} {n : ℕ} {k : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (he : a * n = k)
    (h : x ^ k < y ^ n) : x ^ a < y := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx.le _) hy.le
    (show (0 : ℝ) < n by exact_mod_cast hn)).mp
  rwa [← Real.rpow_mul hx.le, he, Real.rpow_intCast, Real.rpow_natCast]

private noncomputable def logSeries (y : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 10, y ^ (2 * i + 1) / (2 * i + 1)

private noncomputable def logRemainder (y : ℝ) : ℝ :=
  2 * y ^ 21 / (1 - y^2)

private theorem logScaled {x y : ℝ} (k : ℕ) (hy : 1 ≤ y) (hxy : x = (2 : ℝ)^k * y) :
    k * (0.6931471803 : ℝ) + logSeries ((y - 1) / (y + 1)) ≤ Real.log x ∧
    Real.log x ≤ k * (0.6931471808 : ℝ) +
      logSeries ((y - 1) / (y + 1)) + logRemainder ((y - 1) / (y + 1)) := by
  let z := (y - 1) / (y + 1)
  have h₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have h₁ : z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hz : (1 + z) / (1 - z) = y := by
    dsimp [z]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div h₀ h₁ 10
  have hupp := Real.log_div_le_sum_range_add h₀ h₁ 10
  rw [hz] at hlow hupp
  rw [hxy, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  constructor
  · have h := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0 : ℝ) ≤ k by positivity)
    change k * (0.6931471803 : ℝ) + logSeries z ≤ _
    unfold logSeries
    linarith
  · dsimp [logSeries, logRemainder] at *
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0 : ℝ) ≤ k by positivity)
    rw [mul_div_assoc 2 (z ^ 21)] at *
    linarith

private theorem finishCertificate {q l K A B M E : ℝ} (hl : 0 < 1 + l) (hK : 0 < K)
    (hM : Real.log (planeOrder q) ≤ M) (hE : E ≤ Real.log (planeOrder q * (q + 1)))
    (hA : Real.log (spectralTerm q ((1 + l) / 2)) ≤ A)
    (hB : Real.log (spectralTerm q (1 / (1 + l))) ≤ B)
    (hden : B < E) (hcheck : (1 + l) * M + A < K * ((1 + l) * (E - B))) :
    0 < spectralDenominator q l ∧ spectralBound q l < K := by
  have hd : (1 + l) * (E - B) ≤ spectralDenominator q l := by
    apply mul_le_mul_of_nonneg_left _ hl.le
    linarith
  have hpos := (mul_pos hl (sub_pos.mpr hden)).trans_le hd
  refine ⟨hpos, (div_lt_iff₀ hpos).mpr ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hM hl.le) hA).trans_lt
    (hcheck.trans_le (mul_le_mul_of_nonneg_left hd hK.le))

/-- Exact rational certificate for the finite scalar upper bound at order seven. -/
theorem spectralCertificate_seven :
    0 < spectralDenominator 7 (1 / 2) ∧ spectralBound 7 (1 / 2) < 9924 / 10000 := by
  have h₁ : (57 : ℝ) ^ (-1 / 2 : ℝ) < 13245324 / 10^8 :=
    rpow_lt_of_pow_lt (n := 2) (k := -1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₂ : (7 : ℝ) ^ (1 / 4 : ℝ) < 162657657 / 10^8 :=
    rpow_lt_of_pow_lt (n := 4) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₃ : (57 : ℝ) ^ (-1 / 3 : ℝ) < 25984143 / 10^8 :=
    rpow_lt_of_pow_lt (n := 3) (k := -1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₄ : (7 : ℝ) ^ (1 / 3 : ℝ) < 191293119 / 10^8 :=
    rpow_lt_of_pow_lt (n := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hA : spectralTerm 7 ((1 + 1 / 2) / 2) ≤ 268620249 / 10^8 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 7 (1 / (1 + 1 / 2)) ≤ 399166263 / 10^8 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 57) (y := 57 / 32) 5 (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 456) (y := 57 / 32) 8 (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 268620249 / 10^8) (y := 268620249 / (2 * 10^8)) 1
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 399166263 / 10^8) (y := 399166263 / (2 * 10^8)) 1
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  refine finishCertificate (M := 4.043052) (E := 6.122492) (A := 0.988129) (B := 1.384209)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · norm_num [planeOrder]
    linarith
  · norm_num [planeOrder]
    linarith
  · have hp : 0 < spectralTerm 7 ((1 + 1 / 2) / 2) := by unfold spectralTerm planeOrder; positivity
    exact (Real.log_le_log hp hA).trans (by linarith)
  · have hp : 0 < spectralTerm 7 (1 / (1 + 1 / 2)) := by unfold spectralTerm planeOrder; positivity
    exact (Real.log_le_log hp hB).trans (by linarith)

/-- Exact rational certificate for the finite scalar upper bound at order 128. -/
theorem spectralCertificate_128 :
    0 < spectralDenominator 128 (21 / 50) ∧ spectralBound 128 (21 / 50) < 8680 / 10000 := by
  have h₁ : (16513 : ℝ) ^ (-21 / 50 : ℝ) < 1692440 / 10^8 :=
    rpow_lt_of_pow_lt (n := 50) (k := -21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₂ : (128 : ℝ) ^ (29 / 100 : ℝ) < 408404851 / 10^8 :=
    rpow_lt_of_pow_lt (n := 100) (k := 29) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₃ : (16513 : ℝ) ^ (-29 / 71 : ℝ) < 1893329 / 10^8 :=
    rpow_lt_of_pow_lt (n := 71) (k := -29) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h₄ : (128 : ℝ) ^ (21 / 71 : ℝ) < 420009668 / 10^8 :=
    rpow_lt_of_pow_lt (n := 71) (k := 21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hA : spectralTerm 128 ((1 + 21 / 50) / 2) ≤ 626729611 / 10^8 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 128 (1 / (1 + 21 / 50)) ≤ 664249109 / 10^8 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 16513) (y := 16513 / 16384) 14 (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 2130177) (y := 2130177 / 2097152) 21 (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 626729611 / 10^8) (y := 626729611 / (4 * 10^8)) 2
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 664249109 / 10^8) (y := 664249109 / (4 * 10^8)) 2
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  refine finishCertificate (M := 9.711904) (E := 14.571715) (A := 1.835346) (B := 1.893488)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · norm_num [planeOrder]
    linarith
  · norm_num [planeOrder]
    linarith
  · have hp : 0 < spectralTerm 128 ((1 + 21 / 50) / 2) := by unfold spectralTerm planeOrder; positivity
    exact (Real.log_le_log hp hA).trans (by linarith)
  · have hp : 0 < spectralTerm 128 (1 / (1 + 21 / 50)) := by unfold spectralTerm planeOrder; positivity
    exact (Real.log_le_log hp hB).trans (by linarith)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
