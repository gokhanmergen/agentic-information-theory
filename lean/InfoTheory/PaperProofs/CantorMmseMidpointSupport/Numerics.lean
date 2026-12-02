import Mathlib

/-!
# Exact numerics for the `M ≥ 22` midpoint failure (L7)

All bounds are derived from `Real.exp_one_lt_d9` and exact integer/rational comparisons
(`norm_num`); no floating point is trusted.

* `exp_seven_tenths_le`: `e^{7/10} ≤ 2.0138`, from `e^7 < 2.7182818286^7 ≤ 2.0138^{10}`.
* `closedForm_gt`: `(7/5) e^{-7/10} / √(12/5) > 48/107` (`= 0.44859…`; true value `0.448762…`).
  This is the value `s e^{-s/2}/√(1+s)` of the Rademacher lower bound (Lemma 3) at `s = 7/5`.
* `log_two_div_log_lt_of_22_le`: `ln 2 / ln M < 24/107` for `M ≥ 22`, from `2^{107} < 22^{24}`.
* `log_two_div_log_lt_of_5_le`: `ln 2 / ln M < 4/9` for `M ≥ 5`, from `2^9 < 5^4`.
-/

open Real

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

lemma exp_seven_tenths_le : rexp (7 / 10) ≤ 20138 / 10000 := by
  have h7 : rexp (7 / 10) ^ 10 = rexp 1 ^ 7 := by
    rw [← Real.exp_nat_mul, Real.exp_one_pow]; norm_num
  have hlt : rexp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 := by
    gcongr; exact Real.exp_one_lt_d9
  have hle : rexp (7 / 10) ^ 10 ≤ (20138 / 10000 : ℝ) ^ 10 := by
    rw [h7]; refine hlt.le.trans ?_; norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hle

/-- The closed-form Rademacher bound at `s = 7/5` exceeds `48/107`. -/
lemma closedForm_gt :
    (48 / 107 : ℝ) < 7 / 5 * rexp (-(7 / 5) / 2) / √(1 + 7 / 5) := by
  have hE := exp_seven_tenths_le
  have hx : rexp (-(7 / 5) / 2) * rexp (7 / 10) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hxpos : 0 < rexp (-(7 / 5) / 2) := Real.exp_pos _
  have hq : √(1 + 7 / 5 : ℝ) < 15495 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hqpos : 0 < √(1 + 7 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hqpos]
  have hx' : 1 ≤ rexp (-(7 / 5) / 2) * (20138 / 10000) := by
    rw [← hx]; exact mul_le_mul_of_nonneg_left hE hxpos.le
  nlinarith

lemma log_two_div_log_lt_of_22_le {M : ℕ} (hM : 22 ≤ M) :
    Real.log 2 / Real.log M < 24 / 107 := by
  have h22 : (22 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog22 : 0 < Real.log 22 := Real.log_pos (by norm_num)
  have hmono : Real.log 22 ≤ Real.log M := Real.log_le_log (by norm_num) h22
  have hkey : 107 * Real.log 2 < 24 * Real.log 22 := by
    have : Real.log ((2 : ℝ) ^ 107) < Real.log ((22 : ℝ) ^ 24) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using this
  rw [div_lt_iff₀ (hlog22.trans_le hmono)]
  nlinarith

lemma log_two_div_log_lt_of_5_le {M : ℕ} (hM : 5 ≤ M) :
    Real.log 2 / Real.log M < 4 / 9 := by
  have h5 : (5 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hmono : Real.log 5 ≤ Real.log M := Real.log_le_log (by norm_num) h5
  have hkey : 9 * Real.log 2 < 4 * Real.log 5 := by
    have : Real.log ((2 : ℝ) ^ 9) < Real.log ((5 : ℝ) ^ 4) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using this
  rw [div_lt_iff₀ (hlog5.trans_le hmono)]
  nlinarith

end InfoTheory.PaperProofs.CantorMmseMidpoint
