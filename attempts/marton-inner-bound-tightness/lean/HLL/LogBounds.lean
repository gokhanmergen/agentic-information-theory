import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Eighteen-digit bounds on `log 2`, `log 3`, `log 5`, `log 7`

From the series `log(1 - x) = -Σ xⁱ⁺¹/(i+1)` (`Real.abs_log_sub_add_sum_range_le`, 16 terms) at
`x = 1/16, 1/25, 1/81, 1/50` and the identities

  `log 2 = 7 log(16/15) + 5 log(25/24) + 3 log(81/80)`,
  `log 3 = 11 log(16/15) + 8 log(25/24) + 5 log(81/80)`,
  `log 5 = 16 log(16/15) + 12 log(25/24) + 7 log(81/80)`,
  `log 7 = (log 2 + 2 log 5 - log(50/49)) / 2`.
-/

namespace InfoTheory.HLL

/-- `log(m/(m-1))` from 16 terms of the series of `log(1 - 1/m)`. -/
theorem lb_log_series (m : ℝ) (hm : 1 < m) :
    |(∑ i ∈ Finset.range 16, (1 / m) ^ (i + 1) / (i + 1)) - Real.log (m / (m - 1))| ≤
      (1 / m) ^ 17 / (1 - 1 / m) := by
  have hm0 : 0 < m := by linarith
  have hx : |1 / m| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one hm0).mpr hm
  have h := Real.abs_log_sub_add_sum_range_le hx 16
  have hl : Real.log (1 - 1 / m) = -Real.log (m / (m - 1)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  rw [hl, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)] at h
  simpa [sub_eq_add_neg] using h

theorem lb_log_id_a : Real.log (16 / (16 - 1)) =
    4 * Real.log 2 - Real.log 3 - Real.log 5 := by
  rw [show (16 : ℝ) / (16 - 1) = 2 ^ 4 / (3 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  push_cast; ring

theorem lb_log_id_b : Real.log (25 / (25 - 1)) =
    2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
  rw [show (25 : ℝ) / (25 - 1) = 5 ^ 2 / (2 ^ 3 * 3) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem lb_log_id_c : Real.log (81 / (81 - 1)) =
    4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
  rw [show (81 : ℝ) / (81 - 1) = 3 ^ 4 / (2 ^ 4 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem lb_log_id_d : Real.log (50 / (50 - 1)) =
    Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
  rw [show (50 : ℝ) / (50 - 1) = (2 * 5 ^ 2) / 7 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast; ring

/-- Eighteen-digit enclosures of `log 2`, `log 3`, `log 5`, `log 7`. -/
theorem lb_prime_logs :
    ((0.693147180559945309 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147180559945310) ∧
    ((1.098612288668109691 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098612288668109692) ∧
    ((1.609437912434100374 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609437912434100375) ∧
    ((1.945910149055313305 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1.945910149055313306) := by
  have ha := lb_log_series 16 (by norm_num)
  have hb := lb_log_series 25 (by norm_num)
  have hc := lb_log_series 81 (by norm_num)
  have hd := lb_log_series 50 (by norm_num)
  rw [lb_log_id_a] at ha
  rw [lb_log_id_b] at hb
  rw [lb_log_id_c] at hc
  rw [lb_log_id_d] at hd
  norm_num [Finset.sum_range_succ] at ha hb hc hd
  rw [abs_le] at ha hb hc hd
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end InfoTheory.HLL
