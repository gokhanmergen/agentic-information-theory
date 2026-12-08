import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Real Set

noncomputable section

private def secantDrop (y r : ℝ) : ℝ :=
  (1 - (1 + y) ^ (-1 / r)) / y

/-- The scalar function used in the two-point moment comparison. -/
def phi (y r : ℝ) : ℝ :=
  (1 + secantDrop y r) ^ r * (1 + y ^ r)

private theorem secantDrop_nonneg {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    0 ≤ secantDrop y r := by
  apply div_nonneg _ hy.le
  apply sub_nonneg.mpr
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le)

private theorem secantDrop_antitone {y z r : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hr : 0 < r) :
    secantDrop z r ≤ secantDrop y r := by
  let f : ℝ → ℝ := fun t => (1 + t) ^ (-1 / r)
  let a := y / z
  have hz : 0 < z := hy.trans_le hyz
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1 := (div_le_one hz).mpr hyz
  have hay : a * z = y := div_mul_cancel₀ y hz.ne'
  have hf : f y ≤ (1 - a) + a * f z := by
    have hneg : -1 / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Ioi 0 by simp)
      (show (1 + z : ℝ) ∈ Ioi 0 by simpa using (show 0 < 1 + z by positivity))
      (sub_nonneg.mpr ha') ha (show 1 - a + a = 1 by ring)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hlog
    have harg : (1 - a) * 1 + a * (1 + z) = 1 + y := by nlinarith only [hay]
    rw [harg] at hlog
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog hneg)
    calc
      f y = exp ((-1 / r) * log (1 + y)) := by
        change (1 + y) ^ (-1 / r) = _
        rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ exp (a * ((-1 / r) * log (1 + z))) := by
        convert h using 2; ring
      _ ≤ (1 - a) + a * f z := by
        have hcv := convexOn_exp.2 (mem_univ (0 : ℝ))
          (mem_univ ((-1 / r) * log (1 + z))) (sub_nonneg.mpr ha') ha
          (show 1 - a + a = 1 by ring)
        simpa [smul_eq_mul, f, Real.rpow_def_of_pos (by positivity : 0 < 1 + z),
          mul_comm (log (1 + z))] using hcv
  change (1 - f z) / z ≤ (1 - f y) / y
  rw [div_le_div_iff₀ hz hy]
  calc
    (1 - f z) * y = (a - a * f z) * z := by rw [← hay]; ring
    _ ≤ (1 - f y) * z := mul_le_mul_of_nonneg_right (by linarith only [hf]) hz.le

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rw [Real.exp_neg]
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  refine (inv_le_inv₀ (Real.exp_pos x) hpos).mpr
    (Real.quadratic_le_exp_of_nonneg hx) |>.trans ?_
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (x ^ 2)]

private theorem log_one_add_ge_quadratic {s : ℝ} (hs : 0 ≤ s) :
    s - s ^ 2 / 2 ≤ log (1 + s) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hs)
  rw [le_div_iff₀ (by positivity : 0 < s + 2)]
  nlinarith [mul_nonneg hs (sq_nonneg s)]

private theorem log_lower {y r : ℝ} (hy : 0 < y) (hy₁ : y ≤ 1) (hr : 0 < r) :
    log (1 + y) / y - (log (1 + y) / y) ^ 2 / r ≤
      r * log (1 + secantDrop y r) := by
  let L := log (1 + y) / y
  let z := log (1 + y) / r
  let s := secantDrop y r
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith)) hy.le
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg (by linarith)) hr.le
  have hs : 0 ≤ s := secantDrop_nonneg hy hr
  have hform : s = (1 - exp (-z)) / y := by
    unfold s secantDrop z
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + y)]
    congr 3
    ring
  have hzy : z / y = L / r := by dsimp [z, L]; ring
  have hsq : z ^ 2 / y = y * (L / r) ^ 2 := by
    dsimp [z, L]
    field_simp
  have hslo : L / r - (L / r) ^ 2 / 2 ≤ s := calc
    _ ≤ L / r - y * (L / r) ^ 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy₁) (sq_nonneg (L / r))]
    _ = (z - z ^ 2 / 2) / y := by rw [sub_div, div_right_comm (z ^ 2), hzy, hsq]
    _ ≤ s := by
      rw [hform]
      exact div_le_div_of_nonneg_right (by linarith only [exp_neg_le_quadratic hz]) hy.le
  have hshi : s ≤ L / r := by
    rw [hform, ← hzy]
    exact div_le_div_of_nonneg_right (by linarith only [Real.one_sub_le_exp_neg z]) hy.le
  have hsq' : s ^ 2 ≤ (L / r) ^ 2 := by gcongr
  have h := mul_le_mul_of_nonneg_left (log_one_add_ge_quadratic hs) hr.le
  have h' : L / r - (L / r) ^ 2 ≤ s - s ^ 2 / 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left h' hr.le
  calc
    _ = r * (L / r - (L / r) ^ 2) := by dsimp [L]; field_simp
    _ ≤ _ := hm.trans h

private theorem phi_large {y r : ℝ} (hy : 0 < y) (hy₁ : y ≤ 1) (hr : 28 ≤ r) :
    2 ≤ phi y r := by
  let b := 1 - (7 / 2 : ℝ) / r
  have hr₀ : 0 < r := by linarith
  have hb₈ : 7 / 8 ≤ b := by
    dsimp [b]
    have : (7 / 2 : ℝ) / r ≤ 1 / 8 := (div_le_iff₀ hr₀).mpr (by linarith)
    linarith
  have hb : 0 < b := by linarith
  have hb₁ : b ≤ 1 := by dsimp [b]; exact sub_le_self _ (by positivity)
  have hloglo : (69 / 100 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hloghi : log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  unfold phi
  have hposA : 0 < 1 + secantDrop y r := by linarith [secantDrop_nonneg hy hr₀]
  have hposB : 0 < 1 + y ^ r := by positivity
  apply (Real.log_le_log_iff (by norm_num) (mul_pos (Real.rpow_pos_of_pos hposA _) hposB)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hposA _).ne' hposB.ne', Real.log_rpow hposA]
  by_cases hyb : y ≤ b
  · let L := log (1 + b) / b
    have hL₀ : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith)) hb.le
    have hdenom : 1 / (1 + b) ≤ (8 / 15 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos (show 0 < 1 + b by positivity) (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div (by positivity : 1 + b ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl
    have hlo : log 2 - (8 / 15 : ℝ) * (1 - b) ≤ log (1 + b) := by
      have hid : 1 - ((1 + b) / 2)⁻¹ = -(1 / (1 + b)) * (1 - b) := by field_simp; ring
      rw [hid] at hl
      nlinarith [mul_nonneg (sub_nonneg.mpr hdenom) (sub_nonneg.mpr hb₁)]
    have hLlo : log 2 + (47 / 300 : ℝ) * (1 - b) ≤ L := by
      apply (le_div_iff₀ hb).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hloglo) (sub_nonneg.mpr hb₁),
        sq_nonneg (1 - b)]
    have hu := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + b by positivity) (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div (by positivity : 1 + b ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hu
    have hLhi : L ≤ 51 / 70 := by
      apply (div_le_iff₀ hb).mpr
      linarith
    have hLoss : L ^ 2 ≤ (47 / 300 : ℝ) * (7 / 2) := by
      calc
        L ^ 2 ≤ (51 / 70 : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by norm_num
    have heq : 1 - b = (7 / 2 : ℝ) / r := by dsimp [b]; ring
    have hbase : log 2 ≤ L - L ^ 2 / r := by
      rw [heq] at hLlo
      have hquot := div_le_div_of_nonneg_right hLoss hr₀.le
      rw [mul_div_assoc] at hquot
      linarith only [hLlo, hquot]
    have hlmono := Real.log_le_log (by linarith [secantDrop_nonneg hb hr₀] :
      0 < 1 + secantDrop b r) (add_le_add le_rfl (secantDrop_antitone hy hyb hr₀))
    have h := hbase.trans (log_lower hb hb₁ hr₀)
    linarith [mul_le_mul_of_nonneg_left hlmono hr₀.le, Real.log_nonneg (show 1 ≤ 1 + y ^ r by linarith only [Real.rpow_nonneg hy.le r])]
  · have hby : b ≤ y := le_of_not_ge hyb
    have hpow : (1 / 50 : ℝ) ≤ y ^ r := by
      let a : ℝ := 28 / r
      have ha : 0 ≤ a := by positivity
      have ha₁ : a ≤ 1 := (div_le_one hr₀).mpr hr
      have heq : (1 - a) * 1 + a * (7 / 8) = b := by dsimp [a, b]; ring
      have hl := strictConcaveOn_log_Ioi.concaveOn.2
        (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show (7 / 8 : ℝ) ∈ Ioi 0 by norm_num)
        (sub_nonneg.mpr ha₁) ha (show 1 - a + a = 1 by ring)
      simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hl
      rw [heq] at hl
      have h := mul_le_mul_of_nonneg_left hl hr₀.le
      have hh : r * a = 28 := by dsimp [a]; field_simp
      have hh' : (7 / 8 : ℝ) ^ (28 : ℝ) ≤ b ^ r := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7 / 8), Real.log_rpow hb]
        rwa [← mul_assoc, hh] at h
      calc
        _ ≤ (7 / 8 : ℝ) ^ (28 : ℝ) := by rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        _ ≤ _ := hh'.trans (Real.rpow_le_rpow hb.le hby hr₀.le)
    have hbonus : (1 / 51 : ℝ) ≤ log (1 + y ^ r) := calc
      _ ≤ log (51 / 50) := by
        convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 51 / 50) using 1; norm_num
      _ ≤ _ := Real.log_le_log (by norm_num) (by linarith only [hpow])
    have hcost : log 2 ^ 2 / r ≤ (1 / 51 : ℝ) := by
      apply (div_le_iff₀ hr₀).mpr
      have : log 2 ^ 2 ≤ (7 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hloglo]) hloghi 2
      linarith
    have hlmono := Real.log_le_log (by linarith [secantDrop_nonneg one_pos hr₀] :
      0 < 1 + secantDrop 1 r) (add_le_add le_rfl (secantDrop_antitone hy hy₁ hr₀))
    have h := log_lower one_pos le_rfl hr₀
    norm_num at h
    linarith [mul_le_mul_of_nonneg_left hlmono hr₀.le]

private theorem certificate_interval {n : ℕ} {y a b c : ℝ}
    (hy : 0 < y) (hay : a ≤ y) (hyb : y ≤ b) (hn : 0 < n)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hβ : 0 ≤ 1 + b - b * c)
    (hA : 2 ≤ c ^ n * (1 + a ^ n)) (hB : 1 ≤ (1 + b - b * c) ^ n * (1 + b)) :
    2 ≤ phi y n := by
  have hb := hy.trans_le hyb
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot : (1 + b) ^ (-1 / (n : ℝ)) ≤ 1 + b - b * c := by
    apply (Real.rpow_le_rpow_iff (by positivity) hβ hr).mp
    rw [← Real.rpow_mul (by positivity), show -1 / (n : ℝ) * n = -1 by field_simp,
      Real.rpow_neg_one, Real.rpow_natCast]
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    exact hB
  have hsec : c ≤ 1 + secantDrop b n := by
    unfold secantDrop
    apply (sub_le_iff_le_add'.mp _)
    apply (le_div_iff₀ hb).mpr
    linarith only [hroot]
  have hs := hsec.trans (add_le_add le_rfl (secantDrop_antitone hy hyb hr))
  unfold phi
  rw [Real.rpow_natCast, Real.rpow_natCast]
  have hc' : 0 ≤ 1 + secantDrop y n := hc.trans hs
  apply hA.trans
  exact mul_le_mul (pow_le_pow_left₀ hc hs n)
    (add_le_add le_rfl (pow_le_pow_left₀ ha hay n)) (by positivity) (pow_nonneg hc' n)

set_option maxHeartbeats 2000000 in
/-- For every odd positive integer exponent, the scalar function is at least two. -/
theorem scalar_inequality {y : ℝ} {n : ℕ} (hy : 0 < y) (hy₁ : y ≤ 1) (hn : Odd n) :
    2 ≤ phi y n := by
  by_cases hn' : 28 ≤ n
  · exact phi_large hy hy₁ (by exact_mod_cast hn')
  obtain ⟨k, hk⟩ := hn
  have hcases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨
      n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 := by omega
  clear hk k
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold phi secantDrop
    norm_num [Real.rpow_neg_one, Real.rpow_one]
    have heq : (1 - (1 + y)⁻¹) / y = (1 + y)⁻¹ := by field_simp; ring
    rw [heq, add_mul, inv_mul_cancel₀ (by positivity : 1 + y ≠ 0)]
    linarith
  · by_cases h₁ : y ≤ (43 / 100)
    · exact certificate_interval (n := 3) (a := 0) (b := (43 / 100))
        (c := (125993 / 100000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h₂ : y ≤ (73 / 100)
      · exact certificate_interval (n := 3) (a := (43 / 100)) (b := (73 / 100))
          (c := (6141 / 5000)) hy (le_of_not_ge h₁) h₂ (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact certificate_interval (n := 3) (a := (73 / 100)) (b := 1)
          (c := (112921 / 100000)) hy (le_of_not_ge h₂) hy₁ (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (3 / 5)
    · exact certificate_interval (n := 5) (a := 0) (b := (3 / 5))
        (c := (11487 / 10000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h₂ : y ≤ (9 / 10)
      · exact certificate_interval (n := 5) (a := (3 / 5)) (b := (9 / 10))
          (c := (113163 / 100000)) hy (le_of_not_ge h₁) h₂ (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact certificate_interval (n := 5) (a := (9 / 10)) (b := 1)
          (c := (104689 / 100000)) hy (le_of_not_ge h₂) hy₁ (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (7 / 10)
    · exact certificate_interval (n := 7) (a := 0) (b := (7 / 10))
        (c := (110409 / 100000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 7) (a := (7 / 10)) (b := 1)
        (c := (6823 / 6250)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (3 / 4)
    · exact certificate_interval (n := 9) (a := 0) (b := (3 / 4))
        (c := (54003 / 50000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 9) (a := (3 / 4)) (b := 1)
        (c := (107141 / 100000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (79 / 100)
    · exact certificate_interval (n := 11) (a := 0) (b := (79 / 100))
        (c := (21301 / 20000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 11) (a := (79 / 100)) (b := 1)
        (c := (6613 / 6250)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (41 / 50)
    · exact certificate_interval (n := 13) (a := 0) (b := (41 / 50))
        (c := (105477 / 100000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 13) (a := (41 / 50)) (b := 1)
        (c := (52443 / 50000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (21 / 25)
    · exact certificate_interval (n := 15) (a := 0) (b := (21 / 25))
        (c := (10473 / 10000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 15) (a := (21 / 25)) (b := 1)
        (c := (52119 / 50000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (17 / 20)
    · exact certificate_interval (n := 17) (a := 0) (b := (17 / 20))
        (c := (52081 / 50000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 17) (a := (17 / 20)) (b := 1)
        (c := (25947 / 25000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (83 / 100)
    · exact certificate_interval (n := 19) (a := 0) (b := (83 / 100))
        (c := (25929 / 25000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 19) (a := (83 / 100)) (b := 1)
        (c := (2589 / 2500)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (21 / 25)
    · exact certificate_interval (n := 21) (a := 0) (b := (21 / 25))
        (c := (25839 / 25000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 21) (a := (21 / 25)) (b := 1)
        (c := (103231 / 100000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (17 / 20)
    · exact certificate_interval (n := 23) (a := 0) (b := (17 / 20))
        (c := (5153 / 5000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 23) (a := (17 / 20)) (b := 1)
        (c := (20591 / 20000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (43 / 50)
    · exact certificate_interval (n := 25) (a := 0) (b := (43 / 50))
        (c := (25703 / 25000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 25) (a := (43 / 50)) (b := 1)
        (c := (51359 / 50000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h₁ : y ≤ (87 / 100)
    · exact certificate_interval (n := 27) (a := 0) (b := (87 / 100))
        (c := (102601 / 100000)) hy hy.le h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact certificate_interval (n := 27) (a := (87 / 100)) (b := 1)
        (c := (51257 / 50000)) hy (le_of_not_ge h₁) hy₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
