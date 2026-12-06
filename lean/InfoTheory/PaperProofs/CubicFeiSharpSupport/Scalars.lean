import InfoTheory.Solutions.MacWithFeedbackSupport.RationalLog
import Mathlib.Analysis.SpecialFunctions.Log.Base

open InfoTheory
open InfoTheory.Solutions.MacWithFeedbackSupport (log2_mem_bounds logPartial logTail)
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

/-- The sharp entropy per unit influence for algebraic degree at most three. -/
noncomputable def sharpConstant : ℝ := 16/3 - (3/4)*Real.logb 2 9

noncomputable def quarterCost : ℝ := sharpConstant/4

noncomputable def blend : ℝ := 3/20

private lemma log_three : (1.5849 : ℝ) ≤ log2 3 ∧ log2 3 ≤ 1.5850 := by
  have h := log2_mem_bounds 7 1 (x := 3) (q := 3/2) (lo := 0.5849) (hi := 0.5850)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  constructor <;> linarith only [h.1,h.2]

private lemma log_five : (2.3219 : ℝ) ≤ log2 5 ∧ log2 5 ≤ 2.3220 := by
  have h := log2_mem_bounds 7 2 (x := 5) (q := 5/4) (lo := 0.3219) (hi := 0.3220)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  constructor <;> linarith only [h.1,h.2]

private lemma log_seven : log2 7 ≤ 2.8074 := by
  have h := log2_mem_bounds 7 2 (x := 7) (q := 7/4) (lo := 0.8073) (hi := 0.8074)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  linarith only [h.2]

lemma log2_natPow_two (n : ℕ) : log2 ((2 : ℝ)^n) = n := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos (by norm_num)).ne', mul_one]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x/y) = log2 x - log2 y := by simp only [log2, Real.log_div hx hy, sub_div]

lemma negPLogP_of_pos {x : ℝ} (hx : 0 < x) : negPLogP x = -(x * log2 x) := by
  simp [negPLogP, hx.not_ge, neg_mul]

lemma negPLogP_zero : negPLogP 0 = 0 := by simp [negPLogP]

lemma negPLogP_one : negPLogP 1 = 0 := by norm_num [negPLogP, log2]

private lemma log_nine : log2 9 = 2 * log2 3 := by
  rw [show (9 : ℝ) = 3^2 by norm_num]
  simp [log2, Real.log_pow, mul_div_assoc]

lemma quarterCost_lower : (0.73895 : ℝ) ≤ quarterCost := by
  change (0.73895 : ℝ) ≤ (16/3 - (3/4)*log2 9)/4
  rw [log_nine]
  linarith only [log_three.2]

private lemma negPLogP_div_two_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    negPLogP (x / (2 : ℝ)^n) = (x / (2 : ℝ)^n) * (n - log2 x) := by
  rw [negPLogP_of_pos (by positivity), log2_div hx.ne' (by positivity), log2_natPow_two]
  ring

lemma cubic_mass_entropy :
    negPLogP (9/16) + 7 * negPLogP (1/16) = 3*quarterCost := by
  rw [show (16 : ℝ) = 2^4 by norm_num]
  change _ = 3*((16/3-(3/4)*log2 9)/4)
  rw [negPLogP_div_two_pow (by norm_num), negPLogP_div_two_pow (by norm_num)]
  simp [log2]
  ring

lemma pair_mass_entropy :
    negPLogP (5/8) + 3 * negPLogP (1/8) = 3 - (5/8)*log2 5 := by
  rw [show (8 : ℝ) = 2^3 by norm_num]
  rw [negPLogP_div_two_pow (by norm_num), negPLogP_div_two_pow (by norm_num)]
  simp [log2]
  ring

lemma binaryEntropy_quarter : binaryEntropy (1/4) = 2-(3/4)*log2 3 := by
  unfold binaryEntropy
  rw [show (1-(1/4) : ℝ) = 3/4 by norm_num]
  rw [show (4 : ℝ) = 2^2 by norm_num]
  rw [negPLogP_div_two_pow (by norm_num), negPLogP_div_two_pow (by norm_num)]
  simp [log2]
  ring

lemma binaryEntropy_three_eighths :
    binaryEntropy (3/8) = 3-(3/8)*log2 3-(5/8)*log2 5 := by
  unfold binaryEntropy
  rw [show (1-(3/8) : ℝ) = 5/8 by norm_num]
  rw [show (8 : ℝ) = 2^3 by norm_num]
  rw [negPLogP_div_two_pow (by norm_num), negPLogP_div_two_pow (by norm_num)]
  ring

lemma singleton_slack : (1-blend)*binaryEntropy (1/4) ≤ quarterCost-1/200 := by
  rw [binaryEntropy_quarter]
  unfold blend
  linarith only [log_three.1, quarterCost_lower]

lemma pair_slack :
    (1-blend)*(negPLogP (5/8)+3*negPLogP (1/8)) + blend ≤ (quarterCost-1/200)*2 := by
  rw [pair_mass_entropy]
  unfold blend
  linarith only [log_five.1, quarterCost_lower]

lemma triangle_slack :
    (1-blend)*(1+log2 7/2) + blend ≤ (quarterCost-1/200)*3 := by
  unfold blend
  linarith only [log_seven, quarterCost_lower]

lemma large_component_slack {s : ℕ} (hs : 4 ≤ s) :
    1-blend+(s : ℝ)/2 ≤ (quarterCost-1/200)*s := by
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hh := mul_le_mul_of_nonneg_right quarterCost_lower (Nat.cast_nonneg s)
  unfold blend
  linarith only [hsR, hh]

lemma large_cubic_slack {s : ℕ} (hs : 4 ≤ s) :
    3*quarterCost ≤ (quarterCost-1/200)*s := by
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hA : 0 ≤ quarterCost-1/200 := by linarith only [quarterCost_lower]
  exact (by linarith only [quarterCost_lower] :
    3*quarterCost ≤ (quarterCost-1/200)*4).trans (mul_le_mul_of_nonneg_left hsR hA)

lemma high_slack : (binaryEntropy (3/8)+blend)/(3/8) ≤ sharpConstant-1/100 := by
  rw [show sharpConstant = 4*quarterCost by unfold quarterCost; ring, binaryEntropy_three_eighths]
  unfold blend
  linarith only [log_three.1,log_five.1,quarterCost_lower]

/-- Cross-entropy tangent inequality, including a zero mass. -/
lemma negPLogP_le_cross {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    negPLogP t ≤ -(t*log2 q) + (q-t)/Real.log 2 := by
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  rcases ht.eq_or_lt with he | hp
  · rw [← he, negPLogP_zero, zero_mul, neg_zero, zero_add, sub_zero]
    exact div_nonneg hq.le h₂.le
  rw [negPLogP_of_pos hp]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  simp only [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hm
  unfold log2
  simp only [← mul_div_assoc, ← neg_div, ← add_div]
  apply div_le_div_of_nonneg_right _ h₂.le
  linarith only [hm]

lemma binaryEntropy_le_tangent {p q : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 < q) (hq₁ : q < 1) :
    binaryEntropy p ≤ -(p*log2 q) - (1-p)*log2 (1-q) := by
  unfold binaryEntropy
  have h₁ := negPLogP_le_cross hp hq
  have h₂ := negPLogP_le_cross (sub_nonneg.mpr hp₁) (sub_pos.mpr hq₁)
  have he : (q-p)/Real.log 2 + ((1-q)-(1-p))/Real.log 2 = 0 := by ring
  linarith only [h₁,h₂,he]

lemma high_entropy_charge {p : ℝ} (hp : 3/8 ≤ p) (hp₁ : p ≤ 1) :
    binaryEntropy p+blend ≤ (sharpConstant-1/100)*p := by
  let q : ℝ := 3/8
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hCross := binaryEntropy_le_tangent (by linarith : 0 ≤ p) hp₁ hq hq₁
  have hB : 0 ≤ -log2 (1-q)+blend := by
    have h := Real.log_nonpos (sub_nonneg.mpr hq₁.le) (by linarith : 1-q ≤ 1)
    unfold log2 blend
    linarith only [div_nonpos_of_nonpos_of_nonneg h (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  have hT : binaryEntropy q = -(q*log2 q)-(1-q)*log2 (1-q) := by
    unfold binaryEntropy
    rw [negPLogP_of_pos hq, negPLogP_of_pos (sub_pos.mpr hq₁)]
    ring
  have hLin : -(p*log2 q)-(1-p)*log2 (1-q)+blend ≤
      ((binaryEntropy q+blend)/q)*p := by
    rw [hT]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq).2
    nlinarith only [mul_nonneg (show 0 ≤ p-q from sub_nonneg.mpr hp) hB]
  exact (add_le_add_left hCross _).trans (hLin.trans
    (mul_le_mul_of_nonneg_right high_slack (by linarith)))

end InfoTheory.PaperProofs.CubicFeiSharp
