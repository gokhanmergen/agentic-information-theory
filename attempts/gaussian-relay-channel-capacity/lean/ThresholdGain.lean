import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar parts of the rare-threshold Gaussian relay estimate. -/

namespace GaussianRelayThresholdGain

noncomputable def density (s : ℝ) : ℝ :=
  Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi)

noncomputable def threshold : ℝ := 101 / 20

private theorem scale_pos : 0 < Real.sqrt (2 * Real.pi) := by
  positivity

theorem mixture_log_bound {p r : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hr : 0 < r) :
    -Real.log (p + (1 - p) * r) ≥
      min (-Real.log p) (-Real.log r) - Real.log 2 := by
  have hmix : 0 < p + (1 - p) * r :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hp₁) hr.le)
  have hmax : 0 < max p r := hp.trans_le (le_max_left _ _)
  have hbound : p + (1 - p) * r ≤ 2 * max p r := by
    calc
      p + (1 - p) * r ≤ p + r := by nlinarith
      _ ≤ 2 * max p r := by
        linarith [le_max_left p r, le_max_right p r]
  have hlog := Real.log_le_log hmix hbound
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmax.ne'] at hlog
  by_cases h : p ≤ r
  · rw [max_eq_right h] at hlog
    rw [min_eq_right (neg_le_neg (Real.log_le_log hp h))]
    linarith
  · have h' : r ≤ p := le_of_not_ge h
    rw [max_eq_left h'] at hlog
    rw [min_eq_left (neg_le_neg (Real.log_le_log hr h'))]
    linarith

/-- The two printed tail estimates imply the advertised gain coefficient.
The actual Gaussian tail bounds are provided as hypotheses. -/
theorem threshold_gain {q loss₀ loss₁ : ℝ}
    (hq : q ≤ 1)
    (mills : density threshold * (threshold / (1 + threshold ^ 2)) ≤ q)
    (loss₀_bound : loss₀ ≤ density (39 / 8) / (39 / 8) ^ 2)
    (loss₁_bound : loss₁ ≤ density 3 / 3 ^ 2) :
    (1 / 10 ^ 10 : ℝ) < q * (3 / 4) - (1 - q) * loss₀ - q * loss₁ := by
  have hsqrt₂ : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.pi_gt_three]
  have hsqrt₃ : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.pi_lt_four]
  have hqₘ : ((1 : ℝ) / (18 * 3 ^ 13)) < q := by
    have hexp : Real.exp (-threshold ^ 2 / 2) > (1 : ℝ) / 3 ^ 13 := by
      have h : Real.exp (13 : ℝ) < (3 : ℝ) ^ 13 := by
        rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
      have he : (-(13 : ℝ)) < -threshold ^ 2 / 2 := by norm_num [threshold]
      calc
        (1 : ℝ) / 3 ^ 13 < Real.exp (-(13 : ℝ)) := by
          rw [Real.exp_neg, one_div]
          exact (inv_lt_inv₀ (by positivity) (Real.exp_pos _)).mpr h
        _ < Real.exp (-threshold ^ 2 / 2) := Real.exp_lt_exp.mpr he
    have hratio : (1 / 6 : ℝ) < threshold / (1 + threshold ^ 2) := by
      norm_num [threshold]
    have hd : (1 : ℝ) / (3 * 3 ^ 13) < density threshold := by
      unfold density
      calc
        (1 : ℝ) / (3 * 3 ^ 13) = (1 / 3 ^ 13) / 3 := by ring
        _ < Real.exp (-threshold ^ 2 / 2) / 3 :=
          div_lt_div_of_pos_right hexp (by norm_num)
        _ ≤ Real.exp (-threshold ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le scale_pos hsqrt₃.le
    calc
      (1 : ℝ) / (18 * 3 ^ 13) = (1 / (3 * 3 ^ 13)) * (1 / 6) := by ring
      _ < density threshold * (threshold / (1 + threshold ^ 2)) := by
        exact mul_lt_mul hd hratio.le (by norm_num) (by positivity [density])
      _ ≤ q := mills
  have hqpos : 0 < q := lt_trans (by positivity : (0 : ℝ) < 1 / (18 * 3 ^ 13)) hqₘ
  have h₀ : loss₀ < (2 / 3) * q := by
    let s : ℝ := 39 / 8
    have he : (threshold ^ 2 - s ^ 2) / 2 < 1 := by norm_num [threshold, s]
    have hexp : Real.exp ((threshold ^ 2 - s ^ 2) / 2) < 3 :=
      (Real.exp_lt_exp.mpr he).trans Real.exp_one_lt_three
    have hrel : density s = density threshold * Real.exp ((threshold ^ 2 - s ^ 2) / 2) := by
      unfold density
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    have hpos : 0 < density threshold := div_pos (Real.exp_pos _) scale_pos
    have hnorm : (3 : ℝ) / s ^ 2 < (2 / 3) * (threshold / (1 + threshold ^ 2)) := by
      norm_num [threshold, s]
    calc
      loss₀ ≤ density s / s ^ 2 := loss₀_bound
      _ = density threshold * (Real.exp ((threshold ^ 2 - s ^ 2) / 2) / s ^ 2) := by
        rw [hrel, mul_div_assoc]
      _ < density threshold * (3 / s ^ 2) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hexp (by norm_num [s])) hpos
      _ < density threshold * ((2 / 3) * (threshold / (1 + threshold ^ 2))) :=
        mul_lt_mul_of_pos_left hnorm hpos
      _ = (2 / 3) * (density threshold * (threshold / (1 + threshold ^ 2))) := by ring
      _ ≤ (2 / 3) * q := mul_le_mul_of_nonneg_left mills (by norm_num)
  have h₁ : loss₁ < 1 / 18 := by
    have he : Real.exp (-(3 : ℝ)^2 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hd : density 3 < 1 / 2 := by
      unfold density
      calc
        _ < (1 : ℝ) / Real.sqrt (2 * Real.pi) := div_lt_div_of_pos_right he scale_pos
        _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hsqrt₂
    exact loss₁_bound.trans_lt (by linarith)
  have hL₀ := mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr hq)
  have hL₁ := mul_lt_mul_of_pos_left h₁ hqpos
  have hnonneg : 0 ≤ q ^ 2 := sq_nonneg _
  have hgamma : q / 36 < q * (3 / 4) - (1 - q) * loss₀ - q * loss₁ := by
    nlinarith
  have hnorm : (1 / 10 ^ 10 : ℝ) < (1 / (18 * 3 ^ 13)) / 36 := by norm_num
  exact hnorm.trans ((div_lt_div_of_pos_right hqₘ (by norm_num)).trans hgamma)

/-- The fixed-amplitude information bound implies a strict excess over
half the total energy. The inequalities here are the scalar outputs
of the likelihood and energy estimates. -/
theorem finite_excess {p information energy gamma : ℝ} (hp : 0 < p)
    (hgamma : (1 / 10 ^ 10 : ℝ) < gamma)
    (est : information / p - energy / (2 * p) >
      (10 ^ 12 : ℝ) * gamma - 5 - 45 / 2) :
    (145 / 2) * p < information - energy / 2 := by
  have h₁ : (145 / 2 : ℝ) < information / p - energy / (2 * p) := by
    linarith
  rw [← div_div] at h₁
  rw [← sub_div] at h₁
  exact (lt_div_iff₀ hp).mp h₁

end GaussianRelayThresholdGain

open Lean in
run_cmd
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for decl in [`GaussianRelayThresholdGain.mixture_log_bound,
      `GaussianRelayThresholdGain.threshold_gain, `GaussianRelayThresholdGain.finite_excess] do
    let axioms ← Lean.collectAxioms decl
    for dependency in axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {decl}"
