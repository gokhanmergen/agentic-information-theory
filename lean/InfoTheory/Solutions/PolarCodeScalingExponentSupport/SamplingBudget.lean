import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PowerBounds

/-! The joint finite tests consume less than the full probability budget. -/

open Filter
open scoped Topology

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- A mesh of size `ceil(x^β)` and a guard interval of size
`ceil(x^(1-β))` allow all center and endpoint tests to pass simultaneously. -/
theorem eventually_sampling_budget {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) (D : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let w := x ^ (1 - β)
      let n := ⌈x ^ β⌉₊
      let b := ⌈w⌉₊
      (D : ℝ) * x ^ D * (4 / (2 : ℝ) ^ b) +
        2 * (4 : ℝ) ^ n * (x + 1) * Real.exp (-w / 4) < 1 := by
  have hb : 0 < 1 - β := by linarith
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [
    eventually_ge_atTop (1 : ℝ),
    eventually_mul_rpow_le (c := 2 * Real.log 4) (show β < 1 - β by linarith)
      (show (0 : ℝ) < 1 / 8 by norm_num),
    eventually_mul_exp_neg_rpow_le hb hl₂ (show (0 : ℝ) < 1 / 4 by norm_num)
      (4 * (D : ℝ)) (-(D : ℝ)),
    eventually_mul_exp_neg_rpow_le hb (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (0 : ℝ) < 1 / 4 by norm_num) 4 (-1)] with x hx hmesh hdist htests
  let w := x ^ (1 - β)
  let n := ⌈x ^ β⌉₊
  let b := ⌈w⌉₊
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hw : 0 ≤ w := Real.rpow_nonneg hx₀.le _
  have hgrid : (n : ℝ) ≤ 2 * x ^ β := by
    have h := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx₀.le β)).le
    have hxβ : 1 ≤ x ^ β := Real.one_le_rpow hx hβ.le
    dsimp only [n]
    linarith only [h, hxβ]
  have hpow (q : ℝ) (hq : 0 < q) (k : ℕ) : q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  have hcount : (4 : ℝ) ^ n ≤ Real.exp (w / 8) := by
    rw [hpow 4 (by norm_num)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hgrid hl₄.le).trans (by
      change (2 * Real.log 4) * x ^ β ≤ (1 / 8) * w at hmesh
      convert hmesh using 1 <;> ring)
  have hden : 1 / (2 : ℝ) ^ b ≤ Real.exp (-(Real.log 2) * w) := by
    rw [hpow 2 (by norm_num), one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (Nat.le_ceil w) hl₂.le
      linarith only [h])
  have hdist' : (D : ℝ) * x ^ D * (4 / (2 : ℝ) ^ b) ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right hdist (pow_nonneg hx₀.le D)
    rw [← Real.rpow_natCast x D] at hh ⊢
    rw [mul_assoc (1 / 4 : ℝ), ← Real.rpow_add hx₀, neg_add_cancel, Real.rpow_zero, mul_one] at hh
    calc
      _ ≤ (D : ℝ) * x ^ (D : ℝ) * (4 * Real.exp (-(Real.log 2) * w)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (by norm_num)) (by positivity)
      _ = 4 * (D : ℝ) * Real.exp (-(Real.log 2) * x ^ (1 - β)) * x ^ (D : ℝ) := by
        dsimp only [w]
        ring
      _ ≤ _ := hh
  have htests' : 2 * (4 : ℝ) ^ n * (x + 1) * Real.exp (-w / 4) ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right htests hx₀.le
    rw [Real.rpow_neg_one, mul_assoc (1 / 4 : ℝ), inv_mul_cancel₀ hx₀.ne', mul_one] at hh
    have hx1 : x + 1 ≤ 2 * x := by linarith only [hx]
    calc
      _ ≤ 2 * Real.exp (w / 8) * (2 * x) * Real.exp (-w / 4) := by
        gcongr
      _ = 4 * Real.exp (-(1 / 8) * x ^ (1 - β)) * x := by
        have h : Real.exp (w / 8) * Real.exp (-w / 4) = Real.exp (-(1 / 8) * x ^ (1 - β)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [w]
          ring
        rw [← h]
        ring
      _ ≤ _ := hh
  linarith only [hdist', htests']

run_cmd do
  let decl := ``eventually_sampling_budget
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
