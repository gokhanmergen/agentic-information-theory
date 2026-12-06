import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PowerBounds

/-! Choice of power exponents for the three entropy regimes. -/

open Filter
open scoped Topology

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- If the two exponents of a sum lie strictly below a target exponent,
the sum is eventually bounded by the target with coefficient one. -/
theorem eventually_two_powers_le {a b c : ℝ} (hac : a < c) (hbc : b < c) (A B : ℝ) :
    ∀ᶠ x : ℝ in atTop, A * x ^ a + B * x ^ b ≤ x ^ c := by
  filter_upwards [eventually_mul_rpow_le (c := A) hac (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_rpow_le (c := B) hbc (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hy
  linarith only [hx, hy]

set_option maxHeartbeats 800000 in
/-- Power budget for the potential, including all children in the entropy window. -/
theorem eventually_potential_budget {β α θ : ℝ} (hα : 0 < α) (hgap : θ + 5 * α < β)
    {D : ℕ} (hD : 4 ≤ D) (hrate : θ + α < α * ((D : ℝ) - 4)) :
    ∀ᶠ x : ℝ in atTop,
      (2 * x ^ (1 - β)) * (2 * x) ^ α +
          x * (2 * (8 * x ^ 2 * x⁻¹ ^ (D - 2))) ^ α ≤ x ^ (1 - (α + θ)) ∧
      (2 * x ^ (1 - β)) * (2 * x) ^ α +
          x * (2 * ((4 * x / Real.log 2) * x⁻¹ ^ (D - 1))) ^ α ≤ x ^ (1 - (α + θ)) ∧
      ((4 / Real.log 2 + 8) * x ^ (1 - β)) * (2 * (8 * x ^ 4)) ^ α +
          x * (2 * (8 * x ^ 4 * x ^ (-(D : ℝ)))) ^ α ≤ x ^ (1 - (α + θ)) := by
  have h1 : 1 - β + α < 1 - (α + θ) := by linarith
  have h2 : 1 + (4 - (D : ℝ)) * α < 1 - (α + θ) := by nlinarith
  have h3 : 1 + (2 - (D : ℝ)) * α < 1 - (α + θ) := by
    nlinarith only [hα, h2]
  have h4 : 1 - β + 4 * α < 1 - (α + θ) := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [
    eventually_two_powers_le h1 h2 (2 * (2 : ℝ) ^ α) ((16 : ℝ) ^ α),
    eventually_two_powers_le h1 h3 (2 * (2 : ℝ) ^ α) ((8 / Real.log 2) ^ α),
    eventually_two_powers_le h4 h2 ((4 / Real.log 2 + 8) * (16 : ℝ) ^ α) ((16 : ℝ) ^ α),
    eventually_gt_atTop (0 : ℝ)] with x hLo hHi hMid hx
  have hop : (2 * x ^ (1 - β)) * (2 * x) ^ α = (2 * (2 : ℝ) ^ α) * x ^ (1 - β + α) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, Real.rpow_add hx]
    ring
  have hinv (k : ℕ) : x⁻¹ ^ k = x ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow]
  have hlow : x * (2 * (8 * x ^ 2 * x⁻¹ ^ (D - 2))) ^ α =
      (16 : ℝ) ^ α * x ^ (1 + (4 - (D : ℝ)) * α) := by
    rw [hinv, Nat.cast_sub (by omega : 2 ≤ D), Nat.cast_ofNat]
    rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have hrew : 2 * (8 * x ^ (2 : ℝ) * x ^ (-((D : ℝ) - 2))) = 16 * x ^ (4 - (D : ℝ)) := by
      rw [show (4 : ℝ) - D = 2 + -((D : ℝ) - 2) by ring, Real.rpow_add hx]
      ring
    rw [hrew, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, Real.rpow_add hx, Real.rpow_one]
    ring
  have hhigh : x * (2 * ((4 * x / Real.log 2) * x⁻¹ ^ (D - 1))) ^ α =
      (8 / Real.log 2) ^ α * x ^ (1 + (2 - (D : ℝ)) * α) := by
    rw [hinv, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    have hrew : 2 * ((4 * x / Real.log 2) * x ^ (-((D : ℝ) - 1))) =
        (8 / Real.log 2) * x ^ (2 - (D : ℝ)) := by
      rw [show (2 : ℝ) - D = 1 + -((D : ℝ) - 1) by ring, Real.rpow_add hx, Real.rpow_one]
      ring
    rw [hrew, Real.mul_rpow (div_nonneg (by norm_num) hl.le) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, Real.rpow_add hx, Real.rpow_one]
    ring
  have hleft : ((4 / Real.log 2 + 8) * x ^ (1 - β)) * (2 * (8 * x ^ 4)) ^ α =
      ((4 / Real.log 2 + 8) * (16 : ℝ) ^ α) * x ^ (1 - β + 4 * α) := by
    rw [show 2 * (8 * x ^ (4 : ℕ)) = 16 * x ^ (4 : ℝ) by
      norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, Real.rpow_add hx]
    ring
  have hright : x * (2 * (8 * x ^ 4 * x ^ (-(D : ℝ)))) ^ α =
      (16 : ℝ) ^ α * x ^ (1 + (4 - (D : ℝ)) * α) := by
    have hr : x ^ (4 : ℕ) = x ^ (4 : ℝ) := (Real.rpow_natCast x 4).symm
    rw [hr]
    have hrew : 2 * (8 * x ^ (4 : ℝ) * x ^ (-(D : ℝ))) = 16 * x ^ (4 - (D : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hx]
      ring
    rw [hrew, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, Real.rpow_add hx, Real.rpow_one]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hop, hlow]; exact hLo
  · rw [hop, hhigh]; exact hHi
  · rw [hleft, hright]; exact hMid

run_cmd do
  let decl := ``eventually_potential_budget
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
