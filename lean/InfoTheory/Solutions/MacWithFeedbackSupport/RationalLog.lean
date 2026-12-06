import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- The rational Taylor polynomial for the natural logarithm on `[1, 2]`. -/
noncomputable def logPartial (terms : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range terms, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * j + 1 : ℕ)

/-- A geometric majorant for the tail of the natural-log series. -/
noncomputable def logTail (terms : ℕ) (x : ℝ) : ℝ :=
  let z := (x - 1) / (x + 1)
  2 * z ^ (2 * terms + 1) / (1 - z ^ 2)

theorem log_mem_bounds (terms : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    logPartial terms x ≤ Real.log x ∧ Real.log x ≤ logPartial terms x + logTail terms x := by
  let z := (x - 1) / (x + 1)
  have hx' : 0 < x + 1 := by linarith
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) hx'.le
  have hz₁ : z < 1 := (div_lt_one hx').mpr (by linarith)
  have hratio : (1 + z) / (1 - z) = x := by
    have hden : 1 - z ≠ 0 := (sub_pos.mpr hz₁).ne'
    apply (div_eq_iff hden).mpr
    dsimp [z]
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz₀ hz₁ terms
  have hhi := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [hratio] at hlo hhi
  constructor
  · change 2 * (∑ j ∈ Finset.range terms, z ^ (2 * j + 1) / (2 * j + 1 : ℕ)) ≤ _
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (show 2 * (∑ j ∈ Finset.range terms, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
        Real.log x by linarith only [hlo])
  · change _ ≤ 2 * (∑ j ∈ Finset.range terms, z ^ (2 * j + 1) / (2 * j + 1 : ℕ)) +
      2 * z ^ (2 * terms + 1) / (1 - z ^ 2)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_div_assoc] using
      (show Real.log x ≤
        2 * (∑ j ∈ Finset.range terms, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
          2 * (z ^ (2 * terms + 1) / (1 - z ^ 2)) by linarith only [hhi])

/-- Reduction of a logarithm to a rational argument in the Taylor range. The certificate
supplies the normalization `x = 2 ^ e * q` exactly, including negative exponents. -/
theorem log2_scale (e : ℤ) {x q : ℝ} (hq : 0 < q) (hx : x = (2 : ℝ) ^ e * q) :
    log2 x = e + log2 q := by
  unfold log2
  rw [hx, Real.log_mul (zpow_ne_zero _ (by norm_num)) hq.ne', Real.log_zpow, add_div,
    mul_div_assoc, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-- Check base-two bounds using the normalized argument and the rational Taylor bounds. -/
theorem log2_mem_bounds (terms : ℕ) (e : ℤ) {x q lo hi : ℝ}
    (hq : 1 ≤ q) (hx : x = (2 : ℝ) ^ e * q) (hlo₀ : 0 ≤ lo) (hhi₀ : 0 ≤ hi)
    (hlo : lo * 0.6931471808 ≤ logPartial terms q)
    (hhi : logPartial terms q + logTail terms q ≤ hi * 0.6931471803) :
    e + lo ≤ log2 x ∧ log2 x ≤ e + hi := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hl, hu⟩ := log_mem_bounds terms hq
  rw [log2_scale e (by linarith) hx]
  constructor
  · refine add_le_add (le_refl _) ?_
    apply (le_div_iff₀ h₂).2
    exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hlo₀).trans (hlo.trans hl)
  · refine add_le_add (le_refl _) ?_
    apply (div_le_iff₀ h₂).2
    exact hu.trans (hhi.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hhi₀))

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.log_mem_bounds,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.log2_scale,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.log2_mem_bounds] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
