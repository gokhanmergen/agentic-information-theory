import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison lemmas for the polynomial and stretched-exponential terms in the kernel budget. -/

open Filter
open scoped Topology

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- Every positive stretched exponential decays faster than any power. -/
theorem tendsto_rpow_mul_exp_neg_rpow (r : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ r * Real.exp (-c * x ^ b)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / b) c hc).comp (tendsto_rpow_atTop hb)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change (x ^ b) ^ (r / b) * Real.exp (-c * x ^ b) = _
  rw [← Real.rpow_mul hx, show b * (r / b) = r by field_simp]

/-- A fixed constant and a lower power are eventually smaller than any
specified fraction of a higher power. -/
theorem eventually_mul_rpow_le {p q c d : ℝ} (hpq : p < q) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * x ^ p ≤ d * x ^ q := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hd), eventually_gt_atTop (0 : ℝ)] with x hx hx₀
  have hx' : c * x ^ (p - q) ≤ d := by
    simpa only [neg_sub] using hx.le
  have hh := mul_le_mul_of_nonneg_right hx' (Real.rpow_nonneg hx₀.le q)
  rwa [mul_assoc, ← Real.rpow_add hx₀, sub_add_cancel] at hh

/-- A constant times a stretched exponential is eventually smaller
than any positive multiple of any power, including negative powers. -/
theorem eventually_mul_exp_neg_rpow_le {b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (a r : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * Real.exp (-c * x ^ b) ≤ d * x ^ r := by
  have h := (tendsto_rpow_mul_exp_neg_rpow (-r) hb hc).const_mul a
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hd), eventually_gt_atTop (0 : ℝ)] with x hx hx₀
  have hh := mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hx₀.le r)
  change a * (x ^ (-r) * Real.exp (-c * x ^ b)) * x ^ r ≤ _ at hh
  rw [mul_comm (x ^ (-r)), ← mul_assoc, mul_assoc (a * Real.exp _),
    ← Real.rpow_add hx₀, neg_add_cancel, Real.rpow_zero, mul_one] at hh
  exact hh

run_cmd do
  for decl in [``tendsto_rpow_mul_exp_neg_rpow, ``eventually_mul_rpow_le,
      ``eventually_mul_exp_neg_rpow_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
