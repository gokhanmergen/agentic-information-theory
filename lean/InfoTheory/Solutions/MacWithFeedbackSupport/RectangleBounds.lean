import InfoTheory.Known.Entropy
import Mathlib.Analysis.Convex.Deriv

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

/-- The binary cross entropy is a tangent upper bound. This form admits rational upper bounds
on the two negative logarithms without a sign test on the displacement from the tangent point. -/
theorem entropy_le_cross {x p u v : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hu : -log2 p ≤ u) (hv : -log2 (1 - p) ≤ v) :
    binaryEntropy x ≤ x * u + (1 - x) * v := by
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hd := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
  let d := Real.log (1 - p) - Real.log p
  have ht : Real.binEntropy x ≤ Real.binEntropy p + d * (x - p) := by
    rcases lt_trichotomy x p with h | rfl | h
    · have hs := Real.strictConcave_binEntropy.concaveOn.le_slope_of_hasDerivAt hx hp' h hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      dsimp only [d]
      linarith only [hs]
    · simp
    · have hs := Real.strictConcave_binEntropy.concaveOn.slope_le_of_hasDerivAt hp' hx h hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      dsimp only [d]
      linarith only [hs]
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rw [Known.binaryEntropy_eq_binEntropy hx.1 hx.2]
  calc
    Real.binEntropy x / Real.log 2 ≤ (Real.binEntropy p + d * (x - p)) / Real.log 2 :=
      div_le_div_of_nonneg_right ht h₂.le
    _ = x * -log2 p + (1 - x) * -log2 (1 - p) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog, d, log2]
      ring
    _ ≤ x * u + (1 - x) * v :=
      add_le_add (mul_le_mul_of_nonneg_left hu hx.1)
        (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx.2))

/-- An affine function attains its upper bound on a closed interval at an endpoint. -/
private theorem affine_lt_of_endpoints {c d lo hi bound x : ℝ}
    (hx : x ∈ Icc lo hi) (hlo : c * lo + d < bound) (hhi : c * hi + d < bound) :
    c * x + d < bound := by
  rcases le_total 0 c with hc | hc
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 hc) (le_refl d)).trans_lt hhi
  · exact (add_le_add (mul_le_mul_of_nonpos_left hx.1 hc) (le_refl d)).trans_lt hlo

/-- Checking the four corners suffices for a bilinear polynomial plus affine terms. -/
theorem bilinear_lt_of_corners {c d e f a b al ah bl bh bound : ℝ}
    (ha : a ∈ Icc al ah) (hb : b ∈ Icc bl bh)
    (hll : c * al * bl + d * al + e * bl + f < bound)
    (hlh : c * al * bh + d * al + e * bh + f < bound)
    (hhl : c * ah * bl + d * ah + e * bl + f < bound)
    (hhh : c * ah * bh + d * ah + e * bh + f < bound) :
    c * a * b + d * a + e * b + f < bound := by
  have line (x : ℝ)
      (hlo : c * x * bl + d * x + e * bl + f < bound)
      (hhi : c * x * bh + d * x + e * bh + f < bound) :
      c * x * b + d * x + e * b + f < bound := by
    have form (t : ℝ) :
        c * x * t + d * x + e * t + f = (c * x + e) * t + (d * x + f) := by ring
    rw [form] at hlo hhi ⊢
    exact affine_lt_of_endpoints hb hlo hhi
  have form (t : ℝ) : c * t * b + d * t + e * b + f = (c * b + d) * t + (e * b + f) := by
    ring
  have hlo := line al hll hlh
  have hhi := line ah hhl hhh
  rw [form] at hlo hhi ⊢
  exact affine_lt_of_endpoints ha hlo hhi

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.entropy_le_cross,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.bilinear_lt_of_corners] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
