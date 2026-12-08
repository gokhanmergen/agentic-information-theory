import Mathlib

/-!
# Two-helper lossless coding: arithmetic core of the stochastically degraded gap

Arithmetic certificate for the attempt
`attempts/lossless-source-coding-two-helpers/2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md`.

With the binary entropy `hb` in bits, the block-6 scheme on the source
`P_{ε,δ}` at weights `(14, 10, 3)` has per-symbol cost below `14` as soon as
`10 hb(p) + (21/16) hb(δ) + 3 hb(1/64) < 3/8`, where `p ≥ (1/32)(1-(1-ε)^6)`.
We prove this for `p = 3/32000` (which covers `ε = 1/2000`) and `δ = 1/2000`,
and the exact `ε = δ = 0` margin `(64/63)^63 < 4`.
-/

namespace InfoTheory.PaperProofs.TwoHelpersStochasticDegradedGap

open Real

/-- Binary entropy in bits. -/
noncomputable def hb (p : ℝ) : ℝ := (-(p * Real.log p) - (1 - p) * Real.log (1 - p)) / Real.log 2

lemma neg_one_sub_mul_log_le {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    -((1 - p) * Real.log (1 - p)) ≤ p := by
  have hq : 0 < 1 - p := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hq
  have h2 : (1 - p) * (1 - (1 - p)⁻¹) = (1 - p) - 1 := by
    field_simp
  have h3 : (1 - p) * (1 - (1 - p)⁻¹) ≤ (1 - p) * Real.log (1 - p) :=
    mul_le_mul_of_nonneg_left h1 hq.le
  linarith

lemma neg_mul_log_le {p : ℝ} (m : ℕ) (hp0 : 0 < p) (hm : p⁻¹ ≤ 2 ^ m) :
    -(p * Real.log p) ≤ p * (m * Real.log 2) := by
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp0
  have hl : Real.log p⁻¹ ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hinv hm
  rw [Real.log_inv, Real.log_pow] at hl
  nlinarith

/-- Nat-log form of the binary-entropy upper bound used in the attempt. -/
lemma hb_mul_log_two_le {p : ℝ} (m : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hm : p⁻¹ ≤ 2 ^ m) :
    hb p * Real.log 2 ≤ p * (m * Real.log 2) + p := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold hb
  rw [div_mul_cancel₀ _ hl2.ne']
  have := neg_mul_log_le m hp0 hm
  have := neg_one_sub_mul_log_le hp0.le hp1
  linarith

/-- The explicit slack inequality for `ε = δ = 1/2000` (with `p = 3/32000`). -/
theorem slack_inequality :
    10 * hb (3 / 32000) + 21 / 16 * hb (1 / 2000) + 3 * hb (1 / 64) < 3 / 8 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := Real.log_two_gt_d9
  have a := hb_mul_log_two_le (p := 3 / 32000) 14 (by norm_num) (by norm_num) (by norm_num)
  have b := hb_mul_log_two_le (p := 1 / 2000) 11 (by norm_num) (by norm_num) (by norm_num)
  have c := hb_mul_log_two_le (p := 1 / 64) 6 (by norm_num) (by norm_num) (by norm_num)
  have key : (10 * hb (3 / 32000) + 21 / 16 * hb (1 / 2000) + 3 * hb (1 / 64)) * Real.log 2
      < 3 / 8 * Real.log 2 := by
    push_cast at a b c
    nlinarith
  exact lt_of_mul_lt_mul_right key hl2.le

/-- Exact margin at `ε = δ = 0`: `3 hb(1/64) < 3/8` is equivalent to `(64/63)^63 < 4`. -/
theorem margin_at_zero : (64 / 63 : ℚ) ^ 63 < 4 := by norm_num

end InfoTheory.PaperProofs.TwoHelpersStochasticDegradedGap

open Lean InfoTheory.PaperProofs.TwoHelpersStochasticDegradedGap in
run_cmd do
  for result in [``slack_inequality, ``margin_at_zero, ``hb_mul_log_two_le] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
