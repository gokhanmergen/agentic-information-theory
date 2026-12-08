import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

/-!
# Concave envelope of the Bhattacharyya quadratic form for a three-input channel

Finite algebraic facts used in
`attempts/slepian-wolf-error-exponent/2026-12-08-claude-opus-5-5-corner-concave-envelope.md`.

For the channel `W_δ` with inputs `{0,1,2}`, binary output,
`W(·|0) = (1-δ, δ)`, `W(·|1) = (1/2, 1/2)`, `W(·|2) = (δ, 1-δ)`, write
`d = d_B(0,2)` and `e = d_B(0,1) = d_B(1,2)` for the Bhattacharyya distances.
The quadratic form is `f(p) = Σ_{x ≠ x'} p(x) p(x') d_B(x,x')
= 2 e p₀ p₁ + 2 d p₀ p₂ + 2 e p₁ p₂`.

* `quad_le_support`: if `4e ≤ d`, the affine function `(d/2)(p₀+p₂)` dominates `f`
  on the simplex.
* `envelope_le`: hence every decomposition of the uniform law gives at most `d/3`
  (upper concave envelope at `U` is `≤ d/3`);
* `envelope_attained`: the decomposition `(2/3)·(1/2,0,1/2) + (1/3)·(0,1,0)` attains `d/3`;
* `plain_form_lt`: `f(U) = (2/9)(d + 2e) < d/3` when `4e < d`;
* `delta_hundredth`: at `δ = 1/100`, `4 e < d` (in bits).
-/

namespace InfoTheory.PaperProofs.SlepianWolfCornerEnvelope

open Finset

/-- The Bhattacharyya quadratic form of `W_δ` in terms of `d = d_B(0,2)`, `e = d_B(0,1)`. -/
def quadForm (d e p₀ p₁ p₂ : ℝ) : ℝ := 2 * e * p₀ * p₁ + 2 * d * p₀ * p₂ + 2 * e * p₁ * p₂

theorem quad_le_support {d e p₀ p₁ p₂ : ℝ} (he : 0 ≤ e) (hde : 4 * e ≤ d)
    (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (hs : p₀ + p₁ + p₂ = 1) :
    quadForm d e p₀ p₁ p₂ ≤ d / 2 * (p₀ + p₂) := by
  unfold quadForm
  have hd : 0 ≤ d := by linarith
  have hp1 : p₁ = 1 - p₀ - p₂ := by linarith
  subst hp1
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg h₀ h₂) h₁) (sub_nonneg.2 hde),
    mul_nonneg hd (sq_nonneg (p₀ - p₂))]

theorem envelope_le {ι : Type*} (s : Finset ι) (lam p₀ p₁ p₂ : ι → ℝ) {d e : ℝ}
    (he : 0 ≤ e) (hde : 4 * e ≤ d)
    (hlam : ∀ j ∈ s, 0 ≤ lam j)
    (h₀ : ∀ j ∈ s, 0 ≤ p₀ j) (h₁ : ∀ j ∈ s, 0 ≤ p₁ j) (h₂ : ∀ j ∈ s, 0 ≤ p₂ j)
    (hsum : ∀ j ∈ s, p₀ j + p₁ j + p₂ j = 1)
    (hmix : ∑ j ∈ s, lam j * (p₀ j + p₂ j) = 2 / 3) :
    ∑ j ∈ s, lam j * quadForm d e (p₀ j) (p₁ j) (p₂ j) ≤ d / 3 := by
  calc ∑ j ∈ s, lam j * quadForm d e (p₀ j) (p₁ j) (p₂ j)
      ≤ ∑ j ∈ s, lam j * (d / 2 * (p₀ j + p₂ j)) := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left
          (quad_le_support he hde (h₀ j hj) (h₁ j hj) (h₂ j hj) (hsum j hj)) (hlam j hj)
    _ = d / 2 * ∑ j ∈ s, lam j * (p₀ j + p₂ j) := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ = d / 3 := by rw [hmix]; ring

theorem envelope_attained (d e : ℝ) :
    2 / 3 * quadForm d e (1 / 2) 0 (1 / 2) + 1 / 3 * quadForm d e 0 1 0 = d / 3 := by
  unfold quadForm; ring

theorem plain_form_lt {d e : ℝ} (hde : 4 * e < d) :
    quadForm d e (1 / 3) (1 / 3) (1 / 3) = 2 / 9 * (d + 2 * e) ∧
      quadForm d e (1 / 3) (1 / 3) (1 / 3) < d / 3 := by
  unfold quadForm
  constructor
  · ring
  · nlinarith

/-- At `δ = 1/100`: `d_B(0,1) = -log₂(√(99/200) + √(1/200))` and
`d_B(0,2) = -log₂(2√(99/10000))`; then `4 d_B(0,1) < d_B(0,2)`. -/
theorem delta_hundredth :
    4 * (-Real.logb 2 (Real.sqrt (99 / 200) + Real.sqrt (1 / 200))) <
      -Real.logb 2 (2 * Real.sqrt (99 / 10000)) := by
  have ha : (7035 / 10000 : ℝ) ≤ Real.sqrt (99 / 200) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hb : (707 / 10000 : ℝ) ≤ Real.sqrt (1 / 200) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr : Real.sqrt (99 / 10000) ≤ (995 / 10000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr0 : 0 < Real.sqrt (99 / 10000) := Real.sqrt_pos.2 (by norm_num)
  set a := Real.sqrt (99 / 200) + Real.sqrt (1 / 200) with ha_def
  have ha0 : (7742 / 10000 : ℝ) ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hpow : (7742 / 10000 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha0 4
  have hlt : 2 * Real.sqrt (99 / 10000) < a ^ 4 := by nlinarith
  have hlog : Real.logb 2 (2 * Real.sqrt (99 / 10000)) < Real.logb 2 (a ^ 4) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hlt
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end InfoTheory.PaperProofs.SlepianWolfCornerEnvelope

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.SlepianWolfCornerEnvelope.quad_le_support,
      ``InfoTheory.PaperProofs.SlepianWolfCornerEnvelope.envelope_le,
      ``InfoTheory.PaperProofs.SlepianWolfCornerEnvelope.envelope_attained,
      ``InfoTheory.PaperProofs.SlepianWolfCornerEnvelope.plain_form_lt,
      ``InfoTheory.PaperProofs.SlepianWolfCornerEnvelope.delta_hundredth] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
