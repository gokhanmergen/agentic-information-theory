import Mathlib

/-!
# Second variation of entropy under a tensor (inter-block correlating) perturbation

Algebraic/analytic core of the "local tensorization test" for multi-letter
inner bounds (attempt `dm-interference-channel-capacity`, 2026-12-08).

Let `P₁, P₂` be strictly positive weights on finite sets and `F₁, F₂` zero-sum
signed weights.  Perturb the product law `P₁ ⊗ P₂` in the direction `F₁ ⊗ F₂`
(which keeps both marginals fixed).  Writing `H(ε) = ∑ negMulLog (P₁P₂ + ε F₁F₂)`:

* `H'(0) = 0` (`hasDerivAt_tensor_perturb_zero`);
* `H'(ε) = ∑ F₁F₂ (-log(P₁P₂ + ε F₁F₂) - 1)` near `0`, and the derivative of this
  expression at `0` is `-(∑ F₁²/P₁)(∑ F₂²/P₂)` (`hasDerivAt_firstVariation`),
  i.e. `H''(0) = -‖F₁‖²_{P₁} ‖F₂‖²_{P₂}`.
-/

open scoped BigOperators
open Real

namespace InfoTheory.PaperProofs.IcTensorSecondVariation

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The first-order entropy variation in a zero-marginal tensor direction vanishes. -/
theorem tensor_firstOrder_zero (P₁ : α → ℝ) (P₂ : β → ℝ) (F₁ : α → ℝ) (F₂ : β → ℝ)
    (hP₁ : ∀ a, 0 < P₁ a) (hP₂ : ∀ b, 0 < P₂ b)
    (h₁ : ∑ a, F₁ a = 0) (h₂ : ∑ b, F₂ b = 0) :
    ∑ ab : α × β, F₁ ab.1 * F₂ ab.2 * (-Real.log (P₁ ab.1 * P₂ ab.2) - 1) = 0 := by
  have key : ∀ ab : α × β, F₁ ab.1 * F₂ ab.2 * (-Real.log (P₁ ab.1 * P₂ ab.2) - 1)
      = -(F₁ ab.1 * Real.log (P₁ ab.1)) * F₂ ab.2 + F₁ ab.1 * (-(F₂ ab.2 * Real.log (P₂ ab.2)))
        - F₁ ab.1 * F₂ ab.2 := by
    intro ab
    rw [Real.log_mul (hP₁ ab.1).ne' (hP₂ ab.2).ne']
    ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂]
  simp

/-- The perturbation `ε ↦ ∑ negMulLog (P₁P₂ + ε F₁F₂)` has zero derivative at `ε = 0`. -/
theorem hasDerivAt_tensor_perturb_zero (P₁ : α → ℝ) (P₂ : β → ℝ) (F₁ : α → ℝ) (F₂ : β → ℝ)
    (hP₁ : ∀ a, 0 < P₁ a) (hP₂ : ∀ b, 0 < P₂ b)
    (h₁ : ∑ a, F₁ a = 0) (h₂ : ∑ b, F₂ b = 0) :
    HasDerivAt (fun ε : ℝ => ∑ ab : α × β,
      Real.negMulLog (P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2))) 0 0 := by
  have hterm : ∀ ab : α × β, HasDerivAt
      (fun ε : ℝ => Real.negMulLog (P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2)))
      ((-Real.log (P₁ ab.1 * P₂ ab.2) - 1) * (F₁ ab.1 * F₂ ab.2)) 0 := by
    intro ab
    have hpos : P₁ ab.1 * P₂ ab.2 ≠ 0 := (mul_pos (hP₁ ab.1) (hP₂ ab.2)).ne'
    have hlin : HasDerivAt (fun ε : ℝ => P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2))
        (F₁ ab.1 * F₂ ab.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F₁ ab.1 * F₂ ab.2)).const_add
        (P₁ ab.1 * P₂ ab.2)
    have hneg : HasDerivAt Real.negMulLog (-Real.log (P₁ ab.1 * P₂ ab.2) - 1)
        (P₁ ab.1 * P₂ ab.2 + 0 * (F₁ ab.1 * F₂ ab.2)) := by
      rw [zero_mul, add_zero]
      exact Real.hasDerivAt_negMulLog hpos
    exact hneg.comp (0 : ℝ) hlin
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun ab _ => hterm ab)
  have hz : ∑ ab : α × β, (-Real.log (P₁ ab.1 * P₂ ab.2) - 1) * (F₁ ab.1 * F₂ ab.2) = 0 := by
    rw [← tensor_firstOrder_zero P₁ P₂ F₁ F₂ hP₁ hP₂ h₁ h₂]
    exact Finset.sum_congr rfl (fun ab _ => by ring)
  rw [hz] at hsum
  exact hsum

/-- Product identity for the second-order (chi-square) term. -/
theorem tensor_chiSq_mul (P₁ : α → ℝ) (P₂ : β → ℝ) (F₁ : α → ℝ) (F₂ : β → ℝ) :
    ∑ ab : α × β, (F₁ ab.1 * F₂ ab.2) ^ 2 / (P₁ ab.1 * P₂ ab.2)
      = (∑ a, F₁ a ^ 2 / P₁ a) * (∑ b, F₂ b ^ 2 / P₂ b) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [mul_pow, mul_div_mul_comm]

/-- Second variation: the first-variation expression
`ε ↦ ∑ F₁F₂ (-log(P₁P₂ + εF₁F₂) - 1)` has derivative `-(∑ F₁²/P₁)(∑ F₂²/P₂)` at `0`. -/
theorem hasDerivAt_firstVariation (P₁ : α → ℝ) (P₂ : β → ℝ) (F₁ : α → ℝ) (F₂ : β → ℝ)
    (hP₁ : ∀ a, 0 < P₁ a) (hP₂ : ∀ b, 0 < P₂ b) :
    HasDerivAt (fun ε : ℝ => ∑ ab : α × β,
      (-Real.log (P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2)) - 1) * (F₁ ab.1 * F₂ ab.2))
      (-((∑ a, F₁ a ^ 2 / P₁ a) * (∑ b, F₂ b ^ 2 / P₂ b))) 0 := by
  have hterm : ∀ ab : α × β, HasDerivAt
      (fun ε : ℝ => (-Real.log (P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2)) - 1)
        * (F₁ ab.1 * F₂ ab.2))
      (-((F₁ ab.1 * F₂ ab.2) ^ 2 / (P₁ ab.1 * P₂ ab.2))) 0 := by
    intro ab
    have hpos : P₁ ab.1 * P₂ ab.2 + 0 * (F₁ ab.1 * F₂ ab.2) ≠ 0 := by
      simpa using (mul_pos (hP₁ ab.1) (hP₂ ab.2)).ne'
    have hlin : HasDerivAt (fun ε : ℝ => P₁ ab.1 * P₂ ab.2 + ε * (F₁ ab.1 * F₂ ab.2))
        (F₁ ab.1 * F₂ ab.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F₁ ab.1 * F₂ ab.2)).const_add
        (P₁ ab.1 * P₂ ab.2)
    have hlog := hlin.log hpos
    have h := ((hlog.neg).sub_const 1).mul_const (F₁ ab.1 * F₂ ab.2)
    convert h using 1
    simp only [zero_mul, add_zero]
    have : P₁ ab.1 * P₂ ab.2 ≠ 0 := (mul_pos (hP₁ ab.1) (hP₂ ab.2)).ne'
    field_simp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun ab _ => hterm ab)
  rw [Finset.sum_neg_distrib, tensor_chiSq_mul] at hsum
  exact hsum

end InfoTheory.PaperProofs.IcTensorSecondVariation

run_cmd do
  for result in #[``InfoTheory.PaperProofs.IcTensorSecondVariation.tensor_firstOrder_zero,
      ``InfoTheory.PaperProofs.IcTensorSecondVariation.hasDerivAt_tensor_perturb_zero,
      ``InfoTheory.PaperProofs.IcTensorSecondVariation.tensor_chiSq_mul,
      ``InfoTheory.PaperProofs.IcTensorSecondVariation.hasDerivAt_firstVariation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
