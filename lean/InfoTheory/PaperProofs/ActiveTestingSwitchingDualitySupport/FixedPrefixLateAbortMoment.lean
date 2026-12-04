module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A second moment of order `u^2` on the entry event and an abort
probability of order `u^(-12)` yield an `u^(-5)` charge, preserving
the probability of the entry event as a factor. -/
theorem lateAbort_lintegral_le_of_square_bound (μ : Measure Ω) {E F : Set Ω}
    (hF : MeasurableSet F) (hFE : F ⊆ E) {G : Ω → ℝ≥0∞} (hG : Measurable G)
    {u : ℝ} (hu : 0 < u) (C D : ℝ≥0∞)
    (hSquare : (∫⁻ ω in E, G ω ^ 2 ∂μ) ≤ C * ENNReal.ofReal (u^2) * μ E)
    (hRare : μ F ≤ D * ENNReal.ofReal ((u^12)⁻¹) * μ E) :
    (∫⁻ ω in F, G ω ∂μ) ≤ (C+D)*ENNReal.ofReal ((u^5)⁻¹)*μ E := by
  let W := ENNReal.ofReal (u^7)
  have hW₀ : W ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hu 7)).ne'
  have hW₁ : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hy (x : ℝ≥0∞) : x ≤ W⁻¹*x^2 + W := by
    by_cases hx : x ≤ W
    · exact hx.trans (le_add_left (le_refl W))
    · have hmul : x*W ≤ x^2 := by
        rw [pow_two]
        gcongr
        exact le_of_not_ge hx
      have hd := (ENNReal.le_div_iff_mul_le (Or.inl hW₀) (Or.inl hW₁)).2 hmul
      exact (show x ≤ W⁻¹*x^2 by simpa only [div_eq_mul_inv, mul_comm] using hd).trans
        (le_add_right (le_refl _))
  have hSecond : (∫⁻ ω in F, G ω^2 ∂μ) ≤ C * ENNReal.ofReal (u^2) * μ E :=
    (lintegral_mono_set hFE).trans hSquare
  have hDiff : W⁻¹ * ENNReal.ofReal (u^2) = ENNReal.ofReal ((u^5)⁻¹) := by
    dsimp only [W]
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos hu 7), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hu.ne']
  have hProb : W * ENNReal.ofReal ((u^12)⁻¹) = ENNReal.ofReal ((u^5)⁻¹) := by
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hu.ne']
  calc
    _ ≤ ∫⁻ ω in F, W⁻¹*G ω^2 + W ∂μ := setLIntegral_mono' hF (fun ω _ => hy (G ω))
    _ = W⁻¹*(∫⁻ ω in F, G ω^2 ∂μ) + W*μ F := by
      have hpow : Measurable (fun ω => G ω^2) := hG.pow_const 2
      have hmul : Measurable (fun ω => W⁻¹*G ω^2) := measurable_const.mul hpow
      rw [lintegral_add_left hmul, lintegral_const_mul _ hpow, setLIntegral_const]
    _ ≤ W⁻¹*(C * ENNReal.ofReal (u^2) * μ E) + W*(D * ENNReal.ofReal ((u^12)⁻¹) * μ E) := by
      gcongr
    _ = _ := by
      rw [add_mul, add_mul]
      congr 1
      · rw [show W⁻¹*(C * ENNReal.ofReal (u^2) * μ E) =
            C*(W⁻¹ * ENNReal.ofReal (u^2))*μ E by ac_rfl, hDiff]
      · rw [show W*(D * ENNReal.ofReal ((u^12)⁻¹) * μ E) =
            D*(W * ENNReal.ofReal ((u^12)⁻¹))*μ E by ac_rfl, hProb]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean Elab Command

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.lateAbort_lintegral_le_of_square_bound
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
