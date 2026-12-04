module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAScaleBudgets
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An event cover by normal exits, rare probe or fallback histories, and
late aborts gives a bounded expected entry magnitude when the admitted
stage scales halve. The events need not form a partition. -/
theorem phaseA_entry_magnitude_lintegral_le_of_cover (μ : Measure Ω)
    {E normal rare : Set Ω} (abort : ℕ → Set Ω) (X : Ω → ℝ≥0∞)
    (u : ℕ → ℝ) (K : ℕ) {uₛ D : ℝ} (huₛ : 0 < uₛ) (hD : 0 ≤ D)
    (hLo : ∀ k < K, uₛ ≤ u k) (hShrink : ∀ k, k+1 < K → u (k+1) ≤ u k/2)
    (hCover : E ⊆ normal ∪ rare ∪ ⋃ j : Fin K, abort j.val)
    (N R : ℝ≥0∞)
    (hNormal : (∫⁻ ω in normal, X ω ∂μ) ≤ N) (hRare : (∫⁻ ω in rare, X ω ∂μ) ≤ R)
    (hAbort : ∀ k < K, (∫⁻ ω in abort k, X ω ∂μ) ≤ ENNReal.ofReal (D/(u k)^5)) :
    (∫⁻ ω in E, X ω ∂μ) ≤ N+R+ENNReal.ofReal ((32/31:ℝ)*D/uₛ^5) := by
  let U := ⋃ j : Fin K, abort j.val
  have hSum : (∫⁻ ω in U, X ω ∂μ) ≤ ENNReal.ofReal ((32/31:ℝ)*D/uₛ^5) := calc
    _ ≤ ∑' j : Fin K, ∫⁻ ω in abort j.val, X ω ∂μ := lintegral_iUnion_le _ X
    _ ≤ ∑' j : Fin K, ENNReal.ofReal (D/(u j.val)^5) :=
      tsum_le_tsum fun j => hAbort j.val j.isLt
    _ = ENNReal.ofReal (∑ j ∈ Finset.range K, D/(u j)^5) := by
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal (D/(u j)^5)), ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      exact div_nonneg hD (pow_nonneg ((le_of_lt huₛ).trans (hLo j (Finset.mem_range.mp hj))) _)
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (phaseA_abort_charge_sum u (fun j => D/(u j)^5) K uₛ D huₛ hD hLo hShrink (fun _ _ => le_rfl))
  calc
    _ ≤ ∫⁻ ω in normal ∪ rare ∪ U, X ω ∂μ := lintegral_mono_set hCover
    _ ≤ (∫⁻ ω in normal ∪ rare, X ω ∂μ) + (∫⁻ ω in U, X ω ∂μ) := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add ((lintegral_union_le _ _ _).trans (add_le_add hNormal hRare)) hSum

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean Elab Command

run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_entry_magnitude_lintegral_le_of_cover
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
