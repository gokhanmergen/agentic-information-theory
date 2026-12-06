import InfoTheory.Solutions.MacWithFeedbackSupport.Selector
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel
import InfoTheory.Bridge.ContinuityAndShearer

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

private noncomputable def baseSelector := selector 0 le_rfl zero_le_one

/-- The contribution from paths on which no output was replaced by the smoothing coin. -/
theorem selector_likelihood_domination {k : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (s : MACFeedbackStrat k (Fin 2) (Fin 2) × MACFeedbackStrat k (Fin 2) (Fin 2))
    (y : Fin k → Fin 2) :
    (1 - δ) ^ k * strategyLikelihood baseSelector s y ≤
      strategyLikelihood (selector δ hδ₀ hδ₁) s y := by
  let x (i : Fin k) :=
    (s.1 i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩),
      s.2 i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩))
  have hpow : (∏ _ : Fin k, (1 - δ)) = (1 - δ) ^ k := by simp
  change (1 - δ) ^ k * (∏ i, baseSelector.trans (x i) (y i)) ≤
    ∏ i, (selector δ hδ₀ hδ₁).trans (x i) (y i)
  rw [← hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (sub_nonneg.mpr hδ₁) (baseSelector.nonneg _ _)
  · intro i _
    suffices (1 - δ) * baseSelector.trans (x i) (y i) + δ / 2 =
        (selector δ hδ₀ hδ₁).trans (x i) (y i) by
      rw [← this]
      linarith only [hδ₀]
    simp [baseSelector, selector]

/-- A common component with mass `c` bounds total variation by `1 - c`. -/
theorem tv_le_one_sub_of_domination {X : Type*} [Fintype X] (P Q : ProbDist X)
    {c : ℝ} (hc : c ≤ 1) (h : ∀ x, c * P.pmf x ≤ Q.pmf x) :
    tvDistance P Q ≤ 1 - c := by
  rw [Bridge.tvDistance_eq_one_sub_sum_min]
  have hsum : ∑ x, c * P.pmf x ≤ ∑ x, min (P.pmf x) (Q.pmf x) :=
    Finset.sum_le_sum fun x _ =>
      le_min ((mul_le_mul_of_nonneg_right hc (P.nonneg x)).trans_eq (one_mul _)) (h x)
  rw [← Finset.mul_sum, P.sum_one, mul_one] at hsum
  exact sub_le_sub_left hsum 1

open Classical in
/-- Uniform TV bound for the causal rows of the smoothed base selector. -/
theorem selector_row_tv_le {k : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (s : MACFeedbackStrat k (Fin 2) (Fin 2) × MACFeedbackStrat k (Fin 2) (Fin 2)) :
    tvDistance (Bridge.dmcRow (strategyChannel baseSelector k) s)
        (Bridge.dmcRow (strategyChannel (selector δ hδ₀ hδ₁) k) s) ≤
      1 - (1 - δ) ^ k := by
  apply tv_le_one_sub_of_domination
  · exact pow_le_one₀ (sub_nonneg.mpr hδ₁) (by linarith only [hδ₀])
  · exact selector_likelihood_domination hδ₀ hδ₁ s

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.selector_row_tv_le
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
