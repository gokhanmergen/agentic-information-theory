import InfoTheory.Solutions.MacWithFeedbackSupport.GenieHorizon
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorConvexity
import InfoTheory.Solutions.MacWithFeedbackSupport.StatementBypass

namespace InfoTheory.Solutions.MacWithFeedback

open Set MacWithFeedbackSupport
open InfoTheory.Problems.MacWithFeedback (Statement coverLeungKLetterRegion)

private theorem selector_region_genie_cap {k : ℕ} {cap : ℝ}
    (hcap : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ cap)
    (hk : 0 < k)
    {r : ℝ × ℝ} (hr : r ∈ coverLeungKLetterRegion k randomSelector) :
    r.1 + r.2 ≤ 2 * cap := by
  rw [region_eq_closure_rawStrategyRegion] at hr
  apply closure_minimal (s := rawStrategyRegion k randomSelector)
    (t := {q : ℝ × ℝ | q.1 + q.2 ≤ 2 * cap}) _
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hr
  rintro q ⟨_, _, u, p, P₁, P₂, h₁, h₂, h₁₂⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have scale {a b : ℝ} (h : a ≤ (1 / (k : ℝ)) * b) : (k : ℝ) * a ≤ b := by
    rw [one_div, inv_mul_eq_div] at h
    simpa [mul_comm a (k : ℝ)] using (le_div_iff₀ hkR).mp h
  exact selector_strategy_cuts_sum_le hcap hk p P₁ P₂ q.1 q.2
    (scale h₁) (scale h₂) (scale h₁₂)

private theorem selector_closed_genie_cap (r : ℝ × ℝ) (hr : r ∈ closure selectorInformationSet) :
    min r.1 r.2 < 632 / 1000 := by
  obtain ⟨cap, hlt, hcap⟩ := genie_uniform_integrand_cap
  suffices h : min r.1 r.2 ≤ 2 * cap by linarith only [h, hlt]
  apply closure_minimal (s := selectorInformationSet)
    (t := {q : ℝ × ℝ | min q.1 q.2 ≤ 2 * cap}) _
    (isClosed_le (continuous_fst.min continuous_snd) continuous_const) hr
  rintro q ⟨k, u, hk, p, P₁, P₂, rfl⟩
  obtain ⟨rates, hmem, hsum⟩ := strategyPair_sum_attained hk p P₁ P₂
  change min (selectorStrategyPair k p P₁ P₂).1 (selectorStrategyPair k p P₁ P₂).2 ≤ 2 * cap
  rw [← hsum]
  exact selector_region_genie_cap hcap hk hmem

/-- The half-erasure binary random selector has no finite strategy horizon
under the universal stabilization assumption. -/
theorem disproof : ¬ Statement := by
  intro hStmt
  obtain ⟨k, hk, heq⟩ := hStmt 2 2 3 randomSelectorHalf
  exact selector_no_stabilization_of_bounds selectorInformationSet_convex
    (fun r hr => (selector_closed_genie_cap r hr).le)
    (fun j hj => strategy_region_achievable_of_statement hStmt randomSelectorHalf j hj) k hk heq

end InfoTheory.Solutions.MacWithFeedback

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedback.disproof
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
