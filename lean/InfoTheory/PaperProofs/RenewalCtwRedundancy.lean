import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.MinimaxLower
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.RenewalProcess
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CtwLowerWitnesses
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CtwUpperRate
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.MinimaxUpper
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PriorEventConverse
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapHypercube
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Oracle
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PoissonTilt
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.TwoPoint
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.SparseGap
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.LatentGaps

/-!
# Stationary renewals and exact unknown-past KT context-tree weighting

The stationary countdown process realizes the renewal block marginals. The
parameter-free horizon mixture attains the minimax rate, and exact Willems
KT-CTW incurs the additional logarithmic factor in the worst case and
along a subsequence for one fixed stationary ergodic source.
-/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory Filter
open scoped ENNReal

private theorem zero_block_kl (P Q : PMF (Word 0)) :
    klDivergence (finiteLaw P) (finiteLaw Q) = 0 := by
  have h (R : PMF (Word 0)) (w : Word 0) : (finiteLaw R).pmf w = 1 := by
    have hh := (finiteLaw R).sum_one
    have he : (Finset.univ : Finset (Word 0)) = {w} := by
      apply Finset.ext
      intro v
      rw [Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Finset.mem_univ _⟩
    rwa [he, Finset.sum_singleton] at hh
  simp [klDivergence, h, log2]

/-- A single stationary ergodic source attains the logarithmic KT-CTW penalty
along the specified sparse horizons, while the parameter-free code attains
the minimax upper rate at every block length. -/
theorem ctw_sparse_fixed_separation {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    let gap := sparseGap β C hβ hC
    let hμ := meanGap_ne_top hβ hC (sparseGap_powerTail hβ hC)
    let P := fun n => finiteLaw (renewalBlock gap hμ n)
    PowerTail β C gap ∧ 0 < gap 0 ∧ Ergodic streamShift (renewalProcess gap hμ) ∧
      ∃ c_mm c_ctw : ℝ, 0 < c_mm ∧ 0 < c_ctw ∧
        (∀ n, klDivergence (P n) (finiteLaw (Q_mm n)) ≤ c_mm * (n : ℝ) ^ (1 / (1 + β))) ∧
        (∃ j₀ : ℕ, ∀ j ≥ j₀,
          c_ctw * (sparseHorizon β j : ℝ) ^ (1 / (1 + β)) * log2 (sparseHorizon β j) ≤
            klDivergence (P (sparseHorizon β j)) (finiteLaw (ctwBlock (sparseHorizon β j)))) ∧
        (c_ctw : EReal) ≤ limsup (fun n : ℕ => ((klDivergence (P n) (finiteLaw (ctwBlock n)) /
          ((n : ℝ) ^ (1 / (1 + β)) * log2 n) : ℝ) : EReal)) atTop := by
  let gap := sparseGap β C hβ hC
  have hp := sparseGap_powerTail hβ hC
  let hμ := meanGap_ne_top hβ hC hp
  obtain ⟨c_mm, hc_mm, hmm⟩ := minimax_renewal_upper hβ hC
  obtain ⟨c_ctw, hc_ctw, j₀, hctw⟩ := ctw_sparse_subsequence_lower hβ hC
  refine ⟨hp, sparseGap_zero_pos hβ hC, renewalProcess_ergodic gap hμ,
    c_mm, c_ctw, hc_mm, hc_ctw, ?_, ⟨j₀, hctw⟩, ?_⟩
  · intro n
    cases n with
    | zero => rw [zero_block_kl]; positivity
    | succ n => exact hmm gap hp (n + 1) (by omega)
  · refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
    apply frequently_atTop.mpr
    intro N
    let j := max (max N 2) j₀
    let n := sparseHorizon β j
    have hn := sparseHorizon_ge_index hβ j
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl : 0 < log2 (n : ℝ) :=
      div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
    refine ⟨n, by omega, EReal.coe_le_coe_iff.mpr ?_⟩
    apply (le_div_iff₀ (mul_pos (by positivity) hl)).2
    simpa only [← mul_assoc] using hctw j (le_max_right _ _)

run_cmd do
  let env ← Lean.getEnv
  for (name, info) in env.constants.toList do
    if info.isTheorem && (`InfoTheory.PaperProofs.RenewalCtwRedundancy).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RenewalCtwRedundancy
