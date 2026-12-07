import InfoTheory.PaperProofs.HolderKlFastRate
import InfoTheory.PaperProofs.HolderKlFastRateSupport.CellCoverOne

/-! # Fast forward-KL rate at and below the critical radius (dimension one, β ≤ 2)

* `minimax_forwardKL_fast_rate_le_two`: for `1 < β ≤ 2` and every
  `L ≤ L₀(β) = β(β+1)` (`criticalRadius β`), including the critical radius, the
  minimax forward KL risk over `holderClass 1 β L` is `O(n^(-2β/(2β+1)))`. The
  proof combines the critical quadratic envelope `f ≥ c min(x,1-x)²`
  (`envelope_critical_le_two`), the order-one cell entropy
  (`cellEntropy_order_one`) and the envelope-adapted dyadic cover
  (`minimaxRisk_dyadic`) with accuracy exponent `s = 1`.
* `minimax_forwardKL_fast_rate_upto_two`: the same bound for every `0 < β ≤ 2`.
* `minimax_forwardKL_dichotomy_le_two`: together with
  `minimax_forwardKL_slow_rate_one_dim`, the one-dimensional dichotomy for
  `0 < β ≤ 2` (upper bound on the fast side, two-sided bounds on the slow side).
-/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

theorem holderClass_eq_of_le_two {β L : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2) :
    holderClass 1 β L = holderDensities 1 1 (holderFraction β) L := by
  unfold holderClass
  rw [holderOrder_of_le_two hβ1 hβ2]

theorem holderFraction_add_one_of_le_two {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2) :
    holderFraction β + 1 = β := by
  have := holderOrder_add_fraction' β
  rw [holderOrder_of_le_two hβ1 hβ2] at this
  push_cast at this
  linarith

/-- **Fast rate at and below the critical radius for `1 < β ≤ 2`.** For every
`L ≤ criticalRadius β = β(β+1)` the minimax forward KL risk over
`holderClass 1 β L` is at most `C n^(-2β/(2β+1))`. -/
theorem minimax_forwardKL_fast_rate_le_two {β L : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (hL : L ≤ criticalRadius β) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  have hβ : 0 < β := by linarith
  set L₀ := criticalRadius β with hL₀
  have hL₀p : 0 < L₀ := criticalRadius_pos hβ
  have hαβ := holderFraction_add_one_of_le_two hβ1 hβ2
  set α := holderFraction β with hαdef
  have hα : 0 < α := holderFraction_pos' hβ
  obtain ⟨K₀, -, hCover⟩ := holderDensities_uniformEntropy (d := 1) (l := 1) one_pos hα hL₀p
  obtain ⟨M, hMb⟩ := holderDensity_bounded_of_uniformEntropy hCover
  obtain ⟨A, hA, hCE⟩ := cellEntropy_order_one hα hL₀p
  rw [hαβ] at hCE
  have hcls := holderClass_eq_of_le_two (L := L₀) hβ1 hβ2
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨c, hc, henv⟩ := envelope_critical_le_two hβ1 hβ2 (le_refl L₀)
  obtain ⟨C, hC, hrate⟩ := minimaxRisk_dyadic (F := holderClass 1 β L₀) (M := max M 0) (c := c)
    (γ := 2) (s := 1) (A := A) hβ one_pos hβ1 (by norm_num) hc hA hM0
    (fun f hf => by rw [hcls] at hf; exact hf.1)
    (fun f hf x => by rw [hcls] at hf; exact (hMb f hf x).trans (le_max_left _ _))
    (fun f hf x => by
      rw [Real.rpow_two]
      exact henv f hf x)
    (fun a h δ ha hh hah hδ hδ1 => by
      obtain ⟨T, hT, g, hg, hlog, hnet⟩ := hCE a h δ ha hh hah hδ hδ1
      exact ⟨T, hT, g, hg, hlog, fun f hf => hnet f (hcls ▸ hf)⟩)
  exact ⟨C, hC, fun n hn => (minimaxForwardRisk_mono (holderClass_mono hL) n).trans (hrate n hn)⟩

/-- **Fast rate at and below the critical radius for `0 < β ≤ 2`.** -/
theorem minimax_forwardKL_fast_rate_upto_two {β L : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hL : L ≤ criticalRadius β) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  rcases le_or_gt β 1 with h1 | h1
  · exact minimax_forwardKL_fast_rate_le_one hβ h1 hL
  · exact minimax_forwardKL_fast_rate_le_two h1 hβ2 hL

/-- **One-dimensional dichotomy for `0 < β ≤ 2`.** At and below the critical
radius the risk is `O(n^(-2β/(2β+1)))`; above it the risk is `Θ(n^(-β/(β+1)))`. -/
theorem minimax_forwardKL_dichotomy_le_two {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
    (∀ L, L ≤ criticalRadius β → ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))) ∧
    (∀ L, criticalRadius β < L → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
          minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
          ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1))))) :=
  ⟨fun _ hL => minimax_forwardKL_fast_rate_upto_two hβ hβ2 hL,
    fun _ hL => minimax_forwardKL_slow_rate_one_dim hβ hL⟩

run_cmd do
  for result in #[``holderClass_eq_of_le_two, ``holderFraction_add_one_of_le_two,
      ``minimax_forwardKL_fast_rate_le_two, ``minimax_forwardKL_fast_rate_upto_two,
      ``minimax_forwardKL_dichotomy_le_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
