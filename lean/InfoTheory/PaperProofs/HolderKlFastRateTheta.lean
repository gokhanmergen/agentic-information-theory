import InfoTheory.PaperProofs.HolderKlFastRateLeTwo
import InfoTheory.PaperProofs.HolderKlFastRateSupport.PerturbationLower

/-! # Two-sided one-dimensional radius dichotomy for β ≤ 2

* `minimax_forwardKL_fast_lower_dim`: for every dimension `d ≥ 1`, smoothness
  `β > 0` and radius `L > 0`, the minimax forward KL risk over `holderClass d β L`
  is at least `c n^(-2β/(2β+d))` (bump perturbations of the uniform density and
  the affinity hypercube bound).
* `minimax_forwardKL_fast_theta_le_two`: in dimension one, for `0 < β ≤ 2` and
  `0 < L ≤ L₀(β)` (`criticalRadius β`), the risk is `Θ(n^(-2β/(2β+1)))`.
* `minimax_forwardKL_theta_dichotomy_le_two`: for `0 < β ≤ 2`, the risk is
  `Θ(n^(-2β/(2β+1)))` for `0 < L ≤ L₀(β)` and `Θ(n^(-β/(β+1)))` for `L > L₀(β)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- **Fast-rate lower bound in every dimension.** -/
theorem minimax_forwardKL_fast_lower_dim {d : ℕ} {β L : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(2*β/(2*β+d)))) ≤
        minimaxForwardRisk (cubeMeasure d) (holderClass d β L) n := by
  have h := holderRisk_lower_fast (d := d) (l := holderOrder β) hd (holderFraction_pos' hβ)
    (holderFraction_le_one' hβ) hL
  rw [holderOrder_add_fraction' β] at h
  exact h

/-- **Fast-rate lower bound in dimension one.** -/
theorem minimax_forwardKL_fast_lower {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(2*β/(2*β+1)))) ≤
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n := by
  have h := minimax_forwardKL_fast_lower_dim (d := 1) one_pos hβ hL
  simpa using h

/-- **Two-sided fast rate at and below the critical radius, `0 < β ≤ 2`.** -/
theorem minimax_forwardKL_fast_theta_le_two {β L : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hL0 : 0 < L) (hL : L ≤ criticalRadius β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(2*β/(2*β+1)))) ≤
          minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
          ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  obtain ⟨c, hc, hlow⟩ := minimax_forwardKL_fast_lower hβ hL0
  obtain ⟨C, hC, hup⟩ := minimax_forwardKL_fast_rate_upto_two hβ hβ2 hL
  exact ⟨c, hc, C, hC, fun n hn => ⟨hlow n hn, hup n hn⟩⟩

/-- **One-dimensional two-sided radius dichotomy for `0 < β ≤ 2`.** For
`0 < L ≤ L₀(β)` the minimax forward KL risk is `Θ(n^(-2β/(2β+1)))`; for
`L > L₀(β)` it is `Θ(n^(-β/(β+1)))`. -/
theorem minimax_forwardKL_theta_dichotomy_le_two {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
    (∀ L, 0 < L → L ≤ criticalRadius β → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(2*β/(2*β+1)))) ≤
          minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
          ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))) ∧
    (∀ L, criticalRadius β < L → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
          minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
          ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1))))) :=
  ⟨fun _ hL0 hL => minimax_forwardKL_fast_theta_le_two hβ hβ2 hL0 hL,
    fun _ hL => minimax_forwardKL_slow_rate_one_dim hβ hL⟩

run_cmd do
  for result in #[``minimax_forwardKL_fast_lower_dim, ``minimax_forwardKL_fast_lower,
      ``minimax_forwardKL_fast_theta_le_two, ``minimax_forwardKL_theta_dichotomy_le_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
