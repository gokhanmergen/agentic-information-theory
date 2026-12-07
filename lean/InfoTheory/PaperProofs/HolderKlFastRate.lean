import InfoTheory.PaperProofs.HolderKlFastRateSupport.FloorRate
import InfoTheory.PaperProofs.HolderKlRadiusEnvelope

/-! # Fast forward-KL rate below the critical radius (dimension one)

For `0 < β ≤ 1` and `0 ≤ L < L₀(β) = β + 1` (`criticalRadius β`), every density
of `holderClass 1 β L` is bounded below by `1 - L'/L₀ > 0` for any
`L < L' < L₀`, and the minimax forward KL risk is `O(n^(-2β/(2β+1)))`.
This is the strictly subcritical part of the fast side of the one-dimensional
dichotomy; the slow side is `minimax_forwardKL_slow_rate_one_dim`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- The Hölder density class grows with the radius. -/
theorem holderDensities_mono {d l : ℕ} {α L L' : ℝ} (hLL : L ≤ L') :
    holderDensities d l α L ⊆ holderDensities d l α L' := by
  rintro f ⟨hD, g, hg, hC, hH⟩
  refine ⟨hD, g, hg, hC, fun u x y => (hH u x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hLL (Real.rpow_nonneg (norm_nonneg _) _)

theorem holderClass_mono {d : ℕ} {β L L' : ℝ} (hLL : L ≤ L') :
    holderClass d β L ⊆ holderClass d β L' :=
  holderDensities_mono hLL

/-- Rewriting `(n+1)^(-p) ≤ n^(-p)` for `p ≥ 0`. -/
theorem succ_rpow_neg_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) :
    ((n+1 : ℕ) : ℝ) ^ (-p) ≤ (n : ℝ) ^ (-p) :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_succ n)
    (neg_nonpos.mpr hp)

/-- **Fast rate below the critical radius for `β ≤ 1`.** For `0 < β ≤ 1` and
`0 ≤ L < criticalRadius β`, the minimax forward KL risk over `holderClass 1 β L`
is at most `C n^(-2β/(2β+1))`. -/
theorem minimax_forwardKL_fast_rate_floor {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hL0 : 0 ≤ L) (hL : L < criticalRadius β) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  set L' := (L + criticalRadius β) / 2 with hL'def
  have hL'pos : 0 < L' := by
    have := criticalRadius_pos hβ
    rw [hL'def]; linarith
  have hLL' : L ≤ L' := by rw [hL'def]; linarith
  have hL'0 : L' < criticalRadius β := by rw [hL'def]; linarith
  have hα := holderFraction_pos' hβ
  obtain ⟨K, hK, hCover⟩ := holderDensities_uniformEntropy
    (d := 1) (l := holderOrder β) (α := holderFraction β) one_pos hα hL'pos
  obtain ⟨B, hB⟩ := holderDensity_bounded_of_uniformEntropy hCover
  set ρ := 1 - L' / criticalRadius β with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef, sub_pos, div_lt_one (criticalRadius_pos hβ)]
    exact hL'0
  have hfloor : ∀ f ∈ holderClass 1 β L', ∀ x, ρ ≤ f x :=
    fun f hf x => floor_of_lt_le_one hβ hβ1 hL'pos.le hf x
  have hsum : (holderOrder β : ℝ) + holderFraction β = β := holderOrder_add_fraction' β
  have ha : (0 : ℝ) < ((1 : ℕ) : ℝ) / (holderOrder β + holderFraction β) := by
    rw [hsum]; positivity
  refine ⟨K * 2^(((1 : ℕ) : ℝ) / (holderOrder β + holderFraction β)) + 1/(4*ρ),
    by positivity, fun n hn => ?_⟩
  have h := minimaxRisk_of_uniformEntropy_floor (μ := cubeMeasure 1) ha hρ hCover
    (fun _ hf => hf.1) hB hfloor n
  refine (minimaxForwardRisk_mono (holderClass_mono hLL') n).trans (h.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hexp : 2 / (2 + ((1 : ℕ) : ℝ) / (holderOrder β + holderFraction β)) = 2*β/(2*β+1) := by
    rw [hsum]
    field_simp
    push_cast
    ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_left (succ_rpow_neg_le hn (by positivity)) (by positivity)

run_cmd do
  for result in #[``holderDensities_mono, ``holderClass_mono, ``minimax_forwardKL_fast_rate_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
