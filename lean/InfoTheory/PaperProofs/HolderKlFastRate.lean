import InfoTheory.PaperProofs.HolderKlFastRateSupport.FloorRate
import InfoTheory.PaperProofs.HolderKlFastRateSupport.DyadicRate
import InfoTheory.PaperProofs.HolderKlRadiusEnvelope

/-! # Fast forward-KL rate at and below the critical radius (dimension one, β ≤ 1)

* `minimax_forwardKL_fast_rate_floor`: for `0 < β ≤ 1` and `0 ≤ L < L₀(β) = β + 1`
  (`criticalRadius β`) every density of `holderClass 1 β L` has a floor, and the
  uniform cover of the suite gives risk `O(n^(-2β/(2β+1)))`.
* `minimax_forwardKL_fast_rate_le_one`: for `0 < β ≤ 1` and every `L ≤ L₀(β)`,
  including the critical radius, the minimax forward KL risk is `O(n^(-2β/(2β+1)))`.
  The proof uses the linear envelope `f ≥ (1 - 2^(-β)) min(x, 1-x)` and the
  envelope-adapted dyadic cover (`minimaxRisk_dyadic`).
* `minimax_forwardKL_dichotomy_le_one`: together with the slow-rate theorem
  `minimax_forwardKL_slow_rate_one_dim`, the one-dimensional dichotomy for `β ≤ 1`
  (upper bounds on the fast side, two-sided bounds on the slow side).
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

theorem holderClass_eq_of_le_one {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    holderClass 1 β L = holderDensities 1 0 β L := by
  have hfrac : holderFraction β = β := by
    have := holderOrder_add_fraction' β
    rw [holderOrder_of_le_one hβ hβ1] at this
    simpa using this
  unfold holderClass
  rw [holderOrder_of_le_one hβ hβ1, hfrac]

/-- **Fast rate at and below the critical radius for `β ≤ 1`.** For `0 < β ≤ 1`
and every `L ≤ criticalRadius β = β + 1`, the minimax forward KL risk over
`holderClass 1 β L` is at most `C n^(-2β/(2β+1))`. -/
theorem minimax_forwardKL_fast_rate_le_one {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hL : L ≤ criticalRadius β) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  set L₀ := criticalRadius β with hL₀
  have hL₀p : 0 < L₀ := criticalRadius_pos hβ
  obtain ⟨K₀, -, hCover⟩ := holderDensities_uniformEntropy (d := 1) (l := 0) one_pos hβ hL₀p
  obtain ⟨M, hMb⟩ := holderDensity_bounded_of_uniformEntropy hCover
  obtain ⟨A, hA, hCE⟩ := cellEntropy_order_zero hβ hL₀p
  have hcls := holderClass_eq_of_le_one (L := L₀) hβ hβ1
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  set c := 1 - (1/2 : ℝ)^β with hcdef
  have hc : 0 < c := by
    rw [hcdef, sub_pos]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  obtain ⟨C, hC, hrate⟩ := minimaxRisk_dyadic (F := holderClass 1 β L₀) (M := max M 0) (c := c)
    (γ := 1) (s := β/2) (A := A) hβ (by positivity) (by linarith) (by linarith) hc hA hM0
    (fun f hf => by rw [hcls] at hf; exact hf.1)
    (fun f hf x => by rw [hcls] at hf; exact (hMb f hf x).trans (le_max_left _ _))
    (fun f hf x => by
      rw [Real.rpow_one]
      exact envelope_of_le_one hβ hβ1 le_rfl hf x)
    (fun a h δ ha hh hah hδ hδ1 => by
      obtain ⟨T, hT, g, hg, hlog, hnet⟩ := hCE a h δ ha hh hah hδ hδ1
      exact ⟨T, hT, g, hg, hlog, fun f hf => hnet f (hcls ▸ hf)⟩)
  exact ⟨C, hC, fun n hn => (minimaxForwardRisk_mono (holderClass_mono hL) n).trans (hrate n hn)⟩

/-- **One-dimensional dichotomy for `β ≤ 1`.** At and below the critical radius the
risk is `O(n^(-2β/(2β+1)))`; above it the risk is `Θ(n^(-β/(β+1)))`. -/
theorem minimax_forwardKL_dichotomy_le_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    (∀ L, L ≤ criticalRadius β → ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))) ∧
    (∀ L, criticalRadius β < L → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
          minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
          ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1))))) :=
  ⟨fun _ hL => minimax_forwardKL_fast_rate_le_one hβ hβ1 hL,
    fun _ hL => minimax_forwardKL_slow_rate_one_dim hβ hL⟩

run_cmd do
  for result in #[``holderDensities_mono, ``holderClass_mono, ``minimax_forwardKL_fast_rate_floor,
      ``holderClass_eq_of_le_one, ``minimax_forwardKL_fast_rate_le_one,
      ``minimax_forwardKL_dichotomy_le_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
