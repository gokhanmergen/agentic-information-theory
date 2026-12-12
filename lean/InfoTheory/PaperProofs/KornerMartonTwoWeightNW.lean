import Mathlib

/-!
# Two-weight combination of the Nair–Wang modulo-sum converse

Companion to
`attempts/korner-marton-modulo-sum/2026-12-12-claude-opus-5-5-two-weight-nair-wang.md`.

Nair and Wang (ISIT 2020, Thm. 4) prove, for every weight `λ ≥ 1`,
`R_X + λ R_Y ≥ cX λ` and `λ R_X + R_Y ≥ cY λ`, where
`cX λ = H(XY) - C_x[H(Y) - λ H(Z)](p_X)` and symmetrically for `cY`.
Earlier sum-rate evaluations used only `λ = 1`.  This file proves the elementary
real-analysis steps that turn the whole family into a better sum-rate bound:

* `two_weight_combination` : the two inequalities at weights `λ, μ ≥ 1` (`λ μ > 1`) give
  `R_X + R_Y ≥ ((μ-1) cX + (λ-1) cY) / (λ μ - 1)`;
* `symmetric_combination` : at `λ = μ` with equal right-hand sides, `R_X + R_Y ≥ 2c/(1+λ)`;
* `no_gain_of_tangent` : if `c λ ≤ c 1 + D (λ-1)` for `λ ≥ 1` (concavity with right slope `D`)
  and `2 D ≤ c 1`, then `2 c λ / (1+λ) ≤ c 1` for every `λ ≥ 1`;
* `gain_of_deriv` : if `c` has right derivative `D` at `1` and `2 D > c 1`, then some `λ > 1`
  has `2 c λ / (1+λ) > c 1`.

For an exchangeable source with `H(Y) - H(Z)` strictly concave in `p_X`, the attempt file shows
`c 1 = H(X|Y) + H(Z)` and right slope `D = H(Z)` (Danskin), so the criterion `2D > c 1` reads
`H(Z) > H(X|Y)`, i.e. `I(Y;Z) > 0`.  The information-theoretic identification is not formalized.
-/

open Filter Topology Set

namespace InfoTheory.PaperProofs.KornerMartonTwoWeightNW

/-- Dual combination of two weighted rate constraints. -/
theorem two_weight_combination (RX RY cX cY lam mu : ℝ) (hl : 1 ≤ lam) (hm : 1 ≤ mu)
    (hlm : 1 < lam * mu) (h1 : cX ≤ RX + lam * RY) (h2 : cY ≤ mu * RX + RY) :
    ((mu - 1) * cX + (lam - 1) * cY) / (lam * mu - 1) ≤ RX + RY := by
  rw [div_le_iff₀ (by linarith)]
  have e1 : (mu - 1) * cX ≤ (mu - 1) * (RX + lam * RY) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have e2 : (lam - 1) * cY ≤ (lam - 1) * (mu * RX + RY) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith [e1, e2]

/-- Symmetric case `λ = μ`, equal right-hand sides. -/
theorem symmetric_combination (RX RY c lam : ℝ) (hl : 1 ≤ lam)
    (h1 : c ≤ RX + lam * RY) (h2 : c ≤ lam * RX + RY) :
    2 * c / (1 + lam) ≤ RX + RY := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [h1, h2]

/-- No improvement over `λ = 1` when the right slope is at most half the value at `1`. -/
theorem no_gain_of_tangent (c : ℝ → ℝ) (D : ℝ)
    (htan : ∀ lam, 1 ≤ lam → c lam ≤ c 1 + D * (lam - 1)) (hD : 2 * D ≤ c 1) :
    ∀ lam, 1 ≤ lam → 2 * c lam / (1 + lam) ≤ c 1 := by
  intro lam hl
  rw [div_le_iff₀ (by linarith)]
  have := htan lam hl
  have h3 : 2 * D * (lam - 1) ≤ c 1 * (lam - 1) := mul_le_mul_of_nonneg_right hD (by linarith)
  nlinarith [this, h3]

/-- Strict improvement over `λ = 1` when the right derivative exceeds half the value at `1`. -/
theorem gain_of_deriv (c : ℝ → ℝ) (D : ℝ) (hder : HasDerivWithinAt c D (Ici 1) 1)
    (hD : c 1 < 2 * D) : ∃ lam, 1 < lam ∧ c 1 < 2 * c lam / (1 + lam) := by
  have hI : HasDerivWithinAt c D (Ioi 1) 1 := hder.mono Ioi_subset_Ici_self
  have ht := (hasDerivWithinAt_iff_tendsto_slope).1 hI
  have hset : Ioi (1 : ℝ) \ {1} = Ioi 1 := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ne_of_gt h⟩
  rw [hset] at ht
  have hev : ∀ᶠ x in 𝓝[>] (1 : ℝ), c 1 / 2 < slope c 1 x :=
    ht.eventually (lt_mem_nhds (by linarith))
  have hpos : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, h1x⟩ := (hev.and hpos).exists
  refine ⟨x, h1x, ?_⟩
  have hx1 : 0 < x - 1 := by linarith
  rw [slope_def_field] at hx
  rw [lt_div_iff₀ hx1] at hx
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [hx]

end InfoTheory.PaperProofs.KornerMartonTwoWeightNW

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.KornerMartonTwoWeightNW.two_weight_combination,
      ``InfoTheory.PaperProofs.KornerMartonTwoWeightNW.symmetric_combination,
      ``InfoTheory.PaperProofs.KornerMartonTwoWeightNW.no_gain_of_tangent,
      ``InfoTheory.PaperProofs.KornerMartonTwoWeightNW.gain_of_deriv] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
