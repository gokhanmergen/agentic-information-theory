import Mathlib
import Lean.Util.CollectAxioms

/-!
# Entropy chain identity behind the shortening–Turán spectral bound

For `0 < θ < 1` and `0 < δ < 1`,
`h(θ) + θ h(δ) = h(θδ) + (1 - θδ) h((1 - θ)/(1 - θδ))`,
with `h = Real.binEntropy` (nats). Choosing a set of `θn` coordinates and then `δθn`
of them is the same as choosing `θδn` coordinates and then the remaining `(θ - θδ)n`
among the other `(1 - θδ)n`.

Consequence used in the attempt: with a Gilbert–Varshamov-tight black box
`R_UB(δ) = log 2 - h(δ)`, the per-codeword neighbour exponent of the shortening–Turán
inequality at relative distance `ξ = θδ` equals the binomial value `R - log 2 + h(ξ)`,
so the method loses nothing.
-/

namespace InfoTheory.PaperProofs.BscShorteningTuranChain

open Real

theorem chain_identity {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    binEntropy θ + θ * binEntropy δ =
      binEntropy (θ * δ) + (1 - θ * δ) * binEntropy ((1 - θ) / (1 - θ * δ)) := by
  have hθδ : θ * δ < 1 := by nlinarith
  have ha : 0 < 1 - θ * δ := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hc : 1 - (1 - θ) / (1 - θ * δ) = θ * (1 - δ) / (1 - θ * δ) := by
    field_simp
    ring
  simp only [binEntropy, Real.log_inv]
  rw [hc, Real.log_div h1θ.ne' ha.ne', Real.log_div (by positivity) ha.ne',
    Real.log_mul hθ0.ne' h1δ.ne', Real.log_mul hθ0.ne' hδ0.ne']
  field_simp
  ring

/-- Lossless consequence for a GV-tight rate bound (nats): the exponent
`R - log 2 + θ log 2 + h(θ) - θ R_UB(δ) - (1 - θδ) h((1 - θ)/(1 - θδ))`
equals `R - log 2 + h(θδ)` when `R_UB(δ) = log 2 - h(δ)`. -/
theorem gv_lossless {θ δ : ℝ} (R : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    R - Real.log 2 + θ * Real.log 2 + binEntropy θ - θ * (Real.log 2 - binEntropy δ)
        - (1 - θ * δ) * binEntropy ((1 - θ) / (1 - θ * δ)) =
      R - Real.log 2 + binEntropy (θ * δ) := by
  have := chain_identity hθ0 hθ1 hδ0 hδ1
  linarith

end InfoTheory.PaperProofs.BscShorteningTuranChain

open Lean InfoTheory.PaperProofs.BscShorteningTuranChain in
run_cmd do
  for result in [``chain_identity, ``gv_lossless] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
