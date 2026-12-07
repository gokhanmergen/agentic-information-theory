import Mathlib
import Lean.Util.CollectAxioms

/-!
Standalone algebra checks for the general-activity-probability Gaussian erasure channel
(attempt 2026-12-07-claude-opus-5-5-general-p-third-order.md).
Run from `lean/`:  `lake env lean ../attempts/gaussian-erasure-channel-dispersion/code/GecGeneralPAlgebra.lean`
-/

/-- Two-point expansion of the third central moment, before averaging over `B`:
`D = (H - p) m + H B` with `H ∈ {0,1}`, `P(H = 1) = p`. -/
theorem gecTwoPointCubic (p m B : ℝ) :
    (1 - p) * (-p * m) ^ 3 + p * ((1 - p) * m + B) ^ 3 =
      p * (1 - p) * (1 - 2 * p) * m ^ 3 + 3 * p * (1 - p) ^ 2 * m ^ 2 * B
        + 3 * p * (1 - p) * m * B ^ 2 + p * B ^ 3 := by
  ring

/-- Two-point expansion of the variance: `E D² = p(1-p) m² + p E B²` after `E B = 0`. -/
theorem gecTwoPointSquare (p m B : ℝ) :
    (1 - p) * (-p * m) ^ 2 + p * ((1 - p) * m + B) ^ 2 =
      p * (1 - p) * m ^ 2 + 2 * p * (1 - p) * m * B + p * B ^ 2 := by
  ring

/-- Gaussian averaging of `v_p`: with `E G² = P`, `E G⁴ = 3P²`, the average of
`p(1-p) m(G)² + p (G²/s² + P²/(2 s²))`, `m(G) = c + (G² - P)/(2 s)`, equals
`p(1-p)(c² + P²/(2 s²)) + p P/s - ...`; here written with the moments substituted. -/
theorem gecAveragedVariance (p c P : ℝ) (hs : 1 + P ≠ 0) :
    let s := 1 + P
    -- E m(G)² = c² + E(G²-P)²/(4s²) = c² + 2P²/(4s²)
    p * (1 - p) * (c ^ 2 + 2 * P ^ 2 / (4 * s ^ 2)) + p * (P / s ^ 2 + P ^ 2 / (2 * s ^ 2)) =
      p * (1 - p) * c ^ 2 + p * P / s - p ^ 2 * P ^ 2 / (2 * s ^ 2) := by
  intro s
  have hs' : s ≠ 0 := hs
  field_simp
  ring

/-- Leading coefficient of the third cumulant: the `x⁶` part of `p(1-p)(1-2p) m³` with
`m = c + (x² - P)/(2s)` is `p(1-p)(1-2p)/(8 s³)`; it vanishes exactly at `p = 1/2`. -/
theorem gecCubicLeadingVanishes (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) * (1 - 2 * p) = 0 ↔ p = 1 / 2 := by
  constructor
  · intro h
    have h1 : p ≠ 0 := ne_of_gt hp0
    have h2 : 1 - p ≠ 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h1
      · exact absurd h h2
    · linarith
  · intro h; subst h; ring

run_cmd do
  for decl in [``gecTwoPointCubic, ``gecTwoPointSquare, ``gecAveragedVariance,
      ``gecCubicLeadingVanishes] do
    let axioms ← Lean.collectAxioms decl
    unless (axioms.filter fun a =>
        !#[``propext, ``Classical.choice, ``Quot.sound].contains a).isEmpty do
      throwError "{decl} depends on disallowed axioms: {axioms}"
