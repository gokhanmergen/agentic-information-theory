import InfoTheory.PaperProofs.TernaryMiExactSupport.Certificate
import InfoTheory.PaperProofs.TernaryMiExactSupport.EndToEnd

/-!
# Exact mutual-information modulus at `d = 3` on `[0, 1/7]`

Attempt `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md`.

`ternary_mi_modulus : miModulus 3 ε = 2 * binaryEntropy ε - ε` for `0 ≤ ε ≤ 1/7`
(bits), i.e. `M₃(ε) = 2h(ε) + ε log₂ C₃` with `C₃ = 1/2`.  The upper bound reuses the
data-processing reduction of the square case and replaces its separable per-letter
certificate by the coupled three-letter certificate `three_sum`.
-/

open Lean InfoTheory.PaperProofs.TernaryMiExact in
run_cmd do
  for result in [``kap2, ``lamR2, ``Aval2, ``lamA2, ``lamB2, ``log_le_quad, ``mul_log_chord,
      ``ell_le, ``psi3_crude, ``psi3_le, ``psi_le_big, ``three_sum, ``ternary_vector_bound,
      ``ternary_mono, ``ternary_mi_upper, ``ternary_mi_modulus] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
