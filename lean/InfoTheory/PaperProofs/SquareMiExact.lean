import InfoTheory.PaperProofs.SquareMiExactSupport.Certificate

/-!
# Exact mutual-information modulus at square input alphabets: analytic core

Attempt `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-square-exact-mi.md`.
For `d = k²` the upper bound `M_d(ε) ≤ 2h(ε) + 2ε log₂(k-1)` on `0 ≤ ε ≤ 1 - 1/k`
reduces (data processing to the statistic `X·1{X=Y}`) to the vector inequality
`vector_bound`, proved here from the per-letter certificate `psi_le`.
-/

open Lean InfoTheory.PaperProofs.SquareMiExact in
run_cmd do
  for result in [``gibbs, ``gibbs_mono, ``omega_tangent, ``quad_le, ``lemmaK,
      ``param_facts, ``psi_le, ``const_eq, ``vector_bound, ``vector_bound_card] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
