import InfoTheory.Solutions.IndexCodingLinearNonlinearGap
import InfoTheory.Solutions.LinearNetworkCodingGap

/-!
# Axiom audit for the uniform complement certificates and coding gaps

The paper's four numbered results are proved in the two solution
developments. This module checks their complete axiom dependencies.
-/

run_cmd do
  for result in [
      ``InfoTheory.Solutions.IndexCodingLinearNonlinearGap.proof,
      ``InfoTheory.Solutions.LinearNetworkCodingGap.proof,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.complement_weights,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.vector_lower_bound_on] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
