import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.Majority

/-!
# Results of the symmetric primitive BSC relay manuscript

The three-repetition majority witness is stated using the operational capacity with an
all-sufficiently-large-blocklength achievability quantifier, deterministic encoders,
deterministic relay and decoder, and the physical bit-pipe rate `1 / 3`.
-/

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_rate,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_gap_of_entropy_gap,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_rational_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
