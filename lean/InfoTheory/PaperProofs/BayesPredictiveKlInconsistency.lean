import InfoTheory.Solutions.BayesPredictiveKlConsistency

/-! Axiom audit for the one-step predictive risk spikes under KL support. -/

run_cmd do
  for result in [
      ``InfoTheory.Solutions.BayesPredictiveKlConsistency.exists_risk_spikes,
      ``InfoTheory.Solutions.BayesPredictiveKlConsistency.disproof] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
