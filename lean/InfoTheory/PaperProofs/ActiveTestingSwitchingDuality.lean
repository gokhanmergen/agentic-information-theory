module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Separation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Shortcut

/-!
# Lean proofs for "Two-Regime Chernoff--KL Duality and the Exact Double-Logarithmic
# Switching Law for Active Sequential Hypothesis Testing"

The support modules prove the single-node shortcut and fixed-topology dwell LP of Lemma 1,
and the finite path cost lower bounds for the three-hypothesis example of Proposition 1.
-/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_oracle_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_tree_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.dwell_minimum,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.dwell_weak_duality,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.dwell_strong_duality,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_used_leaf_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_dwell_strong_duality,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.adaptive_tree_shortcut] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
