import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.Scalar

/-!
# Lean proofs for the cascade rate-distortion manuscript

Finite product-form witnesses for the Cuff--Su--El Gamal outer region,
the strict pure-relay inequality and quantitative separation algebra for
binary erasure side information, and the Gaussian witness variance identities.
-/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CascadeRateDistortion.finite_witness_in_outer,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_relay_strict,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_gap_from_component_bounds,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussian_witness_variance_algebra] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
