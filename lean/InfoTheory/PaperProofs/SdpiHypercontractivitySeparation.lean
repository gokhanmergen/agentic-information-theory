import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Circulant

/-!
# Two-sided SDPI equality and Bonami–Beckner hypercontractivity

The circulant support module works at uniform input on `Fin 4` for the
channel `(23,12,9,12)/56` and defines the manuscript's positive tilted witness.
The global KL bound is proved by the parity identity, scalar inequalities
for binary KL, and the exact polynomial certificate.
-/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.Wcirc_detailed_balance,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.sdpiChiSqAt_Wcirc,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.sdpiKLAt_Wcirc,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.parity_decomposition,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.termII_envelope,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.termIII_nonpos,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.parityExcess_nonpos_of_nonneg,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.klNat_contraction,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.Qwit_pos,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.witness_violates_bits,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.circulant_disproof] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
