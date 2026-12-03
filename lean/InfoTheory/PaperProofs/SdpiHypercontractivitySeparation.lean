import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Spectral
import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.RibbonLaw
import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Orthogonality

/-!
# Two-sided SDPI equality and Bonami–Beckner hypercontractivity

The circulant support module works at uniform input on `Fin 4` for the
channel `(23,12,9,12)/56` and defines the manuscript's positive tilted witness.
The global KL bound is proved by the parity identity, scalar inequalities
for binary KL, and the exact polynomial certificate. The generator and
diagonalization are explicit, as is the chi-square witness on the
even-parity face. Quartic contains the finite-sum optimization, kurtosis
comparison, self-dual rewriting and root factorization used in Theorem 3.
Cubic proves the exact general third-moment necessity in Theorem 2.
Orthogonality polarizes that identity in both maximal eigenspaces.
RibbonLaw proves the optimized expansions and the neighborhood of strict
norm violations from the scalar remainders and reversible spectral coordinates.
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
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.circulant_disproof,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.circulant_diagonalization,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.circulant_embedding,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.even_face_chi_square_witness,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.circulant_channel_chiSq_lower,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.third_moment_of_kl_perturbations,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.third_order_necessary,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.maximal_eigenfunction_mixed_orthogonality,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.SecondaryEigenbasis.expand_centered_square,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.reversibleKLGap_eq_divergence,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.reversibleKLGap_fourth,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.reversibleHCGap_fourth,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.fourth_order_kl_criterion,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.fourth_order_ribbon_law,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.fourth_order_interior_bulge,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.spectral_identity,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.quadratic_sum_max,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.kurtosis_of_kl_quartic_nonpos,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.quadratic_self_dual,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.quadratic_positive_interval] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
