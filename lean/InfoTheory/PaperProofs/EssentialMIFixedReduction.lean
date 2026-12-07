import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Averaging
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Sampling

/-!
# Fixed-reduction mutual-information loss

The Laplace transform and a multiplicative lower bound for the KL generator
control the average information loss when merging a fixed number of rows.
-/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.phi_mixing_lower,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.lt_cConst,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.cConst_lt_add_one,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.tendsto_laplaceKernel,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.tendsto_laplaceMoment,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.laplace_averaging,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.iid_klJensen_gap_le,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.iidInjectiveMass_uniform,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_injective_le_of_iid_average] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
