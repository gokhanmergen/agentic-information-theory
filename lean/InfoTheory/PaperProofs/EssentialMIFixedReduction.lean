import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.FinalAssembly

/-!
# Fixed-reduction mutual-information loss

The Laplace transform and a multiplicative lower bound for the KL generator
control the average information loss when merging a fixed number of rows.
Geometric mass bins and clipped KL absorption yield the finite single-merge bound.
A uniform-observation witness supplies the matching finite lower bound
against the frozen quantizer ratio. The upper and lower estimates determine
the exact normalized limits with and without uniform observation marginals.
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
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_injective_le_of_iid_average,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.iidInjectiveMass_uniform_ge,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.weighted_kl_centroid,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.comparable_mass_bound,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.kl_absorption,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.small_group_merge_loss,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.ordered_sparse_bin_gap,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.dense_sparse_charge,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.fixed_reduction_rate_of_bin_bound,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_single_merge_quantizer,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.bestQuantizerLoss_le_of_cell,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.fixedReductionWitness_relative_loss,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_uniform_witness_loss_ge,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.essentialAvgMI_eventually_lt_linear,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.fixed_reduction_limits_of_quantizer_bounds,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.mutualInfo_loss_eq_weighted_cells,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.singleMergeLoss_eq_contributions,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.positive_bin_cell_bound,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.sparse_subset_charge,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.dense_bin_charge,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_structured_single_merge_quantizer,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_quantizer_bound_of_positive_pmf,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.comparable_mass_bound_of_supported,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.exists_single_merge_fixed_reduction_bound,
      ``InfoTheory.PaperProofs.EssentialMIFixedReduction.essentialAvgMI_fixed_reduction_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
