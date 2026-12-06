import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventRedundancy
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Oracle
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PoissonTilt
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.TwoPoint
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.SparseGap
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.LatentGaps

/-!
# Stationary renewals and exact unknown-past KT context-tree weighting

The modules prove the stationary block construction, the exact normalized Willems
recursion, the finite oracle and gap-event inequalities, and the binwise count
domination used in the minimax calculation. The finite inequalities isolate the
coding estimates from the asymptotic source-probability estimates.
-/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

run_cmd do
  for result in #[``meanGap_ne_top, ``forwardDelay_stationary, ``renewalBlock_tail,
      ``renewalBlock_init, ``ageDelay_age_mass, ``ageDelay_forward_mass,
      ``ageDelay_terminal_one, ``ageDelay_terminal_mass, ``renewalBlock_eq_latentLaw,
      ``emitGaps_clip, ``map_mass_le, ``twoPointGap_powerTail, ``sparseGap_powerTail,
      ``sparseAtom_tail_le, ``ctwWeight_append_bit,
      ``ctwWeight_sum, ``depthWeight_eq_mixture, ``ctwWeight_ge_comb,
      ``kt_ge_bernoulli, ``ctwWeight_ge_parameter_tree, ``forcedWeight_sum,
      ``deep_tree_likelihood_bound, ``shallow_tree_likelihood_bound,
      ``ctw_gapEvent_bound, ``klDivergence_ge_event, ``ctw_redundancy_ge_gapEvent,
      ``ctw_gapEvent_log_penalty, ``ctw_redundancy_gap_count,
      ``poisson_bin_domination, ``dense_bin_tilt_cost, ``sparse_bin_tilt_cost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RenewalCtwRedundancy
