import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureCorner
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureConditionalBounds
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureWitnessRates

/-!
# Lean proofs for the cascade rate-distortion manuscript

Finite product-form witnesses for the Cuff--Su--El Gamal outer region,
the corner equalities, exact conditional-information identities, normalized conditional
entropy averages, and all explicit witness rates for binary erasure side information,
and the Gaussian witness variance identities.
-/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CascadeRateDistortion.finite_witness_in_outer,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_relay_strict,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_gap_from_component_bounds,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_corner_distortion_and_information_eq,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_reverse_error_constant,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_reverse_bsc_from_entropy_eq,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_corner_time_sharing,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_projection_entropy,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_conditional_mutualInfo,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.flagged_conditional_information,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_information_gap,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_information_gap_of_saturated_rates,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_information_gap_of_bounds,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_information_gap_of_arbitrary_branches,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.flagged_corner_distortion,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_information_gap_of_product_form,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_entropy_difference_convex,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_bsc_entropy_contraction,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_entropy_deficit_quadratic,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.corner_condEntropy_eq_slice_sum,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.corner_condMutualInfo_eq_slice_sum,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.corner_condEntropy_bool,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_bernoulli_mixing_gain,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_flag_information_average,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_bsc_entropy_contraction_average,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.corner_condMutualInfo_bool_nested,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_flag_information_of_conditional_laws,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_bsc_contraction_of_conditional_laws,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_reverse_bsc_factor_of_entropy_eq,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_posterior_map_of_reverse_bsc,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_corner_witness_rates,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_corner_outer_membership,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussian_witness_variance_algebra] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
