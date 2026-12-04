import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureCorner
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureInner
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellLaw
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.QuantizedPullback
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OperationalEntropy

/-!
# Lean proofs for the cascade rate-distortion manuscript

Finite product-form witnesses for the Cuff--Su--El Gamal outer region,
the exact binary-erasure Wyner--Ziv corner theorem, including its finite
inner-region mixtures, the Gaussian posterior geometry and change of
variables, and the quadratic-distortion pullback for quantized codes.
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
      ``InfoTheory.PaperProofs.CascadeRateDistortion.erasure_corner_product_saturation,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_product_first_rate_ge,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_erased_reverse_bsc_at_saturation,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_erased_residual_lower,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_product_corner_gap,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_finite_time_sharing_gap,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_inner_region_strict_gap,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_inner_extreme_exact_witnesses,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.bec_inner_extreme_memberships,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.binary_erasure_wyner_ziv_corner,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussian_witness_variance_algebra,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellPartition_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.integrable_gaussianCellWeight,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.integrable_gaussianCellFirstMoment,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.contDiff_gaussianCellMean,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.hasFDerivAt_gaussianCellPartition,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.hasFDerivAt_gaussianCellMean,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellCovariance_inner,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellCovariance_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellMean_injective,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellCovariance_symmetric,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellCovariance_det_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.hasFDerivAt_gaussianObservationMean,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_injective,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_contDiff,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_det,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservation_likelihood_factor,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.hasFDerivAt_gaussianCellLogPartition,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_embedding,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.map_density_of_injective_derivative,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.entropy_map_of_injective_derivative,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.smooth_inverse_of_injective_derivative,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationJacobian_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_diffeomorphism,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianObservationMean_entropy,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.continuous_gaussianBlockDensity,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianBlock_eq_density,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellJointLaw_eq_density,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellPosterior_isProbabilityMeasure,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellPosterior_mean,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellJointDensity_factor,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellJointLaw_rect,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellJointLaw_snd,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianBlock_cell_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellObservationLaw_isProbabilityMeasure,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellObservationLaw_eq_density,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellMeanLaw_absolutelyContinuous,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellMean_finite_reconstruction_ae,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellMean_finite_reconstruction_sq_pos,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.gaussianCellMeanLaw_entropy,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_quadratic_pullback,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_quantized_encoders,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_quantized_code_pullback,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_quantized_block_law,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_quantized_block_expectation,
      ``InfoTheory.PaperProofs.CascadeRateDistortion.cascade_achievable_entropy_witness] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
