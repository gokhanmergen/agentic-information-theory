import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.AuxiliaryReduction
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CascadedScore
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.Majority
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SlopeCalculus
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SuperLetterCf
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventBasics
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventResolvability
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventBinomialTail
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventHit
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEntropy
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventDecoder
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEntropyRate
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventLimits
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEnsemble
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.OperationalSlope
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.DestinationCut
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderParameters
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TensorizationSplit
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TwoRepetition
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.WitnessExpansions

/-!
# Results of the symmetric primitive BSC relay manuscript

The three-repetition majority witness is stated using the operational capacity with an
all-sufficiently-large-blocklength achievability quantifier, deterministic encoders,
deterministic relay and decoder, and the physical bit-pipe rate `1 / 3`.

The universal CF ceiling uses the frozen single-letter two-branch minimum and its
time-shared envelope. The bound on the posterior kernel is in nats, and averaging
divides by `Real.log 2` to obtain the rate inequalities in bits. A symmetric
binary test attains both right derivatives of the CF rates at zero pipe budget. The
operational capacity has unit right derivative by an opportunistic block code and
exact-budget time sharing with the direct link.
-/

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.sparse_auxiliary_weights,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveTest_reduce_auxiliary,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_ge_superLetterCf,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelaySlope_ge_superLetterCf,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_rate,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_gap_of_entropy_gap,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.majority_three_rational_gap,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cfGnat_le_entropy_slack,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_lagrangian_ceiling,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_conditional_sdpi,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_threshold_root,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_threshold_iff,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_rates_universal_ceiling,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.symmetricCf_witness,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.symmetricCf_gain_budget_limit,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cf_initial_slopes,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelayCapacity_le_destinationCut,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelayCapacity_mono,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetition_rate_identity,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetition_cost_identity,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetitionBlock_information,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetition_operational_rate,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetition_operational_gap_at_two_fifths,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.threeRepetition_gap_expansion,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.twoRepetition_gap_expansion,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_bsc_iff,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_bsc_eq,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_of_superLetter,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_of_superLetterCf,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelayCapacity_ge_superLetterCf,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.binaryRelativeEntropy_hasDerivAt_diagonal,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.operationalSlope_ratio_limit,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.strict_cf_gap_of_operational_slope,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.false_alarm_weight_comparison,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.slope_codebook_rate_lt_one,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.conditionalCodebook_log_bound,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.iidCodebook_output_kl_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_block_hamming_weight_expectation,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_codebook_resolvability_bound,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.codebook_false_alarm_on_selected_fiber,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.codebook_false_alarm_weighted_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_codebook_false_alarm_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_codebook_false_alarm_exponent,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_codebook_false_alarm_probability_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_succ_mul,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_lower_tail_geometric,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_upper_tail_geometric,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_resolvability_sum_le_binomial_weight,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_codebook_resolvability_le_binomial_weight,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_bsc_upper_ratio_lt_one,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_bernoulliWeight_shift_lower,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_empirical_ge,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_type_lower,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_resolvability_div_hit_tendsto_zero,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.rareEvent_conditional_fano_bounds,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.thresholdErasureDecoder_eq_if_no_competitor,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.relayTrialLaw_branch_side,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.relayTrialLaw_branch_competing_mass_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.relayTrialLaw_flag_eq,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_threshold_relay_fano,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.relayTrialLaw_label_conditionalEntropy,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.binaryEntropy_le_rare_event_log,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscHitMass_neg_log2_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscHitMass_scaled_binaryEntropy_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_primitiveCodeSize_bounds,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.log2_primitiveCodeSize_div_tendsto,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_shifted_threshold_bounds,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.shifted_threshold_div_tendsto,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_scaled_hit_entropy_lt,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.eventually_bscEnsemble_gain_cost,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.symmetric_bsc_block_trans,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscEnsemble_eq_codebook_average,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.exists_bscCodebook_positive_score,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscCodebookScore_superLetter_eq,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitive_concat_code,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_timeShare_of_le,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_to_dmc,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_mono,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_concave,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_continuous_slope,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCapacity_ge_superLetterCf_of_card,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveAchievable_timeShare_zero,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelayCapacity_zero_timeShare,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveCfTest_eq_rate_min,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveTestRate_le_singleLetterCf,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveTimeSharedCf_ge_tests,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.independent_relay_test_split,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitive_product_test_decomposition,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitive_product_input_tensorization,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.logarithmic_second_order_of_lines,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.second_order_line_of_block_test,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.binaryRelativeEntropy_le_quadratic,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bernoulliWeight_shift_lower_finite,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.exists_bscCodebook_score_ge_average,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.second_order_line_of_ensemble,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bsc_ensemble_quantitative_score,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscHitMass_ge_half_threshold_weight,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscCodebookMeanOutputKL_le_second_order,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.bscHitMass_second_order_flags,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.secondOrder_pipe_floor,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitiveBscRelay_second_order,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascadedBscObjective_max_exists,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascadedBsc_oneLetter_bound,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.primitive_product_test_lagrangian,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascadedBsc_conditional_oneLetter_bound,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascadedDither_eq_product_test,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.binaryWordShift_marginal_uniform,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.dither_conditional_entropy,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascadedDither_conditional_entropies,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.uniform_bsc_test_reverse_cascade,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.extendRelayCascade_map_test_observations,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.extendRelayCascade_entropy_ZY,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.extendRelayCascade_entropy_XY,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.cascaded_bsc_entropy_tensorization,
      ``InfoTheory.PaperProofs.PrimitiveBscRelay.operational_slope_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
