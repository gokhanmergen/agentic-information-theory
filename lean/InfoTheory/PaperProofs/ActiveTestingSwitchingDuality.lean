module
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ObservationLaws
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Attainment
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BerryEsseen
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanAggregation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanValue
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConditionalEpoch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConstantActionEpoch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Deficit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.GoodHistory
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OneEpochFloor
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseA
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroConverseBounds
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedConverse
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedVariance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroGoodHistory
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStopBranch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RestartPolicy
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroPolicyCosts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalVerification
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroRootConverse
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ScheduledLeaf
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FallbackPolicy

/-!
# Lean proofs for "Two-Regime Chernoff--KL Duality and the Exact Double-Logarithmic
# Switching Law for Active Sequential Hypothesis Testing"

The support modules prove Lemma 1 and the exact finite tree optima for the
three-hypothesis observation laws in Proposition 1, including the marginal
KL formulas. Lemma 2 uses the causal likelihood and expectation identities,
the exact Chernoff maximin normalization, and the dual-weighted stopped
deficit in canonical coordinates. The deterministic crossing, landing, and
log-scale bounds for Phase A are also checked. The causal exponential maximal
inequality supplies the quantitative stage landing bound. The pathwise
one-epoch floor in Lemma 3 uses the centered-walk maximum, the dyadic tail
bound, and the transverse small-ball estimate from the stated Shevtsova input.
The causal restart kernels justify the complete continuation law, and the
stopped prefix change of hypothesis supplies the terminal log bound and
the stopped variance estimate controls the centered prefix fluctuations.
The good-history bound combines four continuation tests under the common
prefix law and retains the explicit Markov and Chebyshev constants. The
Bellman step integrates the two retained branches with the capped loss.
The deterministic values and gluing proof keep all ambient rival constraints
even when the routes are restricted to a current observational class.
Stopped likelihoods have integrable squares after centering. The original
trajectory budgets give the four good-history bounds on the common prefix
law, and the retained stop branch gives the normalized dwell requirement.
A fixed observed prefix gives a restarted causal policy with coherent histories.
Restarted announcements reproduce the remaining stopping time and decision on
actual paths and terminate almost surely under each rival's restart law at
almost every reference prefix. Restricting to those paths gives causal
continuations, and the measurable report and cost integrands evaluate the
actual stopped policy. The exact run split accounts for the switch once. The first wrong traversal branch has the deterministic schedule's
half-likelihood probability bound. Stopped leaf verification and fresh
batch verification satisfy the exponential false-report bounds, which
sum to the allocated error budget. The capped induction applies to actual
causal strategies and gives the uniform small-error converse in Theorem 1.
The verification of planned leaves and the finite fallback also use the
causal law of the realized strategy.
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
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separationTreeRoute_compatible,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_actual_tree_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_witness_costs,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_tree_optima,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_fair_mixture,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_randomized_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_oracle_optimum,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_exploration_gap,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_exponential_rate,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.gaussian_kl_formula,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exponential_kl_formula,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.interval_error_of_left_cdf_error,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epochWalk_add_one,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epochWalk_memLp,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.standard_gaussian_Ico_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.closed_interval_le_of_left_cdf_error,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.shevtsova_closed_interval,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.shevtsova_shifted_walk_smallball,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.square_martingale_absolute_crossing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epoch_walk_absolute_crossing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epoch_walk_linear_boundary,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_window_hit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_negative_start,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_transverse_start,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_positive_start_window,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_positive_start_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epoch_walk_maximal_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_side_cases_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epochWalk_shift,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.epoch_walk_window_maximal_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.one_epoch_positive_quantitative,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.pathwise_one_epoch_floor,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_canonical_depth,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_exists_of_identifiability,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_minimum_on_topology,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_global_attainment,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tree_pruning_and_attainment,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.stopped_likelihood_on_event,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exponential_deficit_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_observation_kl,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.separation_observation_optima,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.actionLogRatio_eq_llr,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_withDensity,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.map_atTime,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.measurable_prefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restartKernel_map_prefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.prefix_atTime,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.map_atTime_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.setLIntegral_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.map_atTime_restart_on,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.setLIntegral_stopped_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.measurable_toTrajectoryPrefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.toTrajectoryPrefix_last,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.trajectoryRestart_map_entry,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_trajectory,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.map_trajectory_restart_on,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.setLIntegral_trajectory_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.setLIntegral_stopped_trajectory_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.measurableSet_usedOnly,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restrict_historyLaw_usedOnly_congr,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restrict_historyLaw_usedOnly_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restrict_historyLaw_usedOnly_repeatAction,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_usedOnly_same_law,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.exists_initialRunExit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_le_stop,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurableSet_initialRunExit_slice,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.usedOnly_initialRunExit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_same_law,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_history_likelihood,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_finite_continuation_likelihood,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_trajectory_continuation_likelihood,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.event_score_ge_log_mass_ratio,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_terminal_log_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.stopped_orthogonal_sum_sq_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.stopped_conditional_sum_sq_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.continuation_error_exponent,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.terminal_branch_normalized_requirement,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.capped_continuation_cost_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.measurableSet_macroscopicGoodHistories,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.macroscopic_bad_history_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.macroscopic_bad_history_bound_paper,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.measurableSet_retainedStopHistories,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.retainedStopHistories_subset,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.bellman_retained_mass,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.bellman_residual_threshold,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.bellman_switch_history_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.bellman_integrate_step,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.RequiredTree.cost_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_le_stop,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_mono,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_scale,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_zero,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_bounds,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_le_value,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_eq_value,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_full,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTree_glue,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_le_switch,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_le_switch,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_likelihood,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.integral_stoppedSum,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_reward_mean,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.expected_llr_deficit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_llr_deficit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_epoch_landing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_stage_landing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_log_scale_contract,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.bounded_supermartingale_crossing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.corrected_exponential_absolute_crossing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.causal_corrected_exponential_supermartingale,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.causal_reward_absolute_crossing,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_optimized_exponential,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_stage_deviation_probability,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.phaseA_stage_bad_landing_probability,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.chernoff_rate_of_equal_dual_value,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.chernoff_rate_of_active_support,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.action_time_sum_abs_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.actionTimeOperatorNorm_pos_of_nonzero,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.weighted_terminal_deficit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.actionExpectedLogRatio_eq_klDiv,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_weighted_cost_identity,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_weighted_deficit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_basic_support_deficit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.adaptive_tree_shortcut,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.stopped_orthogonal_sum_memLp_and_sq_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.stopped_conditional_sum_memLp_and_sq_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.causal_step_on_event,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_next_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_initialRunExit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.condExp_sampledReward,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_causal_centered_reward_memLp,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_llr_memLp,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_indexed,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_continuationExpectation,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_setLIntegral_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_setIntegral_nonneg_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_continuation_integral,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_weighted_continuation_integral,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_bad_history_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_terminal_dwell,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.truncateTo_self,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.truncateTo_pred,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.measurable_readTail,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.trajectoryRestart_map_prefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.trajectoryRestart_map_restartTrace,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restartAt_hasCausalLaw,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.RequiredTree.restrictRoutes,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.requiredTreeValue_initial_partition,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cappedRequiredTreeValue_initial_partition_ge,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.measurableSet_followedSchedule,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.restrict_historyLaw_followedSchedule_congr,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.actionCost_split_initial,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.policyCost_initialRunExit,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.expected_policy_duration_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.halfAffinity_le_one,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_halfAffinity,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_probe_sign_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_scheduled_branch_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_scheduled_branch_error_le_pow,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.exists_decisionRule,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.restartTrace_atTime_trajectory,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.restartAt_announce_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurableSet_decisionAt,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.decisionAt_eq_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurableSet_terminates,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.ae_initialRunExit_restart_terminates,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.HasCausalLaw.restrictPaths,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.exists_announcement,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.mem_decisionAt_iff_terminal,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurableSet_terminal_outcome,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurableSet_terminal_time,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurable_terminalTime,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurable_terminalDecision,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.realized_restart_terminates,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.terminal_outcome_restart_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.policyCost_restart_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurableSet_trajectoryReports,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.mem_trajectoryReports_iff,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.trajectoryReports_measure_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.mem_trajectoryReports_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.measurable_trajectoryTailCost,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.trajectoryTailCost_of_realized,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.trajectoryTailCost_lintegral_eq_policyCost,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_tailCost_lintegral,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.initialRunExit_weighted_report_probability,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.ae_initialRunExit_operational_restart,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_verification_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.restartKernel_fresh_verification_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.fallback_threshold_partial_sum_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.fallback_threshold_sum_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.traversal_verification_union_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.StoppedPolicy.measurable_time,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.StoppedPolicy.measurable_report,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.StoppedPolicy.announce_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.exitAction_ne_of_switching,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurableSet_switching_slice,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurableSet_switching,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurableSet_stopReport_slice,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurableSet_stop_slice,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.actionCost_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_policyCost,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.measurable_firstRunCharge,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.firstRunCharge_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.policyCost_eq_firstRunCharge_add_tail,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.normalizedPolicyCost_lintegral_eq_common_prefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.divergence_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.divergence_pos_iff,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.transition_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.price_diagonal,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.price_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_requiredTree,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.classOf_surjective,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.classOf_separates,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.normalizedCost_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.normalizedPrefix_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurable_normalizedPrefix,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurable_expectedTail,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.normalizedCost_integral_eq_prefix_tail,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.bayesianCost_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.bayesianCost_eq_integral,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.priorSum_le_one,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.goodSwitches_subset,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurable_continuedError,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurable_continuedReport,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurable_exitScore,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.measurableSet_goodSwitches,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.operational_bad_history_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.futureLaw_map,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.futureLaw_isProbability,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.futureLaw_error,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalDecisionRule.futureLaw_reports,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.expectedTail_eq_futureCost,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.normalizedPrefix_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.meanDwell_feasible_of_retained_stop,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.retained_stop_prefix_value_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.goodSwitch_future_budgets,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.converseLoss_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroscopic_converse_depth,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.eventually_converseReady,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tendsto_converseLoss,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroTreeValue_nonneg,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_saturating_depth,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroscopic_root_converse,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroscopic_uniform_lower,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroscopic_lower_at_small_error,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.macroTreeValue_eq_tree_objective,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalHistory.reindex_succ_fst,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.realizedLaw_hasCausalLaw,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_logLikelihood_eq_llr,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_logLikelihood_antisymm,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.exists_measurable_score_decision,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.blockSchedule_at,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.blockSchedule_occurs,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.blockSchedule_pred_eq,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.blockSchedule_cost_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exists_blockSchedule_decision,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_scheduled_score_moment,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.historyLaw_scheduled_leaf_failure_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_uniform_affinity,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.MacroscopicExperiment.exists_fallback_policy,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.sum_classes,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy.logLikelihood_eq_schedule] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
