import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BlockConverse
import Lean

/-!
# The two-sensor binary CEO sum-rate converse

The proof uses an even-moment inequality for independent centered finite laws
and the binary entropy expansion on the closed bias interval. Conditioning
on every other hidden-source coordinate preserves the two local encoder
channels. The resulting conditional information cost cancels the binary
entropy term in Fano's inequality.
-/

open Lean InfoTheory.PaperProofs.CeoSymmetricExactRegion in
run_cmd do
  for result in [``scalar_inequality, ``expected_abs_add_le_one,
      ``two_variable_power_sum, ``separable_bias_inequality, ``biasCost_convexOn,
      ``biasCost_monotoneOn, ``single_letter_converse, ``block_converse,
      ``operational_distortion_floor, ``operational_sum_rate_converse] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
