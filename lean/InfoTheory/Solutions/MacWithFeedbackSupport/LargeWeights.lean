import InfoTheory.Solutions.MacWithFeedbackSupport.RationalLog
import Mathlib.Tactic.NormNum

namespace InfoTheory.Solutions.MacWithFeedbackSupport

private theorem log_p04 : -(4.64387 : ℝ) ≤ log2 (1 / 25) ∧ log2 (1 / 25) ≤ -4.64384 := by
  have h : (-5 : ℝ) + 0.35613 ≤ log2 (1 / 25) ∧ log2 (1 / 25) ≤ (-5 : ℝ) + 0.35616 :=
    log2_mem_bounds 7 (-5) (q := 32 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [logPartial, Finset.sum_range_succ])
        (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem log_p96 : -(0.05891 : ℝ) ≤ log2 (24 / 25) ∧ log2 (24 / 25) ≤ -0.05888 := by
  have h : (-1 : ℝ) + 0.94109 ≤ log2 (24 / 25) ∧ log2 (24 / 25) ≤ (-1 : ℝ) + 0.94112 :=
    log2_mem_bounds 7 (-1) (q := 48 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [logPartial, Finset.sum_range_succ])
        (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem log_p46 : -(1.12031 : ℝ) ≤ log2 (23 / 50) ∧ log2 (23 / 50) ≤ -1.12028 := by
  have h : (-2 : ℝ) + 0.87969 ≤ log2 (23 / 50) ∧ log2 (23 / 50) ≤ (-2 : ℝ) + 0.87972 :=
    log2_mem_bounds 7 (-2) (q := 46 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [logPartial, Finset.sum_range_succ])
        (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem log_p54 : -(0.88898 : ℝ) ≤ log2 (27 / 50) ∧ log2 (27 / 50) ≤ -0.88895 := by
  have h : (-1 : ℝ) + 0.11102 ≤ log2 (27 / 50) ∧ log2 (27 / 50) ≤ (-1 : ℝ) + 0.11105 :=
    log2_mem_bounds 7 (-1) (q := 27 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [logPartial, Finset.sum_range_succ])
        (by norm_num [logPartial, logTail, Finset.sum_range_succ])
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The private sum for the selector's product biases `a = b = 2 / 25`. -/
noncomputable def testPrivateSum : ℝ :=
  2 * (23 / 25 * (binaryEntropy (1 / 25) - 2 / 25) +
    2 / 25 * (binaryEntropy (23 / 50) - 23 / 25))

/-- The test line in the large-support-weight certificate. The joint information `533 / 625`
is the probability of equal inputs, since uniform complementation makes the output fair. -/
theorem testLine_gt {weight : ℝ} (hweight : 3 / 5 ≤ weight) :
    635 / 1000 < (1 - weight) * testPrivateSum + weight * (533 / 625) := by
  have h04 : binaryEntropy (1 / 25) =
      -(1 / 25) * log2 (1 / 25) - (24 / 25) * log2 (24 / 25) := by
    unfold binaryEntropy
    rw [show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num]
    norm_num [negPLogP]
    ring
  have h46 : binaryEntropy (23 / 50) =
      -(23 / 50) * log2 (23 / 50) - (27 / 50) * log2 (27 / 50) := by
    unfold binaryEntropy
    rw [show (1 : ℝ) - 23 / 50 = 27 / 50 by norm_num]
    norm_num [negPLogP]
    ring
  have hlo : 31 / 100 < testPrivateSum := by
    rw [testPrivateSum, h04, h46]
    linarith only [log_p04.2, log_p96.2, log_p46.2, log_p54.2]
  have hhi : testPrivateSum < 2 / 5 := by
    have hp04 := mul_le_mul_of_nonpos_left log_p04.1 (show -(1 / 25 : ℝ) ≤ 0 by norm_num)
    have hp96 := mul_le_mul_of_nonneg_left log_p96.1 (show (0 : ℝ) ≤ 24 / 25 by norm_num)
    have hp46 := mul_le_mul_of_nonpos_left log_p46.1 (show -(23 / 50 : ℝ) ≤ 0 by norm_num)
    have hp54 := mul_le_mul_of_nonneg_left log_p54.1 (show (0 : ℝ) ≤ 27 / 50 by norm_num)
    have hleft : binaryEntropy (1 / 25) < 1 / 4 := by
      rw [h04]
      exact (sub_le_sub hp04 hp96).trans_lt (by norm_num)
    have hright : binaryEntropy (23 / 50) < 1 := by
      rw [h46]
      exact (sub_le_sub hp46 hp54).trans_lt (by norm_num)
    unfold testPrivateSum
    linarith only [hleft, hright]
  have hmono := mul_nonneg (sub_nonneg.mpr hweight)
    (show 0 ≤ 533 / 625 - testPrivateSum by linarith only [hhi])
  nlinarith only [hmono, hlo]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.testLine_gt
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
