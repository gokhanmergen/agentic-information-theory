import InfoTheory.Solutions.MacWithFeedbackSupport.MacPrivateInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

variable {A Y : Type*} [Fintype A] [Fintype Y]

/-- Likelihood-ratio decoding test against the output law under the random-coding
input prior. A zero-mass output does not pass the test. -/
def passesLikelihoodTest (W : DMC A Y) (P : ProbDist A) (α : ℝ) (a : A) (y : Y) : Prop :=
  let out := (W.joint P).snd.pmf y
  0 < out ∧ α * out ≤ W.trans a y

open Classical in
/-- For a fixed received word and an independent competing codeword, the probability
of passing the likelihood test is at most the reciprocal threshold. This applies
after freezing the cloud center and the known user's codeword. -/
theorem likelihood_test_false_positive_le (W : DMC A Y) (P : ProbDist A)
    {α : ℝ} (hα : 0 < α) (y : Y) :
    (∑ a, if passesLikelihoodTest W P α a y then P.pmf a else 0) ≤ 1 / α := by
  let q := (W.joint P).snd.pmf y
  by_cases hq : 0 < q
  · have hq' : 0 < α * q := mul_pos hα hq
    have he : (∑ a, P.pmf a * W.trans a y) = q := rfl
    have hsum : (∑ a, if passesLikelihoodTest W P α a y then P.pmf a else 0) ≤
        ∑ a, P.pmf a * (W.trans a y / (α * q)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hp : passesLikelihoodTest W P α a y
      · rw [ite_eq_left hp]
        have htest : 1 ≤ W.trans a y / (α * q) := (le_div_iff₀ hq').mpr (by
          simpa only [one_mul] using hp.2)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left htest (P.nonneg a)
      · rw [ite_eq_right hp]
        exact mul_nonneg (P.nonneg a) (div_nonneg (W.nonneg a y) hq'.le)
    simp_rw [← mul_div_assoc, ← Finset.sum_div, he] at hsum
    exact hsum.trans_eq (by field_simp)
  · have hnone (a : A) : ¬ passesLikelihoodTest W P α a y := fun hp => hq hp.1
    simp only [hnone, ite_false, Finset.sum_const_zero]
    exact one_div_nonneg.mpr hα.le

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.likelihood_test_false_positive_le
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
