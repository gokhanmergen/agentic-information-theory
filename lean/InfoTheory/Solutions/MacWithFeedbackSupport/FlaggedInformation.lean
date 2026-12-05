import InfoTheory.Bridge.ChannelCoding
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (negPLogP_mul dmc_joint_shannonEntropy dmc_joint_fst dmcRow)

variable {M X : Type*} {Y : M → Type*} [Fintype M] [Fintype X] [∀ m, Fintype (Y m)]

/-- A flag of law `p` followed by a sample from the selected distribution. -/
def flagLaw (p : ProbDist M) (Q : ∀ m, ProbDist (Y m)) : ProbDist (Σ m, Y m) where
  pmf y := p.pmf y.1 * (Q y.1).pmf y.2
  nonneg y := mul_nonneg (p.nonneg _) ((Q _).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]
    exact p.sum_one

theorem flagLaw_entropy (p : ProbDist M) (Q : ∀ m, ProbDist (Y m)) :
    shannonEntropy (flagLaw p Q) =
      shannonEntropy p + ∑ m, p.pmf m * shannonEntropy (Q m) := by
  unfold shannonEntropy
  rw [Fintype.sum_sigma]
  simp_rw [flagLaw, negPLogP_mul (p.nonneg _) ((Q _).nonneg _), Finset.sum_add_distrib,
    ← Finset.sum_mul, (Q _).sum_one, one_mul, ← Finset.mul_sum]
  exact add_comm _ _

/-- A channel with an input-independent flag selecting between component channels. -/
def flagChannel (p : ProbDist M) (W : ∀ m, DMC X (Y m)) : DMC X (Σ m, Y m) where
  trans x y := p.pmf y.1 * (W y.1).trans x y.2
  nonneg _ y := mul_nonneg (p.nonneg _) ((W _).nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (W _).sum_one x, mul_one]
    exact p.sum_one

private theorem flagChannel_out (p : ProbDist M) (W : ∀ m, DMC X (Y m))
    (P : ProbDist X) :
    ((flagChannel p W).joint P).snd = flagLaw p (fun m => ((W m).joint P).snd) := by
  unfold ProbDist.snd DMC.joint flagLaw flagChannel
  congr 1
  funext y
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The mutual information of a flagged channel is the average of the component mutual
informations, even when different flags have different output alphabets. -/
theorem flagChannel_mutualInfo (p : ProbDist M) (W : ∀ m, DMC X (Y m)) (P : ProbDist X) :
    mutualInfo ((flagChannel p W).joint P) = ∑ m, p.pmf m * mutualInfo ((W m).joint P) := by
  unfold mutualInfo
  simp_rw [dmc_joint_fst, dmc_joint_shannonEntropy]
  rw [flagChannel_out, flagLaw_entropy]
  have hrow (x : X) :
      shannonEntropy (dmcRow (flagChannel p W) x) =
        shannonEntropy p + ∑ m, p.pmf m * shannonEntropy (dmcRow (W m) x) := by
    exact flagLaw_entropy p (fun m => dmcRow (W m) x)
  simp_rw [hrow, add_sub_add_left_eq_sub, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, P.sum_one, one_mul, add_sub_add_left_eq_sub]
  have hswap :
      (∑ x, P.pmf x * ∑ m, p.pmf m * shannonEntropy (dmcRow (W m) x)) =
        ∑ m, p.pmf m * ∑ x, P.pmf x * shannonEntropy (dmcRow (W m) x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hswap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Relabeling the output alphabet preserves the information across a channel. -/
theorem channel_mutualInfo_of_output_equiv {A B : Type*} [Fintype A] [Fintype B]
    (V : DMC X A) (W : DMC X B) (e : A ≃ B)
    (h : ∀ x a, V.trans x a = W.trans x (e a)) (P : ProbDist X) :
    mutualInfo (V.joint P) = mutualInfo (W.joint P) := by
  have hrow (x : X) : shannonEntropy (dmcRow V x) = shannonEntropy (dmcRow W x) := by
    unfold shannonEntropy
    apply Fintype.sum_equiv e
    intro a
    exact congrArg negPLogP (h x a)
  have hout : shannonEntropy (V.joint P).snd = shannonEntropy (W.joint P).snd := by
    unfold shannonEntropy
    apply Fintype.sum_equiv e
    intro a
    apply congrArg negPLogP
    simp only [DMC.joint, ProbDist.snd]
    exact Finset.sum_congr rfl fun x _ => congrArg (P.pmf x * ·) (h x a)
  simp only [mutualInfo, dmc_joint_fst, dmc_joint_shannonEntropy, hout, hrow]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.flagChannel_mutualInfo,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.channel_mutualInfo_of_output_equiv] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
