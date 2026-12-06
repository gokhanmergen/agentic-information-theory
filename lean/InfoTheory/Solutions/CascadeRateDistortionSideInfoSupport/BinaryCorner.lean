import InfoTheory.Solutions.CascadeRateDistortionSideInfoSupport.Relabel
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureWitnessRates
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.CoordinateLaws
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OperationalEntropy

open scoped BigOperators

namespace InfoTheory.Solutions.CascadeRateDistortionSideInfoSupport

open InfoTheory.Problems.CascadeRateDistortionSideInfo
open InfoTheory.Problems.MultiterminalSourceCoding (binHamming)
open InfoTheory.PaperProofs.CascadeRateDistortion
open Bridge (dmc_joint_fst)

noncomputable def halfErasureSource : ProbDist (Bool × Option Bool) :=
  (bec (1 / 2) (by norm_num) (by norm_num)).joint ProbDist.uniform

noncomputable def cornerFirstRate : ℝ :=
  (1 / 2) * (1 - binaryEntropy (1 / 4))

noncomputable def cornerOuterRate : ℝ :=
  1 - (1 / 2) * binaryEntropy (1 / 4)

private theorem corner_outer_membership :
    (cornerFirstRate, cornerOuterRate) ∈ cascadeOuterBound halfErasureSource binHamming (1 / 8) := by
  have hd : (1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num
  exact hd ▸ (bec_corner_outer_membership (ε := 1 / 2) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The outer point for the binary quarter-crossover test channel, with half erasures. -/
theorem binary_corner_achievable_of_statement (h : Statement) :
    IsCascadeAchievable halfErasureSource binHamming cornerFirstRate cornerOuterRate (1 / 8) :=
  achievable_of_statement h halfErasureSource binHamming corner_outer_membership

/-- The binary relaying test channel has a strictly larger second-link rate. -/
theorem binary_corner_relay_gap :
    cornerOuterRate < 1 - binaryEntropy (1 / 4) + binaryEntropy (1 / 8) := by
  have he : (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num
  simpa only [cornerOuterRate, becOuterRate, becRelayRate, he] using
    (bec_relay_strict (ε := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

private theorem half_erasure_condEntropy : condEntropy halfErasureSource = 1 / 2 := by
  have h := Known.bec_mutualInfo (ε := 1 / 2) (by norm_num) (by norm_num) ProbDist.uniform
  have hH : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
    rw [Known.shannonEntropy_uniform]
    change Real.log 2 / Real.log 2 = 1
    norm_num [log2, Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  change mutualInfo halfErasureSource = _ at h
  rw [hH] at h
  have hx : halfErasureSource.fst = (ProbDist.uniform : ProbDist Bool) := dmc_joint_fst _ _
  unfold mutualInfo at h
  rw [hx, hH] at h
  unfold condEntropy
  linarith only [h]

/-- At near-corner first-link rates, a deterministic encoder leaves almost
`n * h₂(1/4) / 2` bits of residual uncertainty at the relay. -/
theorem binary_corner_first_entropy {n m : ℕ} (f : (Fin n → Bool) → Fin m)
    {η : ℝ}
    (h : let P := Bridge.iidDist halfErasureSource n
      condEntropy (P.map fun xy => (f (fun i => (xy i).1), fun i => (xy i).2)) ≤
        (n : ℝ) * (cornerFirstRate + η)) :
    let P := Bridge.iidDist halfErasureSource n
    let x := fun xy : Fin n → Bool × Option Bool => fun i => (xy i).1
    let y := fun xy : Fin n → Bool × Option Bool => fun i => (xy i).2
    (n : ℝ) * ((1 / 2) * binaryEntropy (1 / 4) - η) ≤
      cascadeConditionalEntropy P x (fun xy => (f (x xy), y xy)) := by
  dsimp only
  let P := Bridge.iidDist halfErasureSource n
  let x : (Fin n → Bool × Option Bool) → Fin n → Bool := fun xy i => (xy i).1
  let y : (Fin n → Bool × Option Bool) → Fin n → Option Bool := fun xy i => (xy i).2
  have hx : cascadeConditionalEntropy P x y = (n : ℝ) * (1 / 2) := by
    rw [show P = Bridge.iidDist halfErasureSource n from rfl]
    exact (cascade_iid_condEntropy halfErasureSource n).trans (by rw [half_erasure_condEntropy])
  have hi := cascadeConditionalInformation_swap P x (f ∘ x) y
  have hd : cascadeConditionalEntropy P (f ∘ x) (fun xy => (x xy,y xy)) = 0 :=
    cascadeConditionalEntropy_determined P (fun xy => (x xy,y xy)) (f ∘ Prod.fst)
  unfold cascadeConditionalInformation at hi
  rw [hx,hd,sub_zero,cascadeConditionalEntropy_eq P (f ∘ x) y] at hi
  change condEntropy (P.map fun xy => (f (x xy), y xy)) ≤ _ at h
  change _ ≤ cascadeConditionalEntropy P x (fun xy => (f (x xy), y xy))
  change (n : ℝ) * (1 / 2) - cascadeConditionalEntropy P x (fun xy => (f (x xy), y xy)) =
    condEntropy (P.map fun xy => (f (x xy), y xy)) at hi
  unfold cornerFirstRate at h
  nlinarith only [hi,h]

end InfoTheory.Solutions.CascadeRateDistortionSideInfoSupport
