import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridWitness
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianConditionalFiniteChannel

/-!
# Information bounds for the actual clipped Gaussian test channel

The first-hop bound uses a Gaussian reference centered on half the
quantized side information. The limit of the second-hop witness is a
clipped Gaussian channel with noise variance (1/8).
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Bridge
open scoped NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

section FiniteWitness
variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]
variable {k : ℕ} (P : ProbDist (X × Y)) (K : X → ProbDist (Fin k)) (g : Fin k → Y → A)

/-- The auxiliary marginal of the finite witness is the channel joint
law with the original prior on the source pair. -/
theorem cascade_witness_auxiliary_law :
    (witnessDist P K g).map (fun z => (z.1,z.2.2.1,z.2.1)) =
      cascadeConditionalChannelJoint P (fun x _ => K x) := by
  classical
  apply probability_dist_ext
  rintro ⟨x,u,y⟩
  rw [map_pmf_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type,Finset.sum_eq_single u]
      · simp only [witnessDist_pmf,if_true]
        simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        rfl
      · intro u' _ hu
        simp [hu]
      · simp
    · intro y' _ hy
      simp [hy]
    · simp
  · intro x' _ hx
    simp [hx]
  · simp

/-- The reconstruction marginal is the prior followed by the test
channel and then the deterministic reconstruction for its observation. -/
theorem cascade_witness_reconstruction_law :
    (witnessDist P K g).map (fun z => ((z.1,z.2.1),z.2.2.2)) =
      jointPrior P (fun xy => (K xy.1).map (fun a => g a xy.2)) := by
  classical
  apply probability_dist_ext
  rintro ⟨⟨x,y⟩,a⟩
  rw [map_pmf_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single y,Fintype.sum_prod_type]
    · change (∑ u : Fin k, ∑ a' : A,
        if ((x,y),a') = ((x,y),a) then (witnessDist P K g).pmf (x,y,u,a') else 0) =
        P.pmf (x,y)*((K x).map (fun u => g u y)).pmf a
      rw [map_pmf_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [if_true,witnessDist_pmf,mul_ite,mul_one,mul_zero,eq_comm (a := a)]
      · intro a' _ ha
        simp [ha]
      · simp
    · intro y' _ hy
      simp [hy]
    · simp
  · intro x' _ hx
    simp [hx]
  · simp

end FiniteWitness

/-- The first-hop test-channel rate obeys the scalar conditional
second-moment bound uniformly in the auxiliary quantizer. -/
theorem cascade_gaussian_grid_first_rate (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ)
    {S : ℝ} (hS : 0 ≤ S)
    (hMom : ∑ xy, (cascadeGaussianGridSource Δ M).pmf xy *
      (cascadeGridValue Δ M xy.1-(1/2 : ℝ)*cascadeGridValue Δ M xy.2)^2 ≤ S) :
    (cascadeGaussianGridWitnessPoint Δ M δ K).1.1 ≤ (1/2 : ℝ)*log2 (1+2*S) := by
  unfold cascadeGaussianGridWitnessPoint cascadeGaussianGridTestLaw
  dsimp only
  rw [cascade_witness_auxiliary_law]
  have h := cascade_conditional_gaussian_quantized_rate (cascadeGaussianGridSource Δ M)
    (fun x _ => cascadeGridValue Δ M x) (fun y => (1/2 : ℝ)*cascadeGridValue Δ M y)
    (cascadeClippedGrid δ K) (cascade_clipped_grid_measurable δ K)
    (by norm_num : (0 : ℝ≥0) < 1/2) hS hMom
  have he : S/((1/2 : ℝ≥0) : ℝ) = 2*S := by norm_num; ring
  rw [he] at h
  exact h

/-- The limiting reconstruction, after auxiliary refinement, is a grid
quantizer on a Gaussian centered on the same linear combination. -/
noncomputable def cascadeGaussianGridLimitKernel (Δ : ℝ) (M : ℕ)
    (xy : CascadeGridAlphabet M × CascadeGridAlphabet M) : ProbDist (CascadeGridAlphabet M) :=
  cascadeGaussianQuantizedOutput (cascadeClippedGrid Δ M) (cascade_clipped_grid_measurable Δ M)
    ((1/2 : ℝ)*cascadeGridValue Δ M xy.1+(1/4 : ℝ)*cascadeGridValue Δ M xy.2) (1/8 : ℝ≥0)

/-- Rate of the limiting test channel, bounded by its exact Gaussian
reference variance and a second-moment upper bound. -/
theorem cascade_gaussian_grid_limiting_second_rate (Δ : ℝ) (M : ℕ)
    {S : ℝ} (hS : 0 ≤ S)
    (hMom : ∑ xy, (cascadeGaussianGridSource Δ M).pmf xy *
      ((1/2 : ℝ)*cascadeGridValue Δ M xy.1+(1/4 : ℝ)*cascadeGridValue Δ M xy.2)^2 ≤ S) :
    mutualInfo (jointPrior (cascadeGaussianGridSource Δ M) (cascadeGaussianGridLimitKernel Δ M)) ≤
      (1/2 : ℝ)*log2 (1+8*S) := by
  have h := cascade_gaussian_quantized_information_bound (cascadeGaussianGridSource Δ M)
    (fun xy => (1/2 : ℝ)*cascadeGridValue Δ M xy.1+(1/4 : ℝ)*cascadeGridValue Δ M xy.2)
    0 (cascadeClippedGrid Δ M) (cascade_clipped_grid_measurable Δ M)
    (by norm_num : (0 : ℝ≥0) < 1/8) hS (by simpa only [sub_zero] using hMom)
  have he : S/((1/8 : ℝ≥0) : ℝ) = 8*S := by norm_num; ring
  rw [he] at h
  exact h

end InfoTheory.PaperProofs.CascadeRateDistortion
