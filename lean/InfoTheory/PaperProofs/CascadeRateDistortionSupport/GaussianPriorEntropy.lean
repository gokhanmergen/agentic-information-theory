import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianPriorCell

/-!
# Average conditional entropy of the Gaussian source

The finite encoder entropy in nats is the exact reduction from the source
differential entropy to the mean of its normalized cell entropies.
-/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 800000 in
/-- The Gaussian prior entropy after revealing the first message is the
unconditional source entropy minus the message entropy in nats. -/
theorem cascade_gaussian_prior_encoder_entropy {n : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (f : Block n → M) (hf : Measurable f) :
    let A := fun m => f ⁻¹' {m}
    let μ := gaussianBlock n 1
    let w := fun m => (μ (A m)).toReal
    let H := ∑ m, -(w m * Real.log (w m))
    (0 ≤ H ∧ H ≤ Real.log (Fintype.card M)) ∧
    (∑ m, w m * -(∫ x, Real.log (cascadeGaussianPriorCellDensity (A m) x)
      ∂(cascadeGaussianPriorCell (A m)))) =
      (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1) - H := by
  intro A μ w H
  let l := fun x : Block n => Real.log (gaussianBlockDensity 1 x)
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hSum : ∑ m, w m = 1 := cascade_gaussian_encoder_mass_sum f hf
  refine ⟨cascade_finite_entropy_nats_bounds w (fun _ => ENNReal.toReal_nonneg) hSum, ?_⟩
  have hCell (m : M) : w m * -(∫ x, Real.log (cascadeGaussianPriorCellDensity (A m) x)
      ∂(cascadeGaussianPriorCell (A m))) =
        -(∫ x in A m, l x ∂μ) + w m * Real.log (w m) := by
    by_cases hm : volume (A m) = 0
    · have hAC : μ ≪ (volume : Measure (Block n)) := by
        change gaussianBlock n 1 ≪ volume
        rw [gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)]
        exact withDensity_absolutelyContinuous _ _
      have hzero : μ (A m) = 0 := hAC hm
      simp [w,hzero,Measure.restrict_eq_zero.2 hzero]
    · exact cascade_gaussian_prior_cell_entropy (hA m) hm
  have hu : (⋃ m, A m) = univ := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => mem_iUnion.2 ⟨f x,rfl⟩⟩
  have hd : Pairwise (Disjoint on A) := by
    intro m m' hm
    exact Set.disjoint_left.2 fun x hx hx' => hm (hx.symm.trans hx')
  have hl : Integrable l μ := integrable_gaussianBlock_log_density n zero_lt_one
  have hi := integral_iUnion_fintype (f := l) hA hd (fun _ => hl.integrableOn)
  rw [hu, restrict_univ] at hi
  simp_rw [hCell, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← hi]
  have hr : -(∫ x, l x ∂μ) = (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1) := by
    simpa only [mul_one] using cascade_gaussianBlock_entropy n zero_lt_one
  rw [hr]
  dsimp only [H]
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]

end InfoTheory.PaperProofs.CascadeRateDistortion
