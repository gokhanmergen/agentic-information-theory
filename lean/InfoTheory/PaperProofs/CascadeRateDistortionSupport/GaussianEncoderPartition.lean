import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFirstHop
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianRateAlgebra

/-!
# Gaussian source partitions and operational message charges

A finite first-hop encoder partitions the exact joint law into Gaussian
cells. Integrability permits summing the restricted expectations without
losing null cells, and the size constraints convert exactly from bits to nats.
-/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Encoder cell prior probabilities have total mass one. -/
theorem cascade_gaussian_encoder_mass_sum {n : ℕ} {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (f : Block n → M) (hf : Measurable f) :
    (∑ m, (gaussianBlock n 1 (f ⁻¹' {m})).toReal) = 1 := by
  have hm := sum_measureReal_preimage_singleton (μ := gaussianBlock n 1) Finset.univ
    (f := f) (fun m _ => hf (measurableSet_singleton m))
  simpa only [measureReal_def, Finset.coe_univ, preimage_univ, measure_univ, ENNReal.toReal_one] using hm

/-- A real expectation under the actual joint Gaussian law is the sum of
its finitely many integrable encoder-cell expectations. -/
theorem cascade_gaussian_encoder_integral_sum {n : ℕ} {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (f : Block n → M) (hf : Measurable f)
    {v : ℝ} (hv : 0 < v) (g : Block n × Block n → ℝ)
    (hg : Integrable g (gaussianCellJointLaw n univ v)) :
    (∫ z, g z ∂(gaussianCellJointLaw n univ v)) =
      ∑ m, ∫ z, g z ∂(gaussianCellJointLaw n (f ⁻¹' {m}) v) := by
  let B (m : M) : Set (Block n × Block n) := (f ∘ Prod.fst) ⁻¹' {m}
  have hB (m : M) : MeasurableSet (B m) := (hf.comp measurable_fst) (measurableSet_singleton m)
  have hU : (⋃ m, B m) = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ => mem_iUnion.2 ⟨f z.1,rfl⟩⟩
  have hd : Pairwise (Disjoint on B) := by
    intro m m' h
    exact Set.disjoint_left.2 fun z hz hz' => h (hz.symm.trans hz')
  have hcell (m : M) : gaussianCellJointLaw n (f ⁻¹' {m}) v =
      (gaussianCellJointLaw n univ v).restrict (B m) :=
    cascade_gaussian_joint_restrict (hf (measurableSet_singleton m)) hv
  simp_rw [hcell]
  have hInt := integral_iUnion_fintype (f := g) hB hd
    (fun m => (hg.integrableOn (s := B m)))
  simpa only [hU, restrict_univ] using hInt

/-- The finite message-size condition in bits yields the entropy charge in nats. -/
theorem cascade_gaussian_message_charge {M : Type*} [Fintype M] [Nonempty M]
    {n : ℕ} {R : ℝ} (h : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) :
    Real.log (Fintype.card M : ℝ) ≤ (n : ℝ) * R * Real.log 2 := by
  have hpos : 0 < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
  have hi := Real.log_le_log hpos h
  rwa [Real.log_rpow (by norm_num : 0 < (2 : ℝ))] at hi

end InfoTheory.PaperProofs.CascadeRateDistortion
