import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridWitness

/-!
# The independent real Gaussian source, observation noise, and auxiliary noise

The measured scalar laws of all linear combinations used by the
finite witness follow from Gaussian convolution and exact variances.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory InfoTheory.Bridge
open scoped NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Source, observation noise and test noise before either quantizer. -/
noncomputable def cascadeGaussianScalarTriple : Measure ((ℝ × ℝ) × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 (1/2 : ℝ≥0))

instance : IsProbabilityMeasure cascadeGaussianScalarTriple := by
  unfold cascadeGaussianScalarTriple
  infer_instance

/-- The measured pair ((X,Y)), leaving out the independent test noise. -/
theorem cascade_gaussian_scalar_triple_xy :
    cascadeGaussianScalarTriple.map (fun z => (z.1.1,z.1.1+z.1.2)) =
      cascadeGaussianScalarSource 1 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,z.1+z.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  change cascadeGaussianScalarTriple.map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst]
  unfold cascadeGaussianScalarTriple
  rw [map_fst_prod,measure_univ,one_smul]
  simp [cascadeGaussianScalarSource,f]

set_option maxHeartbeats 800000 in
/-- A linear combination of two independent centered Gaussian real
coordinates has its actual diagonal variance. -/
theorem cascade_gaussian_scalar_pair_linear (s v : ℝ≥0) (a b : ℝ) :
    ((gaussianReal 0 s).prod (gaussianReal 0 v)).map (fun z => a*z.1+b*z.2) =
      gaussianReal 0 ((NNReal.mk (a^2) (sq_nonneg a))*s + (NNReal.mk (b^2) (sq_nonneg b))*v) := by
  let f : ℝ × ℝ → ℝ := fun z => z.1+z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have ha : Measurable (fun x : ℝ => a*x) := by fun_prop
  have hb : Measurable (fun x : ℝ => b*x) := by fun_prop
  change ((gaussianReal 0 s).prod (gaussianReal 0 v)).map (f ∘ Prod.map (a*·) (b*·)) = _
  let s' := (NNReal.mk (a^2) (sq_nonneg a))*s
  let v' := (NNReal.mk (b^2) (sq_nonneg b))*v
  have hA : (gaussianReal 0 s).map (fun z => a*z) = gaussianReal 0 s' := by
    simpa only [mul_zero] using gaussianReal_map_const_mul (μ := 0) (v := s) a
  have hB : (gaussianReal 0 v).map (fun z => b*z) = gaussianReal 0 v' := by
    simpa only [mul_zero] using gaussianReal_map_const_mul (μ := 0) (v := v) b
  rw [← Measure.map_map hf (ha.prodMap hb),← map_prod_map _ _ ha hb,hA,hB]
  change gaussianReal 0 s' ∗ gaussianReal 0 v' = gaussianReal 0 (s'+v')
  simpa only [add_zero] using
    (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s') (v₂ := v'))

/-- A linear combination of the three independent coordinates is a
centered Gaussian with the sum of the three scaled variances. -/
theorem cascade_gaussian_scalar_triple_linear (a b c : ℝ) :
    cascadeGaussianScalarTriple.map (fun z => a*z.1.1+b*z.1.2+c*z.2) =
      gaussianReal 0 ((NNReal.mk (a^2) (sq_nonneg a)) + (NNReal.mk (b^2) (sq_nonneg b)) +
        (NNReal.mk (c^2) (sq_nonneg c))*(1/2 : ℝ≥0)) := by
  let f : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
  let g : ℝ × ℝ → ℝ := fun z => z.1+c*z.2
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change cascadeGaussianScalarTriple.map (g ∘ Prod.map f id) = _
  rw [← Measure.map_map hg (hf.prodMap measurable_id)]
  unfold cascadeGaussianScalarTriple
  rw [← map_prod_map _ _ hf measurable_id,Measure.map_id,
    cascade_gaussian_scalar_pair_linear 1 1 a b,mul_one,mul_one]
  have := cascade_gaussian_scalar_pair_linear ((NNReal.mk (a^2) (sq_nonneg a)) + (NNReal.mk (b^2) (sq_nonneg b)))
    (1/2 : ℝ≥0) 1 c
  have h1 : NNReal.mk ((1 : ℝ)^2) (sq_nonneg (1 : ℝ)) = 1 := by
    apply NNReal.eq
    change (1 : ℝ)^2 = 1
    norm_num
  simpa only [one_mul,h1] using this

/-- Under the same Gaussian law as the rate computation, the
distribution of the quantized source pair is exactly its finite PMF. -/
theorem cascade_gaussian_scalar_triple_quantized_xy (Δ : ℝ) (M : ℕ) :
    let q := cascadeClippedGrid Δ M
    cascadeGaussianScalarTriple.map (fun z => (q z.1.1,q (z.1.1+z.1.2))) =
      toMeasure (cascadeGaussianGridSource Δ M) := by
  intro q
  let f : ℝ × ℝ → CascadeGridAlphabet M × CascadeGridAlphabet M := fun z => (q z.1,q z.2)
  have hq : Measurable q := cascade_clipped_grid_measurable Δ M
  have hf : Measurable f := (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  have hy : Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.1+z.1.2)) := by fun_prop
  change cascadeGaussianScalarTriple.map (f ∘ (fun z => (z.1.1,z.1.1+z.1.2))) = _
  rw [← Measure.map_map hf hy,cascade_gaussian_scalar_triple_xy,cascade_gaussian_grid_source_law]

end InfoTheory.PaperProofs.CascadeRateDistortion
