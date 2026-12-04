import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGeneralResidual

/-!
# Arithmetic of isotropic Gaussian blocks

Scaling and independent addition act on the same Gaussian block laws used
by the posterior map. The scaling follows from the scalar Gaussian law
applied to the independent coordinates.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Scaling a centered Gaussian block multiplies its variance by the
square of the scalar. -/
theorem cascade_gaussian_block_scale (n : ℕ) (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussianBlock n v).map (fun x => c • x) = gaussianBlock n (c^2*v) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let F := fun x : Fin n → ℝ => fun i => c * x i
  have hf : Measurable F := by
    apply measurable_pi_iff.2
    intro i
    exact (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ => x i)).const_mul c
  have hs : Measurable (fun x : Block n => c • x) := by
    change Measurable (c • (id : Block n → Block n))
    exact measurable_id.const_smul _
  change ((InfoTheory.awgnNoise n v).map e).map (fun x => c • x) =
    (InfoTheory.awgnNoise n (c^2*v)).map e
  have heF : (fun x : Block n => c • x) ∘ e = e ∘ F := by
    funext x
    ext i
    rfl
  rw [Measure.map_map hs e.measurable, heF, ← Measure.map_map e.measurable hf]
  congr 1
  unfold InfoTheory.awgnNoise
  letI (i : Fin n) : SigmaFinite ((gaussianReal 0 v.toNNReal).map (fun x : ℝ => c*x)) := by
    rw [gaussianReal_map_const_mul]
    infer_instance
  rw [Measure.pi_map_pi (fun i : Fin n => (measurable_const_mul c).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hv)]

/-- The sum under the independent product of two centered isotropic
Gaussian blocks has the Gaussian law at the sum of their variances. -/
theorem cascade_gaussian_block_add (n : ℕ) {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ((gaussianBlock n s).prod (gaussianBlock n v)).map (fun z => z.1+z.2) =
      gaussianBlock n (s+v) := by
  let f : Block n × Block n → Block n × Block n :=
    fun z => (z.1-(s/(s+v)) • (z.1+z.2), z.1+z.2)
  have hf : Measurable f := by fun_prop
  have h := cascade_gaussian_general_residual_law n hs hv
  have he := congrArg (fun μ => μ.map Prod.snd) h
  change (((gaussianBlock n s).prod (gaussianBlock n v)).map f).map Prod.snd =
    ((gaussianBlock n (s*v/(s+v))).prod (gaussianBlock n (s+v))).map Prod.snd at he
  rw [Measure.map_map measurable_snd hf, map_snd_prod, measure_univ, one_smul] at he
  exact he

end InfoTheory.PaperProofs.CascadeRateDistortion
