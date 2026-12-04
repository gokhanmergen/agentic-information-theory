import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedLaw
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scalar and block quantization distortion

The continuous block distortion and the finite source distortion use
exactly the same normalization. The source quantization error in each
coordinate is the Gaussian scalar error.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Projection to any source coordinate has the original standard
Gaussian law. -/
theorem cascade_gaussian_joint_source_coord (n : ℕ) (v : ℝ) (i : Fin n) :
    (gaussianCellJointLaw n Set.univ v).map (fun (z : Block n × Block n) => z.1 i) =
      gaussianReal 0 1 := by
  let E := Block n
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let F : (Fin n → ℝ × ℝ) → E × E :=
    fun z => (WithLp.toLp 2 (fun i => (z i).1), WithLp.toLp 2 (fun i => (z i).2))
  have hF : Measurable F := (e.measurable.prodMap e.measurable).comp
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
  have hP : Measurable (fun z : E × E => z.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst
  rw [← cascade_gaussian_joint_law_iid n v]
  change ((Measure.pi fun _ : Fin n => cascadeGaussianScalarSource v).map F).map
    (fun z : E × E => z.1 i) = _
  rw [Measure.map_map hP hF]
  change (Measure.pi fun _ : Fin n => cascadeGaussianScalarSource v).map
    (Prod.fst ∘ (Function.eval i)) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply i), (measurePreserving_eval
    (μ := fun _ : Fin n => cascadeGaussianScalarSource v) i).map_eq]
  unfold cascadeGaussianScalarSource
  have hS : Measurable (fun z : ℝ × ℝ => (z.1,z.1+z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  rw [Measure.map_map measurable_fst hS]
  change ((gaussianReal 0 1).prod (gaussianReal 0 v.toNNReal)).map Prod.fst = _
  rw [map_fst_prod,measure_univ,one_smul]

/-- Exact normalized source quantization error, with the required square
integrability on the actual Gaussian block law. -/
theorem cascade_gaussian_quantization_error {A : Type*} [MeasurableSpace A] [Finite A]
    [MeasurableSingletonClass A] {n : ℕ} (hn : 0 < n) (v : ℝ)
    (q : ℝ → A) (hq : Measurable q) (a : A → ℝ)
    (hI : Integrable (fun x : ℝ => (x-a (q x))^2) (gaussianReal 0 1)) :
    let μ := gaussianCellJointLaw n Set.univ v
    let F := fun z : Block n × Block n => z.1 - WithLp.toLp 2 (fun i => a (q (z.1 i)))
    MemLp F 2 μ ∧
    (∫ z, ‖F z‖^2 ∂μ)/(n : ℝ) = ∫ x, (x-a (q x))^2 ∂(gaussianReal 0 1) := by
  intro μ F
  have ha : Measurable a := measurable_of_finite _
  let f : ℝ → ℝ := fun x => (x-a (q x))^2
  have hf : Measurable f := (measurable_id.sub (ha.comp hq)).pow_const _
  let g : Fin n → Block n × Block n → ℝ := fun i z => z.1 i
  have hg (i : Fin n) : Measurable (g i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst
  have hF : Measurable F := by
    refine measurable_fst.sub ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp ?_)
    exact measurable_pi_iff.2 fun i => (ha.comp hq).comp (hg i)
  have hEq (z : Block n × Block n) : ‖F z‖^2 = ∑ i, f (g i z) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLaw (i : Fin n) : μ.map (g i) = gaussianReal 0 1 :=
    cascade_gaussian_joint_source_coord n v i
  have hIf (i : Fin n) : Integrable (fun z => f (g i z)) μ := by
    have h := hI
    change Integrable f (gaussianReal 0 1) at h
    rw [← hLaw i] at h
    exact h.comp_measurable (hg i)
  refine ⟨(memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 ?_, ?_⟩
  · simp_rw [hEq]
    exact integrable_finsetSum _ (fun i _ => hIf i)
  · simp_rw [hEq]
    rw [integral_finsetSum _ (fun i _ => hIf i)]
    have hInt (i : Fin n) : (∫ z, f (g i z) ∂μ) = ∫ x, f x ∂(gaussianReal 0 1) := by
      rw [← hLaw i]
      exact (integral_map (hg i).aemeasurable hf.aestronglyMeasurable).symm
    simp_rw [hInt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
