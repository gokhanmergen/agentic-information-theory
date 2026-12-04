import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianOperationalConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.QuantizedPullback

/-!
# The iid Gaussian source law and its finite quantization

A block of coordinatewise quantized Gaussian pairs has exactly the
product of the one-letter pushforward laws.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The scalar source and observation have the pushforward law of
independent centered Gaussian signal and observation noise. -/
noncomputable def cascadeGaussianScalarSource (v : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 v.toNNReal)).map (fun z => (z.1,z.1+z.2))

instance (v : ℝ) : IsProbabilityMeasure (cascadeGaussianScalarSource v) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_fst.add measurable_snd)).aemeasurable).2 inferInstance

/-- The joint Gaussian block law is exactly the unzipped product of the
one-letter joint Gaussian laws. -/
theorem cascade_gaussian_joint_law_iid (n : ℕ) (v : ℝ) :
    let f := fun z : Fin n → ℝ × ℝ =>
      (WithLp.toLp 2 (fun i => (z i).1), WithLp.toLp 2 (fun i => (z i).2))
    (Measure.pi fun _ : Fin n => cascadeGaussianScalarSource v).map f =
      gaussianCellJointLaw n Set.univ v := by
  intro f
  let X := gaussianReal 0 1
  let N := gaussianReal 0 v.toNNReal
  let S : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,z.1+z.2)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let a := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hS : Measurable S := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hA : Measurable (fun (z : Fin n → ℝ × ℝ) i => S (z i)) :=
    measurable_pi_iff.2 fun i => hS.comp (measurable_pi_apply i)
  have hF : Measurable f := (e.measurable.prodMap e.measurable).comp a.measurable
  have hU : (Measure.pi fun _ : Fin n => X.prod N).map a =
        (Measure.pi fun _ : Fin n => X).prod (Measure.pi fun _ : Fin n => N) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => X) (fun _ => N)).map_eq
  have hG : (Measure.pi fun _ : Fin n => cascadeGaussianScalarSource v) =
      (Measure.pi fun _ : Fin n => X.prod N).map (fun z i => S (z i)) :=
    (Measure.pi_map_pi fun _ => hS.aemeasurable).symm
  have hF' : ((Measure.pi fun _ : Fin n => X.prod N).map a).map
      (Prod.map e e) = (gaussianBlock n 1).prod (gaussianBlock n v) := by
    rw [hU, ← map_prod_map _ _ e.measurable e.measurable]
    rfl
  have hB : Measurable (fun z : Block n × Block n => (z.1,z.1+z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hComp : f ∘ (fun z i => S (z i)) =
      (fun z : Block n × Block n => (z.1,z.1+z.2)) ∘ (Prod.map e e ∘ a) := rfl
  rw [hG, Measure.map_map hF hA, hComp, ← Measure.map_map hB
    ((e.measurable.prodMap e.measurable).comp a.measurable),
    ← Measure.map_map (e.measurable.prodMap e.measurable) a.measurable, hF']
  simp only [gaussianCellJointLaw, Measure.restrict_univ]
  rfl

/-- The pullback of the quantized block code through the continuous joint
law has exactly its iid finite-source expectation. -/
theorem cascade_gaussian_quantized_expectation {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (v : ℝ) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (Q : ProbDist (A × B)) (hQ : (cascadeGaussianScalarSource v).map
      (fun z => (q₁ z.1,q₂ z.2)) = InfoTheory.Bridge.toMeasure Q) (c : (Fin n → A × B) → ℝ) :
    (∫ z, c (fun i => (q₁ (z.1 i),q₂ (z.2 i))) ∂(gaussianCellJointLaw n Set.univ v)) =
      ∑ z, (∏ i, Q.pmf (z i))* c z := by
  have hF : Measurable (fun z : Fin n → ℝ × ℝ =>
      (WithLp.toLp 2 (fun i => (z i).1), WithLp.toLp 2 (fun i => (z i).2))) :=
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.prodMap
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable).comp
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
  have hq : Measurable (fun (z : Block n × Block n) i => (q₁ (z.1 i),q₂ (z.2 i))) := by
    refine measurable_pi_iff.2 fun i => (hq₁.comp ?_).prodMk (hq₂.comp ?_)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
  rw [← cascade_gaussian_joint_law_iid n v]
  calc
    _ = ∫ z, c (fun i => (q₁ (z i).1,q₂ (z i).2)) ∂(Measure.pi fun _ : Fin n => cascadeGaussianScalarSource v) :=
      integral_map_of_stronglyMeasurable hF ((measurable_of_finite c).comp hq).stronglyMeasurable
    _ = _ := cascade_quantized_block_expectation (cascadeGaussianScalarSource v) n q₁ q₂ hq₁ hq₂ Q hQ c

end InfoTheory.PaperProofs.CascadeRateDistortion
