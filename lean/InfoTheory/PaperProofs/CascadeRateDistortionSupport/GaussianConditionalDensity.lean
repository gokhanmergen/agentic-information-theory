import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds
import Mathlib.Probability.Independence.Basic

/-!
# Conditional densities with an independent Gaussian residual
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A density of (X) conditional on (O), specified by the actual joint
measure relative to the marginal law of (O) times Lebesgue measure. -/
def CascadeHasConditionalDensity {n : ℕ} {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (μ : Measure Ω) (O : Ω → A)
    (X : Ω → Block n) (p : A → Block n → ℝ) : Prop :=
  μ.map (fun z => (O z,X z)) =
    ((μ.map O).prod volume).withDensity (fun z => ENNReal.ofReal (p z.1 z.2))

/-- Independence and an additive Gaussian residual identify the conditional
density with a translate of the residual density. -/
theorem cascade_gaussian_conditional_density {n : ℕ} {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : Ω → A} (hO : Measurable O) {E : Ω → Block n} (hE : Measurable E)
    {m : A → Block n} (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hLaw : μ.map E = gaussianBlock n v) (hInd : IndepFun E O μ) :
    CascadeHasConditionalDensity μ O (fun z => E z + m (O z))
      (fun a x => gaussianBlockDensity v (x-m a)) := by
  have hProd : μ.map (fun z => (E z,O z)) = (gaussianBlock n v).prod (μ.map O) := by
    rw [← hLaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hO.aemeasurable).1 hInd
  have hSwap : μ.map (fun z => (O z,E z)) = (μ.map O).prod (gaussianBlock n v) := by
    change μ.map (Prod.swap ∘ (fun z => (E z,O z))) = _
    rw [← Measure.map_map measurable_swap (hE.prodMk hO), hProd, Measure.prod_swap]
  let e : A × Block n ≃ᵐ A × Block n :=
    { toFun := fun z => (z.1,z.2+m z.1)
      invFun := fun z => (z.1,z.2-m z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst)) }
  let ρ := (μ.map O).prod (volume : Measure (Block n))
  have he : MeasurePreserving e ρ ρ := by
    letI : IsProbabilityMeasure (μ.map O) :=
      (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
    exact (MeasurePreserving.id (μ.map O)).skew_product
      (measurable_snd.add (hm.comp measurable_fst))
      (Filter.Eventually.of_forall fun a => map_add_right_eq_self volume (m a))
  let f : A × Block n → ℝ≥0∞ := fun z => ENNReal.ofReal (gaussianBlockDensity v z.2)
  have hf₀ : Measurable (fun x : Block n => ENNReal.ofReal (gaussianBlockDensity v x)) :=
    (continuous_gaussianBlockDensity v).measurable.ennreal_ofReal
  have hf : Measurable f := hf₀.comp measurable_snd
  have hPdf : (μ.map O).prod (gaussianBlock n v) = ρ.withDensity f := by
    haveI : IsProbabilityMeasure (μ.map O) :=
      (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
    rw [gaussianBlock_eq_density n hv, prod_withDensity_right hf₀]
  change μ.map (e ∘ (fun z => (O z,E z))) = ρ.withDensity (fun y => f (e.symm y))
  rw [← Measure.map_map e.measurable (hO.prodMk hE), hSwap, hPdf,
    InfoTheory.Bridge.map_withDensity_of_measurePreserving e he hf]

end InfoTheory.PaperProofs.CascadeRateDistortion
