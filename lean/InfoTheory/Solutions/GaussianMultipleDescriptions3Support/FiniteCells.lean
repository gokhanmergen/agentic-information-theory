import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import InfoTheory.Core.Entropy

/-! Integration and Jensen inequalities on the finite cells of a measurable encoder. -/
open MeasureTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse
section Cells
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype A]
variable (μ : Measure X) [IsProbabilityMeasure μ] {f : X → A}

noncomputable def cellMass (a : A) : ℝ := μ.real (f ⁻¹' {a})

lemma sum_cellMass (hf : Measurable f) : ∑ a, cellMass μ (f := f) a = 1 := by
  unfold cellMass
  rw [sum_measureReal_preimage_singleton Finset.univ (fun i _ => hf (measurableSet_singleton i))]
  simp

noncomputable def sourceLaw (hf : Measurable f) : ProbDist A where
  pmf := cellMass μ (f := f)
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := sum_cellMass μ hf

omit [IsProbabilityMeasure μ] in
lemma integral_eq_sum_cellIntegrals (hf : Measurable f) {g : X → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∑ a : A, ∫ x in f ⁻¹' {a}, g x ∂μ := by
  have hUnion : ⋃ a : A, f ⁻¹' {a} = Set.univ := by
    ext x
    simp
  have hdisjoint : Pairwise fun (a b : A) => Disjoint (f ⁻¹' {a}) (f ⁻¹' {b}) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun x ha hb => hab ((Set.mem_singleton_iff.mp ha).symm.trans
      (Set.mem_singleton_iff.mp hb)))
  rw [← integral_iUnion_fintype (fun a => hf (measurableSet_singleton a)) hdisjoint
    (fun _ => hg.integrableOn), hUnion, setIntegral_univ]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
lemma cellMass_mul_setAverage (a : A) (g : X → ℝ) :
    cellMass μ (f := f) a * (⨍ x in f ⁻¹' {a}, g x ∂μ) =
      ∫ x in f ⁻¹' {a}, g x ∂μ := by
  simpa only [cellMass, MeasureTheory.measureReal_restrict_apply_univ, smul_eq_mul]
    using (measure_smul_average (μ := μ.restrict (f ⁻¹' {a})) (f := g))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
lemma set_average_convex_le {g : X → ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hφc : Continuous φ) (a : A)
    (hg : Integrable g μ) (hφg : Integrable (φ ∘ g) μ) :
    cellMass μ (f := f) a * φ (⨍ x in f ⁻¹' {a}, g x ∂μ) ≤
      ∫ x in f ⁻¹' {a}, φ (g x) ∂μ := by
  by_cases h0 : μ (f ⁻¹' {a}) = 0
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    simp [cellMass, measureReal_def, h0]
  · have hj := hφ.map_set_average_le hφc.continuousOn isClosed_univ h0
      (measure_ne_top _ _) (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
      hg.integrableOn hφg.integrableOn
    exact (mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg).trans_eq
      (cellMass_mul_setAverage μ a (φ ∘ g))

lemma sum_cellMass_convex_setAverage_le (hf : Measurable f) {g : X → ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hφc : Continuous φ) (hg : Integrable g μ)
    (hφg : Integrable (φ ∘ g) μ) :
    ∑ a : A, cellMass μ (f := f) a * φ (⨍ x in f ⁻¹' {a}, g x ∂μ) ≤
      ∫ x, φ (g x) ∂μ := by
  change _ ≤ ∫ x, (φ ∘ g) x ∂μ
  rw [integral_eq_sum_cellIntegrals μ hf hφg]
  exact Finset.sum_le_sum (fun a _ => set_average_convex_le μ hφ hφc a hg hφg)


omit [IsProbabilityMeasure μ] in
lemma integrable_cellSelected (hf : Measurable f) {g : A → X → ℝ}
    (hg : ∀ a, Integrable (g a) μ) :
    Integrable (fun x => g (f x) x) μ := by
  have hu : (⋃ a : A, f ⁻¹' {a}) = Set.univ := by
    ext x
    simp
  rw [← integrableOn_univ, ← hu, integrableOn_finite_iUnion]
  intro a
  refine (hg a).integrableOn.congr_fun (fun x hx => ?_) (hf (measurableSet_singleton a))
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [hx]

omit [IsProbabilityMeasure μ] in
lemma integral_cellSelected (hf : Measurable f) {g : A → X → ℝ}
    (hg : ∀ a, Integrable (g a) μ) :
    ∫ x, g (f x) x ∂μ = ∑ a : A, ∫ x in f ⁻¹' {a}, g a x ∂μ := by
  rw [integral_eq_sum_cellIntegrals μ hf (integrable_cellSelected μ hf hg)]
  apply Finset.sum_congr rfl
  intro a _
  refine setIntegral_congr_fun (hf (measurableSet_singleton a)) (fun x hx => ?_)
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [hx]

end Cells
end InfoTheory.GaussianMD3Converse
