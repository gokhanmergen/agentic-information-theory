import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianRefiningGrid
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarSourceLaw

/-!
# The measured limiting finite reconstruction law
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Bridge
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- A bounded function on a finite alphabet integrates to the usual
weighted sum under the same PMF's measure. -/
theorem cascade_integral_toMeasure_fintype {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (P : ProbDist A) (f : A → ℝ) :
    (∫ z, f z ∂(toMeasure P)) = ∑ z, P.pmf z*f z := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def,toMeasure_singleton,ENNReal.toReal_ofReal (P.nonneg _),smul_eq_mul]

/-- The joint law of the quantized pair with the independent auxiliary
noise is its finite law times the test-noise measure. -/
theorem cascade_gaussian_grid_pair_noise_law (Δ : ℝ) (M : ℕ) :
    let q := cascadeClippedGrid Δ M
    cascadeGaussianScalarTriple.map (fun z => ((q z.1.1,q (z.1.1+z.1.2)),z.2)) =
      (toMeasure (cascadeGaussianGridSource Δ M)).prod (gaussianReal 0 (1/2 : ℝ≥0)) := by
  intro q
  let X : ℝ × ℝ → CascadeGridAlphabet M × CascadeGridAlphabet M :=
    fun z => (q z.1,q (z.1+z.2))
  have hq : Measurable q := cascade_clipped_grid_measurable Δ M
  have hX : Measurable X := (hq.comp measurable_fst).prodMk (hq.comp
    (measurable_fst.add measurable_snd))
  let G := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let W := gaussianReal 0 (1/2 : ℝ≥0)
  have hG : G.map X = toMeasure (cascadeGaussianGridSource Δ M) := by
    have h := cascade_gaussian_scalar_triple_quantized_xy Δ M
    change (G.prod W).map (X ∘ Prod.fst) = _ at h
    rw [← Measure.map_map hX measurable_fst,map_fst_prod,measure_univ,one_smul] at h
    exact h
  change (G.prod W).map (Prod.map X id) = _
  rw [← map_prod_map _ _ hX measurable_id,hG,Measure.map_id]

set_option maxHeartbeats 1000000 in
/-- The limiting reconstruction's finite expectation is its measured
value on the original independent scalar triple. -/
theorem cascade_gaussian_grid_limiting_expectation (Δ : ℝ) (M : ℕ)
    (c : (CascadeGridAlphabet M × CascadeGridAlphabet M) × CascadeGridAlphabet M → ℝ) :
    let q := cascadeClippedGrid Δ M
    let val := cascadeGridValue Δ M
    let X := fun z : (ℝ × ℝ) × ℝ => q z.1.1
    let Y := fun z : (ℝ × ℝ) × ℝ => q (z.1.1+z.1.2)
    let G := fun z => q ((1/2 : ℝ)*(val (X z)+z.2)+(1/4 : ℝ)*val (Y z))
    let Q := jointPrior (cascadeGaussianGridSource Δ M) (cascadeGaussianGridLimitKernel Δ M)
    (∫ z, c ((X z,Y z),G z) ∂cascadeGaussianScalarTriple) =
      ∑ z, Q.pmf z * c z := by
  intro q val X Y G Q
  let A := CascadeGridAlphabet M
  let ν := gaussianReal 0 (1/2 : ℝ≥0)
  let P := cascadeGaussianGridSource Δ M
  let pair := fun z : (ℝ × ℝ) × ℝ => ((X z,Y z),z.2)
  let F : (A × A) × ℝ → A := fun r => q ((1/2 : ℝ)*(val r.1.1+r.2)+(1/4 : ℝ)*val r.1.2)
  let f : (A × A) × ℝ → ℝ := fun z => c (z.1,F z)
  have hq : Measurable q := cascade_clipped_grid_measurable Δ M
  have hv : Measurable val := measurable_of_finite _
  have hX : Measurable X := hq.comp (measurable_fst.comp measurable_fst)
  have hY : Measurable Y := hq.comp ((measurable_fst.comp measurable_fst).add
    (measurable_snd.comp measurable_fst))
  have hPair : Measurable pair := (hX.prodMk hY).prodMk measurable_snd
  have hF : Measurable F := hq.comp ((((hv.comp (measurable_fst.comp measurable_fst)).add
    measurable_snd).const_mul _).add ((hv.comp (measurable_snd.comp measurable_fst)).const_mul _))
  have hf : Measurable f := (measurable_of_finite _).comp (measurable_fst.prodMk hF)
  have hLaw : cascadeGaussianScalarTriple.map pair = (toMeasure P).prod ν :=
    cascade_gaussian_grid_pair_noise_law Δ M
  have hfI : Integrable f ((toMeasure P).prod ν) := by
    obtain ⟨b,hb⟩ := (Set.finite_range fun z => ‖c z‖).bddAbove
    exact Integrable.of_bound hf.aestronglyMeasurable b
      (ae_of_all _ fun z => hb ⟨(z.1,F z),rfl⟩)
  have hMap : (∫ z, f z ∂(cascadeGaussianScalarTriple.map pair)) =
      ∫ z, c ((X z,Y z),G z) ∂cascadeGaussianScalarTriple :=
    integral_map hPair.aemeasurable hf.aestronglyMeasurable
  rw [← hMap,hLaw,integral_prod f hfI,cascade_integral_toMeasure_fintype]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy _ => ?_
  let a := (1/2 : ℝ)*val xy.1+(1/4 : ℝ)*val xy.2
  let Z : ℝ → ℝ := fun w => a+(1/2 : ℝ)*w
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hEq : (fun w => F (xy,w)) = q ∘ Z := by
    funext w
    dsimp [F,Z,a]
    congr 1
    ring
  have hKernel : ν.map (q ∘ Z) = toMeasure (cascadeGaussianGridLimitKernel Δ M xy) := by
    rw [← Measure.map_map hq hZ]
    have h := cascade_grid_affine_noise_law a
    change ν.map Z = _ at h
    rw [h]
    exact (cascade_toMeasure_gaussianQuantizedOutput q hq a (1/8 : ℝ≥0)).symm
  have hArg : Measurable (fun a => c (xy,a)) := measurable_of_finite _
  have hInt : (∫ w, f (xy,w) ∂ν) = ∫ a, c (xy,a) ∂(ν.map (q ∘ Z)) := by
    have hh : (∫ a, c (xy,a) ∂(ν.map (q ∘ Z))) = ∫ w, c (xy,(q ∘ Z) w) ∂ν :=
      integral_map (hq.comp hZ).aemeasurable hArg.aestronglyMeasurable
    have hFF : (fun w => f (xy,w)) = (fun w => c (xy,(q ∘ Z) w)) := by
      funext w
      change c (xy,F (xy,w)) = c (xy,(q ∘ Z) w)
      exact congrArg (fun a => c (xy,a)) (congrFun hEq w)
    rw [hFF]
    exact hh.symm
  rw [hInt,hKernel,cascade_integral_toMeasure_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change P.pmf xy * ((cascadeGaussianGridLimitKernel Δ M xy).pmf z * c (xy,z)) =
    (P.pmf xy*(cascadeGaussianGridLimitKernel Δ M xy).pmf z)*c (xy,z)
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
