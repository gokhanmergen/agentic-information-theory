import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridRates
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFiniteContinuity
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteBlockLaws

/-!
# Refinement of the auxiliary quantizer

At fixed source grid, the finite reconstruction law tends to the
clipped Gaussian law with auxiliary noise variance (1/8).
The limit holds for any common filter with shrinking spacing and
diverging extent.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open InfoTheory.Bridge
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The law of a Gaussian coordinate after an affine change with the
specific noise coefficients of the finite witness. -/
theorem cascade_grid_affine_noise_law (m : ℝ) :
    (gaussianReal 0 (1/2 : ℝ≥0)).map (fun w => m+(1/2 : ℝ)*w) =
      gaussianReal m (1/8 : ℝ≥0) := by
  let a : ℝ → ℝ := fun w => (1/2 : ℝ)*w
  let b : ℝ → ℝ := fun w => m+w
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  change (gaussianReal 0 (1/2 : ℝ≥0)).map (b ∘ a) = _
  rw [← Measure.map_map hb ha]
  unfold a b
  rw [gaussianReal_map_const_mul,gaussianReal_map_const_add, mul_zero,zero_add]
  congr 1
  apply NNReal.eq
  norm_num

private theorem gaussian_grid_quantized_output_toReal {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (q : ℝ → A) (hq : Measurable q) (x : ℝ) (v : ℝ≥0) (a : A) :
    (cascadeGaussianQuantizedOutput q hq x v).pmf a = (((gaussianReal x v).map q) {a}).toReal :=
  rfl

set_option maxHeartbeats 1300000 in
/-- The reconstruction conditional PMFs converge under arbitrary
auxiliary-grid refinement with finite source and reconstruction grids. -/
theorem cascade_gaussian_grid_kernel_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) (δ : ι → ℝ) (K : ι → ℕ)
    (hδ₀ : ∀ᶠ i in l, 0 < δ i) (hδ : Tendsto δ l (𝓝 0))
    (hK : Tendsto (fun i => (K i : ℝ)*δ i) l atTop)
    (xy : CascadeGridAlphabet M × CascadeGridAlphabet M) (a : CascadeGridAlphabet M) :
    Tendsto (fun i => ((cascadeGaussianGridAuxiliary Δ M (δ i) (K i) xy.1).map
        (fun u => cascadeGaussianGridReconstruction Δ M (δ i) (K i) u xy.2)).pmf a)
      l (𝓝 ((cascadeGaussianGridLimitKernel Δ M xy).pmf a)) := by
  let x := cascadeGridValue Δ M xy.1
  let y := cascadeGridValue Δ M xy.2
  let μ := gaussianReal 0 (1/2 : ℝ≥0)
  let q := cascadeClippedGrid Δ M
  let m := (1/2 : ℝ)*x+(1/4 : ℝ)*y
  let Z := fun w : ℝ => m+(1/2 : ℝ)*w
  let Zq := fun i w =>
    (1/2 : ℝ)*cascadeGridValue (δ i) (K i) (cascadeClippedGrid (δ i) (K i) (x+w))+(1/4 : ℝ)*y
  let F := fun i => q ∘ Zq i
  let f := q ∘ Z
  have hq : Measurable q := cascade_clipped_grid_measurable Δ M
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hF (i : ι) : Measurable (F i) := by
    apply hq.comp
    unfold Zq
    have hg : Measurable (cascadeGridValue (δ i) (K i)) := measurable_of_finite _
    have hi : Measurable (fun w : ℝ => cascadeGridValue (δ i) (K i)
        (cascadeClippedGrid (δ i) (K i) (x+w))) :=
      hg.comp ((cascade_clipped_grid_measurable (δ i) (K i)).comp (by fun_prop))
    exact (hi.const_mul _).add_const _
  have hf : Measurable f := hq.comp hZ
  have hPMF (i : ι) :
      ((cascadeGaussianGridAuxiliary Δ M (δ i) (K i) xy.1).map
        (fun u => cascadeGaussianGridReconstruction Δ M (δ i) (K i) u xy.2)).pmf a =
        ((μ.map (F i)) {a}).toReal := by
    let q' := cascadeClippedGrid (δ i) (K i)
    let g := fun u => cascadeGaussianGridReconstruction Δ M (δ i) (K i) u xy.2
    let hq' := cascade_clipped_grid_measurable (δ i) (K i)
    let P := cascadeGaussianQuantizedOutput q' hq' x (1/2 : ℝ≥0)
    have hg : Measurable g := measurable_of_finite _
    have hat : Measurable (fun w : ℝ => x+w) := by fun_prop
    have hL : toMeasure (P.map g) = μ.map (F i) := by
      rw [toMeasure_map,cascade_toMeasure_gaussianQuantizedOutput q' hq' x (1/2 : ℝ≥0),
        Measure.map_map hg hq']
      have hShift : μ.map (fun w : ℝ => x+w) = gaussianReal x (1/2 : ℝ≥0) := by
        unfold μ
        rw [gaussianReal_map_const_add,zero_add]
      rw [← hShift,Measure.map_map (hg.comp hq') hat]
      rfl
    have hMass := congrArg (fun ν : Measure (CascadeGridAlphabet M) => (ν {a}).toReal) hL
    rw [toMeasure_singleton, ENNReal.toReal_ofReal ((P.map g).nonneg a)] at hMass
    exact hMass
  have hPMFlim : (cascadeGaussianGridLimitKernel Δ M xy).pmf a = ((μ.map f) {a}).toReal := by
    unfold cascadeGaussianGridLimitKernel
    rw [gaussian_grid_quantized_output_toReal]
    change (((gaussianReal m (1/8 : ℝ≥0)).map q) {a}).toReal = ((μ.map (q ∘ Z)) {a}).toReal
    rw [← cascade_grid_affine_noise_law m,Measure.map_map hq hZ]
  have hZlaw : μ.map Z = gaussianReal m (1/8 : ℝ≥0) := cascade_grid_affine_noise_law m
  let Mid : Set ℝ := Set.range (fun k : ℤ => ((k : ℝ)-1/2)*Δ)
  have hMidC : Mid.Countable := Set.countable_range _
  letI : NullSingletonClass (gaussianReal m (1/8 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hMid0 : μ (Z ⁻¹' Mid) = 0 := by
    rw [← Measure.map_apply hZ hMidC.measurableSet,hZlaw]
    exact hMidC.measure_zero _
  have hNo : ∀ᵐ w ∂μ, w ∉ Z ⁻¹' Mid := by
    rw [ae_iff]
    have hset : {w | ¬ w ∉ Z ⁻¹' Mid} = Z ⁻¹' Mid := by ext w; simp
    rw [hset]
    exact hMid0
  have hae : ∀ᵐ w ∂μ, ∀ᶠ i in l, F i w = f w := by
    filter_upwards [hNo] with w hw
    have hLim := cascade_clipped_grid_tendsto δ K hδ₀ hδ hK (x+w)
    have hZLim : Tendsto (fun i => Zq i w) l (𝓝 (Z w)) := by
      have he : (1/2 : ℝ)*(x+w)+(1/4 : ℝ)*y = Z w := by dsimp [Z,m]; ring
      rw [← he]
      exact (hLim.const_mul (1/2 : ℝ)).add_const _
    exact cascade_clipped_grid_eventual_eq hΔ M hZLim (fun k hk => hw ⟨k,hk.symm⟩)
  simp_rw [hPMF]
  rw [hPMFlim]
  exact cascade_finite_law_tendsto_of_eventually_eq F f hF hf hae a

/-- The second-hop rate and squared distortion for the finite witness
converge to their limiting finite-alphabet Gaussian-channel values. -/
theorem cascade_gaussian_grid_rate_distortion_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) (δ : ι → ℝ) (K : ι → ℕ)
    (hδ₀ : ∀ᶠ i in l, 0 < δ i) (hδ : Tendsto δ l (𝓝 0))
    (hK : Tendsto (fun i => (K i : ℝ)*δ i) l atTop) :
    let P := cascadeGaussianGridSource Δ M
    let Q := jointPrior P (cascadeGaussianGridLimitKernel Δ M)
    let v := cascadeGridValue Δ M
    Tendsto (fun i => (cascadeGaussianGridWitnessPoint Δ M (δ i) (K i)).1.2)
      l (𝓝 (mutualInfo Q)) ∧
    Tendsto (fun i => (cascadeGaussianGridWitnessPoint Δ M (δ i) (K i)).2)
      l (𝓝 (∑ z, Q.pmf z * (v z.1.1-v z.2)^2)) := by
  intro P Q v
  let J := fun i => cascadeGaussianGridTestLaw Δ M (δ i) (K i)
  let J' := fun i => (J i).map (fun z => ((z.1,z.2.1),z.2.2.2))
  have hLaw (i : ι) : J' i = jointPrior P
      (fun xy => (cascadeGaussianGridAuxiliary Δ M (δ i) (K i) xy.1).map
        (fun u => cascadeGaussianGridReconstruction Δ M (δ i) (K i) u xy.2)) :=
    cascade_witness_reconstruction_law _ _ _
  have hPM (z : (CascadeGridAlphabet M × CascadeGridAlphabet M) × CascadeGridAlphabet M) :
      Tendsto (fun i => (J' i).pmf z) l (𝓝 (Q.pmf z)) := by
    simp_rw [hLaw]
    exact (cascade_gaussian_grid_kernel_tendsto hΔ M δ K hδ₀ hδ hK z.1 z.2).const_mul (P.pmf z.1)
  refine ⟨cascade_mutualInfo_pmf_tendsto J' Q hPM,?_⟩
  have hDist (i : ι) : (cascadeGaussianGridWitnessPoint Δ M (δ i) (K i)).2 =
      ∑ z, (J' i).pmf z * (v z.1.1-v z.2)^2 := by
    have h := cascadeExpectation_map (J i) (fun z => ((z.1,z.2.1),z.2.2.2))
      (fun z => (v z.1.1-v z.2)^2)
    exact h.symm
  simp_rw [hDist]
  exact tendsto_finsetSum _ fun z _ => (hPM z).mul_const _

end InfoTheory.PaperProofs.CascadeRateDistortion
