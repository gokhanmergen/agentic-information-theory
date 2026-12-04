import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridClosedBounds

/-!
# Quantitative transfer from the limiting witness to operational codes
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open InfoTheory.Problems.CascadeRateDistortionSideInfo
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private theorem half_log2_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1/2 : ℝ)*log2 x ≤ (1/2 : ℝ)*log2 y := by
  unfold log2
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le) (by norm_num)

set_option maxHeartbeats 2200000 in
/-- Along any refining auxiliary grid, closed-form rate lower bounds
hold for every operational code at the finite witness corner. The EPI
conclusion uses exactly the published additive-Gaussian input. -/
theorem cascade_gaussian_grid_operational_closed_bounds {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Δ γ : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ) (M : ℕ)
    (hSlack : 0 < cascadeGridVarianceSlack Δ ((M : ℝ)*Δ)+γ)
    (δ : ι → ℝ) (K : ι → ℕ) (hδ₀ : ∀ᶠ i in l, 0 < δ i)
    (hδ : Tendsto δ l (𝓝 0)) (hK : Tendsto (fun i => (K i : ℝ)*δ i) l atTop) :
    let L := (M : ℝ)*Δ
    let P := cascadeGaussianGridSource Δ M
    let a := cascadeGridValue Δ M
    let d := cascadeRealSquaredDistortion a a
    ∀ᶠ i in l, let W := cascadeGaussianGridWitnessPoint Δ M (δ i) (K i)
      W.1.2 < cascadeGridRateUpper₂ Δ L+γ ∧
      ∀ R₂, IsCascadeAchievable P d W.1.1 R₂ W.2 →
        cascadeGridElementaryRateLower Δ L γ ≤ R₂ ∧
          (CascadeGaussianVectorEPI → cascadeGridSharpRateLower Δ L γ ≤ R₂) := by
  intro L P a d
  let W := fun i => cascadeGaussianGridWitnessPoint Δ M (δ i) (K i)
  let E := cascadeGridErrorUpper Δ L
  let Q := InfoTheory.Bridge.jointPrior P (cascadeGaussianGridLimitKernel Δ M)
  let Dlim := ∑ z, Q.pmf z*(a z.1.1-a z.2)^2
  let A := cascadeGridRateArgument₁ Δ L
  let V := cascadeGridVarianceLower Δ L
  let B := cascadeGridContinuousDistortionUpper Δ L
  let U := cascadeGridRateUpper₂ Δ L
  let Dg := fun i => (Real.sqrt (W i).2+E.1)^2
  let v₀ := fun i => (1/2 : ℝ)*(2 : ℝ)^(-2*(W i).1.1)
  have hE₁ : 0 ≤ E.1 := Real.sqrt_nonneg _
  have hE₂ : 0 ≤ E.2.1 := Real.sqrt_nonneg _
  have hE₃ : 0 ≤ E.2.2 := Real.sqrt_nonneg _
  have hη₁ : E.1^2 = Δ^2/4 + cascadeGaussianTailMoment 1 L := by
    exact Real.sq_sqrt (add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨hInt,hIntle⟩ := cascade_gaussian_scalar_grid_error hΔ M 1
  have hErr : (∫ x, (x-a (cascadeClippedGrid Δ M x))^2 ∂(gaussianReal 0 1)) ≤ E.1^2 := by
    rw [hη₁]
    exact hIntle
  have hQ : (cascadeGaussianScalarSource 1).map
      (fun z => (cascadeClippedGrid Δ M z.1,cascadeClippedGrid Δ M z.2)) =
        InfoTheory.Bridge.toMeasure P := (cascade_gaussian_grid_source_law Δ M).symm
  obtain ⟨_,hRlim,hDlim⟩ := cascade_gaussian_grid_witness_closed_bounds hΔ M 1 1
  obtain ⟨hRt,hDt⟩ := cascade_gaussian_grid_rate_distortion_tendsto hΔ M δ K hδ₀ hδ hK
  have hV (i : ι) : 0 < V ∧ V ≤ v₀ i :=
    cascade_gaussian_grid_variance_lower hΔ M (δ i) (K i)
  have hDg : Tendsto Dg l (𝓝 ((Real.sqrt Dlim+E.1)^2)) :=
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hDt).add_const _).pow 2
  have hDb : (Real.sqrt Dlim+E.1)^2 ≤ B := by
    let b := (1/2 : ℝ)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2
    have hB : 0 ≤ b := by unfold b; positivity
    have hS := Real.sqrt_le_sqrt (show Dlim ≤ b^2 from hDlim)
    rw [Real.sqrt_sq hB] at hS
    have ht := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hE₁)
      (add_le_add hS (le_rfl (a := E.1))) 2
    have hBeq : B = (b+E.1)^2 := by
      change ((1/2 : ℝ)+(3/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2)^2 =
        ((1/2 : ℝ)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2+E.1)^2
      ring
    rw [hBeq]
    exact ht
  have hD_event : ∀ᶠ i in l, Dg i < B+γ :=
    hDg.eventually (Iio_mem_nhds (hDb.trans_lt (lt_add_of_pos_right _ hγ)))
  have hR_event : ∀ᶠ i in l, (W i).1.2 < U+γ :=
    hRt.eventually (Iio_mem_nhds (hRlim.trans_lt (lt_add_of_pos_right _ hγ)))
  filter_upwards [hD_event,hR_event] with i hD_i hR_i
  refine ⟨hR_i,?_⟩
  intro R hOp
  have hq := cascade_clipped_grid_measurable Δ M
  have hCode := cascade_gaussian_quantized_pullback_converse (show (0:ℝ) < 1 by norm_num)
    (cascadeClippedGrid Δ M) (cascadeClippedGrid Δ M) hq hq a a P hQ hE₁ hInt hErr hOp
  have hBasic : v₀ i < Dg i ∧ (1/2 : ℝ)*log2 ((v₀ i)^2/(Dg i-v₀ i)) ≤ R := by
    simpa only [v₀,Dg,W,show (1:ℝ)/(1+1)=1/2 by norm_num,one_mul] using hCode
  have hPos := (hV i).1
  have hUp := (hV i).2
  have hSlack' : 0 < Dg i-v₀ i := sub_pos.2 hBasic.1
  have hδB : Dg i-v₀ i ≤ cascadeGridVarianceSlack Δ L+γ := by
    change Dg i-v₀ i ≤ B-V+γ
    linarith only [hD_i,hUp]
  have hSq : V^2 ≤ (v₀ i)^2 := pow_le_pow_left₀ hPos.le hUp 2
  have hElem : V^2/(cascadeGridVarianceSlack Δ L+γ) ≤ (v₀ i)^2/(Dg i-v₀ i) :=
    div_le_div₀ (sq_nonneg _) hSq hSlack' hδB
  refine ⟨(half_log2_monotone (div_pos (pow_pos hPos 2) hSlack) hElem).trans hBasic.2,?_⟩
  intro hEPI
  have hCode := cascade_gaussian_quantized_pullback_epi hEPI (show (0:ℝ) < 1 by norm_num)
    (cascadeClippedGrid Δ M) (cascadeClippedGrid Δ M) hq hq a a P hQ hE₁ hInt hErr hOp
  let w := (2 : ℝ)^(-2*(W i).1.1)
  have hSharp : (1/2 : ℝ)*log2 ((1+w)*(v₀ i)^2/(Dg i-v₀ i)) ≤ R := by
    simpa only [v₀,Dg,w,W,show (1:ℝ)/(1+1)=1/2 by norm_num,one_pow,one_mul] using hCode.2
  have hA : 0 < A := by unfold A cascadeGridRateArgument₁; positivity
  have hInv : 1/A ≤ w := by
    change 1/(2*A) ≤ (1/2 : ℝ)*w at hUp
    rw [show (1:ℝ)/(2*A) = (1/2)*(1/A) by ring] at hUp
    linarith only [hUp]
  have hQ : (1+1/A)*V^2 ≤ (1+w)*(v₀ i)^2 :=
    mul_le_mul (add_le_add (le_rfl (a := (1 : ℝ))) hInv) hSq (sq_nonneg _) (by unfold w; positivity)
  have hCompare := div_le_div₀ (show 0 ≤ (1+w)*(v₀ i)^2 by unfold w; positivity) hQ hSlack' hδB
  exact (half_log2_monotone (show 0 < (1+1/A)*V^2/(cascadeGridVarianceSlack Δ L+γ) by positivity)
    hCompare).trans hSharp

end InfoTheory.PaperProofs.CascadeRateDistortion
