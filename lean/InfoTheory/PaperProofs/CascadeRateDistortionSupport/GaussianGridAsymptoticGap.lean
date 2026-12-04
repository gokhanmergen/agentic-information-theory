import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridAsymptotics

/-!
# The exact asymptotic constant in the finite-alphabet rate gap
-/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The constant multiplying the spacing in the first-order
distortion slack. -/
noncomputable def cascadeGridSlackCoefficient : ℝ := 11/8+3*Real.sqrt 2/16

set_option maxHeartbeats 1700000 in
/-- The slack including an auxiliary comparison tolerance of size
`Δ²` has the exact first-order coefficient. -/
theorem cascade_gaussian_grid_slack_tendsto :
    let l := 𝓝[>] (0 : ℝ)
    let L := cascadeGaussianMainGridRadius
    Tendsto (fun Δ => (cascadeGridVarianceSlack Δ (L Δ)+Δ^2)/Δ)
      l (𝓝 cascadeGridSlackCoefficient) ∧
    Tendsto (fun Δ => cascadeGridVarianceLower Δ (L Δ)) l (𝓝 (1/4 : ℝ)) ∧
    Tendsto (fun Δ => cascadeGridRateUpper₂ Δ (L Δ)) l (𝓝 ((1/2 : ℝ)*log2 6)) := by
  intro l L
  let E := fun Δ => cascadeGridErrorUpper Δ (L Δ)
  let A := fun Δ => cascadeGridRateArgument₁ Δ (L Δ)
  let V := fun Δ => cascadeGridVarianceLower Δ (L Δ)
  let B := fun Δ => cascadeGridContinuousDistortionUpper Δ (L Δ)
  let c := Real.sqrt 2
  let u := fun Δ => (E Δ).1/Δ+(1/2 : ℝ)*((E Δ).2.1/Δ)
  let b := fun Δ => (3/2 : ℝ)*((E Δ).1/Δ)+(1/4 : ℝ)*((E Δ).2.1/Δ)+(E Δ).2.2/Δ
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : Tendsto (fun x : ℝ => x) l (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ Δ in l, 0 < Δ := @self_mem_nhdsWithin _ _ 0 (Ioi 0)
  obtain ⟨hx,hy,hz⟩ := cascade_gaussian_main_grid_errors
  have hU : Tendsto u l (𝓝 (3/4 : ℝ)) := by convert hx.add (hy.const_mul (1/2 : ℝ)) using 2 <;> norm_num
  have hB : Tendsto b l (𝓝 (11/8 : ℝ)) := by
    convert ((hx.const_mul (3/2 : ℝ)).add (hy.const_mul (1/4 : ℝ))).add hz using 2 <;> norm_num
  have hU₀ : Tendsto (fun Δ => Δ*u Δ) l (𝓝 0) := by simpa only [zero_mul] using hd.mul hU
  have hA : Tendsto A l (𝓝 2) := by
    have h := ((hU₀.const_add (1/c)).pow 2).const_mul (2 : ℝ) |>.const_add (1 : ℝ)
    have he : (1 : ℝ)+2*(1/c+0)^2 = 2 := by
      rw [add_zero,div_pow,one_pow,hc2]
      norm_num
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    unfold A cascadeGridRateArgument₁ u
    change (1 : ℝ)+2*(1/c+Δ*((E Δ).1/Δ+(1/2 : ℝ)*((E Δ).2.1/Δ)))^2 =
      1+2*(1/c+(E Δ).1+(1/2 : ℝ)*(E Δ).2.1)^2
    field_simp [hp.ne']
    ring
  have hA₁ : Tendsto (fun Δ => (A Δ-2)/Δ) l (𝓝 (3/c)) := by
    have h := ((hU.const_mul (4/c)).add ((hd.mul (hU.pow 2)).const_mul (2 : ℝ)))
    have he : 4/c*(3/4 : ℝ)+2*(0*(3/4 : ℝ)^2) = 3/c := by ring
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    have hP : (E Δ).1+(1/2 : ℝ)*(E Δ).2.1 = Δ*u Δ := by
      unfold u
      field_simp [hp.ne']
    have hEq : A Δ = 1+2*(1/c+Δ*u Δ)^2 := by
      unfold A cascadeGridRateArgument₁
      change 1+2*(1/c+(E Δ).1+(1/2 : ℝ)*(E Δ).2.1)^2 = _
      rw [show 1/c+(E Δ).1+(1/2 : ℝ)*(E Δ).2.1 =
        1/c+((E Δ).1+(1/2 : ℝ)*(E Δ).2.1) by ring,hP]
    rw [hEq]
    field_simp [hp.ne',hc.ne']
    nlinarith only [hc2]
  have hB₁ : Tendsto (fun Δ => (B Δ-1/4)/Δ) l (𝓝 (11/8 : ℝ)) := by
    have h := hB.add (hd.mul (hB.pow 2))
    simp only [zero_mul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    have hQ : (3/2 : ℝ)*(E Δ).1+(1/4 : ℝ)*(E Δ).2.1+(E Δ).2.2 = Δ*b Δ := by
      unfold b
      field_simp [hp.ne']
    have hEq : B Δ = ((1/2 : ℝ)+Δ*b Δ)^2 := by
      unfold B cascadeGridContinuousDistortionUpper
      change ((1/2 : ℝ)+(3/2 : ℝ)*(E Δ).1+(1/4 : ℝ)*(E Δ).2.1+(E Δ).2.2)^2 = _
      rw [show (1/2 : ℝ)+(3/2 : ℝ)*(E Δ).1+(1/4 : ℝ)*(E Δ).2.1+(E Δ).2.2 =
        (1/2 : ℝ)+((3/2 : ℝ)*(E Δ).1+(1/4 : ℝ)*(E Δ).2.1+(E Δ).2.2) by ring,hQ]
    rw [hEq]
    field_simp [hp.ne']
    ring
  have hV : Tendsto V l (𝓝 (1/4 : ℝ)) := by
    have h : Tendsto (fun Δ => (1 : ℝ)/(2*A Δ)) l (𝓝 (1/(2*2) : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (hA.const_mul (2 : ℝ)) (by norm_num)
    rw [show (1/(2*2) : ℝ) = 1/4 by norm_num] at h
    exact h
  have hV₁ : Tendsto (fun Δ => (V Δ-1/4)/Δ) l (𝓝 (-(3*c/16))) := by
    have h := hA₁.neg.div (hA.const_mul (4 : ℝ)) (by norm_num)
    have hConst : -(3/c)/(4*2) = -(3*c/16) := by
      field_simp [hc.ne']
      nlinarith only [hc2]
    rw [hConst] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    have hA₀ : 0 < A Δ := by unfold A cascadeGridRateArgument₁; positivity
    unfold V cascadeGridVarianceLower
    change -((A Δ-2)/Δ)/(4*A Δ) = (1/(2*A Δ)-1/4)/Δ
    field_simp [hp.ne',hA₀.ne']
    ring
  have hSlack : Tendsto (fun Δ => (cascadeGridVarianceSlack Δ (L Δ)+Δ^2)/Δ)
      l (𝓝 cascadeGridSlackCoefficient) := by
    have h := (hB₁.sub hV₁).add hd
    change Tendsto _ l (𝓝 ((11/8 : ℝ)- -(3*c/16)+0)) at h
    have hConst : (11/8 : ℝ)- -(3*c/16)+0 = cascadeGridSlackCoefficient := by
      unfold cascadeGridSlackCoefficient c
      ring
    rw [hConst] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    change (B Δ-1/4)/Δ - (V Δ-1/4)/Δ + Δ = (B Δ-V Δ+Δ^2)/Δ
    field_simp [hp.ne']
    ring
  have hx₀ : Tendsto (fun Δ => (E Δ).1) l (𝓝 0) := by
    have h := hd.mul hx
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    field_simp [hp.ne']
    rfl
  have hy₀ : Tendsto (fun Δ => (E Δ).2.1) l (𝓝 0) := by
    have h := hd.mul hy
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Δ hp
    field_simp [hp.ne']
    rfl
  have hs : Tendsto (fun Δ => (1 : ℝ)+8*(Real.sqrt (5/8)+(1/2 : ℝ)*(E Δ).1+
      (1/4 : ℝ)*(E Δ).2.1)^2) l (𝓝 6) := by
    have h := ((((hx₀.const_mul (1/2 : ℝ)).const_add (Real.sqrt (5/8))).add
      (hy₀.const_mul (1/4 : ℝ))).pow 2).const_mul (8 : ℝ) |>.const_add (1 : ℝ)
    simpa only [mul_zero,add_zero,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/8),
      show (1 : ℝ)+8*(5/8)=6 by norm_num] using h
  refine ⟨hSlack,hV,?_⟩
  exact (((Real.continuousAt_log (show (6 : ℝ) ≠ 0 by norm_num)).tendsto.comp hs).div_const
    (Real.log 2)).const_mul (1/2 : ℝ)

/-- The elementary gap available after allowing the vanishing auxiliary
comparison tolerance in both the lower bound and the witness rate. -/
noncomputable def cascadeGaussianGridGap (Δ : ℝ) : ℝ :=
  let L := cascadeGaussianMainGridRadius Δ
  cascadeGridElementaryRateLower Δ L (Δ^2)-cascadeGridRateUpper₂ Δ L-Δ^2

/-- The exact additive constant in Theorem 3(1), and divergence of the
certified analytical gap. -/
theorem cascade_gaussian_grid_gap_asymptotic :
    let l := 𝓝[>] (0 : ℝ)
    Tendsto (fun Δ => cascadeGaussianGridGap Δ -
      ((1/2 : ℝ)*log2 (1/Δ)-(1/2 : ℝ)*log2 (6*(22+3*Real.sqrt 2))))
      l (𝓝 0) ∧ Tendsto cascadeGaussianGridGap l atTop := by
  intro l
  let L := cascadeGaussianMainGridRadius
  let V := fun Δ => cascadeGridVarianceLower Δ (L Δ)
  let U := fun Δ => cascadeGridRateUpper₂ Δ (L Δ)
  let s := fun Δ => cascadeGridVarianceSlack Δ (L Δ)+Δ^2
  let C := cascadeGridSlackCoefficient
  let F := fun Δ => (1/2 : ℝ)*log2 ((V Δ)^2/(s Δ/Δ)) - U Δ - Δ^2
  let C₀ := (1/2 : ℝ)*log2 (6*(22+3*Real.sqrt 2))
  let B := fun Δ : ℝ => (1/2 : ℝ)*log2 (1/Δ)
  have hC : 0 < C := by unfold C cascadeGridSlackCoefficient; positivity
  obtain ⟨hS,hV,hU⟩ := cascade_gaussian_grid_slack_tendsto
  have hs : Tendsto (fun Δ => s Δ/Δ) l (𝓝 C) := hS
  have hv : Tendsto V l (𝓝 (1/4 : ℝ)) := hV
  have hu : Tendsto U l (𝓝 ((1/2 : ℝ)*log2 6)) := hU
  have hd : Tendsto (fun x : ℝ => x) l (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hv.pow 2).div hs hC.ne'
  have hRatio₀ : 0 < ((1/4 : ℝ)^2)/C := by positivity
  have hlog := (Real.continuousAt_log hRatio₀.ne').tendsto.comp ht
  have hFin := ((((hlog.div_const (Real.log 2)).const_mul (1/2 : ℝ)).sub hu).sub (hd.pow 2))
  have hConst : (1/2 : ℝ)*log2 (((1/4 : ℝ)^2)/C) - (1/2 : ℝ)*log2 6 - (0 : ℝ)^2 = -C₀ := by
    have hC' : 16*C = 22+3*Real.sqrt 2 := by unfold C cascadeGridSlackCoefficient; ring
    have hT : 0 < 22+3*Real.sqrt 2 := by positivity
    have hArg : ((1/4 : ℝ)^2)/C = (22+3*Real.sqrt 2)⁻¹ := by
      rw [← hC']
      ring
    rw [hArg]
    unfold C₀ log2
    rw [Real.log_inv,Real.log_mul (by norm_num) hT.ne']
    ring
  have hF : Tendsto F l (𝓝 (-C₀)) := by
    change Tendsto F l (𝓝 ((1/2 : ℝ)*log2 (((1/4 : ℝ)^2)/C) -
      (1/2 : ℝ)*log2 6 - (0 : ℝ)^2)) at hFin
    rw [hConst] at hFin
    exact hFin
  have hEq : ∀ᶠ Δ in l, cascadeGaussianGridGap Δ = B Δ+F Δ := by
    have hs₀ : ∀ᶠ Δ in l, 0 < s Δ/Δ := hs.eventually (Ioi_mem_nhds hC)
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),hs₀] with Δ hΔ hsΔ
    have hp : 0 < Δ := hΔ
    have hDen : 0 < s Δ := (div_pos_iff_of_pos_right hp).1 hsΔ
    have hNum : 0 < V Δ := by unfold V cascadeGridVarianceLower cascadeGridRateArgument₁; positivity
    have hMul : (V Δ)^2/s Δ = (1/Δ)*((V Δ)^2/(s Δ/Δ)) := by
      field_simp [hp.ne',hDen.ne']
    unfold cascadeGaussianGridGap cascadeGridElementaryRateLower B F
    change (1/2 : ℝ)*log2 ((V Δ)^2/s Δ) - U Δ - Δ^2 =
      (1/2 : ℝ)*log2 (1/Δ) + ((1/2 : ℝ)*log2 ((V Δ)^2/(s Δ/Δ))-U Δ-Δ^2)
    rw [hMul]
    unfold log2
    rw [Real.log_mul (by positivity : (1/Δ : ℝ) ≠ 0)
      (by positivity : ((V Δ)^2/(s Δ/Δ) : ℝ) ≠ 0)]
    ring
  have hF₀ := hF.add_const C₀
  rw [neg_add_cancel] at hF₀
  refine ⟨hF₀.congr' ?_,?_⟩
  · filter_upwards [hEq] with Δ he
    change F Δ+C₀ = cascadeGaussianGridGap Δ - (B Δ-C₀)
    rw [he]
    ring
  · have hB : Tendsto B l atTop := by
      have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      have hc := h.const_mul_atTop (show 0 < (1/2 : ℝ)/Real.log 2 by positivity)
      refine hc.congr fun Δ => ?_
      unfold B log2
      simp only [Function.comp_apply, one_div]
      ring
    apply tendsto_atTop.2
    intro k
    filter_upwards [hEq,(tendsto_atTop.1 hB) (k+C₀+1),
      hF.eventually (Ioi_mem_nhds (show -C₀-1 < -C₀ by linarith))] with Δ he hb hf
    rw [he]
    linarith only [hb,show -C₀-1 < F Δ from hf]

end InfoTheory.PaperProofs.CascadeRateDistortion
