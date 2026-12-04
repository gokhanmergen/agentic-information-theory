import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedRaisedCosineState

/-! Scalar comparisons for the two exact long-time ratios. The first
handles a noiseless direction and the second a strictly positive
projected dephasing rate. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- Both a lower bound achieved on the nullspace and the matching
asymptotic gauge upper bound imply unit ratio. -/
theorem dephasingNull_ratio_tendsto (F V : ℝ → ℝ) (lam κ : ℝ) (hlam : 0 < lam) (hκ : 0 ≤ κ)
    (h : ∀ t > 0,
      (2*t*lam)^2 ≤ F t ∧ (2*t*lam)^2 ≤ V t ∧ F t ≤ (Real.sqrt t*κ+2*t*lam)^2 ∧
      V t ≤ (Real.sqrt t*κ+2*t*lam)^2) :
    Tendsto (fun t => F t/V t) atTop (𝓝 1) := by
  let g (t : ℝ) := (1+κ/(2*lam)*(Real.sqrt t)⁻¹)^2
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hg : Tendsto g atTop (𝓝 1) := by
    simpa only [g,Function.comp_def,mul_zero,add_zero,one_pow] using
      (h1.add ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (κ/(2*lam)))).pow 2
  have hh : Tendsto (fun t => (g t)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hg.inv₀ (by norm_num)
  have hratio (t : ℝ) (ht : 0 < t) : (Real.sqrt t*κ+2*t*lam)^2 = (2*t*lam)^2*g t := by
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have he : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
    dsimp only [g]
    rw [← mul_pow]
    apply congrArg (fun x : ℝ => x^2)
    field_simp [hs,hlam.ne']
    nlinarith [congrArg (fun x : ℝ => x*κ) he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hg
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨hF,hV,_,hVu⟩ := h t ht
    have hp : 0 < V t := lt_of_lt_of_le (by positivity) hV
    have hgt : 0 < g t := by dsimp [g]; positivity
    apply (le_div_iff₀ hp).2
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hgt).2
    rw [hratio t ht] at hVu
    exact hVu.trans (mul_le_mul_of_nonneg_right hF hgt.le)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨_,hV,hFu,_⟩ := h t ht
    have hp : 0 < V t := lt_of_lt_of_le (by positivity) hV
    have hgt : 0 ≤ g t := by dsimp [g]; positivity
    apply (div_le_iff₀ hp).2
    rw [hratio t ht,mul_comm ((2*t*lam)^2)] at hFu
    exact hFu.trans (mul_le_mul_of_nonneg_left hV hgt)

private theorem squeezed_angle_cos_noiseless_limit :
    Tendsto (fun L : ℕ => Real.cos (raisedCosineAngle L)^2) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.pi/2)
  have H : Tendsto (fun L : ℕ => raisedCosineAngle L) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,raisedCosineAngle,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,
      mul_left_comm,zero_mul] using h
  simpa only [Function.comp_def,Real.cos_zero,one_pow] using
    (Real.continuous_cos.continuousAt.tendsto.comp H).pow 2

/-- A positive projected dephasing rate has unit long-time ratio when
all raised-cosine widths are available. -/
theorem dephasingRange_ratio_tendsto (F V : ℝ → ℝ) (a Γ : ℝ) (ha : 0 < a) (hΓ : 0 < Γ)
    (h : ∀ t > 0,
      a*t*(4*Γ*t/(1+4*Γ*t)) ≤ V t ∧ V t ≤ a*t ∧ F t ≤ a*t ∧
      ∀ L : ℕ, 2 ≤ L → a*t*(4*Γ*t*Real.cos (raisedCosineAngle L)^2 /
        (4*raisedCosineVariance L+4*Γ*t)) ≤ F t) :
    Tendsto (fun t => F t/V t) atTop (𝓝 1) := by
  let x (t : ℝ) := 4*Γ*t
  have htinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hx : Tendsto (fun t : ℝ => (x t)⁻¹) atTop (𝓝 0) := by
    simpa only [x,mul_inv_rev,mul_comm,mul_zero,zero_mul] using htinv.const_mul ((4*Γ)⁻¹)
  have hu : Tendsto (fun t => 1+(x t)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hx
  apply tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨L,hL,hl⟩ := ((eventually_ge_atTop (2:ℕ)).and
      ((tendsto_order.1 squeezed_angle_cos_noiseless_limit).1 b hb)).exists
    let q := Real.cos (raisedCosineAngle L)^2
    let Δ := raisedCosineVariance L
    have hΔ : 0 < Δ := raisedCosineVariance_pos L hL
    have hE : Tendsto (fun t => 1+4*Δ*(x t)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add (hx.const_mul (4*Δ))
    have hlow : Tendsto (fun t => q/(1+4*Δ*(x t)⁻¹)) atTop (𝓝 q) := by
      have hd := (tendsto_const_nhds (x := q)).div hE one_ne_zero
      rw [div_one] at hd
      exact hd
    filter_upwards [eventually_gt_atTop (0:ℝ), (tendsto_order.1 hlow).1 b hl] with t ht hlt
    have hX : 0 < x t := by dsimp [x]; positivity
    obtain ⟨hV,hVu,_,hF⟩ := h t ht
    have hv : 0 < V t := lt_of_lt_of_le (by positivity) hV
    have hQ : 0 ≤ q/(1+4*Δ*(x t)⁻¹) := by dsimp [q]; positivity
    refine hlt.trans_le ((le_div_iff₀ hv).2 ?_)
    refine (mul_le_mul_of_nonneg_left hVu hQ).trans ?_
    have he : q/(1+4*Δ*(x t)⁻¹)*(a*t) = a*t*(x t*q/(4*Δ+x t)) := by
      field_simp [hX.ne']
      ring
    rw [he]
    exact hF L hL
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.1 hu).2 b hb] with t ht hlt
    have hX : 0 < x t := by dsimp [x]; positivity
    obtain ⟨hV,_,hFu,_⟩ := h t ht
    have hv : 0 < V t := lt_of_lt_of_le (by positivity) hV
    refine ((div_le_iff₀ hv).2 ?_).trans_lt hlt
    refine hFu.trans ?_
    calc
      _ = (1+(x t)⁻¹)*(a*t*(x t/(1+x t))) := by
        field_simp [hX.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
