import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridClosedBounds

/-!
# Asymptotics of the closed Gaussian grid bounds

Comparing each root mean square to half the spacing gives the exact
coefficient of the limiting distortion slack.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The radius of the paper's grid with (M=lceilDelta^{-2}
ceil). -/
noncomputable def cascadeGaussianMainGridSize (Δ : ℝ) : ℕ := ⌈(Δ⁻¹)^2⌉₊

noncomputable def cascadeGaussianMainGridRadius (Δ : ℝ) : ℝ :=
  (cascadeGaussianMainGridSize Δ : ℝ)*Δ

theorem cascade_gaussian_main_grid_radius {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < cascadeGaussianMainGridSize Δ ∧ Δ⁻¹ ≤ cascadeGaussianMainGridRadius Δ := by
  have hC : (Δ⁻¹)^2 ≤ (cascadeGaussianMainGridSize Δ : ℝ) := Nat.le_ceil _
  have hC' : 0 < (cascadeGaussianMainGridSize Δ : ℝ) :=
    (pow_pos (inv_pos.mpr hΔ) _).trans_le hC
  refine ⟨by exact_mod_cast hC',?_⟩
  have ht := mul_le_mul_of_nonneg_right hC hΔ.le
  have he : (Δ⁻¹)^2*Δ = Δ⁻¹ := by field_simp
  rw [he] at ht
  exact ht

/-- Along grids whose positive radius is at least a constant times the
reciprocal spacing, the normalized Gaussian second-moment tail tends
to zero. -/
theorem cascade_gaussian_grid_tail_scaled (v : ℝ≥0) {c : ℝ} (hc : 0 < c)
    (L : ℝ → ℝ) (hL : ∀ᶠ Δ : ℝ in 𝓝[>] (0 : ℝ), c/Δ ≤ L Δ) :
    Tendsto (fun Δ => cascadeGaussianTailMoment v (L Δ)/Δ^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C := ∫ x : ℝ, x^6 ∂(gaussianReal 0 v)
  have hC : 0 ≤ C := integral_nonneg (fun x => by positivity)
  have hTop : Tendsto (fun x : ℝ => (C/c^4)*x^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => (C/c^4)*x^2) := by fun_prop
    simpa using ((h.continuousAt (x := 0)).tendsto).mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  refine squeeze_zero' ?_ ?_ hTop
  · filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),hL] with Δ hΔ hrad
    have hΔ' : 0 < Δ := hΔ
    have hpos := (div_pos hc hΔ').trans_le hrad
    exact div_nonneg (cascade_gaussian_tail_moment_le v hpos 2).1 (sq_nonneg _)
  · filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0),hL] with Δ hΔ hrad
    have hΔ' : 0 < Δ := hΔ
    have hcΔ := div_pos hc hΔ'
    have hpos := hcΔ.trans_le hrad
    have hTail : cascadeGaussianTailMoment v (L Δ) ≤ C/(L Δ)^4 :=
      (cascade_gaussian_tail_moment_le v hpos 2).2
    have hn : C/(L Δ)^4 ≤ C/(c/Δ)^4 :=
      div_le_div_of_nonneg_left hC (pow_pos hcΔ _) (pow_le_pow_left₀ hcΔ.le hrad 4)
    have h := div_le_div_of_nonneg_right (hTail.trans hn) (sq_nonneg Δ)
    refine h.trans_eq ?_
    field_simp

/-- The normalized square-root error upper bound tends to one half. -/
theorem cascade_gaussian_grid_root_error_scaled (v : ℝ≥0) {c : ℝ} (hc : 0 < c)
    {α : ℝ} (hα : 0 ≤ α) (L : ℝ → ℝ)
    (hL : ∀ᶠ Δ : ℝ in 𝓝[>] (0 : ℝ), c/Δ ≤ L Δ) :
    Tendsto (fun Δ => Real.sqrt (Δ^2/4+α*cascadeGaussianTailMoment v (L Δ))/Δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (1/2 : ℝ)) := by
  have hTail := cascade_gaussian_grid_tail_scaled v hc L hL
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ((hTail.const_mul α).const_add (1/4 : ℝ))
  have hlim : Real.sqrt ((1/4 : ℝ)+α*0) = 1/2 := by
    norm_num
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with Δ hΔ
  have hp : 0 < Δ := hΔ
  have he : (1/4 : ℝ)+α*(cascadeGaussianTailMoment v (L Δ)/Δ^2) =
      (Δ^2/4+α*cascadeGaussianTailMoment v (L Δ))/Δ^2 := by field_simp
  change Real.sqrt ((1/4 : ℝ)+α*(cascadeGaussianTailMoment v (L Δ)/Δ^2)) = _
  rw [he,Real.sqrt_div (by
    apply add_nonneg (by positivity)
    exact mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _)),Real.sqrt_sq hp.le]

/-- Both the absolute RMS upper bounds and their leading coefficients
for the exact manuscript clipping schedule. -/
theorem cascade_gaussian_main_grid_errors :
    let l := 𝓝[>] (0 : ℝ)
    let E := fun Δ => cascadeGridErrorUpper Δ (cascadeGaussianMainGridRadius Δ)
    Tendsto (fun Δ => (E Δ).1/Δ) l (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun Δ => (E Δ).2.1/Δ) l (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun Δ => (E Δ).2.2/Δ) l (𝓝 (1/2 : ℝ)) := by
  intro l E
  have hL : ∀ᶠ Δ : ℝ in l, 1/Δ ≤ cascadeGaussianMainGridRadius Δ := by
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with Δ hΔ
    simpa only [one_div] using (cascade_gaussian_main_grid_radius hΔ).2
  have hL₂ : ∀ᶠ Δ : ℝ in l, (1/2 : ℝ)/Δ ≤ cascadeGaussianMainGridRadius Δ/2 := by
    filter_upwards [hL] with Δ h
    convert div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  have h₁ := cascade_gaussian_grid_root_error_scaled 1 one_pos
    (show 0 ≤ (1 : ℝ) by norm_num) cascadeGaussianMainGridRadius hL
  have h₂ := cascade_gaussian_grid_root_error_scaled 2 one_pos
    (show 0 ≤ (1 : ℝ) by norm_num) cascadeGaussianMainGridRadius hL
  have h₃ := cascade_gaussian_grid_root_error_scaled (1/2 : ℝ≥0)
    (show 0 < (1/2 : ℝ) by norm_num) (show 0 ≤ (1/4 : ℝ) by norm_num)
    (fun Δ => cascadeGaussianMainGridRadius Δ/2) hL₂
  exact ⟨by simpa only [E,l,cascadeGridErrorUpper,one_mul] using h₁,
    by simpa only [E,l,cascadeGridErrorUpper,one_mul] using h₂,h₃⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
