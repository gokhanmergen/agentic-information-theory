import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyPower

/-!
# Conditional observation entropy at the first-hop rate

The ordinary Euclidean EPI is applied to the positive encoder cells.
A scalar convexity inequality then averages the logarithm of the entropy
power after adding the fixed Gaussian variance.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem convex_gaussian_log_entropy_power {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ univ (fun x : ℝ => Real.log (Real.exp x + c)) := by
  let f := fun x : ℝ => Real.log (Real.exp x + c)
  have hD (x : ℝ) : HasDerivAt f (Real.exp x / (Real.exp x + c)) x :=
    ((Real.hasDerivAt_exp x).add_const c).log (add_pos (Real.exp_pos x) hc).ne'
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt).continuousOn
    (fun x _ => (hD x).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [(hD x).deriv,(hD y).deriv,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Real.exp_le_exp.mpr hxy
  nlinarith only [mul_le_mul_of_nonneg_right h hc.le]

set_option maxHeartbeats 1400000 in
/-- The averaged conditional observation entropy has both logarithmic lower
bounds, with the sharpened term at the exact bit charge of the first link. -/
theorem cascade_gaussian_observation_entropy_rate (hEPI : CascadeGaussianVectorEPI)
    {n : ℕ} (hn : 0 < n) {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (f : Block n → M) (hf : Measurable f)
    {v R : ℝ} (hv : 0 < v)
    (hR : (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R)) :
    let A := fun m => f ⁻¹' {m}
    let hY := ∑ m, (gaussianBlock n 1 (A m)).toReal * -(∫ y, Real.log
      (gaussianCellObservationDensity (A m) v y / (gaussianBlock n 1 (A m)).toReal)
      ∂(gaussianCellObservationLaw n (A m) v))
    (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * v) ≤ hY ∧
      (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * (v + Real.exp (-(2*R*Real.log 2)))) ≤ hY := by
  intro A hY
  let C := 2 * Real.pi * Real.exp 1
  let w := fun m => (gaussianBlock n 1 (A m)).toReal
  let p := fun m => cascadeGaussianPriorCellDensity (A m)
  let q := fun m y => gaussianCellObservationDensity (A m) v y / w m
  let hx := fun m => -(∫ x, Real.log (p m x) ∂(cascadeGaussianPriorCell (A m)))
  let hy := fun m => -(∫ y, Real.log (q m y) ∂(gaussianCellObservationLaw n (A m) v))
  let X := ∑ m, w m * hx m
  let Y := ∑ m, w m * hy m
  let H := ∑ m, -(w m * Real.log (w m))
  have hC : 0 < C := by dsimp [C]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ m, w m = 1 := cascade_gaussian_encoder_mass_sum f hf
  have hw₀ (m : M) : 0 ≤ w m := ENNReal.toReal_nonneg
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hEntropy := cascade_gaussian_prior_encoder_entropy f hf
  have hX : X = (n : ℝ)/2 * Real.log C - H := hEntropy.2
  have hH : H ≤ Real.log (Fintype.card M) := hEntropy.1.2
  have hCharge := cascade_gaussian_message_charge hR
  have hXL : Real.log C - 2*R*Real.log 2 ≤ 2*X/(n : ℝ) := by
    rw [le_div_iff₀ hn',hX]
    linarith only [hH,hCharge]
  let ψ := fun x : ℝ => Real.log (Real.exp x + C*v)
  have hConv : ConvexOn ℝ univ ψ := convex_gaussian_log_entropy_power (mul_pos hC hv)
  have hM := hConv.map_sum_le (t := Finset.univ) (w := w)
    (p := fun m => 2*hx m/(n : ℝ)) (fun m _ => hw₀ m) hw (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at hM
  have hMeanX : (∑ m, w m*(2*hx m/(n : ℝ))) = 2*X/(n : ℝ) := by
    dsimp [X]
    simp_rw [← mul_div_assoc, mul_left_comm (w _) (2 : ℝ), ← Finset.sum_div, ← Finset.mul_sum]
  rw [hMeanX] at hM
  have hsum : (∑ m, w m*ψ (2*hx m/(n : ℝ))) ≤ (∑ m, w m*(2*hy m/(n : ℝ))) := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : volume (A m) = 0
    · have hAC : gaussianBlock n 1 ≪ (volume : Measure (Block n)) := by
        rw [gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)]
        exact withDensity_absolutelyContinuous _ _
      simp [w,hAC hm]
    · have hcell := cascade_gaussian_cell_entropy_power hEPI hn (hA m) hm hv
      change (n : ℝ)/2 * ψ (2*hx m/(n : ℝ)) ≤ hy m at hcell
      apply mul_le_mul_of_nonneg_left _ (hw₀ m)
      rw [le_div_iff₀ hn']
      linarith only [hcell]
  have hMeanY : (∑ m, w m*(2*hy m/(n : ℝ))) = 2*Y/(n : ℝ) := by
    dsimp [Y]
    simp_rw [← mul_div_assoc, mul_left_comm (w _) (2 : ℝ), ← Finset.sum_div, ← Finset.mul_sum]
  have hY' : ψ (2*X/(n : ℝ)) ≤ 2*Y/(n : ℝ) := (hM.trans hsum).trans_eq hMeanY
  have hψ : Monotone ψ := fun _ _ h => Real.log_le_log (by positivity)
    (add_le_add (Real.exp_le_exp.mpr h) le_rfl)
  have hY'' := (hψ hXL).trans hY'
  have he : Real.exp (Real.log C - 2*R*Real.log 2) + C*v =
      C*(v + Real.exp (-(2*R*Real.log 2))) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hC]
    ring
  change Real.log (Real.exp (Real.log C - 2*R*Real.log 2) + C*v) ≤ _ at hY''
  rw [he] at hY''
  have hs : (n : ℝ)/2 * Real.log (C*(v+Real.exp (-(2*R*Real.log 2)))) ≤ Y := by
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ) by norm_num)).1
    rw [le_div_iff₀ hn'] at hY''
    linarith only [hY'']
  refine ⟨?_ , hs⟩
  apply le_trans _ hs
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hC hv) ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hC.le

end InfoTheory.PaperProofs.CascadeRateDistortion
