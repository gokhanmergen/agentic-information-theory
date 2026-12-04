import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds

/-!
# Updating an isotropic Gaussian with an independent Gaussian observation

The prior need not have variance one. The same unit-Jacobian shears
identify the residual and the observation as independent Gaussian blocks
with the exact updated variances.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Completion of squares for an arbitrary positive Gaussian prior variance. -/
theorem cascade_gaussian_joint_density_factor_general {n : ℕ} {s v : ℝ}
    (hs : 0 < s) (hv : 0 < v) (x y : Block n) :
    gaussianBlockDensity s x * gaussianBlockDensity v (y-x) =
      gaussianBlockDensity (s+v) y *
        gaussianBlockDensity (s*v/(s+v)) (x-(s/(s+v)) • y) := by
  have hsum : 0 < s+v := by positivity
  have hvar : 0 < s*v/(s+v) := by positivity
  have hp {w : ℝ} (hw : 0 < w) (z : Block n) : 0 < gaussianBlockDensity w z := by
    unfold gaussianBlockDensity
    positivity
  apply Real.log_injOn_pos (mul_pos (hp hs x) (hp hv _)) (mul_pos (hp hsum _) (hp hvar _))
  change Real.log (gaussianBlockDensity s x * gaussianBlockDensity v (y-x)) =
    Real.log (gaussianBlockDensity (s+v) y *
      gaussianBlockDensity (s*v/(s+v)) (x-(s/(s+v)) • y))
  rw [Real.log_mul (hp hs _).ne' (hp hv _).ne', Real.log_mul (hp hsum _).ne' (hp hvar _).ne',
    cascade_gaussian_density_log hs, cascade_gaussian_density_log hv,
    cascade_gaussian_density_log hsum, cascade_gaussian_density_log hvar]
  have hlog : Real.log (2*Real.pi*s) + Real.log (2*Real.pi*v) =
      Real.log (2*Real.pi*(s+v)) + Real.log (2*Real.pi*(s*v/(s+v))) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hsum.ne']
  have hnorm : ‖x‖^2/(2*s) + ‖y-x‖^2/(2*v) =
      ‖y‖^2/(2*(s+v)) + ‖x-(s/(s+v)) • y‖^2/(2*(s*v/(s+v))) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm x y, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hs.ne',hv.ne',hsum.ne']
    ring
  linarith only [hnorm, congrArg (fun r : ℝ => (n : ℝ)/2 * r) hlog]

set_option maxHeartbeats 800000 in
/-- A Gaussian observation leaves an independent Gaussian residual at the
updated variance, under the actual product of source and noise. -/
theorem cascade_gaussian_general_residual_law (n : ℕ) {s v : ℝ}
    (hs : 0 < s) (hv : 0 < v) :
    ((gaussianBlock n s).prod (gaussianBlock n v)).map
      (fun z => (z.1-(s/(s+v)) • (z.1+z.2), z.1+z.2)) =
        (gaussianBlock n (s*v/(s+v))).prod (gaussianBlock n (s+v)) := by
  let E := Block n
  let a := s/(s+v)
  let f : E → E := fun y => a • y
  have hf : Measurable f := by
    change Measurable (a • (id : E → E))
    exact measurable_id.const_smul a
  have hg : Measurable (fun z : E × E => f z.2) := hf.comp measurable_snd
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun z => (z.1 - f (z.1+z.2), z.1+z.2)
      invFun := fun z => (z.1 + f z.2,z.2-(z.1+f z.2))
      left_inv := fun z => by simp [add_assoc]
      right_inv := fun z => by simp [add_sub_cancel_left]
      measurable_toFun := (measurable_fst.sub (hf.comp (measurable_fst.add measurable_snd))).prodMk
        (measurable_fst.add measurable_snd)
      measurable_invFun := (measurable_fst.add hg).prodMk (measurable_snd.sub (measurable_fst.add hg)) }
  have he : MeasurePreserving e ((volume : Measure E).prod volume) (volume.prod volume) := by
    exact (InfoTheory.Bridge.measurePreserving_shear_fst volume volume f hf).comp
      (measurePreserving_prod_add volume volume)
  have hsum : 0 < s+v := by positivity
  have hvar : 0 < s*v/(s+v) := by positivity
  have hp (w : ℝ) : Measurable (fun z : E => ENNReal.ofReal (gaussianBlockDensity w z)) :=
    (continuous_gaussianBlockDensity w).measurable.ennreal_ofReal
  change ((gaussianBlock n s).prod (gaussianBlock n v)).map e = _
  let p : E × E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (gaussianBlockDensity s z.1) * ENNReal.ofReal (gaussianBlockDensity v z.2)
  have hPdf : Measurable p := ((hp s).comp measurable_fst).mul ((hp v).comp measurable_snd)
  have hInput : (gaussianBlock n s).prod (gaussianBlock n v) = (volume.prod volume).withDensity p := by
    rw [gaussianBlock_eq_density n hs, gaussianBlock_eq_density n hv, prod_withDensity (hp s) (hp v)]
  have hPush := InfoTheory.Bridge.map_withDensity_of_measurePreserving e he hPdf
  change ((gaussianBlock n s).prod (gaussianBlock n v)).map e = _
  rw [hInput,hPush]
  let q : E × E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (gaussianBlockDensity (s*v/(s+v)) z.1) *
      ENNReal.ofReal (gaussianBlockDensity (s+v) z.2)
  have hOutput : (gaussianBlock n (s*v/(s+v))).prod (gaussianBlock n (s+v)) =
      (volume.prod volume).withDensity q := by
    rw [gaussianBlock_eq_density n hvar, gaussianBlock_eq_density n hsum, prod_withDensity (hp _) (hp _)]
  rw [hOutput]
  have hEq : p ∘ e.symm = q := by
    funext z
    let x : E := z.1+a • z.2
    have hV : 0 ≤ gaussianBlockDensity s x := by unfold gaussianBlockDensity; positivity
    have hW : 0 ≤ gaussianBlockDensity (s+v) z.2 := by unfold gaussianBlockDensity; positivity
    change ENNReal.ofReal (gaussianBlockDensity s x) *
      ENNReal.ofReal (gaussianBlockDensity v (z.2-x)) =
        ENNReal.ofReal (gaussianBlockDensity (s*v/(s+v)) z.1) *
          ENNReal.ofReal (gaussianBlockDensity (s+v) z.2)
    have hRes : x-(s/(s+v)) • z.2 = z.1 := add_sub_cancel_right _ _
    rw [← ENNReal.ofReal_mul hV, cascade_gaussian_joint_density_factor_general hs hv,
      hRes, ENNReal.ofReal_mul hW, mul_comm]
  exact congrArg ((volume : Measure E).prod volume).withDensity hEq

end InfoTheory.PaperProofs.CascadeRateDistortion
