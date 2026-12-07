import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar inequalities for the fixed-reduction mutual-information bound

The normalized KL generator obeys a multiplicative lower estimate when mixed with its
minimizer. The proof uses the single sign change of the second derivative.
-/

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open Set

/-- The normalized KL generator, with its continuous value at zero. -/
noncomputable def phi (x : ℝ) : ℝ := x * Real.log x - x + 1

theorem phi_zero : phi 0 = 1 := by simp [phi]

theorem phi_one : phi 1 = 0 := by simp [phi]

theorem continuous_phi : Continuous phi := by
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem hasDerivAt_phi {x : ℝ} (hx : x ≠ 0) : HasDerivAt phi (Real.log x) x := by
  have h := ((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id x)).add_const 1
  convert h using 1
  · funext y
    simp [phi]
  · ring

theorem phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [phi_zero]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h
  unfold phi
  linarith

theorem phi_one_sub_lt_sq {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    phi (1 - u) < u ^ 2 := by
  have h : Real.log (1 - u) < -u := by
    simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - u)
      (by linarith : 1 - u ≠ 1)
  have hm := mul_lt_mul_of_pos_left h (by linarith : 0 < 1 - u)
  unfold phi
  nlinarith

private noncomputable def mixingDifference (u c x : ℝ) : ℝ :=
  phi (1 + u * (x - 1)) - c * phi x

private noncomputable def mixingSlope (u c x : ℝ) : ℝ :=
  u * Real.log (1 + u * (x - 1)) - c * Real.log x

private theorem mix_pos {u x : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (hx : 0 ≤ x) :
    0 < 1 + u * (x - 1) := by
  have h := mul_nonneg hu hx
  linarith

private theorem continuous_mixingDifference (u c : ℝ) : Continuous (mixingDifference u c) := by
  unfold mixingDifference
  exact (continuous_phi.comp (by fun_prop)).sub (continuous_const.mul continuous_phi)

private theorem mixingDifference_deriv {u c x : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (hx : 0 < x) :
    HasDerivAt (mixingDifference u c) (mixingSlope u c x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + u * (y - 1)) u x := by
    simpa using (((hasDerivAt_id x).sub_const 1).const_mul u).const_add 1
  have h :=
    ((hasDerivAt_phi (mix_pos hu hu₁ hx.le).ne').comp x hlin).sub
      ((hasDerivAt_phi hx.ne').const_mul c)
  convert h using 1
  · rfl
  · unfold mixingSlope
    ring

private theorem mixingSlope_deriv {u c x : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (hx : 0 < x) :
    HasDerivAt (mixingSlope u c)
      (((u ^ 2 - c * u) * x - c * (1 - u)) / ((1 + u * (x - 1)) * x)) x := by
  have ha := mix_pos hu hu₁ hx.le
  have hlin : HasDerivAt (fun y : ℝ => 1 + u * (y - 1)) u x := by
    simpa using (((hasDerivAt_id x).sub_const 1).const_mul u).const_add 1
  have h := (((Real.hasDerivAt_log ha.ne').comp x hlin).const_mul u).sub
      ((Real.hasDerivAt_log hx.ne').const_mul c)
  convert h using 1
  · rfl
  · field_simp [ha.ne', hx.ne']
    ring

/-- Mixing a nonnegative likelihood ratio with 1 preserves at least the stated
fraction of its scalar KL contribution. -/
theorem phi_mixing_lower {u x : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hx : 0 ≤ x) :
    phi (1 + u * (x - 1)) ≥ phi (1 - u) * phi x := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp [phi_one]
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁
  · have h : (1 : ℝ) + 1 * (x - 1) = x := by ring
    rw [h]
    norm_num [phi_zero]
  let c := phi (1 - u)
  let d := u ^ 2 - c * u
  let p := c * (1 - u) / d
  let f := mixingDifference u c
  let fp := mixingSlope u c
  have hc : 0 ≤ c := phi_nonneg (by linarith)
  have hcs : c < u ^ 2 := phi_one_sub_lt_sq hu hu₁
  have hcu : c < u := hcs.trans (by nlinarith [mul_pos hu (sub_pos.mpr hu₁)])
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_pos hu (sub_pos.mpr hcu)]
  have hp : 0 ≤ p := div_nonneg (by positivity) hd.le
  have hp₁ : p < 1 := by
    change c * (1 - u) / d < 1
    apply (div_lt_iff₀ hd).mpr
    dsimp [d]
    linarith
  have hpd : d * p = c * (1 - u) := by
    dsimp [p]
    field_simp [hd.ne']
  have hf0 : f 0 = 0 := by simp [f, mixingDifference, phi_zero, c, sub_eq_add_neg, add_comm]
  have hf1 : f 1 = 0 := by simp [f, mixingDifference, phi_one]
  have hfp1 : fp 1 = 0 := by simp [fp, mixingSlope]
  let fpp (y : ℝ) := (d * y - c * (1 - u)) / ((1 + u * (y - 1)) * y)
  have hf' : ∀ y > 0, HasDerivAt f (fp y) y :=
    fun _ hy => mixingDifference_deriv hu.le hu₁ hy
  have hfp' : ∀ y > 0, HasDerivAt fp (fpp y) y :=
    fun _ hy => mixingSlope_deriv hu.le hu₁ hy
  have hfc : Continuous f := continuous_mixingDifference u c
  have hcv : ConvexOn ℝ (Ici p) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fp) (f'' := fpp) (convex_Ici p) hfc.continuousOn ?_ ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (hf' y (hp.trans_lt hy)).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hfp' y (hp.trans_lt hy)).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hpy : p < y := hy
      refine div_nonneg ?_ (mul_nonneg (mix_pos hu.le hu₁ (hp.trans hpy.le)).le
        (hp.trans hpy.le))
      rw [← hpd]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hpy.le hd.le)
  have hmin : IsMinOn f (Ici p) 1 :=
    hcv.isMinOn_of_rightDeriv_eq_zero (by simpa [interior_Ici] using hp₁)
      (by
        rw [← hfp1]
        exact (hf' 1 one_pos).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  have hpval : 0 ≤ f p := by
    have h : f 1 ≤ f p := hmin (by simp)
    simpa only [hf1] using h
  apply sub_nonneg.mp
  change 0 ≤ f x
  by_cases hpx : p ≤ x
  · have h : f 1 ≤ f x := hmin hpx
    simpa only [hf1] using h
  have hxp : x < p := lt_of_not_ge hpx
  have hpc : 0 < p := hx.trans_lt hxp
  have hcc : ConcaveOn ℝ (Icc 0 p) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := fp) (f'' := fpp) (convex_Icc 0 p) hfc.continuousOn ?_ ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hf' y hy.1).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hfp' y hy.1).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (mix_pos hu.le hu₁ hy.1.le).le hy.1.le)
      rw [← hpd]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hy.2.le hd.le)
  have hr : 0 ≤ x / p := div_nonneg hx hp
  have hr₁ : x / p ≤ 1 := (div_le_iff₀ hpc).mpr (by simpa using hxp.le)
  have hb := hcc.2 (show (0 : ℝ) ∈ Icc 0 p from ⟨le_rfl, hp⟩)
    (show p ∈ Icc 0 p from ⟨hp, le_rfl⟩)
    (sub_nonneg.mpr hr₁) hr (show 1 - x / p + x / p = 1 by ring)
  have he : (1 - x / p) • (0 : ℝ) + (x / p) • p = x := by
    rw [smul_zero, zero_add, smul_eq_mul]
    exact div_mul_cancel₀ x hpc.ne'
  rw [he, hf0, smul_zero, zero_add, smul_eq_mul] at hb
  exact (mul_nonneg hr hpval).trans hb

/-- The leading loss coefficient for reducing the number of cells by `r`. -/
noncomputable def cConst (r : ℕ) : ℝ :=
  (r : ℝ) * (r + 1 : ℕ) * Real.log (1 + 1 / (r : ℝ))

theorem lt_cConst {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) < cConst r := by
  have h : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have harg : (0 : ℝ) < 1 + 1 / r := by positivity
  have harg₁ : (1 + 1 / (r : ℝ))⁻¹ ≠ 1 := by
    have harg' : (1 : ℝ) < 1 + 1 / r := by linarith [one_div_pos.mpr h]
    exact (inv_lt_one_of_one_lt₀ harg').ne
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr harg) harg₁
  rw [Real.log_inv] at hl
  have heq : 1 - (1 + 1 / (r : ℝ))⁻¹ = 1 / ((r : ℝ) + 1) := by
    field_simp
    ring
  have hm := mul_lt_mul_of_pos_left (show 1 / ((r : ℝ) + 1) <
      Real.log (1 + 1 / (r : ℝ)) by rw [← heq]; linarith) (by positivity : 0 < (r : ℝ) * (r + 1))
  have hlhs : (r : ℝ) * ((r : ℝ) + 1) * (1 / ((r : ℝ) + 1)) = r := by field_simp
  rw [hlhs] at hm
  simpa [cConst, Nat.cast_add] using hm

theorem cConst_lt_add_one {r : ℕ} (hr : 1 ≤ r) : cConst r < (r : ℝ) + 1 := by
  have h : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / r)
    (by linarith [one_div_pos.mpr h] : (1 : ℝ) + 1 / r ≠ 1)
  have hml := mul_lt_mul_of_pos_left (show Real.log (1 + 1 / (r : ℝ)) < 1 / r by linarith)
    (by positivity : 0 < (r : ℝ) * ((r : ℝ) + 1))
  have hrhs : (r : ℝ) * ((r : ℝ) + 1) * (1 / (r : ℝ)) = (r : ℝ) + 1 := by field_simp
  rw [hrhs] at hml
  simpa [cConst, Nat.cast_add] using hml

end InfoTheory.PaperProofs.EssentialMIFixedReduction
