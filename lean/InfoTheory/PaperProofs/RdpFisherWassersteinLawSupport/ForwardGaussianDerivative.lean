import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianKernel

/-!
# Differentiating the forward Gaussian density

The spatial Gaussian derivative has a global bound at each positive
variance. This allows differentiation against an arbitrary source
probability law without a differentiability assumption on its density.
-/

open MeasureTheory InformationTheory Filter
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- Vary one coordinate along its unit line. -/
def heatCoordinateShift (z : Fin d → ℝ) (i : Fin d) (a : ℝ) :=
  fun j => z j + a * if i = j then 1 else 0

@[simp] theorem heatCoordinateShift_zero (z : Fin d → ℝ) (i : Fin d) :
    heatCoordinateShift z i 0 = z := by
  ext j
  simp [heatCoordinateShift]

private theorem squaredHeatCoordinateShift_deriv (z : Fin d → ℝ) (i : Fin d) (a : ℝ) :
    HasDerivAt (fun b => squaredError (heatCoordinateShift z i b) 0)
      (2 * (z i + a)) a := by
  classical
  unfold squaredError
  simp only [Pi.zero_apply, sub_zero]
  have h (j : Fin d) : HasDerivAt (fun b : ℝ => (heatCoordinateShift z i b j) ^ 2)
      (if i = j then 2 * (z i + a) else 0) a := by
    by_cases hj : i = j
    · subst j
      simpa [heatCoordinateShift, Pi.pow_apply] using ((hasDerivAt_id a).const_add (z i)).fun_pow 2
    · simpa only [heatCoordinateShift, if_neg hj, mul_zero, add_zero] using
        (hasDerivAt_const a ((z j) ^ 2))
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) (fun j _ => h j)
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using hsum

/-- The exact coordinatewise derivative of the heat kernel. -/
theorem heatKernel_deriv_coordinate {t : ℝ} (ht : 0 < t)
    (z : Fin d → ℝ) (i : Fin d) (a : ℝ) :
    HasDerivAt (fun b => heatKernel t (heatCoordinateShift z i b))
      (-(z i + a) / t * heatKernel t (heatCoordinateShift z i a)) a := by
  let Q (b : ℝ) := squaredError (heatCoordinateShift z i b) 0
  let C := (1 / Real.sqrt (2 * Real.pi * t)) ^ d
  have hQ : HasDerivAt (fun b => -(Q b) / (2 * t)) (-(2 * (z i + a)) / (2 * t)) a :=
    ((squaredHeatCoordinateShift_deriv z i a).neg).div_const (2 * t)
  have h := hQ.exp.const_mul C
  have hF : (fun b => heatKernel t (heatCoordinateShift z i b)) =
      fun b => C * Real.exp (-(Q b) / (2 * t)) := funext fun b => heatKernel_eq_exp t _
  rw [hF, heatKernel_eq_exp]
  change HasDerivAt (fun b => C * Real.exp (-(Q b) / (2 * t)))
    (-(z i + a) / t * (C * Real.exp (-(Q a) / (2 * t)))) a
  convert h using 1
  field_simp

theorem heatKernel_deriv_bound {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) (i : Fin d) :
    |-(z i) / t * heatKernel t z| ≤ (1 / Real.sqrt (2 * Real.pi * t)) ^ d * (1 + 2 * t) / t := by
  let V := squaredError z 0 / (2 * t)
  have hV : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hs : (z i) ^ 2 ≤ squaredError z 0 := by
    unfold squaredError
    simp only [Pi.zero_apply, sub_zero]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have ha : |z i| ≤ 1 + (z i) ^ 2 := by
    nlinarith [sq_nonneg (|z i| - 1), sq_abs (z i)]
  have hb : Real.exp (-V) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV)
  have hc : V * Real.exp (-V) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one V).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hz : |z i| * Real.exp (-V) ≤ 1 + 2 * t := by
    have hv : squaredError z 0 = (2 * t) * V := by dsimp [V]; field_simp
    calc
      |z i| * Real.exp (-V) ≤ (1 + (z i) ^ 2) * Real.exp (-V) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      _ ≤ (1 + (2*t) * V) * Real.exp (-V) :=
        mul_le_mul_of_nonneg_right (add_le_add_right (hs.trans_eq hv) 1) (Real.exp_pos _).le
      _ = Real.exp (-V) + (2 * t) * (V * Real.exp (-V)) := by ring
      _ ≤ 1 + 2 * t := by
        have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*t by positivity)
        linarith
  have hKe : heatKernel t z = (1 / Real.sqrt (2 * Real.pi * t)) ^ d * Real.exp (-V) := by
    rw [heatKernel_eq_exp]
    simp only [V, neg_div]
  rw [abs_mul, abs_div, abs_neg, abs_of_pos ht, abs_of_pos (heatKernel_pos ht z), hKe]
  calc
    |z i| / t * ((1 / Real.sqrt (2 * Real.pi * t)) ^ d * Real.exp (-V))
      = ((1 / Real.sqrt (2 * Real.pi * t)) ^ d * (|z i| * Real.exp (-V))) / t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) ht.le

/-- The coordinate derivative of the actual convolution density. -/
theorem forwardGaussianDensity_deriv_coordinate (ξ : Measure (Fin d → ℝ)) [IsFiniteMeasure ξ]
    {t : ℝ} (ht : 0 < t) (y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun a => forwardGaussianDensity ξ t (heatCoordinateShift y i a))
      (∫ x, -(y i - x i) / t * heatKernel t (y - x) ∂ξ) 0 := by
  let f (a : ℝ) (x : Fin d → ℝ) := heatKernel t (heatCoordinateShift (y - x) i a)
  let f' (a : ℝ) (x : Fin d → ℝ) :=
    -((y i - x i) + a) / t * heatKernel t (heatCoordinateShift (y - x) i a)
  have hf (a : ℝ) : AEStronglyMeasurable (f a) ξ := by
    have hshift : Measurable (fun x : Fin d → ℝ => heatCoordinateShift (y - x) i a) := by
      apply measurable_pi_iff.mpr
      intro j
      exact ((measurable_const.sub (measurable_pi_apply j)).add_const _)
    exact ((heatKernel_continuous t).measurable.comp hshift).aestronglyMeasurable
  have hf' : AEStronglyMeasurable (f' 0) ξ := by
    apply AEStronglyMeasurable.mul _ (hf 0)
    have hh : Measurable (fun x : Fin d → ℝ => -((y i - x i) + 0) / t) := by fun_prop
    exact hh.aestronglyMeasurable
  have hI : Integrable (f 0) ξ := by
    simpa only [f, heatCoordinateShift_zero] using integrable_heatKernel_sub ξ ht y
  let C := (1 / Real.sqrt (2 * Real.pi * t)) ^ d * (1 + 2 * t) / t
  have hb (a : ℝ) (x : Fin d → ℝ) : ‖f' a x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    have hh := heatKernel_deriv_bound ht (heatCoordinateShift (y - x) i a) i
    simpa only [f', C, heatCoordinateShift, if_true, mul_one, Pi.sub_apply] using hh
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ξ) (s := Set.univ) (x₀ := 0) (F := f) (F' := f') (bound := fun _ => C)
    univ_mem (Eventually.of_forall hf) hI hf'
    (ae_of_all _ fun x a _ => hb a x) (integrable_const C)
    (ae_of_all _ fun x a _ => heatKernel_deriv_coordinate ht (y - x) i a)).2
  have he (a : ℝ) (x : Fin d → ℝ) :
      heatCoordinateShift (y - x) i a = heatCoordinateShift y i a - x := by
    ext j
    simp only [heatCoordinateShift, Pi.sub_apply]
    ring
  simpa only [f, f', he, forwardGaussianDensity, Pi.sub_apply, add_zero, heatCoordinateShift_zero] using hd

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
