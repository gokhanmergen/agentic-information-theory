import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialUpper
import Mathlib.MeasureTheory.Group.LIntegral

open scoped ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set Function

/-- The rate-`a` exponential density, as a nonnegative integrand. -/
noncomputable def exponentialDensity (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a * unitExponentialPdf (a * x))

@[fun_prop]
theorem exponentialDensity_measurable (a : ℝ) : Measurable (exponentialDensity a) := by
  unfold exponentialDensity
  exact (measurable_const.mul (unitExponentialPdf_measurable.comp (by fun_prop))).ennreal_ofReal

theorem exponentialDensity_lintegral (a : ℝ) (ha : 0 < a) :
    (∫⁻ x, exponentialDensity a x) = 1 := by
  have hi : Integrable (fun x => unitExponentialPdf x) volume := unitExponentialService.integrable
  have h1 : (∫ x : ℝ, unitExponentialPdf x) = 1 := unitExponentialService.integral_one
  have ha' : Integrable (fun x => a * unitExponentialPdf (a * x)) volume :=
    (hi.comp_mul_left' ha.ne').const_mul a
  have hn (x : ℝ) : 0 ≤ a * unitExponentialPdf (a * x) :=
    mul_nonneg ha.le (unitExponentialService.nonneg _)
  unfold exponentialDensity
  rw [← ofReal_integral_eq_lintegral_ofReal ha' (Filter.Eventually.of_forall hn),
    integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, h1, abs_of_pos (inv_pos.mpr ha),
    mul_one, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]

private theorem exponentialDensity_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    exponentialDensity a x = ENNReal.ofReal (a * Real.exp (-a * x)) := by
  rw [exponentialDensity, unitExponentialPdf, indicator_of_mem (show a * x ∈ Ioi 0 from mul_pos ha hx)]
  simp only [neg_mul]

private theorem exponentialDensity_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    exponentialDensity a x = 0 := by
  rw [exponentialDensity, unitExponentialPdf, indicator_of_notMem
    (show a * x ∉ Ioi 0 from not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hx)),
    mul_zero, ENNReal.ofReal_zero]

private theorem posPart_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private theorem diff_coords (d m : ℝ) :
    (m + max d 0) - (m + max (-d) 0) = d := by
  linarith [posPart_sub d]

/-- The minimum and the signed difference form unit-volume coordinates on
the entire real plane. This is Tonelli and two scalar translations. -/
private theorem lintegral_min_diff (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (uncurry F)) :
    (∫⁻ x, ∫⁻ t, F x t) = ∫⁻ d : ℝ, ∫⁻ m : ℝ, F (m + max d 0) (m + max (-d) 0) := by
  calc
    (∫⁻ x, ∫⁻ t, F x t) = ∫⁻ t, ∫⁻ d : ℝ, F (d + t) t := by
      rw [lintegral_lintegral_swap hF.aemeasurable]
      exact lintegral_congr fun t => (lintegral_add_right_eq_self (fun d => F d t) t).symm
    _ = ∫⁻ d : ℝ, ∫⁻ t, F (d + t) t := by
      have h : Measurable (uncurry fun t (d : ℝ) => F (d + t) t) :=
        hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2 + p.1, p.1))
      exact lintegral_lintegral_swap h.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro d
      rw [← lintegral_add_right_eq_self (fun t : ℝ => F (d + t) t) (max (-d) 0)]
      apply lintegral_congr
      intro m
      have h : d + (m + max (-d) 0) = m + max d 0 := by
        linarith [posPart_sub d]
      simp only [h]

private noncomputable def differenceDensity (a b d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a * b * Real.exp (-a * max d 0 - b * max (-d) 0))

private theorem exponentialDensity_min_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (d m : ℝ) :
    exponentialDensity a (m + max d 0) * exponentialDensity b (m + max (-d) 0) =
      exponentialDensity 1 m * differenceDensity a b d := by
  by_cases hm : 0 < m
  · rw [exponentialDensity_of_pos ha (add_pos_of_pos_of_nonneg hm (le_max_right _ _)),
      exponentialDensity_of_pos hb (add_pos_of_pos_of_nonneg hm (le_max_right _ _)),
      exponentialDensity_of_pos zero_lt_one hm, differenceDensity,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _ = a * b * Real.exp (-a * (m + max d 0) + -b * (m + max (-d) 0)) := by
        rw [Real.exp_add]
        ring
      _ = a * b * Real.exp (-1 * m + (-a * max d 0 - b * max (-d) 0)) := by
        congr 2
        nlinarith [congrArg (fun c : ℝ => c * m) hsum]
      _ = _ := by rw [Real.exp_add]; ring
  · rw [exponentialDensity_of_nonpos zero_lt_one (le_of_not_gt hm), zero_mul]
    rcases le_total 0 d with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), add_zero, exponentialDensity_of_nonpos hb (le_of_not_gt hm),
        mul_zero]
    · rw [max_eq_right h, add_zero, exponentialDensity_of_nonpos ha (le_of_not_gt hm), zero_mul]

/-- For independent exponential input gap, lag and service with rates
`a`, `b`, and `1` and `a+b=1`, the next departure gap and lag have
independent exponential laws of rates `a` and `b`. The equality tests their
joint law against any nonnegative measurable function. -/
theorem exponentialDeparture_update {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (uncurry F)) :
    (∫⁻ x, ∫⁻ t, exponentialDensity a x * exponentialDensity b t *
      (∫⁻ s : ℝ, exponentialDensity 1 s * F (s + max (x - t) 0) (s + max (t - x) 0))) =
      ∫⁻ y, ∫⁻ u, exponentialDensity a y * exponentialDensity b u * F y u := by
  have hm : Measurable (uncurry fun x t =>
      exponentialDensity a x * exponentialDensity b t *
        (∫⁻ s : ℝ, exponentialDensity 1 s * F (s + max (x - t) 0) (s + max (t - x) 0))) := by
    apply (by fun_prop : Measurable fun p : ℝ × ℝ =>
      exponentialDensity a p.1 * exponentialDensity b p.2).mul
    have h : Measurable fun z : (ℝ × ℝ) × ℝ =>
        exponentialDensity 1 z.2 * F (z.2 + max (z.1.1 - z.1.2) 0) (z.2 + max (z.1.2 - z.1.1) 0) :=
      (by fun_prop : Measurable fun z : (ℝ × ℝ) × ℝ => exponentialDensity 1 z.2).mul
        (hF.comp (by fun_prop : Measurable fun z : (ℝ × ℝ) × ℝ =>
          (z.2 + max (z.1.1 - z.1.2) 0, z.2 + max (z.1.2 - z.1.1) 0)))
    exact h.lintegral_prod_right' (ν := volume)
  have hn : Measurable (uncurry fun y u => exponentialDensity a y * exponentialDensity b u * F y u) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => exponentialDensity a p.1 * exponentialDensity b p.2).mul hF
  rw [lintegral_min_diff _ hm, lintegral_min_diff _ hn]
  apply lintegral_congr
  intro d
  simp_rw [diff_coords d, show ∀ m : ℝ, (m + max (-d) 0) - (m + max d 0) = -d by
    intro m; linarith [diff_coords d m]]
  simp_rw [exponentialDensity_min_diff ha hb hsum]
  simp_rw [mul_assoc]
  rw [lintegral_mul_const _ (exponentialDensity_measurable 1), exponentialDensity_lintegral 1 zero_lt_one,
    one_mul]
  have hFactor (u : ℝ) : exponentialDensity 1 u *
      (differenceDensity a b d * F (u + max d 0) (u + max (-d) 0)) =
      differenceDensity a b d * (exponentialDensity 1 u * F (u + max d 0) (u + max (-d) 0)) := by ac_rfl
  simp_rw [hFactor]
  exact (lintegral_const_mul' (differenceDensity a b d)
    (fun m : ℝ => exponentialDensity 1 m * F (m + max d 0) (m + max (-d) 0))
    ENNReal.ofReal_ne_top).symm

/-- On the event that the gap exceeds the initial lag, their difference has
the original gap law. The event probability is the lag's rate `b`. -/
theorem exponentialDeparture_conditioned_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, ∫⁻ t, if t < x then exponentialDensity a x * exponentialDensity b t * G (x - t) else 0) =
      ENNReal.ofReal b * ∫⁻ d, exponentialDensity a d * G d := by
  have h : Measurable (uncurry fun x t =>
      if t < x then exponentialDensity a x * exponentialDensity b t * G (x - t) else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
      exponentialDensity a p.1 * exponentialDensity b p.2).mul
      (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 - p.2))
  rw [lintegral_min_diff _ h, ← lintegral_const_mul' (ENNReal.ofReal b)
    (fun d : ℝ => exponentialDensity a d * G d) ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro d
  have horder (m : ℝ) : m + max (-d) 0 < m + max d 0 ↔ 0 < d := by
    calc
      _ ↔ 0 < (m + max d 0) - (m + max (-d) 0) := sub_pos.symm
      _ ↔ _ := by rw [diff_coords]
  simp_rw [horder, diff_coords d]
  by_cases hd : 0 < d
  · have hD : differenceDensity a b d = ENNReal.ofReal b * exponentialDensity a d := by
      rw [differenceDensity, max_eq_left hd.le, max_eq_right (neg_nonpos.mpr hd.le), mul_zero,
        sub_zero, exponentialDensity_of_pos ha hd, ← ENNReal.ofReal_mul hb.le]
      congr 1
      ring
    simp_rw [ite_eq_left hd, exponentialDensity_min_diff ha hb hsum, hD, mul_assoc]
    rw [lintegral_mul_const _ (exponentialDensity_measurable 1),
      exponentialDensity_lintegral 1 zero_lt_one, one_mul]
  · simp [hd, exponentialDensity_of_nonpos ha (le_of_not_gt hd)]

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
