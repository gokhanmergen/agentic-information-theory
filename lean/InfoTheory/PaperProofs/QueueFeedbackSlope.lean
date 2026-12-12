import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Group.Integral

/-!
# Heavy-traffic slope of the feedback FIFO timing capacity

For a service density `f` on `(0, ∞)` with mean `1/μ` we write
`q(x) = μ e^{-μ x}` for the exponential density with the same mean,
`D(f‖q) = ∫ f log (f / q)` and, for a shift `w > 0`,
`D_w = ∫_{t>0} f(t) log (f(t) / f(t+w))`, the relative entropy between the
law of `S + w` and the law of `S`.

Main results.

* `averaged_shift_divergence_ge`: if every `D_w` is finite with
  `D_w ≤ K w`, then `w ↦ q(w) D_w` is integrable on `(0, ∞)` and
  `1 + D(f‖q) ≤ ∫ q(w) D_w dw`.
* `slope_ge`: under the same hypothesis, `μ (1 + D(f‖q)) ≤ K`.
* `expDivergence_pos`: `D(f‖q) > 0` unless `f = q` on `(0, ∞)`.
* `slope_gt`: hence `μ < K` for every non-exponential density.
* `shiftDivergence_expDensity`, `expDivergence_expDensity`: for `f = q`,
  `D_w = μ w` and `D(q‖q) = 0`, so the bound is attained.
-/

open MeasureTheory Set Real Filter Topology

namespace InfoTheory.PaperProofs.QueueFeedbackSlope

noncomputable section

/-- The exponential density `μ e^{-μ x}`. -/
def expDensity (μ x : ℝ) : ℝ := μ * Real.exp (-(μ * x))

/-- Survival function `t ↦ ∫_{y > t} f(y) dy`. -/
def survival (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in Ioi t, f y

/-- Relative entropy `D(f(· - w) ‖ f)` of the law of `S + w` with respect to the
law of `S`, written in the variable `t = y - w`. -/
def shiftDivergence (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ t in Ioi 0, f t * Real.log (f t / f (t + w))

/-- Relative entropy `D(f ‖ q_μ)` with respect to the exponential density of rate `μ`. -/
def expDivergence (f : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∫ t in Ioi 0, f t * Real.log (f t / expDensity μ t)

/-- A continuous, strictly positive probability density on `(0, ∞)` with mean `1/μ`
and finite differential entropy. -/
structure IsServiceDensity (f : ℝ → ℝ) (μ : ℝ) : Prop where
  mu_pos : 0 < μ
  zero_of_nonpos : ∀ x, x ≤ 0 → f x = 0
  pos : ∀ x, 0 < x → 0 < f x
  cont : ContinuousOn f (Ioi 0)
  integrable : Integrable f
  integral_one : ∫ x, f x = 1
  mean_integrable : Integrable (fun x => x * f x)
  mean_eq : ∫ x, x * f x = 1 / μ
  entropy_integrable : Integrable (fun x => f x * Real.log (f x))

/-! ### Elementary facts -/

lemma expDensity_pos {μ : ℝ} (hμ : 0 < μ) (x : ℝ) : 0 < expDensity μ x :=
  mul_pos hμ (exp_pos _)

lemma continuous_expDensity (μ : ℝ) : Continuous (expDensity μ) := by
  unfold expDensity; fun_prop

lemma log_expDensity {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Real.log (expDensity μ x) = Real.log μ - μ * x := by
  unfold expDensity
  rw [Real.log_mul hμ.ne' (exp_pos _).ne', Real.log_exp]; ring

lemma expDensity_shift (μ t w : ℝ) :
    expDensity μ w = expDensity μ (t + w) * Real.exp (μ * t) := by
  unfold expDensity
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `∫_0^∞ μ e^{-μ w} dw = 1`. -/
lemma expDensity_integral {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (expDensity μ) (Ioi 0) ∧ ∫ w in Ioi 0, expDensity μ w = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hμ
  simp only [sub_self, rpow_zero, one_mul, rpow_one, Real.Gamma_one, mul_one] at h
  have hI : ∫ w in Ioi 0, expDensity μ w = 1 := by
    unfold expDensity
    rw [integral_const_mul, h]; field_simp
  exact ⟨Integrable.of_integral_ne_zero (by rw [hI]; norm_num), hI⟩

/-- `∫_0^∞ w μ e^{-μ w} dw = 1/μ`. -/
lemma expDensity_mean {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun w => w * expDensity μ w) (Ioi 0) ∧
      ∫ w in Ioi 0, w * expDensity μ w = 1 / μ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hμ
  have h2 : ((2:ℝ) - 1) = 1 := by norm_num
  simp only [h2, rpow_one, Real.Gamma_two, mul_one, Real.rpow_two] at h
  have hI : ∫ w in Ioi 0, w * expDensity μ w = 1 / μ := by
    unfold expDensity
    have : (fun w : ℝ => w * (μ * Real.exp (-(μ * w)))) =
        fun w => μ * (w * Real.exp (-(μ * w))) := by ext w; ring
    rw [this, integral_const_mul, h]; field_simp
  exact ⟨Integrable.of_integral_ne_zero (by rw [hI]; exact one_div_ne_zero hμ.ne'), hI⟩

/-- `a log(a/b) ≥ a - b` for positive `a, b`. -/
lemma mul_log_div_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (b / a), mul_div_cancel₀ b ha.ne', mul_one] at h2
  rw [Real.log_div ha.ne' hb.ne']
  nlinarith

/-- Strict form: `a log(a/b) > a - b` for positive `a ≠ b`. -/
lemma mul_log_div_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have hne : b / a ≠ 1 := by
    intro h; apply hab; field_simp at h; linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h2 : a * (Real.log b - Real.log a) < a * (b / a - 1) :=
    mul_lt_mul_of_pos_left h ha
  rw [mul_sub a (b / a), mul_div_cancel₀ b ha.ne', mul_one] at h2
  rw [Real.log_div ha.ne' hb.ne']
  nlinarith

/-- Gibbs-type bound `log r ≤ log c + r / c - 1` for positive `r, c`. -/
lemma log_le_log_add {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Real.log r ≤ Real.log c + r / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hc)
  rw [Real.log_div hr.ne' hc.ne'] at h
  linarith

lemma setIntegral_Ioi_zero_eq {g : ℝ → ℝ} (hg : ∀ x, x ≤ 0 → g x = 0) :
    ∫ x in Ioi 0, g x = ∫ x, g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (not_lt.mp hx))

/-! ### Facts about a service density -/

namespace IsServiceDensity

variable {f : ℝ → ℝ} {μ : ℝ} (hf : IsServiceDensity f μ)
include hf

lemma nonneg (x : ℝ) : 0 ≤ f x := by
  rcases le_or_gt x 0 with h | h
  · rw [hf.zero_of_nonpos x h]
  · exact (hf.pos x h).le

lemma measurable : Measurable f := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  have hx0 : x ≠ 0 := hx
  rcases lt_or_gt_of_ne hx0 with h | h
  · have hev : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (hf.zero_of_nonpos y (le_of_lt hy)).symm
    exact (continuousAt_const.congr hev).continuousWithinAt
  · exact (hf.cont.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

lemma integrableOn (s : Set ℝ) : IntegrableOn f s := hf.integrable.integrableOn

lemma integral_Ioi_one : ∫ x in Ioi 0, f x = 1 := by
  rw [setIntegral_Ioi_zero_eq hf.zero_of_nonpos]; exact hf.integral_one

lemma mean_Ioi : ∫ x in Ioi 0, x * f x = 1 / μ := by
  rw [setIntegral_Ioi_zero_eq (fun x hx => by rw [hf.zero_of_nonpos x hx, mul_zero])]
  exact hf.mean_eq

lemma survival_zero : survival f 0 = 1 := hf.integral_Ioi_one

lemma survival_nonneg (t : ℝ) : 0 ≤ survival f t :=
  setIntegral_nonneg measurableSet_Ioi (fun x _ => hf.nonneg x)

lemma survival_le_one (t : ℝ) : survival f t ≤ 1 := by
  rw [← hf.integral_one]
  exact setIntegral_le_integral hf.integrable (Eventually.of_forall hf.nonneg)

lemma survival_eq (t : ℝ) (ht : 0 ≤ t) :
    survival f t = 1 - ∫ x in (0:ℝ)..t, f x := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi (hf.integrableOn (Ioi 0)) ht
  unfold survival
  rw [← h, hf.integral_Ioi_one]; ring

lemma survival_pos (t : ℝ) (ht : 0 ≤ t) : 0 < survival f t := by
  have h1 := intervalIntegral.integral_interval_add_Ioi (a := t) (b := t + 1)
    (hf.integrableOn (Ioi t)) (hf.integrableOn (Ioi (t + 1)))
  have h2 : 0 < ∫ x in t..t + 1, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun x hx => hf.pos x (by linarith [hx.1])) (by linarith)
  have h3 := hf.survival_nonneg (t + 1)
  unfold survival at *
  linarith

lemma hasDerivAt_survival (t : ℝ) (ht : 0 < t) :
    HasDerivAt (survival f) (-f t) t := by
  have hd : HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right hf.integrable.intervalIntegrable
      (hf.cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hf.cont.continuousAt (Ioi_mem_nhds ht))
  have heq : survival f =ᶠ[𝓝 t] fun u => 1 - ∫ x in (0:ℝ)..u, f x := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hf.survival_eq u (le_of_lt hu)
  exact (hd.const_sub 1).congr_of_eventuallyEq heq

lemma continuousWithinAt_survival : ContinuousWithinAt (survival f) (Ici 0) 0 := by
  have hc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, f t) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval (hf.integrableOn _)
  rw [uIcc_of_le zero_le_one] at hc
  have hc' : ContinuousWithinAt (fun u => 1 - ∫ x in (0:ℝ)..u, f x) (Icc 0 1) 0 :=
    continuousWithinAt_const.sub (hc 0 ⟨le_rfl, zero_le_one⟩)
  have h2 : ContinuousWithinAt (fun u => 1 - ∫ x in (0:ℝ)..u, f x) (Ici 0) 0 :=
    hc'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  refine h2.congr_of_eventuallyEq ?_ (hf.survival_eq 0 le_rfl)
  filter_upwards [self_mem_nhdsWithin] with u hu using hf.survival_eq u hu

lemma tendsto_survival : Tendsto (survival f) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (b := fun u : ℝ => u) 0
    (hf.integrableOn (Ioi 0)) tendsto_id
  rw [hf.integral_Ioi_one] at h
  have h2 : Tendsto (fun u => 1 - ∫ x in (0:ℝ)..u, f x) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub h
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with u hu using (hf.survival_eq u hu).symm

/-- `∫_0^∞ f(t) log F̄(t) dt = -1`: the survival value `F̄(S)` is uniform. -/
lemma integral_mul_log_survival :
    IntegrableOn (fun t => f t * Real.log (survival f t)) (Ioi 0) ∧
      ∫ t in Ioi 0, f t * Real.log (survival f t) = -1 := by
  set g : ℝ → ℝ := fun t => survival f t * Real.log (survival f t) - survival f t with hg
  have hderiv : ∀ x ∈ Ioi (0:ℝ),
      HasDerivAt g (-(f x * Real.log (survival f x))) x := by
    intro x hx
    have hS := hf.hasDerivAt_survival x hx
    have hpos := hf.survival_pos x (le_of_lt hx)
    have h2 := (hS.mul (hS.log hpos.ne')).sub hS
    convert h2 using 1
    field_simp
    ring
  have hnonneg : ∀ x ∈ Ioi (0:ℝ), 0 ≤ -(f x * Real.log (survival f x)) := by
    intro x _
    have : Real.log (survival f x) ≤ 0 :=
      Real.log_nonpos (hf.survival_nonneg x) (hf.survival_le_one x)
    nlinarith [hf.nonneg x]
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    have hc := hf.continuousWithinAt_survival
    exact ((continuous_mul_log.continuousAt).comp_continuousWithinAt hc).sub hc
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := ((continuous_mul_log.tendsto 0).comp hf.tendsto_survival).sub hf.tendsto_survival
    simpa using this
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  have hg0 : g 0 = -1 := by simp [hg, hf.survival_zero]
  refine ⟨?_, ?_⟩
  · simpa using hint.neg
  · rw [hg0, integral_neg] at heq; linarith

/-- Translation: `∫_0^∞ f(t + w) dw = F̄(t)`. -/
lemma shift_integral (t : ℝ) :
    IntegrableOn (fun w => f (t + w)) (Ioi 0) ∧ ∫ w in Ioi 0, f (t + w) = survival f t := by
  have hind : (Ioi (0:ℝ)).indicator (fun w => f (t + w)) =
      fun w => (Ioi t).indicator f (t + w) := by
    ext w
    simp only [indicator_apply, mem_Ioi]
    by_cases hw : 0 < w
    · rw [ite_eq_left hw, ite_eq_left (by linarith)]
    · rw [ite_eq_right hw, ite_eq_right (by linarith)]
  have hI : Integrable ((Ioi t).indicator f) := hf.integrable.indicator measurableSet_Ioi
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, hind]
    exact hI.comp_add_left t
  · rw [← integral_indicator measurableSet_Ioi, hind, integral_add_left_eq_self,
      integral_indicator measurableSet_Ioi]
    rfl

lemma logRatio_integrable :
    IntegrableOn (fun t => f t * Real.log (f t / expDensity μ t)) (Ioi 0) := by
  have hμ := hf.mu_pos
  have h1 : IntegrableOn (fun t => f t * Real.log (f t) - Real.log μ * f t + μ * (t * f t))
      (Ioi 0) :=
    ((hf.entropy_integrable.integrableOn.sub
      ((hf.integrableOn _).const_mul _)).add (hf.mean_integrable.integrableOn.const_mul _))
  refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have hft := hf.pos t ht
  simp only
  rw [Real.log_div hft.ne' (expDensity_pos hμ t).ne', log_expDensity hμ]
  ring

/-- The pointwise identity behind the averaging argument. -/
lemma key_identity {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    f t * Real.log (f (t + w) / expDensity μ (t + w)) =
      f t * Real.log (f t / expDensity μ t) + μ * w * f t -
        f t * Real.log (f t / f (t + w)) := by
  have hμ := hf.mu_pos
  have hft := hf.pos t ht
  have hftw := hf.pos (t + w) (by linarith)
  rw [Real.log_div hftw.ne' (expDensity_pos hμ _).ne',
    Real.log_div hft.ne' (expDensity_pos hμ _).ne', Real.log_div hft.ne' hftw.ne',
    log_expDensity hμ, log_expDensity hμ]
  ring

end IsServiceDensity

/-! ### The averaging argument -/

section Main

variable {f : ℝ → ℝ} {μ K : ℝ}

/-- The integrand on `(w, t) ∈ (0,∞)²`. -/
def G (f : ℝ → ℝ) (μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  expDensity μ p.1 * (f p.2 * Real.log (f (p.2 + p.1) / expDensity μ (p.2 + p.1)))

/-- Hypothesis that all shifted divergences are finite with `D_w ≤ K w`. -/
def SlopeBound (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ w, 0 < w → IntegrableOn (fun t => f t * Real.log (f t / f (t + w))) (Ioi 0) ∧
    shiftDivergence f w ≤ K * w

lemma G_measurable (hf : IsServiceDensity f μ) : Measurable (G f μ) := by
  have hfm := hf.measurable
  unfold G expDensity
  fun_prop

lemma G_eqOn (hf : IsServiceDensity f μ) {w : ℝ} (hw : 0 < w) :
    EqOn (fun t => G f μ (w, t))
      (fun t => expDensity μ w * (f t * Real.log (f t / expDensity μ t) + μ * w * f t -
        f t * Real.log (f t / f (t + w)))) (Ioi 0) := by
  intro t ht
  simp only [G]
  rw [hf.key_identity ht hw]

lemma G_section_integrable (hf : IsServiceDensity f μ) (hK : SlopeBound f K) {w : ℝ}
    (hw : 0 < w) : IntegrableOn (fun t => G f μ (w, t)) (Ioi 0) := by
  have h : IntegrableOn (fun t => expDensity μ w * (f t * Real.log (f t / expDensity μ t) +
      μ * w * f t - f t * Real.log (f t / f (t + w)))) (Ioi 0) :=
    ((hf.logRatio_integrable.add ((hf.integrableOn _).const_mul _)).sub
      (hK w hw).1).const_mul _
  exact h.congr_fun (G_eqOn hf hw).symm measurableSet_Ioi

lemma G_section_integral (hf : IsServiceDensity f μ) (hK : SlopeBound f K) {w : ℝ}
    (hw : 0 < w) :
    ∫ t in Ioi 0, G f μ (w, t) =
      expDensity μ w * (expDivergence f μ + μ * w - shiftDivergence f w) := by
  have h1 : IntegrableOn (fun t => f t * Real.log (f t / expDensity μ t) + μ * w * f t)
      (Ioi 0) := hf.logRatio_integrable.add ((hf.integrableOn _).const_mul _)
  have h2 : IntegrableOn (fun t => μ * w * f t) (Ioi 0) := (hf.integrableOn _).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi (G_eqOn hf hw), integral_const_mul,
    integral_sub h1 (hK w hw).1, integral_add hf.logRatio_integrable h2,
    integral_const_mul, hf.integral_Ioi_one]
  simp only [expDivergence, shiftDivergence, mul_one]

lemma G_section_norm_bound (hf : IsServiceDensity f μ) (hK : SlopeBound f K) {w : ℝ}
    (hw : 0 < w) :
    ∫ t in Ioi 0, ‖G f μ (w, t)‖ ≤
      expDensity μ w * ((∫ t in Ioi 0, |f t * Real.log (f t / expDensity μ t)|) + 2 +
        (μ + K) * w) := by
  have hμ := hf.mu_pos
  have hq := expDensity_pos hμ w
  set a : ℝ → ℝ := fun t => f t * Real.log (f t / expDensity μ t) with ha
  set φ : ℝ → ℝ := fun t => f t * Real.log (f t / f (t + w)) with hφ
  have hai : IntegrableOn a (Ioi 0) := hf.logRatio_integrable
  have hφi : IntegrableOn φ (Ioi 0) := (hK w hw).1
  have hsh := hf.shift_integral w
  have hshift : IntegrableOn (fun t => f (t + w)) (Ioi 0) := by
    simpa [add_comm] using hsh.1
  have hshift_eq : ∫ t in Ioi 0, f (t + w) = survival f w := by
    simpa [add_comm] using hsh.2
  have hB : IntegrableOn (fun t => expDensity μ w * |a t| + (expDensity μ w * (μ * w)) * f t +
      expDensity μ w * φ t + (2 * expDensity μ w) * f (t + w)) (Ioi 0) :=
    (((hai.abs.const_mul _).add ((hf.integrableOn _).const_mul _)).add
      (hφi.const_mul _)).add (hshift.const_mul _)
  have hle : ∫ t in Ioi 0, ‖G f μ (w, t)‖ ≤ ∫ t in Ioi 0, (expDensity μ w * |a t| +
      (expDensity μ w * (μ * w)) * f t + expDensity μ w * φ t +
      (2 * expDensity μ w) * f (t + w)) := by
    refine setIntegral_mono_on (G_section_integrable hf hK hw).norm hB measurableSet_Ioi ?_
    intro t ht
    have hft := hf.pos t ht
    have hftw := hf.pos (t + w) (by have : (0:ℝ) < t := ht; linarith)
    have hGt := G_eqOn hf hw ht
    simp only at hGt
    rw [hGt, Real.norm_eq_abs, abs_mul, abs_of_pos hq]
    have hφlow : -f (t + w) ≤ φ t := by
      have := mul_log_div_ge hft hftw
      simp only [hφ]; linarith
    have habsφ : |φ t| ≤ φ t + 2 * f (t + w) := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |a t + μ * w * f t - φ t| ≤ |a t| + μ * w * f t + |φ t| := by
      have h1 := abs_sub (a t + μ * w * f t) (φ t)
      have h2 := abs_add_le (a t) (μ * w * f t)
      have h3 : |μ * w * f t| = μ * w * f t := abs_of_nonneg (by positivity)
      linarith
    have : |a t + μ * w * f t - φ t| ≤ |a t| + μ * w * f t + (φ t + 2 * f (t + w)) := by
      linarith
    have := mul_le_mul_of_nonneg_left this hq.le
    simp only [ha] at this ⊢
    nlinarith [this]
  have hp1 : IntegrableOn (fun t => expDensity μ w * |a t| + (expDensity μ w * (μ * w)) * f t)
      (Ioi 0) := (hai.abs.const_mul _).add ((hf.integrableOn _).const_mul _)
  have hp2 : IntegrableOn (fun t => expDensity μ w * |a t| + (expDensity μ w * (μ * w)) * f t +
      expDensity μ w * φ t) (Ioi 0) := hp1.add (hφi.const_mul _)
  have hval : ∫ t in Ioi 0, (expDensity μ w * |a t| + (expDensity μ w * (μ * w)) * f t +
      expDensity μ w * φ t + (2 * expDensity μ w) * f (t + w)) =
      expDensity μ w * ((∫ t in Ioi 0, |a t|) + μ * w + shiftDivergence f w +
        2 * survival f w) := by
    rw [integral_add hp2 (hshift.const_mul _), integral_add hp1 (hφi.const_mul _),
      integral_add (hai.abs.const_mul _) ((hf.integrableOn _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hf.integral_Ioi_one, hshift_eq]
    simp only [shiftDivergence, hφ]
    ring
  have h1 := (hK w hw).2
  have h2 := hf.survival_le_one w
  have h3 : expDensity μ w * (shiftDivergence f w + 2 * survival f w) ≤
      expDensity μ w * (K * w + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  calc ∫ t in Ioi 0, ‖G f μ (w, t)‖
      ≤ _ := hle
    _ = _ := hval
    _ = expDensity μ w * (∫ t in Ioi 0, |a t|) + expDensity μ w * (μ * w) +
        expDensity μ w * (shiftDivergence f w + 2 * survival f w) := by ring
    _ ≤ expDensity μ w * (∫ t in Ioi 0, |a t|) + expDensity μ w * (μ * w) +
        expDensity μ w * (K * w + 2) := by linarith
    _ = _ := by simp only [ha]; ring

lemma G_integrable (hf : IsServiceDensity f μ) (hK : SlopeBound f K) :
    Integrable (G f μ) ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hμ := hf.mu_pos
  have hmeas := G_measurable hf
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact G_section_integrable hf hK hw
  · set A := ∫ t in Ioi 0, |f t * Real.log (f t / expDensity μ t)|
    have hB : IntegrableOn (fun w => expDensity μ w * (A + 2 + (μ + K) * w)) (Ioi 0) := by
      have h1 := (expDensity_integral hμ).1
      have h2 := (expDensity_mean hμ).1
      have : (fun w => expDensity μ w * (A + 2 + (μ + K) * w)) =
          fun w => (A + 2) * expDensity μ w + (μ + K) * (w * expDensity μ w) := by
        ext w; ring
      rw [this]
      exact (h1.const_mul _).add (h2.const_mul _)
    refine hB.mono' ?_ ?_
    · exact (hmeas.norm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
        ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact G_section_norm_bound hf hK hw

/-- The inner (Gibbs) bound: for `t > 0`,
`∫_0^∞ q(w) f(t) log (f(t+w)/q(t+w)) dw ≤ f(t) (μ t + log F̄(t))`. -/
lemma G_inner_bound (hf : IsServiceDensity f μ) {t : ℝ} (ht : 0 < t)
    (hint : IntegrableOn (fun w => G f μ (w, t)) (Ioi 0)) :
    ∫ w in Ioi 0, G f μ (w, t) ≤ f t * (μ * t + Real.log (survival f t)) := by
  have hμ := hf.mu_pos
  have hft := hf.pos t ht
  have hS := hf.survival_pos t ht.le
  set c := Real.exp (μ * t) * survival f t with hc
  have hcpos : 0 < c := mul_pos (exp_pos _) hS
  have hq := expDensity_integral hμ
  have hsh := hf.shift_integral t
  have hR : IntegrableOn (fun w => f t * ((Real.log c - 1) * expDensity μ w +
      f (t + w) / survival f t)) (Ioi 0) :=
    ((hq.1.const_mul _).add (hsh.1.div_const _)).const_mul _
  calc ∫ w in Ioi 0, G f μ (w, t)
      ≤ ∫ w in Ioi 0, f t * ((Real.log c - 1) * expDensity μ w + f (t + w) / survival f t) := by
        refine setIntegral_mono_on hint hR measurableSet_Ioi ?_
        intro w hw
        have hw' : (0:ℝ) < w := hw
        have hftw := hf.pos (t + w) (by linarith)
        have hqtw := expDensity_pos hμ (t + w)
        have hqw := expDensity_pos hμ w
        have hr : 0 < f (t + w) / expDensity μ (t + w) := div_pos hftw hqtw
        have hlog := log_le_log_add hr hcpos
        have hqr : expDensity μ w * (f (t + w) / expDensity μ (t + w) / c) =
            f (t + w) / survival f t := by
          rw [expDensity_shift μ t w, hc]
          field_simp
        simp only [G]
        have h1 : expDensity μ w * Real.log (f (t + w) / expDensity μ (t + w)) ≤
            expDensity μ w * (Real.log c + f (t + w) / expDensity μ (t + w) / c - 1) :=
          mul_le_mul_of_nonneg_left hlog hqw.le
        have h2 : expDensity μ w * (Real.log c + f (t + w) / expDensity μ (t + w) / c - 1) =
            (Real.log c - 1) * expDensity μ w + f (t + w) / survival f t := by
          rw [← hqr]; ring
        rw [h2] at h1
        calc expDensity μ w * (f t * Real.log (f (t + w) / expDensity μ (t + w)))
            = f t * (expDensity μ w * Real.log (f (t + w) / expDensity μ (t + w))) := by ring
          _ ≤ f t * ((Real.log c - 1) * expDensity μ w + f (t + w) / survival f t) :=
            mul_le_mul_of_nonneg_left h1 hft.le
    _ = f t * (μ * t + Real.log (survival f t)) := by
        rw [integral_const_mul, integral_add (hq.1.const_mul _) (hsh.1.div_const _),
          integral_const_mul, hq.2, integral_div, hsh.2, div_self hS.ne', hc,
          Real.log_mul (exp_pos _).ne' hS.ne', Real.log_exp]
        ring

/-- **Averaged shift divergence.** If every `D_w` is finite with `D_w ≤ K w`, then
`w ↦ q(w) D_w` is integrable and `E_{W∼Exp(μ)} D_W ≥ 1 + D(f‖q_μ)`. -/
theorem averaged_shift_divergence_ge (hf : IsServiceDensity f μ) (hK : SlopeBound f K) :
    IntegrableOn (fun w => expDensity μ w * shiftDivergence f w) (Ioi 0) ∧
      1 + expDivergence f μ ≤ ∫ w in Ioi 0, expDensity μ w * shiftDivergence f w := by
  have hμ := hf.mu_pos
  have hG := G_integrable hf hK
  have hq := expDensity_integral hμ
  have hm := expDensity_mean hμ
  -- order 1: integrate `t` first
  have hleft : IntegrableOn (fun w => ∫ t in Ioi 0, G f μ (w, t)) (Ioi 0) :=
    hG.integral_prod_left
  have hI1 : IntegrableOn (fun w => expDensity μ w *
      (expDivergence f μ + μ * w - shiftDivergence f w)) (Ioi 0) :=
    hleft.congr_fun (fun w hw => G_section_integral hf hK hw) measurableSet_Ioi
  have hP : IntegrableOn (fun w => expDensity μ w * (expDivergence f μ + μ * w)) (Ioi 0) := by
    have : (fun w => expDensity μ w * (expDivergence f μ + μ * w)) =
        fun w => expDivergence f μ * expDensity μ w + μ * (w * expDensity μ w) := by
      ext w; ring
    rw [this]; exact (hq.1.const_mul _).add (hm.1.const_mul _)
  have hD : IntegrableOn (fun w => expDensity μ w * shiftDivergence f w) (Ioi 0) := by
    have := hP.sub hI1
    refine this.congr_fun (fun w _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have hval1 : ∫ p, G f μ p ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi 0))) =
      expDivergence f μ + 1 - ∫ w in Ioi 0, expDensity μ w * shiftDivergence f w := by
    rw [integral_prod _ hG, setIntegral_congr_fun measurableSet_Ioi
      (fun w hw => G_section_integral hf hK hw)]
    have : (fun w => expDensity μ w * (expDivergence f μ + μ * w - shiftDivergence f w)) =
        fun w => (expDivergence f μ * expDensity μ w + μ * (w * expDensity μ w)) -
          expDensity μ w * shiftDivergence f w := by
      ext w; ring
    have hP' : IntegrableOn (fun w => expDivergence f μ * expDensity μ w +
        μ * (w * expDensity μ w)) (Ioi 0) := (hq.1.const_mul _).add (hm.1.const_mul _)
    have hq' : IntegrableOn (fun w => expDivergence f μ * expDensity μ w) (Ioi 0) :=
      hq.1.const_mul _
    have hm' : IntegrableOn (fun w => μ * (w * expDensity μ w)) (Ioi 0) := hm.1.const_mul _
    rw [this, integral_sub hP' hD, integral_add hq' hm', integral_const_mul,
      integral_const_mul, hq.2, hm.2]
    field_simp
  -- order 2: integrate `w` first
  have hval2 : ∫ p, G f μ p ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi 0)))
      ≤ 0 := by
    rw [integral_prod_symm _ hG]
    have hsec := hG.prod_left_ae
    have hright := hG.integral_prod_right
    have hL := hf.integral_mul_log_survival
    have hRi : IntegrableOn (fun t => f t * (μ * t + Real.log (survival f t))) (Ioi 0) := by
      have : (fun t => f t * (μ * t + Real.log (survival f t))) =
          fun t => μ * (t * f t) + f t * Real.log (survival f t) := by ext t; ring
      rw [this]; exact (hf.mean_integrable.integrableOn.const_mul _).add hL.1
    calc ∫ t in Ioi 0, ∫ w in Ioi 0, G f μ (w, t)
        ≤ ∫ t in Ioi 0, f t * (μ * t + Real.log (survival f t)) := by
          refine setIntegral_mono_ae_restrict hright hRi ?_
          filter_upwards [hsec, ae_restrict_mem measurableSet_Ioi] with t ht htpos
          exact G_inner_bound hf htpos ht
      _ = 0 := by
          have : (fun t => f t * (μ * t + Real.log (survival f t))) =
              fun t => μ * (t * f t) + f t * Real.log (survival f t) := by ext t; ring
          rw [this, integral_add (hf.mean_integrable.integrableOn.const_mul _) hL.1,
            integral_const_mul, hf.mean_Ioi, hL.2]
          field_simp; ring
  exact ⟨hD, by linarith⟩

/-- **Slope bound.** If `D_w ≤ K w` for all `w > 0` (with every `D_w` finite), then
`μ (1 + D(f‖q_μ)) ≤ K`. Equivalently `sup_{w>0} D_w / w ≥ μ (1 + D(f‖q_μ))`. -/
theorem slope_ge (hf : IsServiceDensity f μ) (hK : SlopeBound f K) :
    μ * (1 + expDivergence f μ) ≤ K := by
  have hμ := hf.mu_pos
  obtain ⟨hD, hge⟩ := averaged_shift_divergence_ge hf hK
  have hm := expDensity_mean hμ
  have hle : ∫ w in Ioi 0, expDensity μ w * shiftDivergence f w ≤
      ∫ w in Ioi 0, K * (w * expDensity μ w) := by
    refine setIntegral_mono_on hD (hm.1.const_mul K) measurableSet_Ioi ?_
    intro w hw
    have h1 := mul_le_mul_of_nonneg_left (hK w hw).2 (expDensity_pos hμ w).le
    have e : expDensity μ w * (K * w) = K * (w * expDensity μ w) := by ring
    linarith
  rw [integral_const_mul, hm.2] at hle
  have h2 : 1 + expDivergence f μ ≤ K * (1 / μ) := hge.trans hle
  calc μ * (1 + expDivergence f μ) ≤ μ * (K * (1 / μ)) :=
        mul_le_mul_of_nonneg_left h2 hμ.le
    _ = K := by field_simp

/-- Gibbs: `D(f‖q_μ) ≥ 0`. -/
theorem expDivergence_nonneg (hf : IsServiceDensity f μ) : 0 ≤ expDivergence f μ := by
  have hμ := hf.mu_pos
  have hq := expDensity_integral hμ
  have hsub : IntegrableOn (fun t => f t * Real.log (f t / expDensity μ t) - f t) (Ioi 0) :=
    hf.logRatio_integrable.sub (hf.integrableOn _)
  have hψi : IntegrableOn (fun t => f t * Real.log (f t / expDensity μ t) - f t +
      expDensity μ t) (Ioi 0) := hsub.add hq.1
  have hψint : ∫ t in Ioi 0, (f t * Real.log (f t / expDensity μ t) - f t + expDensity μ t) =
      expDivergence f μ := by
    rw [integral_add hsub hq.1, integral_sub hf.logRatio_integrable (hf.integrableOn _),
      hf.integral_Ioi_one, hq.2]
    simp [expDivergence]
  rw [← hψint]
  refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
  have := mul_log_div_ge (hf.pos t ht) (expDensity_pos hμ t)
  linarith

/-- Strict Gibbs: `D(f‖q_μ) > 0` unless `f = q_μ` on `(0, ∞)`. -/
theorem expDivergence_pos (hf : IsServiceDensity f μ)
    (hne : ∃ x, 0 < x ∧ f x ≠ expDensity μ x) : 0 < expDivergence f μ := by
  have hμ := hf.mu_pos
  obtain ⟨x0, hx0, hne0⟩ := hne
  set ψ : ℝ → ℝ := fun t => f t * Real.log (f t / expDensity μ t) - f t + expDensity μ t
    with hψ
  have hq := expDensity_integral hμ
  have hsub : IntegrableOn (fun t => f t * Real.log (f t / expDensity μ t) - f t) (Ioi 0) :=
    hf.logRatio_integrable.sub (hf.integrableOn _)
  have hψi : IntegrableOn ψ (Ioi 0) := hsub.add hq.1
  have hψint : ∫ t in Ioi 0, ψ t = expDivergence f μ := by
    simp only [hψ]
    rw [integral_add hsub hq.1, integral_sub hf.logRatio_integrable (hf.integrableOn _),
      hf.integral_Ioi_one, hq.2]
    simp [expDivergence]
  have hψnn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ ψ t := fun t ht => by
    have := mul_log_div_ge (hf.pos t ht) (expDensity_pos hμ t)
    simp only [hψ]; linarith
  have hψpos : 0 < ψ x0 := by
    have := mul_log_div_gt (hf.pos x0 hx0) (expDensity_pos hμ x0) hne0
    simp only [hψ]; linarith
  have hqc : ContinuousOn (expDensity μ) (Ioi 0) := (continuous_expDensity μ).continuousOn
  have hψcont : ContinuousOn ψ (Ioi 0) := by
    refine ((hf.cont.mul ((hf.cont.div hqc (fun t _ => (expDensity_pos hμ t).ne')).log
      ?_)).sub hf.cont).add hqc
    intro t ht
    exact (div_pos (hf.pos t ht) (expDensity_pos hμ t)).ne'
  rw [← hψint, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hψnn) hψi]
  have hU : IsOpen (Ioi (0:ℝ) ∩ ψ ⁻¹' {0}ᶜ) :=
    hψcont.isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hUne : (Ioi (0:ℝ) ∩ ψ ⁻¹' {0}ᶜ).Nonempty :=
    ⟨x0, hx0, by simpa using hψpos.ne'⟩
  calc (0 : ENNReal) < volume (Ioi (0:ℝ) ∩ ψ ⁻¹' {0}ᶜ) := hU.measure_pos volume hUne
    _ ≤ volume (Function.support ψ ∩ Ioi 0) := by
        apply measure_mono
        rintro t ⟨h1, h2⟩
        exact ⟨Function.mem_support.mpr (by simpa using h2), h1⟩

/-- **Strict slope rigidity.** For every non-exponential service density, any `K` with
`D_w ≤ K w` for all `w > 0` satisfies `K > μ`. -/
theorem slope_gt (hf : IsServiceDensity f μ) (hK : SlopeBound f K)
    (hne : ∃ x, 0 < x ∧ f x ≠ expDensity μ x) : μ < K := by
  have h1 := slope_ge hf hK
  have h2 := expDivergence_pos hf hne
  nlinarith [mul_pos hf.mu_pos h2]

end Main

/-! ### The exponential case: equality -/

/-- For exponential service, `D_w = μ w` for every shift `w`. -/
theorem shiftDivergence_expDensity {μ : ℝ} (hμ : 0 < μ) (w : ℝ) :
    shiftDivergence (expDensity μ) w = μ * w := by
  unfold shiftDivergence
  have h : ∀ t, expDensity μ t * Real.log (expDensity μ t / expDensity μ (t + w)) =
      (μ * w) * expDensity μ t := by
    intro t
    rw [Real.log_div (expDensity_pos hμ _).ne' (expDensity_pos hμ _).ne',
      log_expDensity hμ, log_expDensity hμ]
    ring
  simp_rw [h]
  rw [integral_const_mul, (expDensity_integral hμ).2, mul_one]

/-- For exponential service, `D(q_μ‖q_μ) = 0`. -/
theorem expDivergence_expDensity {μ : ℝ} (hμ : 0 < μ) :
    expDivergence (expDensity μ) μ = 0 := by
  unfold expDivergence
  have h : ∀ t, expDensity μ t / expDensity μ t = 1 := fun t =>
    div_self (expDensity_pos hμ t).ne'
  simp [h]

/-- The exponential density satisfies the slope hypothesis with `K = μ`, so the
bound `μ (1 + D) ≤ K` is attained. -/
theorem slopeBound_expDensity {μ : ℝ} (hμ : 0 < μ) : SlopeBound (expDensity μ) μ := by
  intro w _
  refine ⟨?_, (shiftDivergence_expDensity hμ w).le⟩
  have h : ∀ t, expDensity μ t * Real.log (expDensity μ t / expDensity μ (t + w)) =
      (μ * w) * expDensity μ t := by
    intro t
    rw [Real.log_div (expDensity_pos hμ _).ne' (expDensity_pos hμ _).ne',
      log_expDensity hμ, log_expDensity hμ]
    ring
  simp_rw [h]
  exact (expDensity_integral hμ).1.const_mul _

end

end InfoTheory.PaperProofs.QueueFeedbackSlope

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.IsServiceDensity.integral_mul_log_survival,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.averaged_shift_divergence_ge,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.slope_ge,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.expDivergence_nonneg,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.expDivergence_pos,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.slope_gt,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.shiftDivergence_expDensity,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.expDivergence_expDensity,
      ``InfoTheory.PaperProofs.QueueFeedbackSlope.slopeBound_expDensity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
