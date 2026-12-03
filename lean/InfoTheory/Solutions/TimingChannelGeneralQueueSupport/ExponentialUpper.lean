import InfoTheory.Problems.TimingChannelGeneralQueue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Convolution

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set
open InfoTheory.Problems.TimingChannelGeneralQueue

/-- The rate-one exponential density with the frozen convention at zero. -/
noncomputable def unitExponentialPdf : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x))

theorem unitExponentialPdf_measurable : Measurable unitExponentialPdf :=
  (by fun_prop : Measurable fun x : ℝ => Real.exp (-x)).indicator measurableSet_Ioi

private theorem unitExponentialPdf_nonnegative (x : ℝ) : 0 ≤ unitExponentialPdf x :=
  indicator_nonneg (fun t _ => Real.exp_nonneg (-t)) x

private theorem unitExponentialPdf_eq_zero (x : ℝ) (hx : x ≤ 0) : unitExponentialPdf x = 0 :=
  indicator_of_notMem (not_lt.mpr hx) _

private theorem unitExponentialPdf_integral : ∫ x : ℝ, unitExponentialPdf x = 1 := by
  rw [unitExponentialPdf, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]

private theorem unitExponentialPdf_moment : ∫ x : ℝ, x * unitExponentialPdf x = 1 := by
  have hGamma : Real.Gamma 2 = 1 := by
    simp
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
    (by norm_num) (by norm_num)
  have h' : (∫ x : ℝ in Ioi 0, x * Real.exp (-x)) = 1 := by
    simpa [hGamma, show (2 : ℝ) - 1 = 1 by norm_num] using h
  simp_rw [unitExponentialPdf, ← indicator_mul_right _ (fun x : ℝ => x) (fun x => Real.exp (-x)),
    integral_indicator measurableSet_Ioi]
  exact h'

private theorem unitExponentialPdf_moment_integrable :
    Integrable (fun x : ℝ => x * unitExponentialPdf x) volume := by
  by_contra h
  have hm := unitExponentialPdf_moment
  rw [integral_undef h] at hm
  norm_num at hm

private theorem unitExponentialPdf_entropyTerm (x : ℝ) :
    (if unitExponentialPdf x ≤ 0 then 0
      else -unitExponentialPdf x * Real.log (unitExponentialPdf x)) = x * unitExponentialPdf x := by
  by_cases hx : 0 < x
  · rw [unitExponentialPdf, indicator_of_mem hx, ite_eq_right (Real.exp_pos _).not_ge, Real.log_exp]
    ring
  · rw [unitExponentialPdf_eq_zero x (le_of_not_gt hx)]
    simp

/-- Rate-one exponential service as an inhabitant of the exact problem model. -/
noncomputable def unitExponentialService : ServiceDensity where
  pdf := unitExponentialPdf
  nonneg := unitExponentialPdf_nonnegative
  pos_support := unitExponentialPdf_eq_zero
  integrable := (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  integral_one := unitExponentialPdf_integral
  finite_entropy := by simpa only [unitExponentialPdf_entropyTerm] using unitExponentialPdf_moment_integrable
  mean := 1
  mean_pos := zero_lt_one
  mean_eq := unitExponentialPdf_moment

theorem unitExponentialService_isExponential : IsExponential unitExponentialService := by
  refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun x hx => ?_⟩
  simp [unitExponentialService, unitExponentialPdf, hx]

theorem unitExponentialService_entropy :
    (∫ x : ℝ, if unitExponentialService.pdf x ≤ 0 then 0
      else -unitExponentialService.pdf x * Real.log (unitExponentialService.pdf x)) = 1 := by
  change (∫ x : ℝ, if unitExponentialPdf x ≤ 0 then 0
    else -unitExponentialPdf x * Real.log (unitExponentialPdf x)) = 1
  simp only [unitExponentialPdf_entropyTerm, unitExponentialPdf_moment]

private noncomputable def pdfConvolution (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ w : ℝ, f w * g (y - w)

private theorem pdfConvolution_integrable {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (pdfConvolution f g) volume :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg

private theorem pdfConvolution_integral {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ y : ℝ, pdfConvolution f g y = (∫ w : ℝ, f w) * ∫ x : ℝ, g x :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

private theorem pdfConvolution_moment {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hfM : Integrable (fun w => w * f w) volume) (hgM : Integrable (fun x => x * g x) volume) :
    Integrable (fun y => y * pdfConvolution f g y) volume ∧
      (∫ y : ℝ, y * pdfConvolution f g y) =
        (∫ w : ℝ, w * f w) * (∫ x : ℝ, g x) + (∫ w : ℝ, f w) * (∫ x : ℝ, x * g x) := by
  let A := pdfConvolution (fun w => w * f w) g
  let B := pdfConvolution f (fun x => x * g x)
  have hA := pdfConvolution_integrable hfM hg
  have hB := pdfConvolution_integrable hf hgM
  have hEq : (fun y => y * pdfConvolution f g y) =ᵐ[volume] fun y => A y + B y := by
    filter_upwards [hfM.ae_convolution_exists (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) hg,
      hf.ae_convolution_exists (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) hgM] with y h₁ h₂
    change Integrable (fun w : ℝ => (w * f w) * g (y - w)) volume at h₁
    change Integrable (fun w : ℝ => f w * ((y - w) * g (y - w))) volume at h₂
    simp only [A, B, pdfConvolution]
    rw [← integral_const_mul, ← integral_add h₁ h₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by dsimp; ring)
  refine ⟨(hA.add hB).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hA hB, pdfConvolution_integral hfM hg,
    pdfConvolution_integral hf hgM]

private theorem unitExponentialPdf_le_one (x : ℝ) : unitExponentialPdf x ≤ 1 := by
  by_cases hx : 0 < x
  · rw [unitExponentialPdf, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
  · rw [unitExponentialPdf_eq_zero _ (le_of_not_gt hx)]
    exact zero_le_one

private theorem pdfConvolution_unit_bounds (W : ServiceDensity) (y : ℝ) :
    0 ≤ pdfConvolution W.pdf unitExponentialPdf y ∧ pdfConvolution W.pdf unitExponentialPdf y ≤ 1 := by
  unfold pdfConvolution
  have hNon : ∀ w : ℝ, 0 ≤ W.pdf w * unitExponentialPdf (y - w) := fun w =>
    mul_nonneg (W.nonneg w) (unitExponentialPdf_nonnegative _)
  refine ⟨integral_nonneg hNon, ?_⟩
  rw [← W.integral_one]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall hNon) W.integrable ?_
  exact Filter.Eventually.of_forall fun w => mul_le_of_le_one_right (W.nonneg _) (unitExponentialPdf_le_one _)

private theorem pdfConvolution_unit_zero (W : ServiceDensity) (y : ℝ) (hy : y ≤ 0) :
    pdfConvolution W.pdf unitExponentialPdf y = 0 := by
  unfold pdfConvolution
  rw [show (fun w : ℝ => W.pdf w * unitExponentialPdf (y - w)) = 0 by
    funext w
    by_cases hw : w ≤ 0
    · simp [W.pos_support _ hw]
    · have hsub : y - w ≤ 0 := sub_nonpos.mpr (le_trans hy (le_of_lt (lt_of_not_ge hw)))
      simp [unitExponentialPdf_eq_zero _ hsub]]
  exact integral_zero _ _

private noncomputable def halfExponentialPdf (x : ℝ) : ℝ :=
  (1 / 2) * unitExponentialPdf ((1 / 2) * x)

private theorem halfExponentialPdf_integrable : Integrable halfExponentialPdf volume :=
  (unitExponentialService.integrable.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul (1 / 2)

private theorem halfExponentialPdf_integral : ∫ y : ℝ, halfExponentialPdf y = 1 := by
  simp only [halfExponentialPdf, integral_const_mul, Measure.integral_comp_mul_left,
    unitExponentialPdf_integral, smul_eq_mul]
  norm_num

private theorem halfExponentialPdf_log (y : ℝ) (hy : 0 < y) :
    Real.log (halfExponentialPdf y) = -(1 / 2) * y - Real.log 2 := by
  rw [halfExponentialPdf, unitExponentialPdf, indicator_of_mem
    (show (1 / 2 : ℝ) * y ∈ Ioi 0 from mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hy), Real.log_mul (by norm_num) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

private theorem pdfConvolution_unitEntropy (W : ServiceDensity) (hW : W.mean ≤ 1) :
    (∫ y : ℝ, if pdfConvolution W.pdf unitExponentialPdf y ≤ 0 then 0
      else -pdfConvolution W.pdf unitExponentialPdf y *
        Real.log (pdfConvolution W.pdf unitExponentialPdf y)) ≤ 1 + Real.log 2 := by
  let p := pdfConvolution W.pdf unitExponentialPdf
  let ent (y : ℝ) := if p y ≤ 0 then 0 else -p y * Real.log (p y)
  let A (y : ℝ) := (1 / 2) * (y * p y)
  let B (y : ℝ) := Real.log 2 * p y
  let q := halfExponentialPdf
  have hWmoment : Integrable (fun x => x * W.pdf x) volume := by
    by_contra h
    have he := W.mean_eq
    rw [integral_undef h] at he
    exact W.mean_pos.ne' he.symm
  have hG : Integrable unitExponentialPdf volume := unitExponentialService.integrable
  have hP : Integrable p volume := pdfConvolution_integrable W.integrable hG
  have hPone : ∫ y : ℝ, p y = 1 := by
    change (∫ y : ℝ, pdfConvolution W.pdf unitExponentialPdf y) = 1
    rw [pdfConvolution_integral W.integrable hG, W.integral_one,
      unitExponentialPdf_integral, one_mul]
  obtain ⟨hM, hMoment⟩ := pdfConvolution_moment W.integrable
    hG hWmoment unitExponentialPdf_moment_integrable
  have hMsum : ∫ y : ℝ, y * p y = W.mean + 1 := by
    simpa [W.mean_eq, W.integral_one, unitExponentialPdf_integral, unitExponentialPdf_moment] using hMoment
  have hA : Integrable A volume := hM.const_mul (1 / 2)
  have hB : Integrable B volume := hP.const_mul (Real.log 2)
  have hQ : Integrable q volume := halfExponentialPdf_integrable
  change (∫ y, ent y) ≤ _
  calc
    (∫ y, ent y) ≤ ∫ y, A y + B y + q y - p y := by
      refine integral_mono_of_nonneg ?_ (((hA.add hB).add hQ).sub hP) ?_
      · refine Filter.Eventually.of_forall fun y => ?_
        have hp := pdfConvolution_unit_bounds W y
        unfold ent
        split_ifs with h
        · exact le_rfl
        · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp.1) (Real.log_nonpos hp.1 hp.2)
      · refine Filter.Eventually.of_forall fun y => ?_
        change ent y ≤ A y + B y + q y - p y
        by_cases hp : 0 < p y
        · have hy : 0 < y := by
            by_contra! hh
            exact hp.ne' (pdfConvolution_unit_zero W y hh)
          have hq : 0 < q y := by
            unfold q halfExponentialPdf unitExponentialPdf
            rw [indicator_of_mem (show (1 / 2 : ℝ) * y ∈ Ioi 0 from mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hy)]
            positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
          have hh := mul_le_mul_of_nonneg_left hlog hp.le
          simp only [Real.log_div hq.ne' hp.ne', mul_sub, mul_div_cancel₀ _ hp.ne'] at hh
          rw [show Real.log (q y) = -(1 / 2) * y - Real.log 2 from halfExponentialPdf_log y hy] at hh
          rw [show ent y = -p y * Real.log (p y) from ite_eq_right hp.not_ge]
          dsimp only [A, B]
          nlinarith
        · have hp0 : p y = 0 := le_antisymm (le_of_not_gt hp) (pdfConvolution_unit_bounds W y).1
          have hq0 : 0 ≤ q y :=
            mul_nonneg (by norm_num) (unitExponentialPdf_nonnegative _)
          simpa [ent, A, B, hp0] using hq0
    _ = (1 / 2) * (W.mean + 1) + Real.log 2 := by
      change (∫ y, (A + B + q) y - p y) = _
      rw [integral_sub ((hA.add hB).add hQ) hP]
      change (∫ y, (A + B) y + q y) - _ = _
      rw [integral_add (hA.add hB) hQ]
      change (∫ y, A y + B y) + _ - _ = _
      rw [integral_add hA hB]
      simp only [A, B, q, integral_const_mul, hMsum, hPone, halfExponentialPdf_integral, mul_one]
      ring
    _ ≤ _ := by linarith

/-- At arrival rate 1/2, the frozen feedback expression for unit exponential
service is bounded by the usual exponential-server capacity formula. -/
theorem queueFeedbackCapacity_unitExponential_le :
    queueFeedbackCapacity unitExponentialService (1 / 2) ≤ (1 / 2) * Real.log 2 := by
  unfold queueFeedbackCapacity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply csSup_le
  · refine ⟨_, unitExponentialService, ?_, rfl⟩
    norm_num [unitExponentialService]
  · rintro r ⟨W, hW, h⟩
    have hWone : W.mean ≤ 1 := by
      norm_num [unitExponentialService] at hW
      exact hW
    rw [h, unitExponentialService_entropy]
    change (∫ y : ℝ, if pdfConvolution W.pdf unitExponentialPdf y ≤ 0 then 0
      else -pdfConvolution W.pdf unitExponentialPdf y *
        Real.log (pdfConvolution W.pdf unitExponentialPdf y)) - 1 ≤ Real.log 2
    rw [sub_le_iff_le_add, add_comm]
    exact pdfConvolution_unitEntropy W hWone

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
