import InfoTheory.Problems.NonparametricHolderKlRiskLogGap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Probability densities and forward KL on a probability reference space.
On the unit cube the reference is restricted Lebesgue measure of mass one. -/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap (klIntegrand)

variable {X : Type*} [MeasurableSpace X]

/-- A pointwise nonnegative measurable density with mass one. -/
structure IsDensity (μ : Measure X) (f : X → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integral : (∫ x, f x ∂μ) = 1

theorem IsDensity.integrable {μ : Measure X} {f : X → ℝ} (hf : IsDensity μ f) :
    Integrable f μ := by
  by_contra h
  have hm := hf.integral
  rw [integral_undef h] at hm
  exact zero_ne_one hm

/-- The sampling law carried by a density. -/
noncomputable def densityMeasure (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

theorem densityMeasure_isProbability {μ : Measure X} {f : X → ℝ} (hf : IsDensity μ f) :
    IsProbabilityMeasure (densityMeasure μ f) := by
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Filter.Eventually.of_forall hf.nonneg),
    hf.integral, ENNReal.ofReal_one]

/-- The extended forward loss, including the infinite penalty at an estimator zero. -/
noncomputable def forwardKL (μ : Measure X) (f q : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, klIntegrand (f x) (q x) ∂μ

theorem klIntegrand_nonneg_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) + b - a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, hb.le]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb h)
  rw [Real.log_div hb.ne' h.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha
  simp only [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at hmul
  linarith

theorem klIntegrand_eq_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klIntegrand a b = ENNReal.ofReal (a * (Real.log a - Real.log b) + b - a) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, klIntegrand, hb.le]
  simp [klIntegrand, not_le.mpr h, not_le.mpr hb, Real.log_div h.ne' hb.ne']

theorem measurable_klIntegrand {f q : X → ℝ} (hf : Measurable f) (hq : Measurable q) :
    Measurable (fun x => klIntegrand (f x) (q x)) := by
  unfold klIntegrand
  apply Measurable.ite (measurableSet_le hf measurable_const)
  · exact (hq.max measurable_const).ennreal_ofReal
  apply Measurable.ite (measurableSet_le hq measurable_const) measurable_const
  exact (((hf.mul ((hf.div hq).log)).add hq).sub hf).ennreal_ofReal

theorem forwardKL_eq_integral {μ : Measure X} {f q : X → ℝ} (hf : IsDensity μ f)
    (hq : IsDensity μ q) (hqpos : ∀ x, 0 < q x)
    (hlog : Integrable (fun x => f x * (Real.log (f x) - Real.log (q x))) μ) :
    forwardKL μ f q =
      ENNReal.ofReal (∫ x, f x * (Real.log (f x) - Real.log (q x)) ∂μ) := by
  unfold forwardKL
  simp_rw [klIntegrand_eq_ofReal (hf.nonneg _) (hqpos _)]
  let F := fun x => f x * (Real.log (f x) - Real.log (q x))
  change (∫⁻ x, ENNReal.ofReal ((F + q - f) x) ∂μ) = ENNReal.ofReal (∫ x, F x ∂μ)
  rw [← ofReal_integral_eq_lintegral_ofReal ((hlog.add hq.integrable).sub hf.integrable)
    (Filter.Eventually.of_forall fun x => klIntegrand_nonneg_term (hf.nonneg x) (hqpos x))]
  congr 1
  change (∫ x, ((F + q) x) - f x ∂μ) = _
  rw [integral_sub (hlog.add hq.integrable) hf.integrable]
  change (∫ x, F x + q x ∂μ) - (∫ x, f x ∂μ) = _
  rw [integral_add hlog hq.integrable, hf.integral, hq.integral, add_sub_cancel_right]

/-- Loss from the equally likely pair of a positive value and a zero value. -/
theorem pair_klIntegrand_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a * Real.log 2) ≤ klIntegrand a b + klIntegrand 0 b := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rcases hb.eq_or_lt with hb₀ | hbPos
  · simp [← hb₀, klIntegrand, not_le.mpr h]
  rw [klIntegrand_eq_ofReal ha hbPos, klIntegrand_eq_ofReal le_rfl hbPos,
    ← ENNReal.ofReal_add (klIntegrand_nonneg_term ha hbPos) (klIntegrand_nonneg_term le_rfl hbPos)]
  apply ENNReal.ofReal_le_ofReal
  have hdouble : 0 < 2*b := by positivity
  have hnon := klIntegrand_nonneg_term ha hdouble
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hbPos.ne'] at hnon
  nlinarith only [hnon]

section Smoothing

variable {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

/-- Normalize an upper bracket by its exact mass. -/
noncomputable def smoothCenter (δ : ℝ) (g : X → ℝ) (x : X) : ℝ := (g x + δ) / (1 + δ)

theorem smoothCenter_density (hg : IsDensity μ g) {δ : ℝ} (hδ : 0 < δ) :
    IsDensity μ (smoothCenter δ g) := by
  have hd : 0 < 1 + δ := by positivity
  refine ⟨(hg.measurable.add measurable_const).div_const _, fun x => ?_, ?_⟩
  · exact div_nonneg (add_nonneg (hg.nonneg x) hδ.le) hd.le
  unfold smoothCenter
  simp [integral_div, integral_add hg.integrable (integrable_const _), hg.integral, hd.ne']

theorem smoothCenter_floor (hg : IsDensity μ g) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    0 < δ / (1 + δ) ∧ δ / (1 + δ) ≤ smoothCenter δ g x := by
  have hd : 0 < 1 + δ := by positivity
  exact ⟨div_pos hδ hd, div_le_div_of_nonneg_right (le_add_of_nonneg_left (hg.nonneg x)) hd.le⟩

theorem le_smul_smoothCenter {δ : ℝ} (hδ : 0 < δ) (hcover : ∀ x, |f x - g x| ≤ δ) :
    ∀ x, f x ≤ (1 + δ) * smoothCenter δ g x := by
  intro x
  have hd : 0 < 1 + δ := by positivity
  unfold smoothCenter
  rw [mul_div_cancel₀ _ hd.ne']
  linarith [(abs_le.mp (hcover x)).2]

end Smoothing

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
