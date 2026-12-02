import InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.NonparametricHolderKlRiskLogGap

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap
open InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap

local notation "unitInterval" => Set.Icc (0 : ℝ) 1

/-- Normalization gives a common positive lower bound for the frozen class. -/
theorem one_half_le_lipschitzDensity {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    {x : ℝ} (hx : x ∈ unitInterval) : 1 / 2 ≤ f x := by
  have h_reflect : IsLipschitzDensity (fun y => 2 - f y) := by
    refine ⟨fun y hy => ?_, fun y hy z hz => ?_, ?_⟩
    · linarith [lipschitzDensity_le_three_halves hf hy]
    · have h : (2 - f y) - (2 - f z) = f z - f y := by ring
      rw [h, abs_sub_comm y z]
      exact hf.2.1 z hz y hy
    · rw [integral_sub
        (integrableOn_const (measure_Icc_lt_top.ne) :
          IntegrableOn (fun _ : ℝ => (2 : ℝ)) unitInterval volume)
        (lipschitzDensity_integrableOn hf), hf.2.2]
      norm_num
  have h_upper := lipschitzDensity_le_three_halves h_reflect hx
  change 2 - f x ≤ 3 / 2 at h_upper
  linarith

noncomputable def clip (z : ℝ) : ℝ := max (1 / 2) (min (3 / 2) z)

private theorem clip_lower (z : ℝ) : 1 / 2 ≤ clip z := le_max_left _ _

private theorem clip_upper (z : ℝ) : clip z ≤ 3 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem clip_measurable : Measurable clip :=
  measurable_const.max (measurable_const.min measurable_id)

private theorem sq_sub_clip_le {a b : ℝ} (ha₀ : 1 / 2 ≤ a) (ha₁ : a ≤ 3 / 2) :
    (a - clip b) ^ 2 ≤ (a - b) ^ 2 := by
  by_cases hb₀ : b < 1 / 2
  · rw [clip, min_eq_right (by linarith : b ≤ 3 / 2), max_eq_left hb₀.le]
    apply pow_le_pow_left₀ (sub_nonneg.mpr ha₀) (by linarith) 2
  by_cases hb₁ : 3 / 2 < b
  · rw [clip, min_eq_left hb₁.le, max_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 3 / 2)]
    have h := pow_le_pow_left₀ (sub_nonneg.mpr ha₁) (show 3 / 2 - a ≤ b - a by linarith) 2
    simpa only [← neg_sub a, neg_sq] using h
  have hb₀' : 1 / 2 ≤ b := le_of_not_gt hb₀
  have hb₁' : b ≤ 3 / 2 := le_of_not_gt hb₁
  rw [clip, min_eq_right hb₁', max_eq_right hb₀']

private theorem integrableOn_clip {g : ℝ → ℝ} (hg : Measurable g) :
    IntegrableOn (fun t => clip (g t)) unitInterval volume := by
  apply Integrable.of_bound (clip_measurable.comp hg).aestronglyMeasurable (3 / 2)
  filter_upwards with t
  change |clip (g t)| ≤ (3 : ℝ) / 2
  rw [abs_of_nonneg (by linarith [clip_lower (g t)])]
  exact clip_upper _

private theorem integral_clip_pos {g : ℝ → ℝ} (hg : Measurable g) :
    0 < ∫ t in unitInterval, clip (g t) := by
  have hle : (∫ _ : ℝ in unitInterval, (1 : ℝ) / 2) ≤ ∫ t in unitInterval, clip (g t) :=
    integral_mono_ae (integrableOn_const measure_Icc_lt_top.ne)
      (integrableOn_clip hg) (ae_of_all _ fun t => clip_lower (g t))
  simp at hle
  linarith

/-- Clip to the common pointwise range of the model and divide by the resulting mass. -/
noncomputable def normalizedClip (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  clip (g t) / (∫ u in unitInterval, clip (g u))

theorem normalizedClip_valid {n : ℕ} (raw : (Fin n → ℝ) → ℝ → ℝ)
    (hraw : Measurable (Function.uncurry raw)) :
    IsValidDensityEstimator n (fun x => normalizedClip (raw x)) := by
  have hclip : Measurable (fun p : (Fin n → ℝ) × ℝ => clip (raw p.1 p.2)) :=
    clip_measurable.comp hraw
  have hmass : Measurable (fun x => ∫ u in unitInterval, clip (raw x u)) :=
    (hclip.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict unitInterval)).measurable
  refine ⟨hclip.div (hmass.comp measurable_fst), fun x => ?_⟩
  have hx : Measurable (raw x) := hraw.comp (measurable_const.prodMk measurable_id)
  have hpos := integral_clip_pos hx
  refine ⟨fun t _ => div_nonneg (by linarith [clip_lower (raw x t)]) hpos.le, ?_⟩
  unfold normalizedClip
  rw [integral_div, div_self hpos.ne']

private theorem real_kl_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) + b - a := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h := mul_le_mul_of_nonneg_left hlog ha.le
  have hmul : a * (b / a) = b := by field_simp
  rw [Real.log_div hb.ne' ha.ne'] at h
  simp only [mul_sub, mul_one, hmul] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

private theorem real_kl_le_twice_sq (a b : ℝ) (ha : 0 < a) (hb : 1 / 2 ≤ b) :
    a * Real.log (a / b) + b - a ≤ 2 * (a - b) ^ 2 := by
  have hbPos : 0 < b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hbPos)
  have h := mul_le_mul_of_nonneg_left hlog ha.le
  have hinv : 1 / b ≤ 2 := (div_le_iff₀ hbPos).2 (by linarith)
  calc
    _ ≤ a * (a / b - 1) + b - a := by linarith
    _ = (a - b) ^ 2 / b := by field_simp; ring
    _ ≤ _ := by
      simpa only [mul_comm (2 : ℝ), mul_one_div] using
        (mul_le_mul_of_nonneg_left hinv (sq_nonneg (a - b)))

/-- Dividing the clipped estimate by its mass cannot increase its integrated
generalized KL expression. Forward KL is thus at most twice the samplewise
integrated squared error of the raw estimate. -/
theorem klDivDensity_normalizedClip_le {f g : ℝ → ℝ}
    (hf : IsLipschitzDensity f) (hg : Measurable g)
    (hsq : IntegrableOn (fun t => (f t - g t) ^ 2) unitInterval volume) :
    klDivDensity f (normalizedClip g) ≤
      ENNReal.ofReal (2 * ∫ t in unitInterval, (f t - g t) ^ 2) := by
  let A := ∫ t in unitInterval, clip (g t)
  let upper : ℝ → ℝ := fun t =>
    2 * (f t - g t) ^ 2 + f t * (A - 1) + clip (g t) * (1 / A - 1)
  have hA : 0 < A := integral_clip_pos hg
  have hlog := Real.log_le_sub_one_of_pos hA
  have hbound (t : ℝ) (ht : t ∈ unitInterval) :
      0 ≤ upper t ∧ klIntegrand (f t) (normalizedClip g t) ≤ ENNReal.ofReal (upper t) := by
    let a := f t
    let b := clip (g t)
    have ha₀ : 1 / 2 ≤ a := one_half_le_lipschitzDensity hf ht
    have ha₁ : a ≤ 3 / 2 := lipschitzDensity_le_three_halves hf ht
    have ha : 0 < a := by linarith
    have hb₀ : 1 / 2 ≤ b := clip_lower _
    have hb : 0 < b := by linarith
    have hgb : 0 < b / A := div_pos hb hA
    have heq : a / (b / A) = (a / b) * A := by field_simp
    have hnorm : a * Real.log (a / (b / A)) + b / A - a =
        (a * Real.log (a / b) + b - a) + a * Real.log A + b * (1 / A - 1) := by
      rw [heq, Real.log_mul (div_ne_zero ha.ne' hb.ne') hA.ne']
      ring
    have hmain : a * Real.log (a / (b / A)) + b / A - a ≤ upper t := by
      rw [hnorm]
      have hkl := real_kl_le_twice_sq a b ha hb₀
      have hclip := sq_sub_clip_le (b := g t) ha₀ ha₁
      have hmul := mul_le_mul_of_nonneg_left hlog ha.le
      change (a * Real.log (a / b) + b - a) + a * Real.log A + b * (1 / A - 1) ≤
        2 * (a - g t) ^ 2 + a * (A - 1) + b * (1 / A - 1)
      linarith
    refine ⟨(real_kl_nonneg a _ ha hgb).trans hmain, ?_⟩
    change klIntegrand a (b / A) ≤ _
    simpa only [klIntegrand, ite_eq_right (not_le.mpr ha), ite_eq_right (not_le.mpr hgb)] using
      ENNReal.ofReal_le_ofReal hmain
  have hsq₂ := hsq.const_mul 2
  have hfA := (lipschitzDensity_integrableOn hf).mul_const (A - 1)
  have hgA := (integrableOn_clip hg).mul_const (1 / A - 1)
  have hsum : IntegrableOn (fun t => 2 * (f t - g t) ^ 2 + f t * (A - 1))
      unitInterval volume := hsq₂.add hfA
  have hupper : IntegrableOn upper unitInterval volume := hsum.add hgA
  have hnonneg : ∀ᵐ t ∂(volume.restrict unitInterval), 0 ≤ upper t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hbound t ht).1
  unfold klDivDensity
  calc
    _ ≤ ∫⁻ t in unitInterval, ENNReal.ofReal (upper t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hbound t ht).2
    _ = ENNReal.ofReal (∫ t in unitInterval, upper t) :=
      (ofReal_integral_eq_lintegral_ofReal hupper hnonneg).symm
    _ = _ := by
      congr 1
      unfold upper
      rw [integral_add hsum hgA, integral_add hsq₂ hfA, integral_const_mul,
        integral_mul_const, integral_mul_const, hf.2.2]
      change 2 * (∫ t in unitInterval, (f t - g t) ^ 2) + 1 * (A - 1) +
        A * (1 / A - 1) = _
      field_simp
      ring

/-- Transfer a pointwise mean squared error bound to the frozen sampling rule
using a common product law. The upper envelope is measurable even when the
target density is only assumed measurable on the unit interval. -/
theorem expectedKlRisk_normalizedClip_le {n : ℕ} {f : ℝ → ℝ}
    {raw : (Fin n → ℝ) → ℝ → ℝ} (hf : IsLipschitzDensity f)
    (hraw : Measurable (Function.uncurry raw))
    (hsq : ∀ x, IntegrableOn (fun t => (f t - raw x t)^2) unitInterval volume)
    (f0 : ℝ → ℝ) (hf0 : Measurable f0) (heq : Set.EqOn f0 f unitInterval)
    (μ : Measure (Fin n → ℝ)) [SFinite μ]
    (hbridge : ∀ {r : (Fin n → ℝ) → ℝ≥0∞}, Measurable r →
      (∫⁻ x, r x ∂μ) = ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => unitInterval),
        ENNReal.ofReal (∏ i, f (x i)) * r x)
    (C : ℝ≥0∞)
    (hpt : ∀ t ∈ unitInterval, (∫⁻ x, ENNReal.ofReal ((f t - raw x t)^2) ∂μ) ≤ C) :
    expectedKlRisk n f (fun x => normalizedClip (raw x)) ≤ 2 * C := by
  let mse (x : Fin n → ℝ) (t : ℝ) := ENNReal.ofReal ((f0 t - raw x t)^2)
  have hmse : Measurable (Function.uncurry mse) :=
    (((hf0.comp measurable_snd).sub hraw).pow_const (2 : ℕ)).ennreal_ofReal
  let r : (Fin n → ℝ) → ℝ≥0∞ := fun x => ∫⁻ t in unitInterval, mse x t
  have hr : Measurable r := hmse.lintegral_prod_right' (ν := volume.restrict unitInterval)
  have hper (x : Fin n → ℝ) : klDivDensity f (normalizedClip (raw x)) ≤ 2 * r x := by
    have hrawx : Measurable (raw x) := hraw.comp (measurable_const.prodMk measurable_id)
    have h := klDivDensity_normalizedClip_le hf hrawx (hsq x)
    have hsqNonneg : 0 ≤ᵐ[volume.restrict unitInterval] fun t => (f t - raw x t)^2 :=
      ae_of_all _ fun t => sq_nonneg _
    have he : r x = ENNReal.ofReal (∫ t in unitInterval, (f t - raw x t)^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hsq x) hsqNonneg]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [mse, heq ht]
    rw [he]
    exact h.trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  have hmean : (∫⁻ x, r x ∂μ) ≤ C := by
    change (∫⁻ x : Fin n → ℝ, (∫⁻ t : ℝ in unitInterval, mse x t) ∂μ) ≤ C
    rw [lintegral_lintegral_swap hmse.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : ℝ in unitInterval, C := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [mse, heq ht] using hpt t ht
      _ = C := by simp [lintegral_const, Real.volume_Icc]
  unfold expectedKlRisk
  calc
    _ ≤ ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => unitInterval),
        ENNReal.ofReal (∏ i, f (x i)) * (2 * r x) := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (∏ i, f (x i)) * klDivDensity f (normalizedClip (raw x)) ≤
        ENNReal.ofReal (∏ i, f (x i)) * (2 * r x)
      exact mul_le_mul' le_rfl (hper x)
    _ = ∫⁻ x, 2 * r x ∂μ := (hbridge (measurable_const.mul hr)).symm
    _ = 2 * ∫⁻ x, r x ∂μ := lintegral_const_mul _ hr
    _ ≤ _ := by gcongr

end InfoTheory.Solutions.NonparametricHolderKlRiskLogGap
