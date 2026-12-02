import InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.Solutions.NonparametricHolderKlRiskLogGap

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap
open InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap

local notation "unitInterval" => Set.Icc (0 : ℝ) 1

noncomputable def windowLeft (h t : ℝ) : ℝ := max 0 (min t (1 - h))

noncomputable def window (h t : ℝ) : Set ℝ :=
  Set.Icc (windowLeft h t) (windowLeft h t + h)

/-- Empirical density on a window of fixed width that shifts inwards near the endpoints. -/
noncomputable def windowEstimate {n : ℕ} (h : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, (window h t).indicator (fun _ => (1 : ℝ)) (x i)

theorem measurable_windowEstimate (n : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (@windowEstimate n h)) := by
  classical
  unfold windowEstimate Function.uncurry
  apply Measurable.mul measurable_const
  refine Finset.measurable_sum (f := fun i (p : (Fin n → ℝ) × ℝ) =>
    (window h p.2).indicator (fun _ => (1 : ℝ)) (p.1 i)) Finset.univ ?_
  intro i _
  let s : Set ((Fin n → ℝ) × ℝ) := {p | p.1 i ∈ window h p.2}
  have hv : Measurable (fun p : (Fin n → ℝ) × ℝ => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hl : Measurable (fun p : (Fin n → ℝ) × ℝ => windowLeft h p.2) := by
    unfold windowLeft
    fun_prop
  have hs : MeasurableSet s :=
    (measurableSet_le hl hv).inter (measurableSet_le hv (hl.add_const h))
  exact measurable_const.indicator hs

theorem windowEstimate_slice_measurable {n : ℕ} (h : ℝ) (x : Fin n → ℝ) :
    Measurable (windowEstimate h x) := by
  change Measurable (fun t : ℝ => Function.uncurry (@windowEstimate n h) (x, t))
  exact (measurable_windowEstimate n h).comp (measurable_const.prodMk measurable_id)

private theorem window_subset_unit {h t : ℝ} (hh : h ≤ 1) :
    window h t ⊆ unitInterval := by
  intro y hy
  have h0 : 0 ≤ windowLeft h t := le_max_left _ _
  have h1 : windowLeft h t ≤ 1 - h :=
    max_le (sub_nonneg.mpr hh) (min_le_right _ _)
  exact ⟨h0.trans hy.1, by linarith [hy.2]⟩

private theorem mem_window {h t : ℝ} (hh : 0 ≤ h) (ht : t ∈ unitInterval) :
    t ∈ window h t := by
  constructor
  · exact max_le ht.1 (min_le_left _ _)
  · rw [windowLeft]
    rcases le_total t (1 - h) with hle | hge
    · rw [min_eq_left hle]
      linarith [le_max_right (0 : ℝ) t]
    · rw [min_eq_right hge]
      linarith [le_max_right (0 : ℝ) (1 - h), ht.2]

private theorem abs_sub_le_width {h t y : ℝ} (hh : 0 ≤ h) (ht : t ∈ unitInterval)
    (hy : y ∈ window h t) : |y - t| ≤ h := by
  have ht' := mem_window hh ht
  exact abs_le.mpr ⟨by linarith [hy.1, ht'.2], by linarith [hy.2, ht'.1]⟩

private theorem volume_window {h t : ℝ} :
    volume (window h t) = ENNReal.ofReal h := by
  rw [window, Real.volume_Icc, add_sub_cancel_left]

/-- The target extended by zero, so its point values outside the prescribed interval are immaterial. -/
noncomputable def supportedDensity (f : ℝ → ℝ) : ℝ → ℝ := unitInterval.indicator f

theorem measurable_supportedDensity {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    Measurable (supportedDensity f) := by
  classical
  have h := (lipschitzDensity_continuousOn hf).measurable_piecewise
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (0 : ℝ)) unitIntervalᶜ)
    measurableSet_Icc
  convert h using 1
  ext y
  by_cases hy : y ∈ unitInterval <;> simp [supportedDensity, Set.piecewise, hy]

private theorem supportedDensity_nonneg {f : ℝ → ℝ} (hf : IsLipschitzDensity f) (t : ℝ) :
    0 ≤ supportedDensity f t :=
  Set.indicator_nonneg (fun x hx => hf.1 x hx) _

private theorem supportedDensity_integrable {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    Integrable (supportedDensity f) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr (lipschitzDensity_integrableOn hf)

noncomputable def densityLaw (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (supportedDensity f t))

theorem densityLaw_isProbabilityMeasure {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    IsProbabilityMeasure (densityLaw f) := by
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (supportedDensity_integrable hf)
      (Filter.Eventually.of_forall (supportedDensity_nonneg hf)),
    supportedDensity, integral_indicator measurableSet_Icc, hf.2.2, ENNReal.ofReal_one]

noncomputable def sampleLaw (n : ℕ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => densityLaw f)

theorem sampleLaw_isProbabilityMeasure (n : ℕ) {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    IsProbabilityMeasure (sampleLaw n f) := by
  let _ := densityLaw_isProbabilityMeasure hf
  unfold sampleLaw
  infer_instance

private theorem sampleLaw_withDensity (n : ℕ) {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    sampleLaw n f = volume.withDensity
      (fun x : Fin n → ℝ => ∏ i : Fin n, ENNReal.ofReal (supportedDensity f (x i))) := by
  classical
  let _ := densityLaw_isProbabilityMeasure hf
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi (i : Fin n) : Integrable (supportedDensity f) (volume.restrict (s i)) :=
    (supportedDensity_integrable hf).restrict
  have hμ : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi s) =
      Measure.pi (fun i : Fin n => (volume : Measure ℝ).restrict (s i)) :=
    Measure.restrict_pi_pi _ _
  change (∫⁻ a : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal (supportedDensity f (a i))
    ∂volume.restrict (Set.univ.pi s)) = _
  simp_rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => supportedDensity_nonneg hf _)]
  rw [hμ, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => supportedDensity_nonneg hf _),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (supportedDensity_nonneg hf))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [densityLaw, withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i)
      (Filter.Eventually.of_forall (supportedDensity_nonneg hf))]

theorem sampleLaw_lintegral (n : ℕ) {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    {r : (Fin n → ℝ) → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ x, r x ∂sampleLaw n f =
      ∫⁻ x in Set.univ.pi (fun _ : Fin n => unitInterval),
        ENNReal.ofReal (∏ i : Fin n, f (x i)) * r x := by
  classical
  rw [sampleLaw_withDensity n hf]
  have hm : Measurable (fun x : Fin n → ℝ =>
      ∏ i : Fin n, ENNReal.ofReal (supportedDensity f (x i))) := by
    apply Finset.measurable_prod
    intro i _
    exact ENNReal.measurable_ofReal.comp ((measurable_supportedDensity hf).comp
      (measurable_pi_apply i))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable hr.aemeasurable,
    ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  apply lintegral_congr
  intro x
  change (∏ i : Fin n, ENNReal.ofReal (supportedDensity f (x i))) * r x = _
  by_cases hx : x ∈ Set.univ.pi (fun _ : Fin n => unitInterval)
  · rw [Set.indicator_of_mem hx,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hf.1 _ (hx i trivial))]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [supportedDensity, hx i trivial]
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show ENNReal.ofReal (supportedDensity f (x i)) = 0 by simp [supportedDensity, hi]), zero_mul]


private theorem windowEstimate_bounds {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (x : Fin n → ℝ) (t : ℝ) : windowEstimate h x t ∈ Set.Icc 0 h⁻¹ := by
  classical
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs0 : 0 ≤ ∑ i : Fin n, (window h t).indicator (fun _ => (1 : ℝ)) (x i) :=
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hs1 : ∑ i : Fin n, (window h t).indicator (fun _ => (1 : ℝ)) (x i) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        by_cases hx : x i ∈ window h t <;> simp [hx]
      _ = _ := by simp
  refine ⟨mul_nonneg (by positivity) hs0, ?_⟩
  calc
    windowEstimate h x t ≤ ((n : ℝ) * h)⁻¹ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    _ = h⁻¹ := by field_simp

theorem windowEstimate_sq_integrableOn {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : IsLipschitzDensity f) (x : Fin n → ℝ) :
    IntegrableOn (fun t => (f t - windowEstimate h x t) ^ 2) unitInterval volume := by
  have hf0 : Measurable (fun t => (supportedDensity f t - windowEstimate h x t) ^ 2) :=
    ((measurable_supportedDensity hf).sub (windowEstimate_slice_measurable h x)).pow_const _
  have hfinite : volume unitInterval < ⊤ := by simp [Real.volume_Icc]
  have hbound : ∀ᵐ t ∂(volume.restrict unitInterval),
      ‖(supportedDensity f t - windowEstimate h x t) ^ 2‖ ≤ (3 / 2 + h⁻¹) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hc := windowEstimate_bounds hn hh x t
    have hf_lower := hf.1 t ht
    have hf_upper := lipschitzDensity_le_three_halves hf ht
    have hsum : |f t - windowEstimate h x t| ≤ 3 / 2 + h⁻¹ :=
      abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1, inv_nonneg.mpr hh.le]⟩
    rw [supportedDensity, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (f t - windowEstimate h x t),
      sq_abs (f t - windowEstimate h x t)]
  apply Integrable.congr
    ((integrableOn_const hfinite.ne).mono' hf0.aestronglyMeasurable hbound)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp [supportedDensity, ht]

private theorem densityLaw_window_toReal {f : ℝ → ℝ} (hf : IsLipschitzDensity f) {h t : ℝ}
    (hh : h ≤ 1) :
    (densityLaw f (window h t)).toReal = ∫ y in window h t, f y := by
  rw [densityLaw, withDensity_apply (s := window h t) _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (supportedDensity_integrable hf).restrict
        (Filter.Eventually.of_forall (supportedDensity_nonneg hf)),
      ENNReal.toReal_ofReal (integral_nonneg (supportedDensity_nonneg hf))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (window h t))] with y hy
  simp [supportedDensity, window_subset_unit hh hy]

private theorem densityLaw_window_bounds {f : ℝ → ℝ} (hf : IsLipschitzDensity f) {h t : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (ht : t ∈ unitInterval) :
    let p := (densityLaw f (window h t)).toReal
    (f t - h) * h ≤ p ∧ p ≤ (f t + h) * h ∧ p ≤ (3 / 2) * h := by
  dsimp only
  rw [densityLaw_window_toReal hf hh₁]
  have hfin : volume (window h t) ≠ ⊤ := by rw [volume_window]; exact ENNReal.ofReal_ne_top
  have hconst (c : ℝ) : ∫ _ in window h t, c = c * h := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, volume_window,
      ENNReal.toReal_ofReal hh, smul_eq_mul, mul_comm]
  have hf_int : IntegrableOn f (window h t) volume :=
    (lipschitzDensity_integrableOn hf).mono_set (window_subset_unit hh₁)
  have hlip {y : ℝ} (hy : y ∈ window h t) : |f y - f t| ≤ h :=
    (hf.2.1 _ (window_subset_unit hh₁ hy) _ ht).trans (abs_sub_le_width hh ht hy)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hconst]
    apply integral_mono_ae (integrableOn_const hfin) hf_int
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (window h t))] with y hy
    linarith [(abs_le.mp (hlip hy)).1]
  · rw [← hconst]
    apply integral_mono_ae hf_int (integrableOn_const hfin)
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (window h t))] with y hy
    linarith [(abs_le.mp (hlip hy)).2]
  · rw [← hconst]
    apply integral_mono_ae hf_int (integrableOn_const hfin)
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (window h t))] with y hy
    exact lipschitzDensity_le_three_halves hf (window_subset_unit hh₁ hy)

set_option maxHeartbeats 800000 in
private theorem windowEstimate_mean_variance {n : ℕ} (hn : 0 < n) {h t : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    (ht : t ∈ unitInterval) :
    (∫ x, windowEstimate h x t ∂sampleLaw n f) =
        (densityLaw f (window h t)).toReal / h ∧
    variance (fun x => windowEstimate h x t) (sampleLaw n f) ≤
        (3 / 2) / ((n : ℝ) * h) := by
  classical
  let _ := densityLaw_isProbabilityMeasure hf
  let μ := densityLaw f
  let ν := sampleLaw n f
  let _ : IsProbabilityMeasure μ := densityLaw_isProbabilityMeasure hf
  let _ : IsProbabilityMeasure ν := by unfold ν sampleLaw; infer_instance
  let A := window h t
  let p := (μ A).toReal
  let ψ : ℝ → ℝ := A.indicator (fun _ => 1)
  let count : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, ψ (x i)
  let raw : (Fin n → ℝ) → ℝ := fun x => windowEstimate h x t
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hψm : Measurable ψ := measurable_const.indicator measurableSet_Icc
  have hψb : ∀ y, ψ y ∈ Set.Icc 0 1 := fun y => by
    by_cases hy : y ∈ A <;> simp [ψ, hy]
  have hψlp : MemLp ψ 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall hψb) hψm.aestronglyMeasurable 2
  have hψmean : ∫ y, ψ y ∂μ = p := by
    change (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂μ) = p
    rw [integral_indicator (show MeasurableSet A by exact measurableSet_Icc), integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  have hψvar : variance ψ μ ≤ p := by
    have hv := variance_le_sub_mul_sub (μ := μ) (X := ψ)
      (Filter.Eventually.of_forall hψb) hψm.aemeasurable
    rw [hψmean] at hv
    nlinarith [sq_nonneg p]
  have hcoord (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ => x i) ν μ :=
    measurePreserving_eval (fun _ : Fin n => densityLaw f) i
  have hterm (i : Fin n) : Integrable (fun x : Fin n → ℝ => ψ (x i)) ν :=
    (hψlp.comp_measurePreserving (hcoord i)).integrable (by norm_num)
  have hterm_mean (i : Fin n) : ∫ x : Fin n → ℝ, ψ (x i) ∂ν = p := by
    rw [← hψmean, ← (hcoord i).map_eq, integral_map (measurable_pi_apply i).aemeasurable]
    rw [(hcoord i).map_eq]
    exact hψm.aestronglyMeasurable
  have hrawm : Measurable raw :=
    show Measurable (fun x : Fin n → ℝ => Function.uncurry (@windowEstimate n h) (x, t)) from
      (measurable_windowEstimate n h).comp (measurable_id.prodMk measurable_const)
  have hraw_mean : ∫ x, raw x ∂ν = p / h := by
    change ∫ x, ((n : ℝ) * h)⁻¹ * count x ∂ν = _
    rw [integral_const_mul, show (∫ x, count x ∂ν) = (n : ℝ) * p by
      unfold count
      rw [integral_finsetSum _ (fun i _ => hterm i)]
      simp [hterm_mean]]
    field_simp
  have hcount_var : variance count ν = (n : ℝ) * variance ψ μ := by
    have hvar := variance_sum_pi (μ := fun _ : Fin n => μ)
      (X := fun _ : Fin n => ψ) (fun _ => hψlp)
    have hcount : (∑ i : Fin n, fun x : Fin n → ℝ => ψ (x i)) = count := by
      funext x
      simp only [Finset.sum_apply, count]
    rw [hcount] at hvar
    simpa only [ν, sampleLaw, μ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hvar
  have hraw_var : variance raw ν ≤ (3 / 2) / ((n : ℝ) * h) := by
    change variance (fun x => ((n : ℝ) * h)⁻¹ * count x) ν ≤ _
    rw [variance_const_mul, hcount_var]
    have hp := (densityLaw_window_bounds hf hh.le hh₁ ht).2.2
    change p ≤ (3 / 2) * h at hp
    have h1 : (n : ℝ) * variance ψ μ ≤ (n : ℝ) * ((3 / 2) * h) :=
      mul_le_mul_of_nonneg_left (hψvar.trans hp) hn'.le
    calc
      _ ≤ (((n : ℝ) * h)⁻¹) ^ 2 * ((n : ℝ) * ((3 / 2) * h)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by field_simp
  exact ⟨hraw_mean, hraw_var⟩

private theorem meanSquaredError_le_of_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (raw : Ω → ℝ) (target bias varBound : ℝ)
    (hraw : MemLp raw 2 μ) (hbias_nonneg : 0 ≤ bias)
    (hbias : |(∫ x, raw x ∂μ) - target| ≤ bias)
    (hvar : variance raw μ ≤ varBound) :
    (∫⁻ x, ENNReal.ofReal ((target - raw x) ^ 2) ∂μ) ≤
      ENNReal.ofReal (bias ^ 2 + varBound) := by
  let err : Ω → ℝ := fun x => target - raw x
  have herr : MemLp err 2 μ := (memLp_const target).sub hraw
  change (∫⁻ x, ENNReal.ofReal (err x ^ 2) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal herr.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (err x))]
  apply ENNReal.ofReal_le_ofReal
  have heq := variance_eq_sub herr
  change variance (fun x => target - raw x) μ =
    (∫ x, err x ^ 2 ∂μ) - (∫ x, err x ∂μ) ^ 2 at heq
  rw [variance_const_sub hraw.aestronglyMeasurable] at heq
  have hm : (∫ x, err x ∂μ) = target - ∫ x, raw x ∂μ := by
    change (∫ x, target - raw x ∂μ) = _
    rw [integral_sub (integrable_const _) (hraw.integrable one_le_two), integral_const]
    simp
  rw [hm] at heq
  let z : ℝ := (∫ x, raw x ∂μ) - target
  have hbias' : |z| ≤ bias := hbias
  have hp := mul_nonneg (sub_nonneg.mpr hbias') (add_nonneg hbias_nonneg (abs_nonneg z))
  have hsq : z ^ 2 ≤ bias ^ 2 := by nlinarith only [hp, sq_abs z]
  have hs : (target - ∫ x, raw x ∂μ) ^ 2 ≤ bias ^ 2 := by
    calc
      _ = z ^ 2 := by unfold z; ring
      _ ≤ _ := hsq
  linarith only [heq, hvar, hs]

/-- The fixed-location mean-square bound under the genuine product sampling law. -/
theorem windowEstimate_point_lintegral_le {n : ℕ} (hn : 0 < n) {h t : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    (ht : t ∈ unitInterval) :
    ∫⁻ x, ENNReal.ofReal ((f t - windowEstimate h x t) ^ 2) ∂sampleLaw n f ≤
      ENNReal.ofReal (h ^ 2 + (3 / 2) / ((n : ℝ) * h)) := by
  let _ := sampleLaw_isProbabilityMeasure n hf
  let ν := sampleLaw n f
  let raw : (Fin n → ℝ) → ℝ := fun x => windowEstimate h x t
  let p := (densityLaw f (window h t)).toReal
  have hrawm : Measurable raw :=
    show Measurable (fun x : Fin n → ℝ => Function.uncurry (@windowEstimate n h) (x, t)) from
      (measurable_windowEstimate n h).comp (measurable_id.prodMk measurable_const)
  obtain ⟨hraw_mean, hraw_var⟩ := windowEstimate_mean_variance hn hh hh₁ hf ht
  change (∫ x, raw x ∂ν) = p / h at hraw_mean
  change variance raw ν ≤ _ at hraw_var
  have hrawlp : MemLp raw 2 ν :=
    memLp_of_bounded (Filter.Eventually.of_forall fun x => windowEstimate_bounds hn hh x t)
      hrawm.aestronglyMeasurable 2
  obtain ⟨hpl, hpu, _⟩ := densityLaw_window_bounds hf hh.le hh₁ ht
  change (f t - h) * h ≤ p at hpl
  change p ≤ (f t + h) * h at hpu
  have hbias : |p / h - f t| ≤ h := abs_le.mpr
    ⟨by linarith [(le_div_iff₀ hh).mpr hpl], by linarith [(div_le_iff₀ hh).mpr hpu]⟩
  exact meanSquaredError_le_of_variance ν raw (f t) h _ hrawlp hh.le
    (by rw [hraw_mean]; exact hbias) hraw_var

end InfoTheory.Solutions.NonparametricHolderKlRiskLogGap
