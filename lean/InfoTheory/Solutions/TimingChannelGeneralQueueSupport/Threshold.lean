import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialLikelihood
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set Filter

/-- Empty-start output gaps, as a measurable channel driven by service gaps. -/
noncomputable def fifoGapOutput {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  (fifoGapRun n 0 p.1 p.2).1

@[fun_prop] theorem fifoGapOutput_measurable (n : ℕ) :
    Measurable (fifoGapOutput (n := n)) :=
  ((fifoGapRun_measurable n).comp (measurable_const.prodMk measurable_id)).fst

/-- Empty-start output density averaged over the input ensemble. -/
noncomputable def fifoAverageDensity (a : ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, fifoGapDensity 0 x y ∂expVectorMeasure a n

theorem measurable_fifoGapDensity_zero (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fifoGapDensity 0 p.1 p.2) := by
  change Measurable ((fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
    fifoGapDensity p.1 p.2.1 p.2.2) ∘ (fun p => (0, p)))
  exact (fifoGapDensity_measurable n).comp (measurable_const.prodMk measurable_id)

theorem fifoAverageDensity_measurable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Measurable (fifoAverageDensity a (n := n)) := by
  let hp := expVectorMeasure_isProbabilityMeasure a ha n
  exact (measurable_fifoGapDensity_zero n).lintegral_prod_left'

private theorem lintegral_average_mul_test {A Y : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] {μ : Measure A} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (W : A → Y → ℝ≥0∞)
    (hW : Measurable (Function.uncurry W)) (F : Y → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, (∫⁻ x, W x y ∂μ) * F y ∂ν) =
      ∫⁻ x, ∫⁻ y, W x y * F y ∂ν ∂μ := by
  have hprod : Measurable (Function.uncurry (fun x y => W x y * F y)) :=
    hW.mul (hF.comp measurable_snd)
  calc
    _ = ∫⁻ y, ∫⁻ x, W x y * F y ∂μ ∂ν := by
      apply lintegral_congr
      intro y
      have hsection : Measurable (fun x => W x y) :=
        hW.comp (measurable_id.prodMk measurable_const)
      exact (lintegral_mul_const _ hsection).symm
    _ = _ := (lintegral_lintegral_swap hprod.aemeasurable).symm

theorem fifoAverageDensity_lintegral {a : ℝ} (ha : 0 < a) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, fifoAverageDensity a y * F y) =
      ∫⁻ x, ∫⁻ s, F (fifoGapRun n 0 x s).1 ∂expVectorMeasure 1 n ∂expVectorMeasure a n := by
  let hp := expVectorMeasure_isProbabilityMeasure a ha n
  calc
    _ = ∫⁻ x, ∫⁻ y, fifoGapDensity 0 x y * F y ∂volume ∂expVectorMeasure a n :=
      lintegral_average_mul_test (μ := expVectorMeasure a n) (ν := volume)
        (fifoGapDensity 0) (measurable_fifoGapDensity_zero n) F hF
    _ = _ := lintegral_congr fun x => (fifoGapDensity_lintegral n 0 x F hF).symm

theorem fifoAverageDensity_ae_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) :
    fifoAverageDensity a (n := n) ≤ᵐ[volume]
      fun y => (ENNReal.ofReal b)⁻¹ * exponentialVectorDensity a y := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (fifoAverageDensity_measurable ha n)
  intro S hS _
  let F : (Fin n → ℝ) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hDom := fifoGapRun_empty_lintegral_le ha hb hsum n F hF
  rw [← fifoAverageDensity_lintegral ha n F hF,
    exponentialVectorDensity_lintegral a ha n F hF] at hDom
  have hLeft : (∫⁻ y, fifoAverageDensity a y * F y) = ∫⁻ y in S, fifoAverageDensity a y := by
    rw [← lintegral_indicator hS]
    exact lintegral_congr fun y => by by_cases h : y ∈ S <;> simp [F, h]
  have hRight : (∫⁻ y, exponentialVectorDensity a y * F y) =
      ∫⁻ y in S, exponentialVectorDensity a y := by
    rw [← lintegral_indicator hS]
    exact lintegral_congr fun y => by by_cases h : y ∈ S <;> simp [F, h]
  rw [hLeft, hRight, ← lintegral_const_mul _ (exponentialVectorDensity_measurable a n)] at hDom
  exact hDom

/-- Trim the likelihood threshold to outputs where its reference density is
positive and the averaged likelihood is pointwise dominated. -/
def fifoThresholdSet (a b γ : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | exponentialVectorDensity a p.2 ≠ 0 ∧
    fifoAverageDensity a p.2 ≤ (ENNReal.ofReal b)⁻¹ * exponentialVectorDensity a p.2 ∧
    ENNReal.ofReal (Real.exp ((n : ℝ) * γ)) * exponentialVectorDensity a p.2 ≤
      fifoGapDensity 0 p.1 p.2}

theorem fifoThresholdSet_measurable {a : ℝ} (ha : 0 < a) (b γ : ℝ) (n : ℕ) :
    MeasurableSet (fifoThresholdSet a b γ n) := by
  have hg := (exponentialVectorDensity_measurable a n).comp
    (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ))
  have hG := (fifoAverageDensity_measurable ha n).comp
    (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ))
  exact (measurableSet_eq_fun hg measurable_const).compl.inter
    ((measurableSet_le hG (measurable_const.mul hg)).inter
      (measurableSet_le (measurable_const.mul hg) (measurable_fifoGapDensity_zero n)))

theorem fifoThresholdSet_false_le (a b γ : ℝ) (n : ℕ) (y : Fin n → ℝ) :
    expVectorMeasure a n {x | (x, y) ∈ fifoThresholdSet a b γ n} ≤
      (ENNReal.ofReal b)⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)) := by
  let E := {x | (x, y) ∈ fifoThresholdSet a b γ n}
  let U := ENNReal.ofReal (Real.exp ((n : ℝ) * γ))
  let g := exponentialVectorDensity a y
  let C := (ENNReal.ofReal b)⁻¹
  by_cases hy : g ≠ 0 ∧ fifoAverageDensity a y ≤ C * g
  · have hU0 : U ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hUt : U ≠ ⊤ := ENNReal.ofReal_ne_top
    have hgTop : g ≠ ⊤ := exponentialVectorDensity_ne_top _ _
    have hmeas : Measurable (fun x : Fin n → ℝ => fifoGapDensity 0 x y) := by
      change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        fifoGapDensity 0 p.1 p.2) ∘ (fun x => (x, y)))
      exact (measurable_fifoGapDensity_zero n).comp (measurable_id.prodMk measurable_const)
    have hE : E ⊆ {x | U * g ≤ fifoGapDensity 0 x y} := fun _ hx => hx.2.2
    have h := (mul_le_mul' (le_rfl : U * g ≤ U * g) (measure_mono hE)).trans
      ((mul_meas_ge_le_lintegral (μ := expVectorMeasure a n) hmeas (U * g)).trans hy.2)
    change expVectorMeasure a n E ≤ C / U
    refine (ENNReal.le_div_iff_mul_le (Or.inl hU0) (Or.inl hUt)).2 ?_
    refine (ENNReal.mul_le_mul_iff_left hy.1 hgTop).mp ?_
    calc
      _ = (U * g) * expVectorMeasure a n E := by ac_rfl
      _ ≤ _ := h
  · have hE : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hy ⟨hx.1, hx.2.1⟩
    change expVectorMeasure a n E ≤ C / U
    simp [hE]

theorem fifoAverageDensity_output_ae_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) (x : Fin n → ℝ) :
    ∀ᵐ s ∂expVectorMeasure 1 n, fifoAverageDensity a (fifoGapRun n 0 x s).1 ≤
      (ENNReal.ofReal b)⁻¹ * exponentialVectorDensity a (fifoGapRun n 0 x s).1 := by
  let B : Set (Fin n → ℝ) :=
    {y | ¬ fifoAverageDensity a y ≤ (ENNReal.ofReal b)⁻¹ * exponentialVectorDensity a y}
  have hB : MeasurableSet B :=
    (measurableSet_le (fifoAverageDensity_measurable ha n)
      (measurable_const.mul (exponentialVectorDensity_measurable a n))).compl
  have hB0 : volume B = 0 := ae_iff.mp (fifoAverageDensity_ae_le ha hb hsum n)
  let F : (Fin n → ℝ) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hB
  have hr : Measurable (fun s : Fin n → ℝ => (fifoGapRun n 0 x s).1) :=
    (fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id)
  have hEq := fifoGapDensity_lintegral n 0 x F hF
  have hL : (∫⁻ s, F (fifoGapRun n 0 x s).1 ∂expVectorMeasure 1 n) =
      expVectorMeasure 1 n ((fun s => (fifoGapRun n 0 x s).1) ⁻¹' B) := by
    change (∫⁻ s, (((fun s => (fifoGapRun n 0 x s).1) ⁻¹' B).indicator (fun _ => 1)) s
      ∂expVectorMeasure 1 n) = _
    rw [lintegral_indicator (hr hB), lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hR : (∫⁻ y, fifoGapDensity 0 x y * F y) = 0 := by
    have hae : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y ∉ B := by
      rw [ae_iff]
      simpa using hB0
    calc
      _ = ∫⁻ _, (0 : ℝ≥0∞) := lintegral_congr_ae (hae.mono fun y hy => by simp [F, hy])
      _ = _ := lintegral_zero
  exact ae_iff.mpr (hL.symm.trans (hEq.trans hR))

def fifoArrivalBad (a δ : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | a * ∑ i, x i < (1 - δ) * n}

def fifoServiceBad (δ : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {s | (1 + δ) * n < ∑ i, s i}

/-- The threshold miss probability is bounded by the two empirical-sum tails. -/
theorem fifoThresholdSet_miss_le {a b γ δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (hγ : γ ≤ -Real.log a - 2 * δ) (n : ℕ) :
    (∫⁻ x, expVectorMeasure 1 n {s | (x, (fifoGapRun n 0 x s).1) ∉ fifoThresholdSet a b γ n}
        ∂expVectorMeasure a n) ≤
      expVectorMeasure a n (fifoArrivalBad a δ n) + expVectorMeasure 1 n (fifoServiceBad δ n) := by
  let hS := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  let hA := expVectorMeasure_isProbabilityMeasure a ha n
  let A := fifoArrivalBad a δ n
  let S := fifoServiceBad δ n
  have hAmeas : MeasurableSet A := by
    unfold A fifoArrivalBad
    exact measurableSet_lt (by fun_prop) measurable_const
  let J : (Fin n → ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hJ : Measurable J := measurable_const.indicator hAmeas
  let u := expVectorMeasure 1 n S
  calc
    _ ≤ ∫⁻ x, (J x + u) ∂expVectorMeasure a n := by
      apply lintegral_mono
      intro x
      change expVectorMeasure 1 n {s | (x, (fifoGapRun n 0 x s).1) ∉
        fifoThresholdSet a b γ n} ≤ J x + u
      by_cases hx : x ∈ A
      · have h : expVectorMeasure 1 n {s | (x, (fifoGapRun n 0 x s).1) ∉
            fifoThresholdSet a b γ n} ≤ 1 :=
          (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        exact h.trans (by simp [J, hx])
      · simp only [J, indicator_of_notMem hx, zero_add]
        apply measure_mono_ae
        filter_upwards [expVectorMeasure_ae_pos 1 zero_lt_one n,
          fifoAverageDensity_output_ae_le ha hb hsum n x] with s hs hDom
        intro hmiss
        by_contra hn
        exact hmiss ⟨exponentialVectorDensity_run_pos ha hs, hDom,
          fifoGapDensity_ge_threshold ha hγ hs (le_of_not_gt hn) (le_of_not_gt hx)⟩
    _ = _ := by
      rw [lintegral_add_left hJ _, lintegral_const, measure_univ, mul_one]
      unfold J u
      rw [lintegral_indicator hAmeas, lintegral_const, one_mul, Measure.restrict_apply_univ]

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
