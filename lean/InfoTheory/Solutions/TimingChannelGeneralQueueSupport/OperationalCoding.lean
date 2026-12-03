import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ContinuousCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.Threshold
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.AsymptoticCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.GenericServiceDensity

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set Filter
open InfoTheory.Problems.TimingChannelGeneralQueue

/-- The frozen operational code predicate at rate one half and unit service rate,
with a specified number of messages and positive block size. -/
def HasUnitFifoCode (n M : ℕ) (ε : ℝ) : Prop :=
  ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M),
    Measurable dec ∧
    (∀ m : Fin M, ∀ i : Fin n, 0 ≤ enc m i) ∧
    (∀ m : Fin M, ∀ i j : Fin n, i ≤ j → enc m i ≤ enc m j) ∧
    (∑ m : Fin M, ∫⁻ s : Fin n → ℝ, ENNReal.ofReal
      (lastDeparture n (enc m) s * ∏ i : Fin n, unitExponentialService.pdf (s i))) ≤
      ENNReal.ofReal ((M : ℝ) * ((n : ℝ) / (1/2))) ∧
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, (∫⁻ s : Fin n → ℝ,
        if dec (lindleyDepartures n (enc m) s) ≠ m
        then ENNReal.ofReal (∏ i : Fin n, unitExponentialService.pdf (s i)) else 0).toReal ≤ ε

private theorem unitDensity_prod {n : ℕ} (s : Fin n → ℝ) :
    exponentialVectorDensity 1 s = ENNReal.ofReal (∏ i, unitExponentialService.pdf (s i)) :=
  exponentialDensity_one_prod s

private noncomputable def fifoDuration (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i) ∂expVectorMeasure 1 n

private theorem exact_fifoDuration (n : ℕ) (x : Fin n → ℝ) :
    fifoDuration n x = ∫⁻ s, ENNReal.ofReal
      (lastDeparture n (gapEpochs x) s * ∏ i, unitExponentialService.pdf (s i)) := by
  have hm : Measurable (fun s : Fin n → ℝ => ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i)) :=
    (by fun_prop : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (∑ i, y i)).comp
      ((fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id))
  rw [fifoDuration, exponentialVectorDensity_lintegral 1 zero_lt_one n _ hm]
  exact lintegral_congr fun s => by
    rw [unitDensity_prod, ← lastDeparture_fifoGapRun_zero, mul_comm,
      ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => unitExponentialService.nonneg (s i))]

private theorem exact_fifoError {n M : ℕ} (x : Fin n → ℝ) (decode : (Fin n → ℝ) → Fin M)
    (hdecode : Measurable decode) (m : Fin M) :
    expVectorMeasure 1 n {s | decode (fifoGapRun n 0 x s).1 ≠ m} =
      ∫⁻ s : Fin n → ℝ,
        if decode (epochGaps (lindleyDepartures n (gapEpochs x) s)) ≠ m
        then ENNReal.ofReal (∏ i : Fin n, unitExponentialService.pdf (s i)) else 0 := by
  let E := {s | decode (fifoGapRun n 0 x s).1 ≠ m}
  have hr : Measurable (fun s : Fin n → ℝ => (fifoGapRun n 0 x s).1) :=
    (fifoGapOutput_measurable n).comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := (measurableSet_eq_fun (hdecode.comp hr) measurable_const).compl
  let F : (Fin n → ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hE
  change expVectorMeasure 1 n E = _
  calc
    _ = ∫⁻ s, F s ∂expVectorMeasure 1 n := by
      change expVectorMeasure 1 n E =
        ∫⁻ s, E.indicator (fun _ => 1) s ∂expVectorMeasure 1 n
      rw [lintegral_indicator hE, lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ = ∫⁻ s, exponentialVectorDensity 1 s * F s :=
      exponentialVectorDensity_lintegral 1 zero_lt_one n F hF
    _ = _ := by
      apply lintegral_congr
      intro s
      rw [← gapEpochs_fifoGapRun_zero, epochGaps_gapEpochs, unitDensity_prod]
      by_cases h : decode (fifoGapRun n 0 x s).1 ≠ m <;> simp [F, E, h]

/-- Finite-block achievability from a strict normalized deadline/error budget. -/
theorem unitFifoCode_of_slack {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {a b γ δ ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 1) (hε : 0 < ε)
    (hγ : γ ≤ -Real.log a - 2 * δ)
    (hSlack :
      ENNReal.ofReal ((n : ℝ) / a + 1 / b) / ENNReal.ofReal ((n : ℝ) / (1/2)) +
        ((expVectorMeasure a n (fifoArrivalBad a δ n) +
          expVectorMeasure 1 n (fifoServiceBad δ n)) +
          ((M - 1 : ℕ) : ℝ≥0∞) *
            ((ENNReal.ofReal b)⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) /
          ENNReal.ofReal ε < 1) :
    HasUnitFifoCode n M ε := by
  let hA := expVectorMeasure_isProbabilityMeasure a ha n
  let hS := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  have hD : 0 < (n : ℝ) / (1/2) := div_pos (Nat.cast_pos.mpr hn) (by norm_num)
  have hd : Measurable (fifoDuration n) := by
    have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (∑ i, fifoGapOutput p i)) :=
      (by fun_prop : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (∑ i, y i)).comp
        (fifoGapOutput_measurable n)
    exact hm.lintegral_prod_right'
  have hCost := fifoGapRun_empty_duration_lintegral_le ha hb hsum n
  have hSlack' := (add_le_add (ENNReal.div_le_div_right hCost (ENNReal.ofReal
    ((n : ℝ) / (1/2)))) le_rfl).trans_lt hSlack
  obtain ⟨code, decode, hdec, hcode, hcost, herr⟩ :=
    exists_continuous_codebook hM (fifoThresholdSet_measurable ha b γ n)
      (fifoGapOutput_measurable n) (fifoDuration n) hd (expVectorMeasure_ae_pos a ha n)
      ((ENNReal.ofReal_pos.mpr hD).ne') ENNReal.ofReal_ne_top
      ((ENNReal.ofReal_pos.mpr hε).ne') ENNReal.ofReal_ne_top
      (fifoThresholdSet_miss_le ha hb hsum hγ n)
      (Eventually.of_forall fun z => fifoThresholdSet_false_le a b γ n (fifoGapOutput z))
      hSlack'
  refine ⟨fun m => gapEpochs (code m), decode ∘ epochGaps, hdec.comp continuous_epochGaps.measurable,
    fun m => gapEpochs_nonneg fun i => (hcode m i).le,
    fun m => gapEpochs_monotone fun i => (hcode m i).le, ?_, ?_⟩
  · simp_rw [← exact_fifoDuration]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    exact hcost
  · simp only [Function.comp_apply]
    simp_rw [← exact_fifoError _ decode hdec]
    exact fifoCodingAverageError_le hM hε.le _ herr

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
