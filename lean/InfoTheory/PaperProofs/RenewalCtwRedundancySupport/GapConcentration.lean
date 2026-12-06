import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapEventSource
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.IidMeasure
import Mathlib.Probability.Moments.Variance

/-! Markov and Chebyshev bounds for the latent gaps of a stationary renewal block. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

theorem iidGaps_span_tail (gap : PMF ℕ) {n k : ℕ} (hk : k ≤ n) {b : ℕ}
    (hb : 0 < b) :
    (iidGaps gap n).toMeasure {z | b ≤ gapSpan z k} ≤ (k : ℝ≥0∞) * meanGap gap / b := by
  let f (z : Fin n → ℕ) : ℝ≥0∞ := gapSpan z k
  have hs : (∫⁻ z, f z ∂(iidGaps gap n).toMeasure) = (k : ℝ≥0∞) * meanGap gap := by
    have he (z : Fin n → ℕ) :
        f z = ∑ i : Fin k, ((z (Fin.castLE hk i) + 1 : ℕ) : ℝ≥0∞) := by
      change ((gapSpan z k : ℕ) : ℝ≥0∞) = _
      rw [gapSpan, ← Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => gapAt z i + 1)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.castLE, gapAt, i.isLt.trans_le hk]
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _), iidGaps_toMeasure]
    conv_lhs =>
      enter [2, i]
      rw [(measurePreserving_eval (fun _ : Fin n => gap.toMeasure) (Fin.castLE hk i)).lintegral_comp
        (f := fun t => ((t + 1 : ℕ) : ℝ≥0∞)) (measurable_of_countable _), ← meanGap_eq_lintegral]
    simp [nsmul_eq_mul]
  have h := meas_ge_le_lintegral_div (μ := (iidGaps gap n).toMeasure) (f := f)
    (measurable_of_countable f).aemeasurable (ε := (b : ℝ≥0∞)) (by exact_mod_cast hb.ne')
    (by simp)
  rw [hs] at h
  simpa [f] using h

theorem iidGaps_support_failure (gap : PMF ℕ) (n : ℕ) (good : ℕ → Prop) :
    (iidGaps gap n).toMeasure {z | ¬ ∀ i, good (z i)} ≤
      (n : ℝ≥0∞) * gap.toMeasure {t | ¬ good t} := by
  rw [iidGaps_toMeasure]
  have he : {z : Fin n → ℕ | ¬ ∀ i, good (z i)} = ⋃ i : Fin n, {z | ¬ good (z i)} := by
    ext z
    simp
  rw [he]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  have hf (i : Fin n) :
      (Measure.pi fun _ : Fin n => gap.toMeasure) {z | ¬ good (z i)} =
        gap.toMeasure {t | ¬ good t} := by
    exact (measurePreserving_eval (fun _ : Fin n => gap.toMeasure) i).measure_preimage
      ((Set.to_countable {t : ℕ | ¬ good t}).measurableSet.nullMeasurableSet)
  simp [hf, nsmul_eq_mul]

theorem iidGaps_hits_failure (gap : PMF ℕ) {n k length m : ℕ}
    (hk : k ≤ n) (hL : 0 < length)
    (hm : (m : ℝ) ≤ (k : ℝ) * (gap (length - 1)).toReal / 2)
    (hmean : 32 ≤ (k : ℝ) * (gap (length - 1)).toReal) :
    (iidGaps gap n).toMeasure {z | gapHits z k length < m} ≤ ENNReal.ofReal (1 / 8) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => gap.toMeasure)
  let p := (gap (length - 1)).toReal
  let hit (t : ℕ) : ℝ := if t = length - 1 then 1 else 0
  let X (i : Fin k) (z : Fin n → ℕ) : ℝ := hit (z (Fin.castLE hk i))
  let Y (z : Fin n → ℕ) : ℝ := ∑ i : Fin k, X i z
  have hy (z : Fin n → ℕ) : (gapHits z k length : ℝ) = Y z := by
    change ((gapHits z k length : ℕ) : ℝ) = ∑ i : Fin k, X i z
    rw [gapHits, ← Fin.sum_univ_eq_sum_range (fun i => if gapAt z i + 1 = length then 1 else 0),
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    simp [X, hit, Fin.castLE, gapAt, i.isLt.trans_le hk,
      show ∀ t : ℕ, t + 1 = length ↔ t = length - 1 from fun t => by omega]
  have hX (i : Fin k) : MemLp (X i) 2 μ := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall (fun z => by dsimp [X, hit]; split <;> norm_num)
  have hY : MemLp Y 2 μ := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable k ?_
    apply Filter.Eventually.of_forall
    intro z
    have hn : 0 ≤ Y z := Finset.sum_nonneg (fun i _ => by dsimp [X, hit]; split <;> norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    simpa using (Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin k))) (g := fun _ => (1 : ℝ))
      (fun i _ => show X i z ≤ 1 by dsimp [X, hit]; split <;> norm_num))
  have hE (i : Fin k) : (∫ z, X i z ∂μ) = p := by
    have he : X i = {z : Fin n → ℕ | z (Fin.castLE hk i) = length - 1}.indicator (fun _ => (1 : ℝ)) := by
      funext z
      simp [X, hit, Set.indicator]
    rw [he, integral_indicator (Set.to_countable _).measurableSet, integral_const,
      smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    congr 1
    exact ((measurePreserving_eval (fun _ : Fin n => gap.toMeasure) (Fin.castLE hk i)).measure_preimage
      (measurableSet_singleton (length - 1)).nullMeasurableSet).trans
        (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _))
  have hEY : (∫ z, Y z ∂μ) = (k : ℝ) * p := by
    change (∫ z, ∑ i : Fin k, X i z ∂μ) = _
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [hE, nsmul_eq_mul]
  have hV : Var[Y; μ] ≤ (k : ℝ) * p := by
    have hI := iIndepFun_pi (μ := fun _ : Fin n => gap.toMeasure)
      (X := fun _ => hit) (fun _ => (measurable_of_countable _).aemeasurable)
    have he : Y = ∑ i : Fin k, X i := by ext z; simp [Y, Finset.sum_apply]
    rw [he]
    rw [IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => hI.indepFun (fun he => hij (Fin.castLE_injective _ he)))]
    calc
      _ ≤ ∑ i : Fin k, p := by
        apply Finset.sum_le_sum
        intro i _
        have he : (X i) ^ 2 = X i := by
          funext z
          dsimp [X, hit]
          split <;> norm_num
        simpa only [he, hE] using
          variance_le_expectation_sq (μ := μ) (X := X i) (hX i).aestronglyMeasurable
      _ = _ := by simp [nsmul_eq_mul]
  have hc : 0 < (k : ℝ) * p / 2 := by linarith
  rw [iidGaps_toMeasure]
  calc
    μ {z | gapHits z k length < m} ≤ μ {z | (k : ℝ) * p / 2 ≤ |Y z - ∫ x, Y x ∂μ|} := by
      apply measure_mono
      intro z hz
      have hh : (gapHits z k length : ℝ) < m := by exact_mod_cast (show gapHits z k length < m from hz)
      rw [hy] at hh
      change (k : ℝ) * p / 2 ≤ |Y z - ∫ x, Y x ∂μ|
      rw [hEY]
      have hh' := neg_le_abs (Y z - (k : ℝ) * p)
      dsimp [p] at hh' hc
      linarith
    _ ≤ ENNReal.ofReal (Var[Y; μ] / ((k : ℝ) * p / 2) ^ 2) := meas_ge_le_variance_div_sq hY hc
    _ ≤ ENNReal.ofReal (1 / 8) := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (pow_pos hc 2)).2
      refine hV.trans ?_
      have h := mul_le_mul_of_nonneg_right (show 32 ≤ (k : ℝ) * p from hmean)
        (show 0 ≤ (k : ℝ) * p by linarith)
      nlinarith

end InfoTheory.PaperProofs.RenewalCtwRedundancy
