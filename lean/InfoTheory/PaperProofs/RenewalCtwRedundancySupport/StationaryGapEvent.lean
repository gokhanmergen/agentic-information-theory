import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapConcentration
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CtwLowerRate

/-! Lower bounds on the CTW event under the stationary renewal law. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped BigOperators ENNReal

theorem renewalBlock_gapEvent_mass {n s length k m : ℕ} (gap : PMF ℕ)
    (hμ : meanGap gap ≠ ⊤) (hn : 0 < n) (hk : k ≤ n) (hL : 0 < length)
    (hspan : (k : ℝ≥0∞) * meanGap gap ≤ (n : ℝ≥0∞) * ENNReal.ofReal (1 / 4))
    (htail : (n : ℝ≥0∞) * gap.toMeasure {t | ¬ (t < s ∨ t + 1 = length)} ≤
      ENNReal.ofReal (1 / 8))
    (hmean : 32 ≤ (k : ℝ) * (gap (length - 1)).toReal)
    (hm : (m : ℝ) ≤ (k : ℝ) * (gap (length - 1)).toReal / 2) :
    (2 * (meanGap gap).toReal)⁻¹ ≤
      ∑ w : Word n with gapEvent s length m (List.ofFn w), (renewalBlock gap hμ n w).toReal := by
  classical
  let μ := (iidGaps gap n).toMeasure
  let A : Set (Fin n → ℕ) := {z | n ≤ gapSpan z k}
  let B : Set (Fin n → ℕ) := {z | ¬ ∀ i, z i < s ∨ z i + 1 = length}
  let D : Set (Fin n → ℕ) := {z | gapHits z k length < m}
  let E : Set (Word n) := {w | gapEvent s length m (List.ofFn w)}
  have hA : μ A ≤ ENNReal.ofReal (1 / 4) := (iidGaps_span_tail gap hk hn).trans
    ((ENNReal.div_le_iff (by exact_mod_cast hn.ne') (by simp)).2 (by simpa [mul_comm] using hspan))
  have hB : μ B ≤ ENNReal.ofReal (1 / 8) := (iidGaps_support_failure gap n _).trans htail
  have hD : μ D ≤ ENNReal.ofReal (1 / 8) := iidGaps_hits_failure gap hk hL hm hmean
  have hu : μ (A ∪ B ∪ D) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ ≤ μ A + μ B + μ D := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hgood : ENNReal.ofReal (1 / 2) ≤ μ ((A ∪ B ∪ D)ᶜ) := by
    rw [measure_compl (Set.to_countable _).measurableSet (measure_ne_top _ _), measure_univ]
    have he : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      norm_num
    rw [← he]
    gcongr
  have hsub : (A ∪ B ∪ D)ᶜ ⊆ emitGaps n 0 ⁻¹' E := by
    intro z hz
    have hs : gapSpan z k < n := by
      by_contra! h
      exact hz (Or.inl (Or.inl h))
    have hb : ∀ i, z i < s ∨ z i + 1 = length := by
      by_contra h
      exact hz (Or.inl (Or.inr h))
    have hc : m ≤ gapHits z k length := by
      by_contra! h
      exact hz (Or.inr h)
    exact gapEvent_emitGaps_of_pos z hn hL hb hs hc
  have hmeas : (meanGap gap)⁻¹ * ENNReal.ofReal (1 / 2) ≤ (renewalBlock gap hμ n).toMeasure E := by
    rw [renewalBlock, PMF.toMeasure_bind_apply _ _ E (Set.to_countable E).measurableSet]
    calc
      _ ≤ (forwardDelay gap hμ 0) * (renewalFrom gap n 0).toMeasure E := by
        rw [forwardDelay_apply, gapTail_zero, mul_one, ← iidGaps_emit,
          PMF.toMeasure_map_apply (emitGaps n 0) (iidGaps gap n) E
            (measurable_of_countable _) (Set.to_countable E).measurableSet]
        gcongr
        exact hgood.trans (measure_mono hsub)
      _ ≤ _ := le_tsum (fun a : ℕ => forwardDelay gap hμ a * (renewalFrom gap n a).toMeasure E) 0
  have hfin : (renewalBlock gap hμ n).toMeasure E ≠ ⊤ := measure_ne_top _ _
  have hr := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)] at hr
  have hi (w : Word n) : E.indicator (renewalBlock gap hμ n) w ≠ ⊤ := by
    rw [Set.indicator_apply]
    split
    · exact PMF.apply_ne_top _ _
    · simp
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun w _ => hi w)] at hr
  simpa only [E, Set.indicator_apply, Set.mem_setOf_eq, apply_ite ENNReal.toReal,
    ENNReal.toReal_zero, ← Finset.sum_filter, mul_inv_rev, one_div] using hr

end InfoTheory.PaperProofs.RenewalCtwRedundancy
