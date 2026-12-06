import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.LatentGaps
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi

/-! Product measures and first moments for the independent latent gaps. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped BigOperators ENNReal

theorem iidGaps_apply (gap : PMF ℕ) (n : ℕ) (z : Fin n → ℕ) :
    iidGaps gap n z = ∏ i, gap (z i) := by
  classical
  induction n with
  | zero =>
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    simp [iidGaps, hz]
  | succ n ih =>
    rw [iidGaps, PMF.bind_apply, Fin.prod_univ_succ]
    have hm (t : ℕ) : ((iidGaps gap n).map (Fin.cons t)) z =
        if t = z 0 then iidGaps gap n (Fin.tail z) else 0 := by
      rw [PMF.map_apply]
      by_cases ht : t = z 0
      · subst t
        rw [if_pos rfl, tsum_eq_single (Fin.tail z)]
        · simp [Fin.cons_self_tail]
        · intro y hy
          apply ite_eq_right
          intro he
          apply hy
          simpa using congrArg Fin.tail he.symm
      · rw [ite_eq_right ht]
        have he (y : Fin n → ℕ) : z ≠ Fin.cons t y := by
          intro hy
          exact ht (by simpa using (congrFun hy 0).symm)
        simp [he]
    simp_rw [hm, mul_ite, mul_zero]
    rw [tsum_eq_single (z 0), if_pos rfl, ih]
    · rfl
    · exact fun t ht => ite_eq_right ht

/-- The recursive latent gap sampler has the usual finite product law. -/
theorem iidGaps_toMeasure (gap : PMF ℕ) (n : ℕ) :
    (iidGaps gap n).toMeasure = Measure.pi (fun _ : Fin n => gap.toMeasure) := by
  apply Measure.ext_of_singleton
  intro z
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Measure.pi_singleton, iidGaps_apply]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem gapTail_toMeasure (gap : PMF ℕ) (k : ℕ) :
    gap.toMeasure {t | k ≤ t} = gapTail gap k := by
  classical
  let e : ℕ ≃ {t : ℕ // k ≤ t} :=
    { toFun := fun i => ⟨i + k, by omega⟩
      invFun := fun t => t.val - k
      left_inv := fun i => by change i + k - k = i; omega
      right_inv := fun t => Subtype.ext (by change t.val - k + k = t.val; omega) }
  rw [PMF.toMeasure_apply_eq_tsum, ← tsum_subtype]
  exact (e.tsum_eq (fun t => gap t.val)).symm

/-- The survival-sum definition of the mean agrees with the expectation of gap length. -/
theorem meanGap_eq_lintegral (gap : PMF ℕ) :
    meanGap gap = ∫⁻ t : ℕ, ((t + 1 : ℕ) : ℝ≥0∞) ∂gap.toMeasure := by
  classical
  have hsum (t : ℕ) : ((t + 1 : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, Set.indicator {u : ℕ | k ≤ u} (fun _ => (1 : ℝ≥0∞)) t := by
    rw [tsum_eq_sum (s := Finset.range (t + 1))]
    · calc
        _ = ∑ _ ∈ Finset.range (t + 1), (1 : ℝ≥0∞) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [Set.indicator, show k ≤ t by have := Finset.mem_range.mp hk; omega]
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact Set.indicator_of_notMem (show ¬ k ≤ t by omega) _
  simp_rw [hsum]
  rw [lintegral_tsum (fun _ => (measurable_of_countable _).aemeasurable)]
  simp_rw [lintegral_indicator (Set.to_countable _).measurableSet, lintegral_const,
    one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, gapTail_toMeasure]
  rfl

end InfoTheory.PaperProofs.RenewalCtwRedundancy
