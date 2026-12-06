import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PairedOccupancy

/-! A uniform probability of reading many paired choices from a renewal block. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal BigOperators

private theorem gapIndex_lintegral_le {L n : ℕ} (θ : Word L)
    (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) :
    (∫⁻ t : ℕ, (t : ℝ≥0∞) ∂(pairedGap θ (n : ℝ≥0∞)⁻¹ hp).toMeasure) ≤
      (2 * L : ℕ) * ((L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
  let P := pairedGap θ (n : ℝ≥0∞)⁻¹ hp
  have hs : ∀ᵐ t ∂P.toMeasure, t ≤ 2 * L := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet, Set.disjoint_left]
    intro t ht ht'
    have hh : ¬ t ≤ 2 * L := ht'
    rcases pairedGap_support θ _ hp (show P t ≠ 0 from ht) with rfl | ⟨i, hi⟩
    · exact hh (Nat.zero_le _)
    · exact hh (hi ▸ pairedGapIndex_le i (θ i))
  have hf : ∀ᵐ t : ℕ ∂P.toMeasure, (t : ℝ≥0∞) ≤
      {u : ℕ | 1 ≤ u}.indicator (fun _ => ((2 * L : ℕ) : ℝ≥0∞)) t := by
    filter_upwards [hs] with t ht
    by_cases h : 1 ≤ t
    · rw [Set.indicator_of_mem h]
      exact_mod_cast ht
    · have : t = 0 := by omega
      simp [this]
  refine (lintegral_mono_ae hf).trans ?_
  rw [lintegral_indicator (Set.to_countable _).measurableSet, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, gapTail_toMeasure]
  exact mul_le_mul_of_nonneg_left (pairedGap_tail_le θ _ hp (by decide : 1 ≤ 1)) zero_le

private theorem gapSpan_le_total_offset {n k : ℕ} (z : Fin n → ℕ) (hk : k ≤ n) :
    gapSpan z k ≤ k + ∑ i, z i := by
  have he : gapSpan z k = ∑ i : Fin k, z (Fin.castLE hk i) + k := by
    rw [gapSpan, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun i => gapAt z i)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [gapAt, i.isLt.trans_le hk, Fin.castLE]
  rw [he, add_comm]
  apply Nat.add_le_add_left
  change (∑ i : Fin k, z ((Fin.castLEEmb hk) i)) ≤ _
  rw [← Finset.sum_map (Finset.univ : Finset (Fin k)) (Fin.castLEEmb hk) z]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem iid_total_offset_le {L n : ℕ} (θ : Word L) (hn : 0 < n)
    (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) :
    (∫⁻ z, ((∑ i, z i : ℕ) : ℝ≥0∞) ∂(iidGaps (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) n).toMeasure) ≤
      ((2 * L ^ 2 : ℕ) : ℝ≥0∞) := by
  let gap := pairedGap θ (n : ℝ≥0∞)⁻¹ hp
  rw [iidGaps_toMeasure]
  simp_rw [Nat.cast_sum]
  rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
  change (∑ i : Fin n, ∫⁻ z, (z i : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n => gap.toMeasure)) ≤ _
  have h (i : Fin n) : (∫⁻ z, (z i : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n => gap.toMeasure)) =
      ∫⁻ t : ℕ, (t : ℝ≥0∞) ∂gap.toMeasure :=
    (measurePreserving_eval (fun _ : Fin n => gap.toMeasure) i).lintegral_comp (measurable_of_countable _)
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (gapIndex_lintegral_le θ hp) zero_le).trans_eq ?_
  push_cast
  rw [show (n : ℝ≥0∞) * (2 * (L : ℝ≥0∞) * ((L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)) =
    ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (2 * ((L : ℝ≥0∞) * L)) by ac_rfl,
    ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (by simp), one_mul, pow_two]

private theorem iid_paired_span_failure {L n : ℕ} (θ : Word L) (hn : 0 < n)
    (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) (hsize : 64 * L ^ 2 ≤ n) :
    (iidGaps (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) n).toMeasure {z | n ≤ gapSpan z (n / 2)} ≤
      ENNReal.ofReal (1 / 16) := by
  let μ := (iidGaps (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) n).toMeasure
  let f (z : Fin n → ℕ) : ℝ≥0∞ := ((∑ i, z i : ℕ) : ℝ≥0∞)
  have hsub : {z : Fin n → ℕ | n ≤ gapSpan z (n / 2)} ⊆
      {z | ((n : ℝ≥0∞) / 2) ≤ f z} := by
    intro z hz
    change n ≤ gapSpan z (n / 2) at hz
    have hh := gapSpan_le_total_offset z (Nat.div_le_self n 2)
    have h : n ≤ 2 * ∑ i, z i := by omega
    change (n : ℝ≥0∞) / 2 ≤ f z
    apply (ENNReal.div_le_iff (by norm_num) (by simp)).2
    have he : (n : ℝ≥0∞) ≤ ((2 * ∑ i, z i : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    simpa only [f, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using he
  have hε : (n : ℝ≥0∞) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hn.ne', by simp⟩
  have hε' : (n : ℝ≥0∞) / 2 ≠ ⊤ := by finiteness
  calc
    _ ≤ μ {z | ((n : ℝ≥0∞) / 2) ≤ f z} := measure_mono hsub
    _ ≤ (∫⁻ z, f z ∂μ) / ((n : ℝ≥0∞) / 2) :=
      meas_ge_le_lintegral_div (measurable_of_countable f).aemeasurable hε hε'
    _ ≤ ((2 * L ^ 2 : ℕ) : ℝ≥0∞) / ((n : ℝ≥0∞) / 2) := by
      gcongr
      exact iid_total_offset_le θ hn hp
    _ ≤ _ := by
      apply (ENNReal.div_le_iff hε hε').2
      have he : (n : ℝ≥0∞) / 2 = ENNReal.ofReal ((n : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
      rw [he, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 16), ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have hs : (64 : ℝ) * (L : ℝ) ^ 2 ≤ n := by exact_mod_cast hsize
      push_cast
      linarith

private theorem iid_paired_supported {L n : ℕ} (θ : Word L)
    (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) :
    ∀ᵐ z ∂(iidGaps (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) n).toMeasure, ∀ i, z i = 0 ∨
      ∃ j, z i = pairedGapIndex j (θ j) := by
  let good (t : ℕ) := t = 0 ∨ ∃ j, t = pairedGapIndex j (θ j)
  have h : (pairedGap θ (n : ℝ≥0∞)⁻¹ hp).toMeasure {t | ¬ good t} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet, Set.disjoint_left]
    intro t ht ht'
    exact ht' (pairedGap_support θ _ hp ht)
  rw [ae_iff]
  exact le_antisymm ((iidGaps_support_failure _ n good).trans (by rw [h, mul_zero])) zero_le

private theorem sampledPairs_subset_observed {L n k : ℕ} (θ : Word L) (hk : k ≤ n)
    (z : Fin n → ℕ) (hn : 0 < n) (hspan : gapSpan z k < n) :
    sampledPairs θ hk z ⊆ observedPairs (List.ofFn (emitGaps n 0 z)) := by
  intro i hi
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  let length := pairedGapIndex i (θ i) + 1
  have hh : 0 < gapHits z k length := by
    have hg : gapAt z j.val + 1 = length := by
      simpa [gapAt, j.isLt.trans_le hk, Fin.castLE, length] using hj
    have h : (1 : ℕ) ≤ gapHits z k length := by
      unfold gapHits
      nth_rw 1 [show (1 : ℕ) = (if gapAt z j.val + 1 = length then 1 else 0) by simp [hg]]
      exact Finset.single_le_sum (f := fun i => if gapAt z i + 1 = length then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
    omega
  have he : gapHits z k length ≤ completed length (rows (List.ofFn (emitGaps n 0 z))) := by
    cases n with
    | zero => omega
    | succ n => exact gapHits_le_completed_emit z (by dsimp [length]; omega) (by omega)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨θ i, hh.trans_le he⟩⟩

/-- Under the stationary paired-gap law, the observed block recovers many
parameter bits with a probability bounded below independently of the horizon. -/
theorem pairedEvent_source_mass {L n : ℕ} (θ : Word L) (hL : 0 < L) (hn : 4 ≤ n)
    (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) (hsize : 64 * L ^ 2 ≤ n)
    (hμ : meanGap (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) ≠ ⊤) :
    (meanGap (pairedGap θ (n : ℝ≥0∞)⁻¹ hp))⁻¹ * ENNReal.ofReal (1 / 16) ≤
      (renewalBlock (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) hμ n).toMeasure
        {w | pairedEvent (L / 8) (θ, w) = true} := by
  classical
  let gap := pairedGap θ (n : ℝ≥0∞)⁻¹ hp
  let μ := (iidGaps gap n).toMeasure
  let k := n / 2
  let A : Set (Fin n → ℕ) := {z | n ≤ gapSpan z k}
  let B : Set (Fin n → ℕ) := {z | L / 8 ≤ (sampledPairs θ (Nat.div_le_self n 2) z).card}
  let E : Set (Word n) := {w | pairedEvent (L / 8) (θ, w) = true}
  have hA : μ A ≤ ENNReal.ofReal (1 / 16) := iid_paired_span_failure θ (by omega) hp hsize
  have hB : ENNReal.ofReal (1 / 8) ≤ μ B :=
    sampledPairs_many θ hL hn (Nat.div_le_self n 2) (by omega) hp
  have hAB : ENNReal.ofReal (1 / 16) ≤ μ (B ∩ Aᶜ) := by
    have h := measure_inter_add_sdiff (μ := μ) B (Set.to_countable A).measurableSet
    have hle : μ (B ∩ A) ≤ ENNReal.ofReal (1 / 16) :=
      (measure_mono Set.inter_subset_right).trans hA
    have hfin := measure_ne_top μ (B ∩ Aᶜ)
    have ht : ENNReal.ofReal (1 / 8) ≤ ENNReal.ofReal (1 / 16) + μ (B ∩ Aᶜ) := by
      refine hB.trans ?_
      rw [← h, Set.sdiff_eq_compl_inter, Set.inter_comm Aᶜ B]
      exact add_le_add_left hle _
    have hr := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (1 / 16) + μ (B ∩ Aᶜ) ≠ ⊤) ht
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin] at hr
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hr
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mp
    rw [ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hsub : μ (B ∩ Aᶜ) ≤ μ (emitGaps n 0 ⁻¹' E) := by
    apply measure_mono_ae
    filter_upwards [iid_paired_supported θ hp] with z hz
    intro hz'
    have hspan : gapSpan z k < n := not_le.mp hz'.2
    have hc : L / 8 ≤ (observedPairs (L := L) (List.ofFn (emitGaps n 0 z))).card :=
      (show L / 8 ≤ _ from hz'.1).trans
        (Finset.card_le_card (sampledPairs_subset_observed θ (Nat.div_le_self n 2) z (by omega) hspan))
    change pairedEvent (L / 8) (θ, emitGaps n 0 z) = true
    exact decide_eq_true ⟨hc, pairCompatible_emitGaps θ z hz⟩
  change _ ≤ (renewalBlock gap hμ n).toMeasure E
  rw [renewalBlock, PMF.toMeasure_bind_apply _ _ E (Set.to_countable E).measurableSet]
  calc
    _ ≤ (forwardDelay gap hμ 0) * (renewalFrom gap n 0).toMeasure E := by
      rw [forwardDelay_apply, gapTail_zero, mul_one, ← iidGaps_emit,
        PMF.toMeasure_map_apply (emitGaps n 0) (iidGaps gap n) E
          (measurable_of_countable _) (Set.to_countable E).measurableSet]
      exact mul_le_mul_of_nonneg_left (hAB.trans hsub) zero_le
    _ ≤ _ := le_tsum (fun a : ℕ => forwardDelay gap hμ a * (renewalFrom gap n a).toMeasure E) 0

end InfoTheory.PaperProofs.RenewalCtwRedundancy
