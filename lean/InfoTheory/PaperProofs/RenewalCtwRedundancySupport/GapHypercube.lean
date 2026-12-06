import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.IidMeasure

/-! The paired-atom family used in the minimax renewal converse. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal BigOperators

/-- Zero-based gap index at the chosen member of pair `i`. -/
def pairedGapIndex {L : ℕ} (i : Fin L) (b : Bool) : ℕ :=
  2 * i.val + 1 + b.toNat

theorem pairedGapIndex_pos {L : ℕ} (i : Fin L) (b : Bool) : 0 < pairedGapIndex i b := by
  unfold pairedGapIndex
  omega

theorem pairedGapIndex_le {L : ℕ} (i : Fin L) (b : Bool) : pairedGapIndex i b ≤ 2 * L := by
  have hi := i.isLt
  cases b <;> simp [pairedGapIndex] <;> omega

theorem pairedGapIndex_inj {L : ℕ} {i j : Fin L} {a b : Bool}
    (h : pairedGapIndex i a = pairedGapIndex j b) : i = j ∧ a = b := by
  cases a <;> cases b <;> simp [pairedGapIndex] at h ⊢ <;>
    first | omega | exact Fin.ext (by omega)

/-- At pair `i`, the selected member has mass `p`. The remaining mass is at gap one. -/
noncomputable def pairedGap {L : ℕ} (θ : Word L) (p : ℝ≥0∞) (hp : (L : ℝ≥0∞) * p ≤ 1) :
    PMF ℕ := by
  classical
  refine ⟨fun t => (if t = 0 then 1 - (L : ℝ≥0∞) * p else 0) +
      ∑ i : Fin L, if t = pairedGapIndex i (θ i) then p else 0,
    CompleteLattice.summable.hasSum_iff.2 ?_⟩
  rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp [nsmul_eq_mul, tsub_add_cancel_of_le hp]

theorem pairedGap_atom {L : ℕ} (θ : Word L) (p : ℝ≥0∞) (hp : (L : ℝ≥0∞) * p ≤ 1)
    (i : Fin L) : pairedGap θ p hp (pairedGapIndex i (θ i)) = p := by
  classical
  change (if pairedGapIndex i (θ i) = 0 then 1 - (L : ℝ≥0∞) * p else 0) +
    (∑ j : Fin L, if pairedGapIndex i (θ i) = pairedGapIndex j (θ j) then p else 0) = p
  have h (j : Fin L) : pairedGapIndex i (θ i) = pairedGapIndex j (θ j) ↔ i = j :=
    ⟨fun h => (pairedGapIndex_inj h).1, fun h => by subst j; rfl⟩
  simp [h, (pairedGapIndex_pos i (θ i)).ne']

theorem pairedGap_support {L : ℕ} (θ : Word L) (p : ℝ≥0∞) (hp : (L : ℝ≥0∞) * p ≤ 1)
    {t : ℕ} (ht : pairedGap θ p hp t ≠ 0) : t = 0 ∨ ∃ i, t = pairedGapIndex i (θ i) := by
  by_contra! h
  change (if t = 0 then 1 - (L : ℝ≥0∞) * p else 0) +
    (∑ j : Fin L, if t = pairedGapIndex j (θ j) then p else 0) ≠ 0 at ht
  simp [h.1, h.2] at ht

theorem pairedGap_tail_le {L : ℕ} (θ : Word L) (p : ℝ≥0∞) (hp : (L : ℝ≥0∞) * p ≤ 1)
    {a : ℕ} (ha : 1 ≤ a) :
    gapTail (pairedGap θ p hp) a ≤ (L : ℝ≥0∞) * p := by
  classical
  unfold gapTail
  have he (t : ℕ) : pairedGap θ p hp (t + a) =
      ∑ i : Fin L, if t + a = pairedGapIndex i (θ i) then p else 0 := by
    change (if t + a = 0 then 1 - (L : ℝ≥0∞) * p else 0) + _ = _
    rw [ite_eq_right (by omega), zero_add]
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  calc
    _ ≤ ∑ _i : Fin L, p := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : a ≤ pairedGapIndex i (θ i)
      · rw [tsum_eq_single (pairedGapIndex i (θ i) - a)]
        · simp [Nat.sub_add_cancel h]
        · exact fun t ht => ite_eq_right (by omega)
      · simp [show ∀ t : ℕ, t + a ≠ pairedGapIndex i (θ i) by intro t; omega]
    _ = _ := by simp [nsmul_eq_mul]

theorem pairedGap_tail_zero {L : ℕ} (θ : Word L) (p : ℝ≥0∞) (hp : (L : ℝ≥0∞) * p ≤ 1)
    {a : ℕ} (ha : 2 * L < a) : gapTail (pairedGap θ p hp) a = 0 := by
  unfold gapTail
  have he (t : ℕ) : pairedGap θ p hp (t + a) = 0 := by
    by_contra ht
    rcases pairedGap_support θ p hp ht with h | ⟨i, hi⟩
    · omega
    · have := pairedGapIndex_le i (θ i)
      omega
  simp [he]

theorem pairedGap_powerTail {L : ℕ} (θ : Word L) {p : ℝ}
    (hp : (L : ℝ≥0∞) * ENNReal.ofReal p ≤ 1) {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : (L : ℝ) * p ≤ C * (2 * (L : ℝ)) ^ (-β)) :
    PowerTail β C (pairedGap θ (ENNReal.ofReal p) hp) := by
  intro a ha
  by_cases hs : a ≤ 2 * L
  · refine (pairedGap_tail_le θ _ hp ha).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < a by omega))
        (by exact_mod_cast hs) (by linarith)) hC)
  · rw [pairedGap_tail_zero θ _ hp (not_le.mp hs)]
    exact zero_le

end InfoTheory.PaperProofs.RenewalCtwRedundancy
