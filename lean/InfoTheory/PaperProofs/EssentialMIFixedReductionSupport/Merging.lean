import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Absorption

/-!
# KL centroids and grouped merge losses

The weighted entropy Jensen gap equals the information lost in pooling the
reference masses. Its value is independent of the external reference when
that reference is positive.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem klKernel_expand {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    klKernel x b = x * Real.log x - x * Real.log b - x + b := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [klKernel]
  · unfold klKernel
    rw [Real.log_div hx.ne' hb.ne']
    ring

/-- Entropy Jensen gap for a cell with positive total weight. -/
noncomputable def entropyMergeGap {ι : Type*} [Fintype ι] (w X : ι → ℝ) (a μ : ℝ) : ℝ :=
  (∑ i, w i * (X i * Real.log (X i))) - a * (μ * Real.log μ)

/-- Weighted centroid identity underlying the single-cell information loss. -/
theorem weighted_kl_centroid {ι : Type*} [Fintype ι] (w X : ι → ℝ) {a μ b : ℝ}
    (hX : ∀ i, 0 ≤ X i) (hμ : 0 ≤ μ) (hb : 0 < b)
    (ha : ∑ i, w i = a) (hmean : ∑ i, w i * X i = a * μ) :
    (∑ i, w i * klKernel (X i) b) - a * klKernel μ b = entropyMergeGap w X a μ := by
  simp_rw [klKernel_expand (hX _) hb]
  rw [klKernel_expand hμ hb]
  unfold entropyMergeGap
  have hsum : (∑ i, w i * (X i * Real.log (X i) - X i * Real.log b - X i + b)) =
      (∑ i, w i * (X i * Real.log (X i))) - (a * μ) * Real.log b - a * μ + a * b := by
    simp_rw [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hmean, ← Finset.sum_mul, ha]
  rw [hsum]
  ring

/-- The mass-weighted centroid minimizes the KL cost. A reference with positive
mass alone suffices for the upper estimate. -/
theorem entropyMergeGap_le_kl_cost {ι : Type*} [Fintype ι] (w X : ι → ℝ) {a μ b : ℝ}
    (hX : ∀ i, 0 ≤ X i) (hμ : 0 ≤ μ) (hb : 0 < b)
    (ha : ∑ i, w i = a) (hmean : ∑ i, w i * X i = a * μ) (ha₀ : 0 ≤ a) :
    entropyMergeGap w X a μ ≤ ∑ i, w i * klKernel (X i) b := by
  rw [← weighted_kl_centroid w X hX hμ hb ha hmean]
  exact sub_le_self _ (mul_nonneg ha₀ (klKernel_nonnegative hμ hb))

/-- Pooling a light group with a heavy letter loses at most the contribution
of the light group with the stated overcharge, plus the stated heavy charge. -/
theorem small_group_merge_loss {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ι : Type} [Fintype ι] (q x y : ι → ℝ)
      {a b S : ℝ}, 0 < a → 0 < b → b ≤ κ * a →
      (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, q i = 0 → x i = 0 ∧ y i = 0) →
      (∑ i, klKernel (y i) (b * q i)) ≤ S →
      S + (∑ i, klKernel (x i) (a * q i)) -
          (∑ i, klKernel (x i + y i) ((a + b) * q i)) ≤
        (1 + η) * S + η * ∑ i, klKernel (x i) (a * q i) := by
  obtain ⟨κ, hκ, h⟩ := kl_absorption hη
  refine ⟨κ, hκ, ?_⟩
  intro ι _ q x y a b S ha hb hab hq hx hy hsupp hS
  have hd : ∀ i, (1 - η) * klKernel (x i) (a * q i) -
      η * klKernel (y i) (b * q i) ≤ klKernel (x i + y i) ((a + b) * q i) := by
    intro i
    rcases eq_or_lt_of_le (hq i) with hzero | hpos
    · have hxy := hsupp i hzero.symm
      simp [hzero.symm, hxy.1, hxy.2, klKernel]
    · rw [add_mul]
      exact h (mul_pos ha hpos) (mul_pos hb hpos)
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hab hpos.le)
        (hx i) (hy i)
  classical
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hd i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hs' := mul_le_mul_of_nonneg_left hS hη.le
  nlinarith only [hs, hs']

end InfoTheory.PaperProofs.EssentialMIFixedReduction
