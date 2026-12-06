import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.DeepTree

/-! The shared-leaf penalty along a shallow zero path. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

private def singleOne (k j : ℕ) : List Bool :=
  List.replicate j false ++ true :: List.replicate (k - j) false

private theorem singleOne_count_false {k j : ℕ} (h : j ≤ k) :
    (singleOne k j).count false = k := by
  simp [singleOne, List.count_append]
  omega

private theorem singleOne_count_true (k j : ℕ) :
    (singleOne k j).count true = 1 := by
  simp [singleOne, List.count_append, List.count_replicate]

private theorem sum_singleOne_le (k a b : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ktFrom a b (singleOne k j)) ≤ 1 := by
  induction k generalizing a b with
  | zero => simpa [singleOne] using ktFrom_le_one a b [true]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsucc (j : ℕ) : singleOne (k + 1) (j + 1) = false :: singleOne k j := by
      simp [singleOne, List.replicate_succ]
    simp only [hsucc, ktFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      ← Finset.mul_sum]
    have hz := mul_le_mul_of_nonneg_left (ih (a + 1) b) (ktStep_pos a b false).le
    have ho : ktFrom a b (singleOne (k + 1) 0) ≤ ktStep a b true := by
      change ktStep a b true * ktFrom a (b + 1) (List.replicate (k + 1) false) ≤ _
      exact mul_le_of_le_one_right (ktStep_pos a b true).le (ktFrom_le_one _ _ _)
    calc
      _ ≤ ktStep a b false * 1 + ktStep a b true := add_le_add hz ho
      _ = 1 := by rw [mul_one, ktStep_add]

private theorem ktFrom_singleOne_le (k a b : ℕ) :
    ktFrom a b (singleOne k k) ≤ 1 / ((k : ℝ) + 1) := by
  have he (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ktFrom a b (singleOne k j) = ktFrom a b (singleOne k k) :=
    ktFrom_eq_of_counts a b
      ((singleOne_count_false (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
        (singleOne_count_false le_rfl).symm)
      (by simp [singleOne_count_true])
  have hr := sum_singleOne_le k a b
  rw [Finset.sum_congr rfl he] at hr
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hr
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact hr

private def groups (k m : ℕ) : List Bool :=
  (List.replicate m (singleOne k k)).flatten

private theorem groups_succ (k m : ℕ) :
    groups k (m + 1) = singleOne k k ++ groups k m := by
  simp [groups, List.replicate_succ]

private theorem groups_count_false (k m : ℕ) : (groups k m).count false = m * k := by
  induction m with
  | zero => simp [groups]
  | succ m ih =>
    rw [groups_succ, List.count_append, singleOne_count_false le_rfl, ih, Nat.succ_mul, Nat.add_comm]

private theorem groups_count_true (k m : ℕ) : (groups k m).count true = m := by
  induction m with
  | zero => simp [groups]
  | succ m ih =>
    rw [groups_succ, List.count_append, singleOne_count_true, ih, Nat.add_comm]

private theorem ktFrom_groups_le (k m a b : ℕ) :
    ktFrom a b (groups k m) ≤ (1 / ((k : ℝ) + 1)) ^ m := by
  induction m generalizing a b with
  | zero => simp [groups, ktFrom]
  | succ m ih =>
    rw [groups_succ, ktFrom_append, pow_succ']
    exact mul_le_mul (ktFrom_singleOne_le _ _ _) (ih _ _) (ktFrom_pos _ _ _).le (by positivity)

/-- With (m) additional ones and (km) additional zeros, the KT likelihood
is reduced by at least ((k+1)^{-m}). -/
theorem kt_mixed_rows_bound (full keep : List Bool) (k m : ℕ)
    (hz : keep.count false + m * k ≤ full.count false)
    (ho : keep.count true + m ≤ full.count true) :
    kt full ≤ (1 / ((k : ℝ) + 1)) ^ m * kt keep := by
  have h := kt_le_of_count_le (xs := keep ++ groups k m) (ys := full)
    (by simpa [List.count_append, groups_count_false] using hz)
    (by simpa [List.count_append, groups_count_true] using ho)
  refine h.trans ?_
  change ktFrom 0 0 (keep ++ groups k m) ≤ _ * ktFrom 0 0 keep
  rw [ktFrom_append, mul_comm ((1 / ((k : ℝ) + 1)) ^ m)]
  exact mul_le_mul_of_nonneg_left (ktFrom_groups_le _ _ _ _) (ktFrom_pos _ _ _).le

/-- All of the additional ones and zeros reach the same all-zero-path leaf. -/
theorem shallow_tree_likelihood_bound (tree : Tree) {full keep : List Row} (k m : ℕ)
    (hsub : keep.Sublist full)
    (hz : ((zeroRows tree.zeroDepth keep).map Prod.snd).count false + m * k ≤
      ((zeroRows tree.zeroDepth full).map Prod.snd).count false)
    (ho : ((zeroRows tree.zeroDepth keep).map Prod.snd).count true + m ≤
      ((zeroRows tree.zeroDepth full).map Prod.snd).count true) :
    treeWeight tree full ≤ (1 / ((k : ℝ) + 1)) ^ m * treeWeight tree keep := by
  induction tree generalizing full keep with
  | leaf => exact kt_mixed_rows_bound _ _ _ _ hz ho
  | split zero one ihzero _ =>
    have hs := ihzero (child_sublist false hsub) hz ho
    have h1 := treeWeight_sublist_mono one (child_sublist true hsub)
    have hm : (2⁻¹ : ℝ) ^ missing full ≤ (2⁻¹ : ℝ) ^ missing keep :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (missing_mono hsub)
    simp only [treeWeight]
    calc
      _ ≤ (2⁻¹ : ℝ) ^ missing keep *
          ((1 / ((k : ℝ) + 1)) ^ m * treeWeight zero (child false keep)) *
            treeWeight one (child true keep) :=
        mul_le_mul (mul_le_mul hm hs (treeWeight_pos _ _).le (by positivity))
          h1 (treeWeight_pos _ _).le
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (treeWeight_pos _ _).le))
      _ = _ := by ring

end InfoTheory.PaperProofs.RenewalCtwRedundancy
