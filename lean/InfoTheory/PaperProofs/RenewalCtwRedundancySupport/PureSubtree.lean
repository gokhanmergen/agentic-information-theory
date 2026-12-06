import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.KrichevskyTrofimov

/-! Factor estimates when selection removes observations from a context tree. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

theorem child_sublist (b : Bool) {r s : List Row} (h : r.Sublist s) :
    (child b r).Sublist (child b s) := h.filterMap _

theorem missing_mono {r s : List Row} (h : r.Sublist s) : missing r ≤ missing s :=
  (h.filter _).length_le

theorem treeWeight_sublist_mono (tree : Tree) {r s : List Row} (h : r.Sublist s) :
    treeWeight tree s ≤ treeWeight tree r := by
  induction tree generalizing r s with
  | leaf => exact kt_sublist_mono (h.map _)
  | split zero one ihz iho =>
    simp only [treeWeight]
    have hm : (2⁻¹ : ℝ) ^ missing s ≤ (2⁻¹ : ℝ) ^ missing r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (missing_mono h)
    exact mul_le_mul (mul_le_mul hm (ihz (child_sublist _ h)) (treeWeight_pos _ _).le
      (by positivity)) (iho (child_sublist _ h)) (treeWeight_pos _ _).le
      (mul_nonneg (by positivity) (treeWeight_pos _ _).le)

theorem missing_add_children (rs : List Row) :
    missing rs + (child false rs).length + (child true rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [show r :: rs = [r] ++ rs by rfl, missing_append, child_append, child_append]
    rcases r with ⟨past, bit⟩
    cases past with
    | nil => simp at *; omega
    | cons head past => cases head <;> simp at * <;> omega

private theorem child_bit_preserved {rs : List Row} {b : Bool} {r : Row}
    (hr : r ∈ child b rs) : ∃ u ∈ rs, r.2 = u.2 := by
  rw [child, List.mem_filterMap] at hr
  obtain ⟨⟨past, bit⟩, hu, he⟩ := hr
  cases past with
  | nil => simp at he
  | cons head past =>
    by_cases h : head = b
    · simp [h] at he
      subst r
      exact ⟨(head :: past, bit), hu, rfl⟩
    · simp [h] at he

private theorem half_pow_le_pureKT (n : ℕ) : (2⁻¹ : ℝ) ^ n ≤ pureKT n := by
  induction n with
  | zero => simp [pureKT]
  | succ n ih =>
    rw [pow_succ', pureKT]
    have hratio : (2⁻¹ : ℝ) ≤ ((n + 1 / 2 : ℝ) / (n + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul hratio ih (by positivity) (by positivity)

/-- Refining a subtree of pure zero predictions gives weight at most the pure KT weight. -/
theorem treeWeight_le_pureKT (tree : Tree) (rs : List Row)
    (h : ∀ r ∈ rs, r.2 = false) : treeWeight tree rs ≤ pureKT rs.length := by
  induction tree generalizing rs with
  | leaf =>
    rw [treeWeight, kt_eq_pureKT, List.length_map]
    intro bit hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    exact h r hr
  | split zero one hz ho =>
    have hc (b : Bool) (r : Row) (hr : r ∈ child b rs) : r.2 = false := by
      obtain ⟨u, hu, he⟩ := child_bit_preserved hr
      exact he.trans (h u hu)
    simp only [treeWeight]
    calc
      _ ≤ pureKT (missing rs) * pureKT (child false rs).length *
          pureKT (child true rs).length := by
        exact mul_le_mul (mul_le_mul (half_pow_le_pureKT _) (hz _ (hc false))
            (treeWeight_pos _ _).le (pureKT_pos _).le)
          (ho _ (hc true)) (treeWeight_pos _ _).le (mul_nonneg (pureKT_pos _).le (pureKT_pos _).le)
      _ ≤ pureKT (missing rs + (child false rs).length + (child true rs).length) :=
        (mul_le_mul_of_nonneg_right (pureKT_mul_le _ _) (pureKT_pos _).le).trans
          (pureKT_mul_le _ _)
      _ = _ := by rw [missing_add_children]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
