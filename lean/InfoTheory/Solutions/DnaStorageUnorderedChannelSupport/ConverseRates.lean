import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ConverseAssembly

/-!
# Rate estimates at the frozen logarithmic strand length

Both floors are retained. The boundary case where the prefix occupies the
entire strand is included.
-/

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- The prefix takes the shorter of the entire strand and the coverable
logarithmic length. -/
noncomputable def shufflingPrefixLength (C β η : ℝ) (M : ℕ) : ℕ :=
  min (Nat.floor (β * log2 (M : ℝ))) (Nat.floor (log2 (M : ℝ) / (C + 3 * η)))

theorem shufflingPrefixLength_le (C β η : ℝ) (M : ℕ) :
    shufflingPrefixLength C β η M ≤ Nat.floor (β * log2 (M : ℝ)) :=
  min_le_left _ _

theorem shufflingSuffix_rate_le {C β η : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hη : 0 < η)
    {M : ℕ} (hM : 1 ≤ M) :
    let L := Nat.floor (β * log2 (M : ℝ))
    let k := shufflingPrefixLength C β η M
    (C + η) * ((L - k : ℕ) : ℝ) ≤
      (max 0 (C - 1 / β) + 3 * η) * L + (C + 3 * η) := by
  dsimp only
  let L := Nat.floor (β * log2 (M : ℝ))
  let k := shufflingPrefixLength C β η M
  let D := C + 3 * η
  let A := max 0 (C - 1 / β)
  change (C + η) * ((L - k : ℕ) : ℝ) ≤ (A + 3 * η) * L + D
  have hD : 0 < D := by dsimp [D]; linarith
  have hlog : 0 ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) (Real.log_pos (by norm_num)).le
  have hk : k ≤ L := shufflingPrefixLength_le _ _ _ _
  by_cases h : k = L
  · rw [h, Nat.sub_self, Nat.cast_zero, mul_zero]
    have hA : 0 ≤ A := le_max_left _ _
    positivity
  have hk' : k = Nat.floor (log2 (M : ℝ) / D) := by
    dsimp only [k, shufflingPrefixLength, L, D] at h ⊢
    exact min_eq_right (le_of_not_ge fun he => h (min_eq_left he))
  have hL : (L : ℝ) / β ≤ log2 (M : ℝ) := by
    apply (div_le_iff₀ hβ).2
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hβ.le hlog)
  have hK : log2 (M : ℝ) < ((k : ℝ) + 1) * D := by
    apply (div_lt_iff₀ hD).mp
    rw [hk']
    exact Nat.lt_floor_add_one _
  have hgain : (L : ℝ) / β < ((k : ℝ) + 1) * D := hL.trans_lt hK
  calc
    _ ≤ D * ((L - k : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Nat.cast_nonneg _)
    _ ≤ (D - 1 / β) * L + D := by
      rw [Nat.cast_sub hk]
      have he : (L : ℝ) / β = (1 / β) * L := by ring
      rw [he] at hgain
      linarith
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg L)
      have hA : C - 1 / β ≤ A := le_max_right _ _
      dsimp [D]
      linarith

run_cmd do
  for decl in [``shufflingPrefixLength, ``shufflingPrefixLength_le, ``shufflingSuffix_rate_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
