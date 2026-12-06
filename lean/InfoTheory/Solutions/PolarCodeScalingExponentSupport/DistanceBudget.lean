import InfoTheory.Solutions.PolarCodeScalingExponentSupport.KernelDistances

/-! The probability of failing one of the two endpoint distance tests. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
local notation "Words" => {v : Fin ℓ → ZMod 2 // v ≠ 0}
local notation "Scalars" => {a : F // a ≠ 0}
local instance instDistanceBudgetNonzeroScalar : Nonempty Scalars := ⟨⟨1, one_ne_zero⟩⟩

open Classical in
private noncomputable def shortWords (n D : ℕ) : Finset {v : Fin n → ZMod 2 // v ≠ 0} :=
  Finset.univ.filter fun v => binaryWeight v.val < D

open Classical in
private theorem shortWords_card {D : ℕ} (hℓ : 1 ≤ ℓ) :
    (shortWords ℓ D).card ≤ D * ℓ ^ D := by
  let X : Finset (Fin ℓ → ZMod 2) := Finset.univ.filter fun v => binaryWeight v < D
  have hsub : (shortWords ℓ D).map (⟨Subtype.val, Subtype.val_injective⟩ : Words ↪ (Fin ℓ → ZMod 2)) ⊆ X := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  refine hcard.trans ?_
  have hsplit : X = (Finset.range D).biUnion
      (fun j => Finset.univ.filter fun v : Fin ℓ → ZMod 2 => binaryWeight v = j) := by
    ext v
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun hv => ⟨binaryWeight v, hv, rfl⟩, fun ⟨j, hj, he⟩ => he ▸ hj⟩
  rw [hsplit]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range D, ℓ ^ D := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h := binaryWeight_fiber_card_le (Finset.univ : Finset (Fin ℓ → ZMod 2)) j
      rw [Fintype.card_fin] at h
      exact h.trans ((Nat.choose_le_pow ℓ j).trans (Nat.pow_le_pow_right hℓ (Finset.mem_range.mp hj).le))
    _ = _ := by simp

open Classical in
noncomputable def distanceCost (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (b D : ℕ) (a : Scalars) : ℝ :=
  if PassesDistances E b D a then 0 else 1

theorem distanceCost_nonneg (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (b D : ℕ) (a : Scalars) :
    0 ≤ distanceCost E b D a := by
  unfold distanceCost
  split_ifs <;> norm_num

theorem passesDistances_of_cost_le (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (b D : ℕ) (a : Scalars)
    (h : distanceCost E b D a ≤ 1 / 2) : PassesDistances E b D a := by
  unfold distanceCost at h
  split_ifs at h with hp
  · exact hp
  · norm_num at h

private theorem distanceRatio_le (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (A : Finset (Fin ℓ)) :
    ((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ A.card := by
  have hx : (1 : Fin ℓ → ZMod 2) ≠ 0 := by
    intro h
    have hh := congrFun h (⟨0, hℓ⟩ : Fin ℓ)
    exact one_ne_zero hh
  have h := fieldCoordinateHash_collision_le hℓ E A hx
  rw [fieldCoordinateHash_collision_eq E A hx] at h
  simpa [Fintype.card_pi_const, ZMod.card] using h

/-- The distance-test failure probability is at most twice the number
of short words times the probability of vanishing on the protected coordinates. -/
theorem distanceCost_expected (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    {b D : ℕ} (hb : b ≤ ℓ) :
    (∑ a : Scalars, (ProbDist.uniform : ProbDist Scalars).pmf a * distanceCost E b D a) ≤
      ((D * ℓ ^ D : ℕ) : ℝ) * (2 / (2 : ℝ) ^ b) := by
  classical
  let A := prefixIndices ℓ b
  let B := (prefixIndices ℓ (ℓ - b))ᶜ
  have hA : A.card = b := prefixIndices_card hb
  have hB : B.card = b := by
    simpa [B, Finset.card_compl, prefixIndices_card (Nat.sub_le ℓ b)] using
      Nat.sub_sub_self hb
  have h := field_distance_failure_le E (shortWords ℓ D) A B scalarInverse
  have hmatch (a : Scalars) : (¬ PassesDistances E b D a) ↔
      (∃ x ∈ shortWords ℓ D, ∀ i ∈ A, (x.val ᵥ* multiplicationKernel E (scalarInverse a).val) i = 0) ∨
      (∃ x ∈ shortWords ℓ D, ∀ i ∈ B, (multiplicationKernel E a.val *ᵥ x.val) i = 0) := by
    simp only [PassesDistances, not_and_or, not_forall, not_le, shortWords,
      Finset.mem_filter, Finset.mem_univ, true_and, A, B, prefixIndices, Finset.mem_compl,
      Finset.mem_filter, Finset.mem_univ, true_and, not_lt, scalarInverse]
    constructor
    · rintro (⟨v, hv, hz, hw⟩ | ⟨v, hv, hz, hw⟩)
      · exact Or.inl ⟨⟨v, hv⟩, hw, hz⟩
      · exact Or.inr ⟨⟨v, hv⟩, hw, hz⟩
    · rintro (⟨v, hw, hz⟩ | ⟨v, hw, hz⟩)
      · exact Or.inl ⟨v.val, v.property, hz, hw⟩
      · exact Or.inr ⟨v.val, v.property, hz, hw⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (h.trans ?_)
  · by_cases hp : PassesDistances E b D a
    · rw [ite_eq_right (fun h => (hmatch a).mpr h hp), distanceCost, ite_eq_left hp, mul_zero]
    · rw [ite_eq_left ((hmatch a).mp hp), distanceCost, ite_eq_right hp, mul_one]
  · have hs : ((shortWords ℓ D).card : ℝ) ≤ (D * ℓ ^ D : ℕ) := by
      exact_mod_cast shortWords_card hℓ
    have hr := add_le_add (distanceRatio_le hℓ E A) (distanceRatio_le hℓ E B)
    rw [hA, hB] at hr ⊢
    rw [show 1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b = 2 / (2 : ℝ) ^ b by ring] at hr
    exact mul_le_mul hs hr (by positivity) (by positivity)

run_cmd do
  let decl := ``distanceCost_expected
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
