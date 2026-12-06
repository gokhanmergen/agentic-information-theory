import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Potential

/-! Entropy potential estimates for a transition window and the endpoint regimes. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem entropyPotential_upper (α x : ℝ) (hα : 0 ≤ α) (hx : x ∈ Set.Icc 0 1) :
    entropyPotential α x ≤ min x (1 - x) ^ α := by
  have h := sub_nonneg.mpr hx.2
  apply Real.rpow_le_rpow (mul_nonneg hx.1 h) _ hα
  exact le_min (by simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 hx.1) hx.1)
    (by simpa using mul_le_mul_of_nonneg_right hx.2 h)

private theorem entropyPotential_lower (α x : ℝ) (hα : 0 ≤ α) (hx : x ∈ Set.Icc 0 1) :
    (min x (1 - x) / 2) ^ α ≤ entropyPotential α x := by
  have h := sub_nonneg.mpr hx.2
  refine Real.rpow_le_rpow (div_nonneg (le_min hx.1 h) (by norm_num)) ?_ hα
  rcases le_total x (1 - x) with hle | hle
  · rw [min_eq_left hle]
    nlinarith [mul_nonneg hx.1 (show 0 ≤ 1 - x - 1 / 2 by linarith)]
  · rw [min_eq_right hle]
    nlinarith [mul_nonneg h (show 0 ≤ x - 1 / 2 by linarith)]

private theorem entropyPotential_le_mul_of_min_le (α x y a : ℝ) (hα : 0 ≤ α)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (ha : 0 ≤ a)
    (h : min y (1 - y) ≤ a * min x (1 - x)) :
    entropyPotential α y ≤ (2 * a) ^ α * entropyPotential α x := by
  have hxmin : 0 ≤ min x (1 - x) := le_min hx.1 (sub_nonneg.mpr hx.2)
  have hymin : 0 ≤ min y (1 - y) := le_min hy.1 (sub_nonneg.mpr hy.2)
  calc
    _ ≤ min y (1 - y) ^ α := entropyPotential_upper α y hα hy
    _ ≤ (a * min x (1 - x)) ^ α := Real.rpow_le_rpow hymin h hα
    _ = (2 * a) ^ α * (min x (1 - x) / 2) ^ α := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * a) (by positivity)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (entropyPotential_lower α x hα hx) (by positivity)

/-- A uniform relative potential bound from good-child and exceptional-child
entropy bounds. The hypotheses apply at both endpoints, including parent
entropy zero or one. The same estimate applies in the middle interval after
dividing absolute child bounds by a common lower bound on the parent minimum. -/
theorem entropyPotential_child_sum_le {ι : Type*} [Fintype ι]
    (B : Finset ι) (x α a b : ℝ) (f : ι → ℝ) (hx : x ∈ Set.Icc 0 1) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (hB : ∀ i ∈ B, min (f i) (1 - f i) ≤ a * min x (1 - x))
    (hGood : ∀ i ∉ B, min (f i) (1 - f i) ≤ b * min x (1 - x)) :
    (∑ i, entropyPotential α (f i)) ≤
      ((B.card : ℝ) * (2 * a) ^ α + (Fintype.card ι - B.card : ℕ) * (2 * b) ^ α) *
        entropyPotential α x := by
  classical
  have hsplit : (∑ i ∈ B, entropyPotential α (f i)) +
      ∑ i ∈ Finset.univ \ B, entropyPotential α (f i) = ∑ i, entropyPotential α (f i) :=
    by simpa only [add_comm] using
      Finset.sum_sdiff (f := fun i => entropyPotential α (f i)) (Finset.subset_univ B)
  rw [← hsplit, add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ B, ((2 * a) ^ α * entropyPotential α x) :=
        Finset.sum_le_sum fun i hi => entropyPotential_le_mul_of_min_le α x (f i) a hα hx (hf i) ha (hB i hi)
      _ = _ := by simp [mul_assoc]
  · calc
      _ ≤ ∑ _i ∈ Finset.univ \ B, ((2 * b) ^ α * entropyPotential α x) :=
        Finset.sum_le_sum fun i hi => entropyPotential_le_mul_of_min_le α x (f i) b hα hx (hf i) hb
          (hGood i (Finset.mem_sdiff.mp hi).2)
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ B), mul_assoc]

run_cmd do
  let decl := ``entropyPotential_child_sum_le
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
