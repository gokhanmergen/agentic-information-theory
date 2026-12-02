import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.GaussianErasureChannelDispersion

/-- The sum of the likelihood lower tails over codewords is bounded by the
sum of their decoder error probabilities plus the likelihood threshold.
The decoder's regions partition the common reference probability measure. -/
theorem likelihood_tail_sum_le {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (likelihood : Fin M → Ω → ℝ≥0∞)
    (hl : ∀ m, Measurable (likelihood m))
    (dec : Ω → Fin M) (hdec : Measurable dec) (a : ℝ≥0∞) :
    (∑ m, (Q.withDensity (likelihood m)) {y | likelihood m y ≤ a}) ≤
      (∑ m, (Q.withDensity (likelihood m)) {y | dec y ≠ m}) + a := by
  classical
  let D (m : Fin M) : Set Ω := {y | dec y = m}
  let L (m : Fin M) : Set Ω := {y | likelihood m y ≤ a}
  have hD (m : Fin M) : MeasurableSet (D m) :=
    hdec (measurableSet_singleton m)
  have hL (m : Fin M) : MeasurableSet (L m) :=
    measurableSet_Iic.preimage (hl m)
  have hdisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) D := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    intro y hi hj
    exact hij (Eq.trans hi.symm hj)
  have hsumD : (∑ m : Fin M, Q (D m)) ≤ 1 := by
    rw [← measure_biUnion_finset hdisjoint (fun m _ => hD m), ← measure_univ (μ := Q)]
    exact measure_mono (Set.subset_univ _)
  have hcap (m : Fin M) : (Q.withDensity (likelihood m)) (L m ∩ D m) ≤ a * Q (D m) := by
    rw [withDensity_apply _ ((hL m).inter (hD m))]
    calc
      _ ≤ ∫⁻ _ in L m ∩ D m, a ∂Q := by
        apply setLIntegral_mono measurable_const
        exact fun y hy => hy.1
      _ = a * Q (L m ∩ D m) := setLIntegral_const _ _
      _ ≤ a * Q (D m) := by gcongr; exact Set.inter_subset_right
  have hsplit (m : Fin M) :
      (Q.withDensity (likelihood m)) (L m) ≤
        (Q.withDensity (likelihood m)) {y | dec y ≠ m} + a * Q (D m) := by
    have hsubset : L m ⊆ {y | dec y ≠ m} ∪ (L m ∩ D m) := by
      intro y hy
      by_cases he : dec y = m
      · exact Or.inr ⟨hy, he⟩
      · exact Or.inl he
    calc
      _ ≤ (Q.withDensity (likelihood m)) ({y | dec y ≠ m} ∪ (L m ∩ D m)) :=
        measure_mono hsubset
      _ ≤ (Q.withDensity (likelihood m)) {y | dec y ≠ m} +
          (Q.withDensity (likelihood m)) (L m ∩ D m) := measure_union_le _ _
      _ ≤ _ := add_le_add (le_refl _) (hcap m)
  change (∑ m, (Q.withDensity (likelihood m)) (L m)) ≤ _
  calc
    _ ≤ ∑ m, ((Q.withDensity (likelihood m)) {y | dec y ≠ m} + a * Q (D m)) :=
      Finset.sum_le_sum fun m _ => hsplit m
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (le_refl _) (mul_le_of_le_one_right' hsumD)

end InfoTheory.Solutions.GaussianErasureChannelDispersion
