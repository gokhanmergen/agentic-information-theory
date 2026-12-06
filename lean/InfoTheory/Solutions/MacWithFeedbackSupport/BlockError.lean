import InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCodes

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private theorem one_sub_prod_le_sum {I : Type*} (s : Finset I) (p : I → ℝ)
    (hnn : ∀ i ∈ s, 0 ≤ p i) (hle : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, show 1 - p i * (∏ j ∈ s, p j) =
      (1 - p i) + p i * (1 - ∏ j ∈ s, p j) by ring]
    have hnns j (hj : j ∈ s) := hnn j (Finset.mem_insert_of_mem hj)
    have hles j (hj : j ∈ s) := hle j (Finset.mem_insert_of_mem hj)
    have hprod := sub_nonneg.mpr (Finset.prod_le_one₀ hnns hles)
    exact add_le_add_right ((mul_le_of_le_one_left hprod
      (hle i (Finset.mem_insert_self _ _))).trans (ih hnns hles)) _

/-- A block code can be compared with independent ideal blocks on the event that
every prescribed local decoder test succeeds. -/
theorem errorAt_le_sum_block_failures {n M₁ M₂ : ℕ}
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (x : Fin n → X₁ × X₂)
    (good : Fin n → Y → Prop) [∀ i, DecidablePred (good i)]
    (heq : ∀ y : Fin n → Y, (∀ i, good i (y i)) →
      c.likelihood W m₁ m₂ y = ∏ i, W.trans (x i) (y i))
    (hdecode : ∀ y : Fin n → Y, (∀ i, good i (y i)) → c.dec y = (m₁, m₂)) :
    c.errorAt W m₁ m₂ ≤ ∑ i, (1 - ∑ z ∈ Finset.univ.filter (good i), W.trans (x i) z) := by
  classical
  let select (i : Fin n) : Finset Y := Finset.univ.filter (good i)
  let p (i : Fin n) : ℝ := ∑ z ∈ select i, W.trans (x i) z
  have hp0 (i : Fin n) : 0 ≤ p i := Finset.sum_nonneg fun z _ => W.nonneg _ z
  have hp1 (i : Fin n) : p i ≤ 1 := by
    rw [← W.sum_one (x i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => W.nonneg _ z
  let success (y : Fin n → Y) : ℝ :=
    if c.dec y = (m₁, m₂) then c.likelihood W m₁ m₂ y else 0
  have hmass : (∑ y, c.likelihood W m₁ m₂ y) = 1 :=
    Bridge.feedbackCausalProd_sum_one n
      (fun i h y => W.trans (c.enc₁ i m₁ h, c.enc₂ i m₂ h) y) (fun _ _ => W.sum_one _)
  have hsuccess : c.errorAt W m₁ m₂ = 1 - ∑ y, success y := by
    rw [← hmass, ← Finset.sum_sub_distrib]
    unfold errorAt
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : c.dec y = (m₁, m₂) <;> simp [success, hy]
  have hprod : (∏ i, p i) ≤ ∑ y, success y := by
    dsimp only [p]
    rw [Finset.prod_univ_sum]
    calc
      _ = ∑ y ∈ Fintype.piFinset select, success y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hg (i : Fin n) : good i (y i) :=
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
        simpa only [success, hdecode y hg, ite_true] using (heq y hg).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro y _ _
        unfold success likelihood strategyLikelihood
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => W.nonneg _ _
        · exact le_rfl)
  rw [hsuccess]
  exact (sub_le_sub_left hprod 1).trans (one_sub_prod_le_sum Finset.univ p
    (fun i _ => hp0 i) (fun i _ => hp1 i))

end InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.errorAt_le_sum_block_failures
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
