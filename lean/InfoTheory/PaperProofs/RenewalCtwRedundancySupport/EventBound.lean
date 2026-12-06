import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.AgeCounts
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.ShallowTree
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Mixture
import Mathlib.Algebra.BigOperators.Intervals

/-! The finite event bound for the full unknown-past KT-CTW mixture. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

private def ageIn (lo hi : ℕ) (row : Row) : Bool :=
  match observedAge row.1 with
  | none => false
  | some a => decide (lo ≤ a ∧ a < hi)

private theorem count_ageIn (rs : List Row) (lo hi : ℕ) :
    rs.countP (ageIn lo hi) = ∑ r ∈ Finset.Ico lo hi, visits r rs := by
  classical
  induction rs with
  | nil => simp [visits]
  | cons row rest ih =>
    simp only [visits, List.countP_cons, Finset.sum_add_distrib]
    change rest.countP (ageIn lo hi) + _ = (∑ r ∈ Finset.Ico lo hi, visits r rest) + _
    rw [ih]
    congr 1
    cases ha : observedAge row.1 with
    | none => simp [ageIn, ha]
    | some a => simp [ageIn, ha, beq_iff_eq, Finset.sum_ite_eq, Finset.mem_Ico]

private def bitAtDepth (depth : ℕ) (bit : Bool) (row : Row) : Bool :=
  (afterZeros depth row.1).isSome && (row.2 == bit)

private theorem count_bitAtDepth (d : ℕ) (bit : Bool) (rs : List Row) :
    ((zeroRows d rs).map Prod.snd).count bit = rs.countP (bitAtDepth d bit) := by
  rw [zeroRows_eq_filterMap, List.count_eq_countP, List.countP_map, List.countP_filterMap]
  congr 1
  funext row
  rcases row with ⟨past, b⟩
  cases b <;> cases bit <;> cases h : afterZeros d past <;>
    simp [h, bitAtDepth, Function.comp_def]

private theorem count_removed (rule : Prescription) (rs : List Row) (p : Row → Bool) :
    (retained rule rs).countP p +
      rs.countP (fun row => !(rule row.1).isNone && p row) = rs.countP p := by
  have h := (List.countP_eq_countP_filter_add rs p (fun row => (rule row.1).isNone)).symm
  rw [List.countP_filter, List.countP_filter] at h
  simpa only [retained, List.countP_filter, Bool.and_comm] using h

private theorem prescribed_matches {rule : Prescription} {rs : List Row} {row : Row}
    {b : Bool} (h : obeys rule rs = true) (hr : row ∈ rs) (hb : rule row.1 = some b) :
    row.2 = b := by
  have hm := List.all_eq_true.mp h _ hr
  simp only [hb, Option.isNone_some, Bool.false_or, beq_iff_eq, Option.some.injEq] at hm
  exact hm.symm

private theorem gapEvent_shallow_counts {s length m h d : ℕ} {word : List Bool}
    (he : gapEvent s length m word) (hsh : s ≤ h) (hh : h < length) (hd : d ≤ h) :
    let rs := rows word
    let keep := retained (renewalPrescription s length) rs
    (((zeroRows d keep).map Prod.snd).count false + m * (length - h - 1) ≤
        ((zeroRows d rs).map Prod.snd).count false) ∧
      (((zeroRows d keep).map Prod.snd).count true + m ≤
        ((zeroRows d rs).map Prod.snd).count true) := by
  dsimp only
  simp only [count_bitAtDepth]
  let rule := renewalPrescription s length
  have hz : m * (length - h - 1) ≤ (rows word).countP (ageIn h (length - 1)) := by
    rw [count_ageIn]
    calc
      _ = ∑ r ∈ Finset.Ico h (length - 1), m := by
        simp [Nat.card_Ico, Nat.mul_comm, Nat.sub_sub, Nat.add_comm]
      _ ≤ _ := Finset.sum_le_sum fun r hr =>
        he.2.trans (completed_le_visits word (by have := Finset.mem_Ico.mp hr; omega))
  have hcatch (b : Bool) :
      (retained rule (rows word)).countP (bitAtDepth d b) +
        (rows word).countP (fun row => !(rule row.1).isNone && bitAtDepth d b row) =
      (rows word).countP (bitAtDepth d b) := count_removed rule _ _
  constructor
  · rw [← hcatch false]
    apply Nat.add_le_add_left (hz.trans ?_)
    apply List.countP_mono_left
    intro row hr hp
    cases ha : observedAge row.1 with
    | none => simp [ageIn, ha] at hp
    | some a =>
      have had : h ≤ a ∧ a < length - 1 := by simpa [ageIn, ha] using hp
      have hb : rule row.1 = some false := by
        simpa [show a + 1 ≠ length by omega] using
          prescription_of_age ha (by omega : s ≤ a) (by omega : a < length)
      have hbit := prescribed_matches he.1 hr hb
      simp [hb, bitAtDepth, afterZeros_isSome_of_age (hd.trans had.1) ha, hbit]
  · rw [← hcatch true]
    apply Nat.add_le_add_left (he.2.trans ?_)
    change completed length (rows word) ≤ _
    apply List.countP_mono_left
    intro row _ hp
    have hb : row.2 = true := (Bool.and_eq_true_iff.mp hp).1
    have ha : observedAge row.1 = some (length - 1) :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).2
    have hpr : rule row.1 = some true := by
      simpa [show length - 1 + 1 = length by omega] using
        prescription_of_age ha (by omega : s ≤ length - 1) (by omega : length - 1 < length)
    simp [hpr, bitAtDepth, afterZeros_isSome_of_age (by omega : d ≤ length - 1) ha, hb]

/-- All trees give the same event bound, regardless of where the zero path stops. -/
theorem tree_gapEvent_bound {s length m h : ℕ} {word : List Bool}
    (tree : Tree) (he : gapEvent s length m word) (hsh : s ≤ h) (hh : h < length) :
    treeWeight tree (rows word) ≤
      max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s)) *
        forcedWeight tree (renewalPrescription s length) word := by
  rw [forcedWeight, ite_eq_left he.1]
  have hsub : (retained (renewalPrescription s length) (rows word)).Sublist (rows word) :=
    List.filter_sublist
  by_cases hdeep : h ≤ tree.zeroDepth
  · exact (deep_tree_likelihood_bound tree (by omega) hsub
      (gapEvent_pureAgeInterval he hh)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (treeWeight_pos _ _).le)
  · have hc := gapEvent_shallow_counts he hsh hh (d := tree.zeroDepth) (by omega)
    have hb := shallow_tree_likelihood_bound tree (length - h - 1) m hsub hc.1 hc.2
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      show length - h - 1 + 1 = length - h by omega] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (treeWeight_pos _ _).le)

/-- The exact probability bound for a specified number of completed length-`length` gaps. -/
theorem ctw_gapEvent_bound (n s length m h : ℕ) (hsh : s ≤ h) (hh : h < length) :
    (∑ word : Word n with gapEvent s length m (List.ofFn word), ctwWeight (List.ofFn word)) ≤
      max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s)) := by
  classical
  apply ctw_event_le_of_tree_event_le
  intro tree
  let bound := max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s))
  have hb : 0 ≤ bound := le_trans (pow_nonneg (by positivity) _) (le_max_left _ _)
  calc
    _ ≤ ∑ word : Word n with gapEvent s length m (List.ofFn word),
        bound * forcedWeight tree (renewalPrescription s length) (List.ofFn word) :=
      Finset.sum_le_sum fun w hw => tree_gapEvent_bound tree (Finset.mem_filter.mp hw).2 hsh hh
    _ ≤ ∑ word : Word n, bound * forcedWeight tree (renewalPrescription s length) (List.ofFn word) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
        mul_nonneg hb (forcedWeight_nonneg _ _ _)
    _ = bound := by rw [← Finset.mul_sum, forcedWeight_sum, mul_one]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
