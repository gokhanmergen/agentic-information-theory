import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FavorableEnds

/-! The binary adjacent-layer transition deficits are bounded by the densities of favorable
endpoint blocks. This certifies the direct construction for sufficiently small first layers. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

/-- The eligible left ends with at most one eligible prepend. -/
def adjacentFavorableLeft {m : ℕ} (A : Finset (Word Bool m)) : Finset (Word Bool m) :=
  A.filter fun x => (allowedPrepends 1 A x).card ≤ 1

/-- The eligible right ends with at most one eligible append. -/
def adjacentFavorableRight {m : ℕ} (B : Finset (Word Bool m)) : Finset (Word Bool m) :=
  B.filter fun y => (allowedAppends 1 B y).card ≤ 1

/-- The density of words that pass the first block test and fail the second. -/
def adjacentDeficit {m : ℕ} (A : Finset (Word Bool m)) : ℚ :=
  density A - density (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A)

private theorem card_adjacent_prepends {m : ℕ} (A : Finset (Word Bool m)) :
    (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card =
      ∑ x ∈ A, (allowedPrepends 1 A x).card := by
  rw [card_eq_sum_card_fiberwise (f := back (by omega : m ≤ m + 1))
    (t := A) (fun _ hw => (mem_endBlocks ..).1 hw |>.2)]
  apply sum_congr rfl
  intro x hx
  refine card_nbij' (front (by omega : 1 ≤ m + 1)) (join (Nat.add_comm 1 m) · x) ?_ ?_ ?_ ?_
  · intro w hw
    change w ∈ (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).filter
      (fun w => back (by omega : m ≤ m + 1) w = x) at hw
    have hends := (mem_endBlocks ..).1 (mem_filter.1 hw).1
    have hx' := (mem_filter.1 hw).2
    change front (by omega : 1 ≤ m + 1) w ∈ allowedPrepends 1 A x
    rw [← hx']
    have hj := join_eq (Nat.add_comm 1 m) w
    simp only [allowedPrepends, mem_filter, mem_univ, true_and]
    convert hends.1 using 1
    apply Subtype.ext
    exact congrArg (List.take m) (congrArg Subtype.val hj)
  · intro z hz
    change z ∈ allowedPrepends 1 A x at hz
    have hz' := (mem_filter.1 hz).2
    change join (Nat.add_comm 1 m) z x ∈
      (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).filter
        (fun w => back (by omega : m ≤ m + 1) w = x)
    refine mem_filter.2 ⟨(mem_endBlocks ..).2 ⟨?_, by simpa using hx⟩, by simp⟩
    have he : (join (Nat.add_comm 1 m) z x).val = (join (rfl : 1 + m = 1 + m) z x).val := rfl
    simpa only [front, he] using hz'
  · intro w hw
    have hx' : back (by omega : m ≤ m + 1) w = x := (mem_filter.1 hw).2
    rw [← hx']
    exact join_eq (Nat.add_comm 1 m) w
  · intro z _
    exact front_join (Nat.add_comm 1 m) z x

private theorem card_adjacent_appends {m : ℕ} (B : Finset (Word Bool m)) :
    (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) B B).card =
      ∑ y ∈ B, (allowedAppends 1 B y).card := by
  rw [card_eq_sum_card_fiberwise (f := front (by omega : m ≤ m + 1))
    (t := B) (fun _ hw => (mem_endBlocks ..).1 hw |>.1)]
  apply sum_congr rfl
  intro y hy
  refine card_nbij' (back (by omega : 1 ≤ m + 1)) (join rfl y) ?_ ?_ ?_ ?_
  · intro w hw
    have hends := (mem_endBlocks ..).1 (mem_filter.1 hw).1
    have hy' : front (by omega : m ≤ m + 1) w = y := (mem_filter.1 hw).2
    change back (by omega : 1 ≤ m + 1) w ∈ allowedAppends 1 B y
    rw [← hy']
    exact mem_filter.2 ⟨mem_univ _, by rw [join_eq rfl w]; exact hends.2⟩
  · intro z hz
    have hz' := (mem_filter.1 hz).2
    exact mem_filter.2
      ⟨(mem_endBlocks ..).2 ⟨by simpa using hy, hz'⟩, front_join rfl y z⟩
  · intro w hw
    have hy' : front (by omega : m ≤ m + 1) w = y := (mem_filter.1 hw).2
    rw [← hy']
    exact join_eq rfl w
  · intro z _
    exact back_join rfl y z

private theorem deficit_nonneg_of_count {m : ℕ} (A : Finset (Word Bool m))
    (f : Word Bool m → Finset (Word Bool 1))
    (hc : (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card =
      ∑ x ∈ A, (f x).card) : 0 ≤ adjacentDeficit A := by
  have hcard : (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card ≤
      A.card * 2 := by
    rw [hc]
    calc
      _ ≤ ∑ _ ∈ A, (2 : ℕ) := sum_le_sum fun x _ => by
        simpa [card_word] using (card_le_univ (f x))
      _ = _ := by simp
  unfold adjacentDeficit
  apply sub_nonneg.mpr
  simp only [density, Fintype.card_bool, Nat.cast_ofNat, pow_succ]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card : ℚ) ≤
      (A.card : ℚ) * 2 := by exact_mod_cast hcard
  calc
    _ ≤ ((A.card : ℚ) * 2) * 2 ^ m :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by ring

private theorem deficit_le_favorable_density {m : ℕ} (A : Finset (Word Bool m))
    (f : Word Bool m → ℕ)
    (hc : (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card =
      ∑ x ∈ A, f x) :
    adjacentDeficit A ≤ density (A.filter fun x => f x ≤ 1) := by
  let good := A.filter fun x => f x ≤ 1
  have hcard : A.card * 2 ≤
      (endBlocks (by omega : m ≤ m + 1) (by omega : m ≤ m + 1) A A).card + good.card * 2 := by
    calc
      _ = ∑ _ ∈ A, (2 : ℕ) := by simp
      _ ≤ ∑ x ∈ A, (f x + if f x ≤ 1 then 2 else 0) := by
        apply sum_le_sum
        intro x _
        split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib, hc, ← sum_filter]; simp [good]
  unfold adjacentDeficit
  apply (sub_le_iff_le_add).mpr
  change density A ≤ density good + density (endBlocks _ _ A A)
  have hscaled (S : Finset (Word Bool m)) :
      density S = ((S.card : ℚ) * 2) / (2 : ℚ) ^ (m + 1) := by
    simp only [density, Fintype.card_bool, Nat.cast_ofNat, pow_succ]
    field_simp
  rw [hscaled A, hscaled good]
  simp only [density, Fintype.card_bool, Nat.cast_ofNat]
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right (show 0 < (2 : ℚ) ^ (m + 1) by positivity)).mpr
  rw [add_comm ((good.card : ℚ) * 2)]
  exact_mod_cast hcard

theorem adjacentDeficit_nonneg {m : ℕ} (A : Finset (Word Bool m)) : 0 ≤ adjacentDeficit A :=
  deficit_nonneg_of_count A (allowedPrepends 1 A) (card_adjacent_prepends A)

theorem adjacentDeficit_le_leftFavorable {m : ℕ} (A : Finset (Word Bool m)) :
    adjacentDeficit A ≤ density (adjacentFavorableLeft A) :=
  deficit_le_favorable_density A (fun x => (allowedPrepends 1 A x).card) (card_adjacent_prepends A)

theorem adjacentDeficit_le_rightFavorable {m : ℕ} (B : Finset (Word Bool m)) :
    adjacentDeficit B ≤ density (adjacentFavorableRight B) :=
  deficit_le_favorable_density B (fun y => (allowedAppends 1 B y).card) (card_adjacent_appends B)

/-- The binary favorable rectangle has density at least the product of deficits. -/
theorem adjacentDeficit_product_le_favorable {m k : ℕ} (hk : 2 * m ≤ k)
    (A B : Finset (Word Bool m)) :
    adjacentDeficit A * adjacentDeficit B ≤
      density (endBlocks (by omega : m ≤ k) (by omega : m ≤ k)
        (adjacentFavorableLeft A) (adjacentFavorableRight B)) := by
  rw [density_endBlocks (by omega : m + m ≤ k)]
  exact mul_le_mul (adjacentDeficit_le_leftFavorable A) (adjacentDeficit_le_rightFavorable B)
    (adjacentDeficit_nonneg B) (density_nonneg _)

/-- Direct adjacent-layer extension when the first-layer request fits within the favorable
rectangle, at the exact `3/4` threshold. -/
theorem extendsBy_adjacent_of_favorable_size {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : m < k) (hk : 2 * m ≤ k)
    (hr : (r : ℚ) / 2 ^ k ≤
      density (endBlocks hm.le hm.le (adjacentFavorableLeft (allowedLeft C m))
        (adjacentFavorableRight (allowedRight C m))))
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4) :
    ExtendsBy C k (k + 1) r s := by
  refine extendsBy_of_favorableEnds hC hCm hm hk (by decide)
      (adjacentFavorableLeft (allowedLeft C m)) (adjacentFavorableRight (allowedRight C m))
      (filter_subset ..) (filter_subset ..) ?_ ?_ ?_
  · intro x hx y hy
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    simp only [Fintype.card_bool, pow_one]
    omega
  · exact card_le_of_le_density (by simpa using hr)
  · simpa using hK

/-- In particular, the direct extension works when the first-layer density is at most
the product of the two transition deficits. -/
theorem extendsBy_adjacent_of_deficit_size {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : m < k) (hk : 2 * m ≤ k)
    (hr : (r : ℚ) / 2 ^ k ≤ adjacentDeficit (allowedLeft C m) * adjacentDeficit (allowedRight C m))
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4) :
    ExtendsBy C k (k + 1) r s :=
  extendsBy_adjacent_of_favorable_size hC hCm hm hk
    (hr.trans (adjacentDeficit_product_le_favorable hk _ _)) hK

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.adjacentDeficit_product_le_favorable,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_adjacent_of_favorable_size,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_adjacent_of_deficit_size] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
