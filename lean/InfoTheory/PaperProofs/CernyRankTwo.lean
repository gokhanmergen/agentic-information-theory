import InfoTheory.Problems.CernyConjecture

/-!
# Reset bounds from a short low-rank prefix (Černý conjecture, frozen objects)

All results are about the frozen objects of `InfoTheory.Problems.CernyConjecture`:
update maps `f : Fin A → Fin k → Fin A` and `IsResetSequence`.

* `exists_reset_le_of_prefix` — if a word `u` already brings the set of possible states down
  to at most `r` states and the channel is resettable, then some resetting word has length at
  most `|u| + #{S ⊆ Fin A : 2 ≤ |S| ≤ r}`.  (Along a shortest continuation the possible-state
  sets are pairwise distinct and have between `2` and `r` elements.)
* `exists_reset_le_of_rank_two` — the case `r = 2`: `rt ≤ |u| + A(A-1)/2`.
* `statement_of_letter_rank_le_two` — the Černý bound `(A-1)²` holds for every resettable
  channel having one input letter whose state map has image of size at most `2`.
* `statement_of_le_three` — the frozen `Statement` holds for all `A ≤ 3`, for every alphabet
  size `k`.
* `exists_reset_le_two_pow_sub` — Černý's exponential bound `rt ≤ 2^A - A - 1` (`A ≥ 2`), which
  is one better than Gallager's Problem 4.26 (`2^A - A`).
-/

namespace InfoTheory.PaperProofs.CernyRankTwo

open InfoTheory.Problems.CernyConjecture

section General

variable {A k : ℕ} (f : Fin A → Fin k → Fin A)

/-- The set of states that are possible after reading `w`, from an unknown initial state. -/
def imgSet (w : List (Fin k)) : Finset (Fin A) :=
  Finset.univ.image fun s => w.foldl f s

theorem mem_imgSet {w : List (Fin k)} {x : Fin A} :
    x ∈ imgSet f w ↔ ∃ s, w.foldl f s = x := by
  simp [imgSet]

theorem imgSet_append (u v : List (Fin k)) :
    imgSet f (u ++ v) = (imgSet f u).image fun s => v.foldl f s := by
  ext x
  simp [imgSet, List.foldl_append]

theorem card_imgSet_append_le (u v : List (Fin k)) :
    (imgSet f (u ++ v)).card ≤ (imgSet f u).card := by
  rw [imgSet_append]; exact Finset.card_image_le

/-- Cutting out a segment between two equal possible-state sets preserves the possible-state
    set of the whole word. -/
theorem imgSet_cut {u v r : List (Fin k)} (h : imgSet f u = imgSet f (u ++ v)) :
    imgSet f (u ++ r) = imgSet f (u ++ v ++ r) := by
  rw [imgSet_append, imgSet_append, h]

theorem isReset_iff_imgSet {w : List (Fin k)} :
    IsResetSequence f w ↔ ∀ x ∈ imgSet f w, ∀ y ∈ imgSet f w, x = y := by
  simp only [mem_imgSet]
  constructor
  · rintro h x ⟨s, rfl⟩ y ⟨t, rfl⟩; exact h s t
  · intro h s t; exact h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩

theorem isReset_iff_card_le_one {w : List (Fin k)} :
    IsResetSequence f w ↔ (imgSet f w).card ≤ 1 := by
  rw [isReset_iff_imgSet, Finset.card_le_one]

theorem isReset_append (u : List (Fin k)) {w : List (Fin k)} (hw : IsResetSequence f w) :
    IsResetSequence f (u ++ w) := by
  intro s t; simp only [List.foldl_append]; exact hw _ _

/-- The sets that can occur strictly between rank `r` and synchronization. -/
def midSets (A r : ℕ) : Finset (Finset (Fin A)) :=
  Finset.univ.filter fun s : Finset (Fin A) => 2 ≤ s.card ∧ s.card ≤ r

/-- **Low-rank prefix bound.**  If `u` leaves at most `r` possible states and the channel is
    resettable, a resetting word of length at most `|u| + #{S : 2 ≤ |S| ≤ r}` exists. -/
theorem exists_reset_le_of_prefix (r : ℕ) (u : List (Fin k)) (hu : (imgSet f u).card ≤ r)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ u.length + (midSets A r).card := by
  classical
  have hex : ∃ L, ∃ v : List (Fin k), IsResetSequence f (u ++ v) ∧ v.length = L := by
    obtain ⟨w, hw⟩ := h; exact ⟨_, w, isReset_append f u hw, rfl⟩
  obtain ⟨v, hv, hlen⟩ := Nat.find_spec hex
  refine ⟨u ++ v, hv, ?_⟩
  rw [List.length_append]
  suffices hv' : v.length ≤ (midSets A r).card by omega
  let g : Fin v.length → Finset (Fin A) := fun i => imgSet f (u ++ v.take i)
  -- every intermediate set has between `2` and `r` elements
  have hmaps : ∀ i : Fin v.length, g i ∈ midSets A r := by
    intro i
    simp only [midSets, Finset.mem_filter, Finset.mem_univ, true_and, g]
    refine ⟨?_, (card_imgSet_append_le f u _).trans hu⟩
    by_contra hlt
    have hreset : IsResetSequence f (u ++ v.take i) :=
      (isReset_iff_card_le_one f).2 (by omega)
    have := Nat.find_min' hex ⟨v.take i, hreset, rfl⟩
    have hi := i.2
    simp only [List.length_take] at this
    omega
  -- and they are pairwise distinct
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    set a := v.take i
    set b := (v.drop i).take (j - i)
    set c := v.drop j
    have hdrop : v.drop j = (v.drop i).drop (j - i) := by
      rw [List.drop_drop]; congr 1; omega
    have hv_eq : v = a ++ b ++ c := by
      simp only [a, b, c, List.append_assoc]
      rw [hdrop, List.take_append_drop, List.take_append_drop]
    have hab : a ++ b = v.take j := by
      simp only [a, b]
      rw [← List.take_add]; congr 1; omega
    have hcut := imgSet_cut f (u := u ++ a) (v := b) (r := c)
      (by simp only [g] at hij; rw [List.append_assoc, hab]; exact hij)
    have hreset : IsResetSequence f (u ++ (a ++ c)) := by
      rw [isReset_iff_imgSet, ← List.append_assoc, hcut]
      have : u ++ a ++ b ++ c = u ++ v := by rw [hv_eq]; simp [List.append_assoc]
      rw [this, ← isReset_iff_imgSet]; exact hv
    have hshort : (a ++ c).length < v.length := by
      simp only [a, c, List.length_append, List.length_take, List.length_drop]
      have := i.2; have := j.2; omega
    have := Nat.find_min' hex ⟨a ++ c, hreset, rfl⟩
    omega
  have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := midSets A r)
    (fun i _ => hmaps i) hinj.injOn
  simpa using this

theorem midSets_two (A : ℕ) : midSets A 2 = Finset.powersetCard 2 Finset.univ := by
  ext s
  simp only [midSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  omega

theorem card_midSets_two (A : ℕ) : (midSets A 2).card = A.choose 2 := by
  rw [midSets_two, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Rank-two prefix bound.**  If `u` leaves at most two possible states, then
    `rt ≤ |u| + A(A-1)/2`. -/
theorem exists_reset_le_of_rank_two (u : List (Fin k)) (hu : (imgSet f u).card ≤ 2)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ u.length + A.choose 2 := by
  simpa [card_midSets_two] using exists_reset_le_of_prefix f 2 u hu h

/-- A resettable channel with at least two states has a letter that is not a permutation. -/
theorem exists_letter_rank_lt (hA : 2 ≤ A) (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ x : Fin k, (imgSet f [x]).card ≤ A - 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : ∀ x : Fin k, Function.Injective fun s => f s x := by
    intro x
    have hc : (Finset.univ.image fun s : Fin A => f s x).card =
        (Finset.univ : Finset (Fin A)).card := by
      have h1 := Finset.card_le_univ (Finset.univ.image fun s : Fin A => f s x)
      have h2 := hcon x
      simp only [imgSet, List.foldl_cons, List.foldl_nil] at h2
      rw [Finset.card_univ, Fintype.card_fin] at *
      omega
    have := Finset.card_image_iff.1 hc
    intro s t hst
    exact this (Finset.mem_coe.2 (Finset.mem_univ s)) (Finset.mem_coe.2 (Finset.mem_univ t)) hst
  have hfold : ∀ (w : List (Fin k)) (s t : Fin A), w.foldl f s = w.foldl f t → s = t := by
    intro w
    induction w with
    | nil => intro s t h; simpa using h
    | cons a w ih => intro s t hst; exact hinj a (ih _ _ hst)
  obtain ⟨w, hw⟩ := h
  have := hfold w ⟨0, by omega⟩ ⟨1, by omega⟩ (hw _ _)
  simp [Fin.ext_iff] at this

/-- **Černý bound for channels with a letter of rank at most two.** -/
theorem statement_of_letter_rank_le_two_of_three_le (hA : 3 ≤ A) (x : Fin k)
    (hx : (imgSet f [x]).card ≤ 2) (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (A - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := exists_reset_le_of_rank_two f [x] hx h
  refine ⟨w, hw, hlen.trans ?_⟩
  simp only [List.length_singleton]
  rw [Nat.choose_two_right]
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 3 := ⟨A - 3, by omega⟩
  have h1 : B + 3 - 1 = B + 2 := by omega
  rw [h1]
  have h2 : (B + 3) * (B + 2) / 2 ≤ ((B + 3) * (B + 2)) / 2 := le_refl _
  have h3 : (B + 3) * (B + 2) / 2 * 2 ≤ (B + 3) * (B + 2) := Nat.div_mul_le_self _ _
  nlinarith

end General

/-- **The frozen statement for `A ≤ 3`** (every input alphabet size `k`). -/
theorem statement_of_le_three {A k : ℕ} (hA : A ≤ 3) (f : Fin A → Fin k → Fin A)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (A - 1) ^ 2 := by
  rcases Nat.lt_or_ge A 2 with hA2 | hA2
  · refine ⟨[], fun s t => ?_, Nat.zero_le _⟩
    have : ∀ a b : Fin A, a = b := fun a b => Fin.ext (by omega)
    exact this _ _
  obtain ⟨x, hx⟩ := exists_letter_rank_lt f hA2 h
  rcases Nat.lt_or_ge A 3 with hA3 | hA3
  · -- `A = 2`: the non-permutation letter resets
    refine ⟨[x], (isReset_iff_card_le_one f).2 (by omega), ?_⟩
    simp only [List.length_singleton]
    have : A = 2 := by omega
    subst this; norm_num
  · exact statement_of_letter_rank_le_two_of_three_le f hA3 x (by omega) h

/-- **The frozen statement for channels with a letter of rank at most two.** -/
theorem statement_of_letter_rank_le_two {A k : ℕ} (f : Fin A → Fin k → Fin A) (x : Fin k)
    (hx : (imgSet f [x]).card ≤ 2) (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (A - 1) ^ 2 := by
  rcases Nat.lt_or_ge A 3 with hA | hA
  · exact statement_of_le_three (by omega) f h
  · exact statement_of_letter_rank_le_two_of_three_le f hA x hx h

/-- Sets of size `0`, `1` or `A` are not intermediate sets, so for `A ≥ 2`
    there are at most `2^A - A - 2` sets with `2 ≤ |S| ≤ A - 1`. -/
theorem card_midSets_le (A : ℕ) (hA : 2 ≤ A) : (midSets A (A - 1)).card ≤ 2 ^ A - A - 2 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin A))))
    (fun s : Finset (Fin A) => 2 ≤ s.card ∧ s.card ≤ A - 1)
  have hcompl : Finset.powersetCard 0 (Finset.univ : Finset (Fin A)) ∪
      Finset.powersetCard 1 Finset.univ ∪ Finset.powersetCard A Finset.univ ⊆
      Finset.univ.filter fun s : Finset (Fin A) => ¬ (2 ≤ s.card ∧ s.card ≤ A - 1) := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj1 : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin A)))
      (Finset.powersetCard 1 Finset.univ) :=
    Finset.disjoint_left.2 fun s h0 h1 => by
      rw [Finset.mem_powersetCard] at h0 h1; omega
  have hdisj2 : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin A)) ∪
      Finset.powersetCard 1 Finset.univ) (Finset.powersetCard A Finset.univ) :=
    Finset.disjoint_left.2 fun s h01 hA' => by
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at h01
      rw [Finset.mem_powersetCard] at hA'
      omega
  have hc := Finset.card_le_card hcompl
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self] at hc
  have huniv : (Finset.univ : Finset (Finset (Fin A))).card = 2 ^ A := by
    simp
  unfold midSets
  omega

theorem add_two_le_two_pow (A : ℕ) (hA : 2 ≤ A) : A + 2 ≤ 2 ^ A := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- **Černý's exponential bound** `rt ≤ 2^A - A - 1` for `A ≥ 2`, one better than the
    `2^A - A` of Gallager's Problem 4.26. -/
theorem exists_reset_le_two_pow_sub {A k : ℕ} (hA : 2 ≤ A) (f : Fin A → Fin k → Fin A)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ 2 ^ A - A - 1 := by
  obtain ⟨x, hx⟩ := exists_letter_rank_lt f hA h
  obtain ⟨w, hw, hlen⟩ := exists_reset_le_of_prefix f (A - 1) [x] hx h
  have hc := card_midSets_le A hA
  have hpow := add_two_le_two_pow A hA
  refine ⟨w, hw, ?_⟩
  simp only [List.length_singleton] at hlen
  omega

run_cmd do
  for result in #[``exists_reset_le_of_prefix, ``exists_reset_le_of_rank_two,
      ``exists_letter_rank_lt, ``statement_of_letter_rank_le_two_of_three_le,
      ``statement_of_le_three, ``statement_of_letter_rank_le_two, ``card_midSets_le,
      ``exists_reset_le_two_pow_sub] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CernyRankTwo
