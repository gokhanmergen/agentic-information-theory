import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes

/-! Exact extension for small requests from endpoint pairs with favorable shadow counts. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Allowed (d)-letter prepends for the left test. -/
def allowedPrepends {m : ℕ} (d : ℕ) (A : Finset (Word α m)) (x : Word α m) :
    Finset (Word α d) :=
  univ.filter fun z => front (by omega : m ≤ d + m) (join rfl z x) ∈ A

/-- Allowed (d)-letter appends for the right test. -/
def allowedAppends {m : ℕ} (d : ℕ) (B : Finset (Word α m)) (y : Word α m) :
    Finset (Word α d) :=
  univ.filter fun z => back (by omega : m ≤ m + d) (join rfl y z) ∈ B

private theorem back_append {m k d : ℕ} (hk : m ≤ k) (v : Word α k) (z : Word α d) :
    back (by omega : m ≤ k + d) (join rfl v z) =
      back (by omega : m ≤ m + d) (join rfl (back hk v) z) := by
  apply Subtype.ext
  change (v.val ++ z.val).drop (k + d - m) =
    (v.val.drop (k - m) ++ z.val).drop (m + d - m)
  rw [← List.drop_append_of_le_length (show k - m ≤ v.val.length by rw [v.property]; omega),
    List.drop_drop, show k - m + (m + d - m) = k + d - m by omega]

private theorem front_prepend {m k d : ℕ} (hk : m ≤ k) (z : Word α d) (v : Word α k) :
    front (by omega : m ≤ k + d) (join (Nat.add_comm d k) z v) =
      front (by omega : m ≤ d + m) (join rfl z (front hk v)) := by
  apply Subtype.ext
  change (z.val ++ v.val).take m = (z.val ++ v.val.take m).take m
  simp only [List.take_append, List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]

private def wordShadow {m k d : ℕ} (hm : m ≤ k)
    (A B : Finset (Word α m)) (v : Word α k) : Finset (Word α (k + d)) :=
  ((allowedPrepends d A (front hm v)).image (fun z => join (Nat.add_comm d k) z v)) ∪
    ((allowedAppends d B (back hm v)).image (fun z => join rfl v z))

private theorem wordShadow_card_le {m k d : ℕ} (hm : m ≤ k) (A B : Finset (Word α m))
    (v : Word α k) :
    (wordShadow (d := d) hm A B v).card ≤
      (allowedPrepends d A (front hm v)).card + (allowedAppends d B (back hm v)).card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- The length-(k+d) shadow of (r) words with favorable end blocks occupies
at most (r q^d) compatible words. -/
theorem favorable_loss_card_le {m k d : ℕ} (hm : m ≤ k) (A B : Finset (Word α m))
    (D : Finset (Word α k))
    (hfavorable : ∀ v ∈ D, (allowedPrepends d A (front hm v)).card +
        (allowedAppends d B (back hm v)).card ≤ Fintype.card α ^ d) :
    ((endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B) \
      residual hm (by omega : k ≤ k + d) A B D).card ≤ D.card * Fintype.card α ^ d := by
  let W := endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B
  let R := residual hm (by omega : k ≤ k + d) A B D
  have hbad : W \ R ⊆ D.biUnion (wordShadow hm A B) := by
    intro w hw
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
    obtain ⟨hwA, hwB⟩ := (mem_endBlocks ..).mp hw
    have hb : front (by omega : k ≤ k + d) w ∈ D ∨ back (by omega : k ≤ k + d) w ∈ D := by
      by_contra! hc
      exact hn ((mem_residual ..).2 ⟨⟨hwA, hwB⟩, hc.1, hc.2⟩)
    rcases hb with hf | hb
    · let v := front (by omega : k ≤ k + d) w
      let z := back (by omega : d ≤ k + d) w
      have he : join (rfl : k + d = k + d) v z = w := join_eq rfl w
      refine mem_biUnion.mpr ⟨v, hf, mem_union_right _ (mem_image.mpr ⟨z, ?_, he⟩)⟩
      rw [← he, back_append hm] at hwB
      exact mem_filter.mpr ⟨mem_univ _, hwB⟩
    · let v := back (by omega : k ≤ k + d) w
      let z := front (by omega : d ≤ k + d) w
      have he : join (Nat.add_comm d k) z v = w := join_eq (Nat.add_comm d k) w
      refine mem_biUnion.mpr ⟨v, hb, mem_union_left _ (mem_image.mpr ⟨z, ?_, he⟩)⟩
      rw [← he, front_prepend hm] at hwA
      exact mem_filter.mpr ⟨mem_univ _, hwA⟩
  calc
    _ ≤ (D.biUnion (wordShadow hm A B)).card := card_le_card hbad
    _ ≤ ∑ v ∈ D, (wordShadow hm A B v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ D, Fintype.card α ^ d := sum_le_sum fun v hv =>
      (wordShadow_card_le hm A B v).trans (hfavorable v hv)
    _ = _ := by simp

/-- If the first request fits in the eligible rectangle with favorable end blocks,
both requested multiplicities fit at the exact three-quarters Kraft threshold. -/
theorem extendsBy_of_favorableEnds {C : List (List α)} {m k d r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : m < k) (hk : 2 * m ≤ k)
    (hd : 0 < d) (A₀ B₀ : Finset (Word α m))
    (hA : A₀ ⊆ allowedLeft C m) (hB : B₀ ⊆ allowedRight C m)
    (hfav : ∀ x ∈ A₀, ∀ y ∈ B₀, (allowedPrepends d (allowedLeft C m) x).card +
        (allowedAppends d (allowedRight C m) y).card ≤ Fintype.card α ^ d)
    (hr : r ≤ (endBlocks hm.le hm.le A₀ B₀).card)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4) :
    ExtendsBy C k (k + d) r s := by
  let A := allowedLeft C m
  let B := allowedRight C m
  let W := endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B
  obtain ⟨D, hD, hDr⟩ := exists_subset_card_eq hr
  let R := residual hm.le (by omega : k ≤ k + d) A B D
  have hsub : R ⊆ W := fun w hw => (mem_endBlocks ..).2 ((mem_residual ..).1 hw).1
  have hD' : D ⊆ endBlocks hm.le hm.le A B := by
    intro v hv
    obtain ⟨hx, hy⟩ := (mem_endBlocks ..).1 (hD hv)
    exact (mem_endBlocks ..).2 ⟨hA hx, hB hy⟩
  have hbad : (W \ R).card ≤ r * Fintype.card α ^ d := by
    rw [← hDr]
    exact favorable_loss_card_le hm.le A B D fun v hv => by
      obtain ⟨hx, hy⟩ := (mem_endBlocks ..).1 (hD hv)
      exact hfav _ hx _ hy
  have hq : 0 < (Fintype.card α : ℚ) := by positivity
  have hloss : density (W \ R) ≤ (r : ℚ) / (Fintype.card α : ℚ) ^ k := by
    unfold density
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : ((W \ R).card : ℚ) ≤ (r : ℚ) * (Fintype.card α : ℚ) ^ d := by
      exact_mod_cast hbad
    calc
      _ ≤ ((r : ℚ) * (Fintype.card α : ℚ) ^ d) * (Fintype.card α : ℚ) ^ k :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hW : density W = (1 - kraft C) ^ 2 := by
    change density (endBlocks _ _ A B) = _
    rw [density_endBlocks (by omega), density_allowedLeft hC hCm, density_allowedRight hC hCm,
      pow_two]
  have hR := density_sdiff_add hsub
  rw [hW] at hR
  have hs : (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ density R := by
    nlinarith only [hR, hK, hloss, sq_nonneg ((1 / 2 : ℚ) - kraft C)]
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq (card_le_of_le_density hs)
  exact extendsBy_of_selection hC hCm hm (by omega) D E hD' hE hDr hEc

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.favorable_loss_card_le,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_of_favorableEnds] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
