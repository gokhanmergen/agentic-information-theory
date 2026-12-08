import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! Fix-free list codes over arbitrary finite alphabets. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*}

/-- The frozen binary predicate with an arbitrary alphabet. -/
def IsBifix (C : List (List α)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ u <+: v ∧ ¬ u <:+ v

def ExtendsBy (C : List (List α)) (k L r s : ℕ) : Prop :=
  ∃ D E : List (List α),
    IsBifix (C ++ D ++ E) ∧ D.map List.length = List.replicate r k ∧
      E.map List.length = List.replicate s L

variable [Fintype α] [DecidableEq α]

def kraft (C : List (List α)) : ℚ :=
  (C.map fun c => ((Fintype.card α : ℚ) ^ c.length)⁻¹).sum

noncomputable def allowedLeft (C : List (List α)) (n : ℕ) : Finset (Word α n) := by
  classical
  exact univ.filter fun w => ∀ c ∈ C, ¬ c <+: w.val

noncomputable def allowedRight (C : List (List α)) (n : ℕ) : Finset (Word α n) := by
  classical
  exact univ.filter fun w => ∀ c ∈ C, ¬ c <:+ w.val

@[simp] theorem mem_allowedLeft {C : List (List α)} {n : ℕ} {w : Word α n} :
    w ∈ allowedLeft C n ↔ ∀ c ∈ C, ¬ c <+: w.val := by
  classical
  simp [allowedLeft]

@[simp] theorem mem_allowedRight {C : List (List α)} {n : ℕ} {w : Word α n} :
    w ∈ allowedRight C n ↔ ∀ c ∈ C, ¬ c <:+ w.val := by
  classical
  simp [allowedRight]

theorem mem_ends_iff {C : List (List α)} {m n : ℕ}
    (hC : ∀ c ∈ C, c.length ≤ m) (hm : m ≤ n) (w : Word α n) :
    w ∈ endBlocks hm hm (allowedLeft C m) (allowedRight C m) ↔
      ∀ c ∈ C, ¬ c <+: w.val ∧ ¬ c <:+ w.val := by
  rw [mem_endBlocks, mem_allowedLeft, mem_allowedRight]
  constructor
  · rintro ⟨hp, hs⟩ c hc
    exact ⟨fun h => hp c hc ((prefix_iff_front (hC c hc) hm w).1 h),
      fun h => hs c hc ((suffix_iff_back (hC c hc) hm w).1 h)⟩
  · intro h
    exact ⟨fun c hc hp => (h c hc).1 ((prefix_iff_front (hC c hc) hm w).2 hp),
      fun c hc hs => (h c hc).2 ((suffix_iff_back (hC c hc) hm w).2 hs)⟩

noncomputable def prefixCylinder (c : List α) (n : ℕ) : Finset (Word α n) := by
  classical
  exact univ.filter fun w => c <+: w.val

@[simp] theorem mem_prefixCylinder {c : List α} {n : ℕ} {w : Word α n} :
    w ∈ prefixCylinder c n ↔ c <+: w.val := by
  classical
  simp [prefixCylinder]

theorem card_prefixCylinder {c : List α} {n : ℕ} (hc : c.length ≤ n) :
    (prefixCylinder c n).card = Fintype.card α ^ (n - c.length) := by
  rw [← card_word, ← card_univ]
  apply card_nbij' (back (a := n - c.length) (by omega))
    (join (show c.length + (n - c.length) = n by omega) ⟨c, rfl⟩)
  · intro _ _
    exact mem_univ _
  · intro w _
    exact mem_prefixCylinder.mpr (List.prefix_append c w.val)
  · intro w hw
    obtain ⟨y, h⟩ := mem_prefixCylinder.mp hw
    apply Subtype.ext
    change c ++ w.val.drop (n - (n - c.length)) = w.val
    rw [show n - (n - c.length) = c.length by omega, ← h, List.drop_append_length]
  · intro w _
    exact back_join _ _ _

theorem density_prefixCylinder [Nonempty α] {c : List α} {n : ℕ} (hc : c.length ≤ n) :
    density (prefixCylinder c n) = ((Fintype.card α : ℚ) ^ c.length)⁻¹ := by
  have hq : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  unfold density
  rw [card_prefixCylinder hc, Nat.cast_pow]
  conv_lhs =>
    arg 2
    rw [show n = c.length + (n - c.length) by omega, pow_add]
  field_simp

theorem density_allowedLeft [Nonempty α] {C : List (List α)} {n : ℕ}
    (hC : IsBifix C) (hn : ∀ c ∈ C, c.length ≤ n) :
    density (allowedLeft C n) = 1 - kraft C := by
  classical
  let T := C.toFinset.biUnion (fun c => prefixCylinder c n)
  have hT : Tᶜ = allowedLeft C n := by
    ext w
    simp [T, not_exists, not_and]
  have hDisj : (C.toFinset : Set (List α)).PairwiseDisjoint
      (fun c => prefixCylinder c n) := by
    intro c hc d hd hne
    simp only [Finset.mem_coe, List.mem_toFinset] at hc hd
    change Disjoint (prefixCylinder c n) (prefixCylinder d n)
    rw [disjoint_left]
    intro w hwc hwd
    have hp := List.prefix_iff_eq_take.mp (mem_prefixCylinder.mp hwc)
    have hq := List.prefix_iff_eq_take.mp (mem_prefixCylinder.mp hwd)
    rcases le_total c.length d.length with hle | hle
    · apply (hC.2 c hc d hd hne).1
      rw [List.prefix_iff_eq_take]
      conv_rhs => rw [hq, List.take_take, Nat.min_eq_left hle]
      exact hp
    · apply (hC.2 d hd c hc hne.symm).1
      rw [List.prefix_iff_eq_take]
      conv_rhs => rw [hp, List.take_take, Nat.min_eq_left hle]
      exact hq
  have hK : density T = kraft C := by
    unfold density T
    rw [card_biUnion hDisj, Nat.cast_sum, sum_div]
    change (∑ c ∈ C.toFinset, density (prefixCylinder c n)) = kraft C
    rw [List.sum_toFinset _ hC.1]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun c hc => density_prefixCylinder (hn c hc)
  have hu : density (univ : Finset (Word α n)) = 1 := by
    have hq : (Fintype.card α : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    simp [density, card_word, hq]
  have h := density_sdiff_add (show T ⊆ univ from subset_univ _)
  rw [← compl_eq_univ_sdiff, hT, hK, hu] at h
  linarith

theorem isBifix_reversed {C : List (List α)} (hC : IsBifix C) :
    IsBifix (C.map List.reverse) := by
  refine ⟨hC.1.map List.reverse_injective, ?_⟩
  intro u hu v hv hne
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have h := hC.2 c hc d hd (fun he => hne (congrArg List.reverse he))
  exact ⟨fun hp => h.2 (by simpa using hp.reverse), fun hs => h.1 (by simpa using hs.reverse)⟩

theorem density_allowedRight [Nonempty α] {C : List (List α)} {n : ℕ}
    (hC : IsBifix C) (hn : ∀ c ∈ C, c.length ≤ n) :
    density (allowedRight C n) = 1 - kraft C := by
  let rev : Word α n ≃ Word α n :=
    { toFun := fun w => ⟨w.val.reverse, by simp [w.property]⟩
      invFun := fun w => ⟨w.val.reverse, by simp [w.property]⟩
      left_inv := fun w => Subtype.ext (List.reverse_reverse w.val)
      right_inv := fun w => Subtype.ext (List.reverse_reverse w.val) }
  have hcard : (allowedRight C n).card = (allowedLeft (C.map List.reverse) n).card := by
    apply card_equiv rev
    intro w
    simp only [mem_allowedRight, mem_allowedLeft]
    constructor
    · intro h c hc hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact h d hd (by simpa [rev] using hp.reverse)
    · intro h c hc hs
      exact h c.reverse (List.mem_map_of_mem hc) (by simpa [rev] using hs.reverse)
  have hlen : ∀ c ∈ C.map List.reverse, c.length ≤ n := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa using hn d hd
  have hK : kraft (C.map List.reverse) = kraft C := by
    simp [kraft, List.map_map, Function.comp_def]
  have h := density_allowedLeft (isBifix_reversed hC) hlen
  rw [hK] at h
  unfold density at h ⊢
  rwa [hcard]

/-- The list of underlying words, retaining a proof that the lengths are all equal. -/
noncomputable def asList {n : ℕ} (D : Finset (Word α n)) : List (List α) :=
  D.toList.map Subtype.val

@[simp] theorem asList_lengths {n : ℕ} (D : Finset (Word α n)) :
    (asList D).map List.length = List.replicate D.card n := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [asList], ?_⟩
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
  exact v.property

@[simp] theorem mem_asList {n : ℕ} {D : Finset (Word α n)} {w : List α} :
    w ∈ asList D ↔ ∃ v ∈ D, v.val = w := by
  simp [asList]

theorem nodup_asList {n : ℕ} (D : Finset (Word α n)) : (asList D).Nodup :=
  (nodup_toList D).map Subtype.val_injective

/-- Combining two disjoint layers of a code preserves fix-freeness when all cross checks pass. -/
theorem isBifix_append {C D : List (List α)} (hC : IsBifix C) (hD : IsBifix D)
    (hCD : ∀ u ∈ C, ∀ v ∈ D,
      (¬ u <+: v ∧ ¬ u <:+ v) ∧ (¬ v <+: u ∧ ¬ v <:+ u)) : IsBifix (C ++ D) := by
  refine ⟨List.nodup_append.mpr ⟨hC.1, hD.1, ?_⟩, ?_⟩
  · intro u hu v hv h
    exact (hCD u hu v hv).1.1 (h ▸ List.prefix_refl _)
  · intro u hu v hv hne
    rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
    · exact hC.2 u hu v hv hne
    · exact (hCD u hu v hv).1
    · exact (hCD v hv u hu).2
    · exact hD.2 u hu v hv hne

theorem isBifix_asList {n : ℕ} (D : Finset (Word α n)) : IsBifix (asList D) := by
  refine ⟨nodup_asList D, ?_⟩
  intro u hu v hv hne
  obtain ⟨x, _, rfl⟩ := mem_asList.mp hu
  obtain ⟨y, _, rfl⟩ := mem_asList.mp hv
  have hlen : x.val.length = y.val.length := x.property.trans y.property.symm
  exact ⟨fun hp => hne (hp.eq_of_length hlen), fun hs => hne (hs.eq_of_length hlen)⟩

theorem extendsBy_of_selection {C : List (List α)} {m k L r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : m < k) (hk : k < L)
    (D : Finset (Word α k)) (E : Finset (Word α L))
    (hD : D ⊆ endBlocks hm.le hm.le (allowedLeft C m) (allowedRight C m))
    (hE : E ⊆ residual hm.le hk.le (allowedLeft C m) (allowedRight C m) D)
    (hr : D.card = r) (hs : E.card = s) :
    ExtendsBy C k L r s := by
  refine ⟨asList D, asList E, ?_, by rw [asList_lengths, hr], by rw [asList_lengths, hs]⟩
  have hCD : IsBifix (C ++ asList D) := by
    apply isBifix_append hC (isBifix_asList D)
    intro u hu v hv
    obtain ⟨w, hw, rfl⟩ := mem_asList.mp hv
    have h := (mem_ends_iff hCm hm.le w).1 (hD hw) u hu
    have hu' := hCm u hu
    exact ⟨h, fun hp => by have := hp.length_le; omega,
      fun hs => by have := hs.length_le; omega⟩
  apply isBifix_append hCD (isBifix_asList E)
  intro u hu v hv
  obtain ⟨w, hw, rfl⟩ := mem_asList.mp hv
  have h := (mem_residual ..).mp (hE hw)
  rcases List.mem_append.mp hu with hu | hu
  · have hu' := hCm u hu
    exact ⟨(mem_ends_iff hCm (hm.le.trans hk.le) w).1 ((mem_endBlocks ..).2 h.1) u hu,
      fun hp => by have := hp.length_le; omega,
      fun hs => by have := hs.length_le; omega⟩
  · obtain ⟨x, hx, rfl⟩ := mem_asList.mp hu
    have hlen := x.property
    exact ⟨⟨fun hp => h.2.1 (by
                have heq : x = front hk.le w := Subtype.ext (by
                  simpa [List.prefix_iff_eq_take, hlen, front] using hp)
                exact heq ▸ hx),
              fun hp => h.2.2 (by
                have heq : x = back hk.le w := Subtype.ext (by
                  simpa [List.suffix_iff_eq_drop, hlen, w.property, back] using hp)
                exact heq ▸ hx)⟩,
      fun hp => by have := hp.length_le; omega,
      fun hs => by have := hs.length_le; omega⟩

/-- An overlap of the stated size suffices for an extension with exact multiplicities. -/
theorem extendsBy_of_overlap [Nonempty α] {C : List (List α)} {m k L r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : m < k) (hk : k < L)
    (hgap : k + m ≤ L)
    (hA : density (allowedLeft C m) = 1 - kraft C)
    (hB : density (allowedRight C m) = 1 - kraft C)
    (D : Finset (Word α k))
    (hD : D ⊆ endBlocks hm.le hm.le (allowedLeft C m) (allowedRight C m))
    (hr : D.card = r)
    (hJ : 2 * (1 / 2 - kraft C) * density D - (1 / 2 - kraft C) ^ 2 ≤
      density (overlap hk.le D))
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  have hE : (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤
      density (residual hm.le hk.le (allowedLeft C m) (allowedRight C m) D) := by
    have hd : density D = (r : ℚ) / (Fintype.card α : ℚ) ^ k := by rw [density, hr]
    rw [density_residual_threeQuarters hm.le hgap _ _ D hD _ hA hB]
    linarith
  obtain ⟨E, he, hcard⟩ := exists_subset_card_eq (card_le_of_le_density hE)
  exact extendsBy_of_selection hC hCm hm hk D E hD he hr hcard

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
