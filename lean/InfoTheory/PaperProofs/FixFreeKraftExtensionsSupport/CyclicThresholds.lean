import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowAgreement
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowSelection

/-! Cyclic window bounds in the fixed-length word representation. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private theorem card_equiv {X Y : Type*} (e : X ≃ Y)
    (A : Finset X) (B : Finset Y) (hmem : ∀ x, x ∈ A ↔ e x ∈ B) : A.card = B.card := by
  apply card_nbij' e e.symm
  · exact fun x hx => (hmem x).1 hx
  · intro y hy
    exact (hmem (e.symm y)).2 (by simpa using hy)
  · exact fun x _ => e.symm_apply_apply x
  · exact fun y _ => e.apply_symm_apply y

private theorem finEquiv_val {h : ℕ} [NeZero h] (i : Fin h) :
    (ZMod.finEquiv h i).val = i.val := by
  cases h with
  | zero => exact Fin.elim0 i
  | succ h => rfl

private theorem finEquiv_symm_val {h : ℕ} [NeZero h] (i : ZMod h) :
    ((ZMod.finEquiv h).symm i).val = i.val := by
  rw [← finEquiv_val, RingEquiv.apply_symm_apply]

private def indexedWord (h : ℕ) [NeZero h] : Word α h ≃ (ZMod h → α) :=
  (wordEquiv α h).symm.trans (Equiv.arrowCongr (ZMod.finEquiv h).toEquiv (Equiv.refl α))

/-- A label for each length-`h` window, obtained by taking the minimum of the
ordered codes of its cyclic length-`l` substrings. -/
noncomputable def cyclicWordLabel {h : ℕ} [NeZero h] (l : ℕ) (w : Word α h) :
    Fin (Fintype.card (Fin l → α)) :=
  cyclicMinimum (Fintype.equivFin (Fin l → α)) (indexedWord h w)

/-- The test accepting precisely the windows with label at most `z`. -/
noncomputable def cyclicThreshold {h : ℕ} [NeZero h] (l : ℕ)
    (z : Fin (Fintype.card (Fin l → α))) : Finset (Word α h) :=
  univ.filter fun w => cyclicWordLabel l w ≤ z

@[simp] private theorem mem_cyclicThreshold {h : ℕ} [NeZero h] (l : ℕ)
    (z : Fin (Fintype.card (Fin l → α))) (w : Word α h) :
    w ∈ cyclicThreshold l z ↔ cyclicWordLabel l w ≤ z := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- A label atom has density at most `h/q^l`. -/
theorem density_cyclicWordLabel_atom {h l : ℕ} [NeZero h] (hl : l ≤ h)
    (z : Fin (Fintype.card (Fin l → α))) :
    density (univ.filter (fun w : Word α h => cyclicWordLabel l w = z)) ≤
      (h : ℚ) / (Fintype.card α : ℚ) ^ l := by
  let e := Fintype.equivFin (Fin l → α)
  have he := cyclicMinimum_atom_card hl e e.injective (e.symm z)
  rw [e.apply_symm_apply] at he
  unfold density cyclicWordLabel
  change ((univ.filter fun w => cyclicMinimum e (indexedWord h w) = z).card : ℚ) /
    (Fintype.card α : ℚ) ^ h ≤ _
  have hcards : (univ.filter fun w : Word α h => cyclicMinimum e (indexedWord h w) = z).card =
      (univ.filter fun w : ZMod h → α => cyclicMinimum e w = z).card := by
    apply card_equiv (indexedWord (α := α) h)
    intro w
    simp
  rw [hcards]
  have hq : 0 < (Fintype.card α : ℚ) := by positivity
  have he' : ((univ.filter fun w : ZMod h → α => cyclicMinimum e w = z).card : ℚ) ≤
      (h : ℚ) * (Fintype.card α : ℚ) ^ (h - l) := by exact_mod_cast he
  apply (div_le_div_iff₀ (pow_pos hq _) (pow_pos hq _)).2
  calc
    _ ≤ ((h : ℚ) * (Fintype.card α : ℚ) ^ (h - l)) * (Fintype.card α : ℚ) ^ l :=
      mul_le_mul_of_nonneg_right he' (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

private theorem front_indexedWord {h d : ℕ} [NeZero h] (w : Word α (h + d)) :
    indexedWord h (front (by omega : h ≤ h + d) w) = leftWindow ((wordEquiv α _).symm w) := by
  funext i
  have hi := i.val_lt
  have hj := ((ZMod.finEquiv h).symm i).isLt
  change (w.val.take h)[((ZMod.finEquiv h).symm i).val]'(by rw [List.length_take, w.property]; omega) =
    w.val[i.val]'(by rw [w.property]; omega)
  simp only [List.getElem_take]
  congr 1
  exact finEquiv_symm_val i

private theorem back_indexedWord {h d : ℕ} [NeZero h] (w : Word α (h + d)) :
    indexedWord h (back (by omega : h ≤ h + d) w) = rightWindow ((wordEquiv α _).symm w) := by
  funext i
  have hi := i.val_lt
  have hj := ((ZMod.finEquiv h).symm i).isLt
  change (w.val.drop (h + d - h))[((ZMod.finEquiv h).symm i).val]'(by rw [List.length_drop, w.property]; omega) =
    w.val[d + i.val]'(by rw [w.property]; omega)
  simp [List.getElem_drop, finEquiv_symm_val]

/-- The one-sided failure probability for any threshold of cyclic window labels
is at most `(d+l−1)/h`. -/
theorem cyclic_threshold_deficit {h d l : ℕ} [NeZero h]
    (hl : 1 ≤ l) (hfit : d + l ≤ h) (z : Fin (Fintype.card (Fin l → α))) :
    density (cyclicThreshold l z : Finset (Word α h)) -
      density (jointWindowTests d (cyclicThreshold (h := h) (α := α) l z)) ≤ ((d + l - 1 : ℕ) : ℚ) / h := by
  classical
  let rank := Fintype.equivFin (Fin l → α)
  let T : Finset (Word α h) := cyclicThreshold l z
  let B : Finset (ZMod h → α) := univ.filter fun w => cyclicMinimum rank w ≤ z
  let L : Finset (Word α (h+d)) := univ.filter fun w => front (by omega : h ≤ h+d) w ∈ T
  let R : Finset (Word α (h+d)) := univ.filter fun w => back (by omega : h ≤ h+d) w ∈ T
  have hT : T.card = B.card := by
    apply card_equiv (indexedWord (α := α) h)
    intro w
    simp [T, B, cyclicWordLabel, rank]
  have hCL : L.card = T.card * Fintype.card α ^ d := by
    rw [hT, ← left_card_window (h := h) (d := d) B]
    apply card_equiv (wordEquiv α (h+d)).symm
    intro w
    simp [L, T, B, cyclicWordLabel, rank, front_indexedWord]
  have hCR : R.card = T.card * Fintype.card α ^ d := by
    rw [hT, ← right_card_window (h := h) (d := d) B]
    apply card_equiv (wordEquiv α (h+d)).symm
    intro w
    simp [R, T, B, cyclicWordLabel, rank, back_indexedWord]
  have hq : (Fintype.card α : ℚ) ≠ 0 := by positivity
  have hD (S : Finset (Word α (h+d))) (hS : S.card = T.card * Fintype.card α ^ d) :
      density S = density T := by
    rw [density, density, hS, Nat.cast_mul, Nat.cast_pow, pow_add]
    field_simp
  have hLR : L ∩ R = jointWindowTests d T := by
    ext w
    simp only [L, R, mem_inter, mem_filter, mem_univ, true_and, jointWindowTests,
      mem_windowEvent]
    rw [middleWindow_zero]
    have hb : middleWindow d (by omega : d + h ≤ h + d) w = back (by omega : h ≤ h + d) w := by
      apply Subtype.ext
      rw [middleWindow_val]
      change (w.val.drop d).take h = w.val.drop (h + d - h)
      rw [Nat.add_sub_cancel_left, List.take_of_length_le]
      simp [w.property]
    rw [hb]
  let Bad : Finset (Word α (h + d)) := (L ∪ R) \ (L ∩ R)
  let Mismatch : Finset (Word α (h+d)) := univ.filter fun w =>
    cyclicWordLabel l (front (by omega : h ≤ h+d) w) ≠
      cyclicWordLabel l (back (by omega : h ≤ h+d) w)
  have hBad : Bad ⊆ Mismatch := by
    intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro he
    change w ∈ (L ∪ R) \ (L ∩ R) at hw
    simp only [L, R, T, cyclicThreshold, mem_sdiff, mem_union, mem_inter, mem_filter,
      mem_univ, true_and, he, or_self, and_self, and_not_self] at hw
  have hMismatch :
      Mismatch.card * h ≤ 2 * (d + l - 1) * Fintype.card α ^ (h+d) := by
    have he : Mismatch.card = ((univ : Finset (Fin (h+d) → α)).filter fun w =>
        cyclicMinimum rank (leftWindow w) ≠ cyclicMinimum rank (rightWindow w)).card := by
      apply card_equiv (wordEquiv α (h+d)).symm
      intro w
      simp [Mismatch, cyclicWordLabel, rank, front_indexedWord, back_indexedWord]
    rw [he]
    exact cyclic_window_mismatch_card hl hfit rank
  have hNat := (Nat.mul_le_mul_right h (card_le_card hBad)).trans hMismatch
  have h₁ : (Bad.card : ℚ) * h ≤
      2 * ((d + l - 1 : ℕ) : ℚ) * (Fintype.card α : ℚ) ^ (h+d) := by
    exact_mod_cast hNat
  have hpos : 0 < (h : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have h₂ : density Bad ≤ 2 * (((d + l - 1 : ℕ) : ℚ) / h) := by
    unfold density
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpos]
    exact h₁
  have he₁ := density_sdiff_add (show L ∩ R ⊆ L ∪ R from inter_subset_left.trans subset_union_left)
  have he₂ := density_union_add_inter L R
  change density Bad + density (L ∩ R) = density (L ∪ R) at he₁
  rw [hD L hCL, hD R hCR, hLR] at he₂
  rw [hLR] at he₁
  change density T - density (jointWindowTests d T) ≤ _
  linarith only [he₁, he₂, h₂]

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.density_cyclicWordLabel_atom,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.cyclic_threshold_deficit] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
