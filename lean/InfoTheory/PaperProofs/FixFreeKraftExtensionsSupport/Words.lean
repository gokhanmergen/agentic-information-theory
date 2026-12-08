import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeDrop
import Lean.Util.CollectAxioms
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite words and their end blocks

The subtype of lists of fixed length retains the prefix and suffix conventions
of the binary fix-free conjecture.
-/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

variable {α : Type*}

abbrev Word (α : Type*) (n : ℕ) := {w : List α // w.length = n}

def wordEquiv (α : Type*) (n : ℕ) : (Fin n → α) ≃ Word α n where
  toFun g := ⟨List.ofFn g, List.length_ofFn⟩
  invFun w i := w.val[i.val]'(by rw [w.property]; exact i.isLt)
  left_inv g := by ext i; simp
  right_inv w := by
    rcases w with ⟨w, rfl⟩
    apply Subtype.ext
    exact List.ofFn_getElem (xs := w)

instance [Fintype α] (n : ℕ) : Fintype (Word α n) :=
  Fintype.ofEquiv _ (wordEquiv α n)

theorem card_word [Fintype α] (n : ℕ) :
    Fintype.card (Word α n) = Fintype.card α ^ n := by
  rw [← Fintype.card_congr (wordEquiv α n)]
  exact Fintype.card_pi_const α n

def front {a n : ℕ} (h : a ≤ n) (w : Word α n) : Word α a :=
  ⟨w.val.take a, List.length_take_of_le (by simpa only [w.property] using h)⟩

def back {a n : ℕ} (h : a ≤ n) (w : Word α n) : Word α a :=
  ⟨w.val.drop (n - a), by simp [w.property, Nat.sub_sub_self h]⟩

def join {a b n : ℕ} (h : a + b = n) (u : Word α a) (v : Word α b) : Word α n :=
  ⟨u.val ++ v.val, by simpa [u.property, v.property] using h⟩

@[simp] theorem front_join {a b n : ℕ} (h : a + b = n) (u : Word α a) (v : Word α b) :
    front (by omega : a ≤ n) (join h u v) = u := by
  apply Subtype.ext
  change (u.val ++ v.val).take a = u.val
  simpa only [u.property] using List.take_append_length (l₁ := u.val) (l₂ := v.val)

@[simp] theorem back_join {a b n : ℕ} (h : a + b = n) (u : Word α a) (v : Word α b) :
    back (by omega : b ≤ n) (join h u v) = v := by
  apply Subtype.ext
  change (u.val ++ v.val).drop (n - b) = v.val
  rw [show n - b = a by omega]
  simpa only [u.property] using List.drop_append_length (l₁ := u.val) (l₂ := v.val)

theorem join_eq {a b n : ℕ} (h : a + b = n) (w : Word α n) :
    join h (front (by omega) w) (back (by omega) w) = w := by
  apply Subtype.ext
  change w.val.take a ++ w.val.drop (n - b) = w.val
  rw [show n - b = a by omega, List.take_append_drop]

def splitEquiv {a b n : ℕ} (h : a + b = n) : Word α n ≃ Word α a × Word α b where
  toFun w := (front (by omega) w, back (by omega) w)
  invFun uv := join h uv.1 uv.2
  left_inv := join_eq h
  right_inv uv := Prod.ext (front_join h uv.1 uv.2) (back_join h uv.1 uv.2)

@[simp] theorem front_front {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (w : Word α n) :
    front hab (front hbn w) = front (hab.trans hbn) w := by
  apply Subtype.ext
  simp [front, List.take_take, Nat.min_eq_left hab]

@[simp] theorem back_back {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (w : Word α n) :
    back hab (back hbn w) = back (hab.trans hbn) w := by
  apply Subtype.ext
  change (w.val.drop (n - b)).drop (b - a) = w.val.drop (n - a)
  rw [List.drop_drop, show n - b + (b - a) = n - a by omega]

theorem prefix_iff_front {u : List α} {a n : ℕ} (hun : u.length ≤ a) (han : a ≤ n)
    (w : Word α n) :
    u <+: w.val ↔ u <+: (front han w).val := by
  simp only [List.prefix_iff_eq_take, front, List.take_take, Nat.min_eq_left hun]

theorem suffix_iff_back {u : List α} {a n : ℕ} (hun : u.length ≤ a) (han : a ≤ n)
    (w : Word α n) :
    u <:+ w.val ↔ u <:+ (back han w).val := by
  simp only [List.suffix_iff_eq_drop]
  rw [w.property, (back han w).property]
  change (u = w.val.drop (n - u.length)) ↔
    u = (w.val.drop (n - a)).drop (a - u.length)
  rw [List.drop_drop, show n - a + (a - u.length) = n - u.length by omega]

theorem card_joinEnds [Fintype α] [DecidableEq α] {a b d n : ℕ} (h : a + d + b = n)
    (A : Finset (Word α a)) (B : Finset (Word α b)) :
    (Finset.univ.filter fun w : Word α n =>
      front (by omega) w ∈ A ∧ back (by omega) w ∈ B).card =
      A.card * Fintype.card α ^ d * B.card := by
  let e : Word α n ≃ (Word α a × Word α d) × Word α b :=
    (splitEquiv h).trans ((splitEquiv (show a + d = a + d by rfl)).prodCongr (Equiv.refl _))
  have hc : (Finset.univ.filter fun w : Word α n =>
      front (by omega) w ∈ A ∧ back (by omega) w ∈ B).map e.toEmbedding =
        (A ×ˢ Finset.univ) ×ˢ B := by
    ext w
    rcases w with ⟨⟨x, y⟩, z⟩
    let v := join h (join (rfl : a + d = a + d) x y) z
    have hv : e.symm ((x, y), z) = v := rfl
    rw [Finset.mem_map_equiv, hv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    have hf : front (by omega : a ≤ n) v = x := by
      rw [← front_front (a := a) (b := a + d) (by omega) (by omega) v]
      simp [v]
    have hb : back (by omega : b ≤ n) v = z := back_join h _ _
    simp [hf, hb]
  rw [← Finset.card_map e.toEmbedding, hc, Finset.card_product,
    Finset.card_product, Finset.card_univ, card_word]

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
