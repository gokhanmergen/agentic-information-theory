import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Words
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact overlap enumeration for two word layers. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*}

/-- The length-k suffix and prefix in a length-L word share exactly b symbols. -/
theorem overlap_eq {b k L : ℕ} (hb : b ≤ k) (hk : k ≤ L) (hL : L + b = 2 * k)
    (w : Word α L) :
    back hb (front hk w) = front hb (back hk w) := by
  apply Subtype.ext
  change (w.val.take k).drop (k - b) = (w.val.drop (L - k)).take b
  rw [List.drop_take, show k - b = L - k by omega, show k - (L - k) = b by omega]

/-- Glue two overlapping length-k words using the left nonshared part and the right word. -/
def glue {b k L : ℕ} (hb : b ≤ k) (hL : L + b = 2 * k)
    (x y : Word α k) : Word α L :=
  join (a := k - b) (by omega) (front (by omega) x) y

@[simp] theorem back_glue {b k L : ℕ} (hb : b ≤ k) (hL : L + b = 2 * k)
    (x y : Word α k) :
    back (by omega) (glue hb hL x y) = y := by
  exact back_join _ _ _

theorem front_glue {b k L : ℕ} (hb : b ≤ k) (hL : L + b = 2 * k)
    (x y : Word α k) (hxy : back hb x = front hb y) :
    front (by omega) (glue hb hL x y) = x := by
  apply Subtype.ext
  change (x.val.take (k - b) ++ y.val).take k = x.val
  rw [List.take_append, List.length_take, x.property, Nat.min_eq_left (by omega : k - b ≤ k),
    List.take_take, Nat.min_eq_right (by omega : k - b ≤ k), show k - (k - b) = b by omega]
  exact (congrArg (fun v : Word α b => x.val.take (k - b) ++ v.val) hxy).symm.trans
    (List.take_append_drop _ _)

theorem glue_ends {b k L : ℕ} (hb : b ≤ k) (hk : k ≤ L) (hL : L + b = 2 * k)
    (w : Word α L) : glue hb hL (front hk w) (back hk w) = w := by
  unfold glue
  rw [front_front]
  exact join_eq _ _

variable [Fintype α] [DecidableEq α]

def row {b k : ℕ} (hb : b ≤ k) (S : Finset (Word α k)) (z : Word α b) :
    Finset (Word α k) :=
  S.filter fun w => front hb w = z

def column {b k : ℕ} (hb : b ≤ k) (S : Finset (Word α k)) (z : Word α b) :
    Finset (Word α k) :=
  S.filter fun w => back hb w = z

def overlap {k L : ℕ} (hk : k ≤ L) (S : Finset (Word α k)) : Finset (Word α L) :=
  univ.filter fun w => front hk w ∈ S ∧ back hk w ∈ S

/-- Exact counting form of the overlap identity. -/
theorem card_overlap {b k L : ℕ} (hb : b ≤ k) (hk : k ≤ L) (hL : L + b = 2 * k)
    (S : Finset (Word α k)) :
    (overlap hk S).card = ∑ z : Word α b, (row hb S z).card * (column hb S z).card := by
  rw [card_eq_sum_card_fiberwise (f := fun w => front hb (back hk w))
    (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z hz
  rw [mul_comm, ← card_product]
  refine card_nbij' (fun w => (front hk w, back hk w))
    (fun xy => glue hb hL xy.1 xy.2) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, overlap, mem_filter, mem_univ, true_and] at hw
    simp only [Finset.mem_coe, mem_product]
    simp [row, column, hw.1.1, hw.1.2, hw.2, overlap_eq hb hk hL w]
  · rintro ⟨x,y⟩ hxy
    simp only [Finset.mem_coe, mem_product, column, row, mem_filter] at hxy
    obtain ⟨⟨hx, hzx⟩, ⟨hy, hzy⟩⟩ := hxy
    have heq := hzx.trans hzy.symm
    simp [Finset.mem_coe, overlap, front_glue hb hL x y heq, hx, hy, hzy]
  · intro w _; exact glue_ends hb hk hL w
  · rintro ⟨x,y⟩ hxy
    simp only [Finset.mem_coe, mem_product, column, row, mem_filter] at hxy
    exact Prod.ext (front_glue hb hL x y (hxy.1.2.trans hxy.2.2.symm))
      (back_glue hb hL x y)

/-- The density of a set of words relative to the entire length layer. -/
def density {n : ℕ} (S : Finset (Word α n)) : ℚ :=
  S.card / (Fintype.card α : ℚ) ^ n

/-- The prefix-suffix intersection density equals the scaled sum of row and column products. -/
theorem density_overlap {b k L : ℕ} (hb : b ≤ k) (hk : k ≤ L) (hL : L + b = 2 * k)
    (S : Finset (Word α k)) :
    density (overlap hk S) = ((Fintype.card α : ℚ) ^ L)⁻¹ *
      ∑ z : Word α b, ((row hb S z).card : ℚ) * (column hb S z).card := by
  rw [density, card_overlap hb hk hL]
  simp only [Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, mul_comm]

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
