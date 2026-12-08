import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowMinima
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-! Cyclic substring labels and agreement of overlapping windows. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A cyclic substring starting at the indicated residue. -/
def cyclicSubstring {h : ℕ} (l : ℕ) (w : ZMod h → α) (i : ZMod h) : Fin l → α :=
  fun j => w (i + (j.val : ZMod h))

/-- Rotation acts on windows by subtracting the offset from the index. -/
def rotateWindow {h : ℕ} (a : ZMod h) : (ZMod h → α) ≃ (ZMod h → α) where
  toFun w i := w (i - a)
  invFun w i := w (i + a)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

/-- The label function of each start can use any fixed order on the substrings. -/
def cyclicLabelAt {h l : ℕ} {Y : Type*} (label : (Fin l → α) → Y)
    (w : ZMod h → α) (i : ZMod h) : Y :=
  label (cyclicSubstring l w i)

private theorem cyclicLabelAt_rotate {h l : ℕ} {Y : Type*} (label : (Fin l → α) → Y)
    (w : ZMod h → α) (i a : ZMod h) :
    cyclicLabelAt label (rotateWindow a w) (i + a) = cyclicLabelAt label w i := by
  apply congrArg label
  funext j
  unfold cyclicSubstring rotateWindow
  simp only [Equiv.coe_fn_mk]
  congr 1
  abel

/-- The fraction of length-`h` windows whose minimizing starts all belong to
a designated set is at most the relative size of that set. -/
theorem cyclic_minimizers_bad_card {h l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (label : (Fin l → α) → Y) (bad : Finset (ZMod h)) :
    ((univ : Finset (ZMod h → α)).filter fun w =>
      ∀ i, IsMinimizer (cyclicLabelAt label) w i → i ∈ bad).card * h ≤
      Fintype.card α ^ h * bad.card := by
  classical
  have hmin (a : ZMod h) (w : ZMod h → α) (i : ZMod h)
      (hi : IsMinimizer (cyclicLabelAt label) w i) :
      IsMinimizer (cyclicLabelAt label) (rotateWindow a w) (i + a) := by
    intro j
    rw [cyclicLabelAt_rotate label]
    rw [show j = j - a + a by simp, cyclicLabelAt_rotate label]
    exact hi (j - a)
  have h := cardinal_all_minimizers_bad (cyclicLabelAt label)
    rotateWindow (fun a i => i + a) (fun i _ _ he => add_left_cancel he) hmin bad
  rwa [Fintype.card_fun, ZMod.card] at h

/-- First length-`h` window of a length-`h+d` word. -/
def leftWindow {h d : ℕ} [NeZero h] (w : Fin (h + d) → α) (i : ZMod h) : α :=
  w ⟨i.val, by have := i.val_lt; omega⟩

/-- The same-length window shifted by `d` letters. -/
def rightWindow {h d : ℕ} [NeZero h] (w : Fin (h + d) → α) (i : ZMod h) : α :=
  w ⟨d + i.val, by have := i.val_lt; omega⟩

private theorem left_shared_substring {h d l : ℕ} [NeZero h] (w : Fin (h + d) → α)
    (i : ZMod h) (hi : d ≤ i.val) (hfit : i.val + l ≤ h) :
    cyclicSubstring l (leftWindow w) i =
      cyclicSubstring l (rightWindow w) ((i.val - d : ℕ) : ZMod h) := by
  have h0 := i.val_lt
  funext j
  have hj := j.isLt
  unfold cyclicSubstring leftWindow rightWindow
  apply congrArg w
  apply Fin.ext
  have hjh : j.val < h := by omega
  have hh : i.val - d < h := by omega
  change (i + (j.val : ZMod h)).val = d + (((i.val - d : ℕ) : ZMod h) + (j.val : ZMod h)).val
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt hjh]; omega),
    ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt hjh, ZMod.val_natCast_of_lt hh]; omega),
    ZMod.val_natCast_of_lt hjh, ZMod.val_natCast_of_lt hh]
  omega

private theorem right_shared_substring {h d l : ℕ} [NeZero h] (w : Fin (h + d) → α)
    (i : ZMod h) (hfit : d + i.val + l ≤ h) :
    cyclicSubstring l (rightWindow w) i =
      cyclicSubstring l (leftWindow w) ((d + i.val : ℕ) : ZMod h) := by
  funext j
  have hj := j.isLt
  unfold cyclicSubstring leftWindow rightWindow
  apply congrArg w
  apply Fin.ext
  have hjh : j.val < h := by omega
  have hh : d + i.val < h := by omega
  change d + (i + (j.val : ZMod h)).val = (((d + i.val : ℕ) : ZMod h) + (j.val : ZMod h)).val
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt hjh]; omega),
    ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt hjh, ZMod.val_natCast_of_lt hh]; omega),
    ZMod.val_natCast_of_lt hjh, ZMod.val_natCast_of_lt hh]
  omega

/-- If each shifted window has a minimizing substring lying in the common letters
without wraparound, the smallest labels agree. -/
theorem cyclic_window_minima_agree {h d l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (label : (Fin l → α) → Y) (w : Fin (h + d) → α) {i j : ZMod h}
    (hi : IsMinimizer (cyclicLabelAt label) (leftWindow w) i)
    (hj : IsMinimizer (cyclicLabelAt label) (rightWindow w) j)
    (hi₀ : d ≤ i.val) (hi₁ : i.val + l ≤ h) (hj₁ : d + j.val + l ≤ h) :
    cyclicLabelAt label (leftWindow w) i = cyclicLabelAt label (rightWindow w) j := by
  exact window_minima_agree _ _ hi hj
    ⟨_, congrArg label (left_shared_substring w i hi₀ hi₁)⟩
    ⟨_, congrArg label (right_shared_substring w j hj₁)⟩

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.cyclic_minimizers_bad_card,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.cyclic_window_minima_agree] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
