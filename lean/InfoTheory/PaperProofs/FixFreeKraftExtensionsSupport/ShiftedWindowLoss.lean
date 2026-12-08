import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Residual

/-! Exact factorization of the trial-layer loss into independent left, central and right events. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*}

/-- A fixed-length window starting at a specified position. -/
def middleWindow {n h : ℕ} (i : ℕ) (hi : i + h ≤ n) (w : Word α n) : Word α h :=
  front (by omega) (back (by omega : n - i ≤ n) w)

@[simp] theorem middleWindow_val {n h i : ℕ} (hi : i + h ≤ n) (w : Word α n) :
    (middleWindow i hi w).val = (w.val.drop i).take h := by
  simp [middleWindow, front, back, show n - (n - i) = i by omega]

private theorem middleWindow_front {n k h i : ℕ} (hi : i + h ≤ k) (hk : k ≤ n) (w : Word α n) :
    middleWindow i hi (front hk w) = middleWindow i (by omega : i + h ≤ n) w := by
  apply Subtype.ext
  rw [middleWindow_val, middleWindow_val]
  change ((w.val.take k).drop i).take h = (w.val.drop i).take h
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : h ≤ k - i)]

private theorem middleWindow_back {n k h i : ℕ} (hi : i + h ≤ k) (hk : k ≤ n) (w : Word α n) :
    middleWindow i hi (back hk w) = middleWindow (n - k + i) (by omega : n - k + i + h ≤ n) w := by
  apply Subtype.ext
  rw [middleWindow_val, middleWindow_val]
  change ((w.val.drop (n - k)).drop i).take h = _
  rw [List.drop_drop]

theorem middleWindow_middleWindow {n b h i j : ℕ} (hi : i + b ≤ n) (hj : j + h ≤ b)
    (w : Word α n) :
    middleWindow j hj (middleWindow i hi w) =
      middleWindow (i + j) (by omega : i + j + h ≤ n) w := by
  apply Subtype.ext
  rw [middleWindow_val, middleWindow_val, middleWindow_val]
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega : h ≤ b - j)]

private theorem back_front_eq_front_back_left {m k d : ℕ} (hm : m ≤ k) (w : Word α (k + d)) :
    back hm (front (by omega : k ≤ k + d) w) =
      front (by omega : m ≤ m + d) (back (by omega : m + d ≤ k + d) w) := by
  apply Subtype.ext
  change (w.val.take k).drop (k - m) = (w.val.drop (k + d - (m + d))).take m
  rw [List.drop_take, show k + d - (m + d) = k - m by omega,
    show k - (k - m) = m by omega]

private theorem front_back_eq_back_front_right {m k d : ℕ} (hm : m ≤ k) (w : Word α (k + d)) :
    front hm (back (by omega : k ≤ k + d) w) =
      back (by omega : m ≤ m + d) (front (by omega : m + d ≤ k + d) w) := by
  apply Subtype.ext
  change (w.val.drop (k + d - k)).take m = (w.val.take (m + d)).drop (m + d - m)
  rw [List.drop_take, show k + d - k = d by omega, show m + d - m = d by omega,
    show m + d - d = m by omega]

@[simp] theorem middleWindow_zero {n h : ℕ} (hn : h ≤ n) (w : Word α n) :
    middleWindow 0 (by omega : 0 + h ≤ n) w = front hn w := by
  apply Subtype.ext
  simp [front]

variable [Fintype α] [DecidableEq α] [Nonempty α]

/-- A window event viewed as a subset of a longer word layer. -/
def windowEvent {n h : ℕ} (i : ℕ) (hi : i + h ≤ n) (T : Finset (Word α h)) :
    Finset (Word α n) := univ.filter fun w => middleWindow i hi w ∈ T

omit [Nonempty α] in
@[simp] theorem mem_windowEvent {n h : ℕ} (i : ℕ) (hi : i + h ≤ n)
    (T : Finset (Word α h)) (w : Word α n) :
    w ∈ windowEvent i hi T ↔ middleWindow i hi w ∈ T := by
  simp [windowEvent]

/-- Three constraints on consecutive disjoint blocks of a word. -/
def threeBlockEvent {a b c n : ℕ} (hn : a + b + c = n)
    (A : Finset (Word α a)) (M : Finset (Word α b)) (B : Finset (Word α c)) :
    Finset (Word α n) :=
  univ.filter fun w => front (by omega) w ∈ A ∧ middleWindow a (by omega) w ∈ M ∧
    back (by omega) w ∈ B

omit [Nonempty α] in
@[simp] theorem mem_threeBlockEvent {a b c n : ℕ} (hn : a + b + c = n)
    (A : Finset (Word α a)) (M : Finset (Word α b)) (B : Finset (Word α c)) (w : Word α n) :
    w ∈ threeBlockEvent hn A M B ↔ front (by omega) w ∈ A ∧
      middleWindow a (by omega) w ∈ M ∧ back (by omega) w ∈ B := by
  simp [threeBlockEvent]

theorem card_threeBlockEvent {a b c n : ℕ} (hn : a + b + c = n)
    (A : Finset (Word α a)) (M : Finset (Word α b)) (B : Finset (Word α c)) :
    (threeBlockEvent hn A M B).card = A.card * M.card * B.card := by
  let e : Word α n ≃ Word α a × (Word α b × Word α c) :=
    (splitEquiv (by omega : a + (b + c) = n)).trans
      ((Equiv.refl _).prodCongr (splitEquiv (rfl : b + c = b + c)))
  have hf (w : Word α n) : (e w).1 = front (by omega : a ≤ n) w := rfl
  have hm (w : Word α n) : (e w).2.1 = middleWindow a (by omega : a + b ≤ n) w := by
    change front (by omega : b ≤ b + c) (back (by omega : b + c ≤ n) w) = _
    apply Subtype.ext
    rw [middleWindow_val]
    change (w.val.drop (n - (b + c))).take b = _
    rw [show n - (b + c) = a by omega]
  have hb (w : Word α n) : (e w).2.2 = back (by omega : c ≤ n) w := by
    exact back_back (by omega : c ≤ b + c) (by omega : b + c ≤ n) w
  have he : (threeBlockEvent hn A M B).map e.toEmbedding = A ×ˢ (M ×ˢ B) := by
    ext t
    rw [mem_map_equiv]
    simp only [mem_threeBlockEvent, mem_product]
    rw [← hf, ← hm, ← hb, Equiv.apply_symm_apply]
  rw [← card_map e.toEmbedding, he, card_product, card_product, mul_assoc]

/-- Independent constraints on consecutive disjoint blocks multiply in density. -/
theorem density_threeBlockEvent {a b c n : ℕ} (hn : a + b + c = n)
    (A : Finset (Word α a)) (M : Finset (Word α b)) (B : Finset (Word α c)) :
    density (threeBlockEvent hn A M B) = density A * density M * density B := by
  have hq : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  simp only [density, card_threeBlockEvent, Nat.cast_mul]
  rw [← hn, pow_add, pow_add]
  field_simp [hq]

theorem density_windowEvent {n h : ℕ} (i : ℕ) (hi : i + h ≤ n)
    (T : Finset (Word α h)) : density (windowEvent i hi T) = density T := by
  have he : windowEvent i hi T =
      threeBlockEvent (by omega : i + h + (n - i - h) = n)
        (univ : Finset (Word α i)) T (univ : Finset (Word α (n - i - h))) := by
    ext w
    simp
  rw [he, density_threeBlockEvent]
  have hu (b : ℕ) : density (univ : Finset (Word α b)) = 1 := by
    simp [density, card_word, div_self, Fintype.card_ne_zero]
  rw [hu, hu, one_mul, mul_one]

/-- The provisional first layer specified by the old end tests and a central window test. -/
def shiftedTrial {m k d h : ℕ} (hfit : 2 * m + d + h ≤ k)
    (A B : Finset (Word α m)) (T : Finset (Word α h)) : Finset (Word α k) :=
  endBlocks (by omega) (by omega) A B ∩ windowEvent (m + d) (by omega) T

theorem density_shiftedTrial {m k d h : ℕ} (hfit : 2 * m + d + h ≤ k)
    (A B : Finset (Word α m)) (T : Finset (Word α h)) :
    density (shiftedTrial hfit A B T) = density A * density B * density T := by
  let b := k - 2 * m
  have he : shiftedTrial hfit A B T =
      threeBlockEvent (by dsimp [b]; omega : m + b + m = k)
        A (windowEvent d (by dsimp [b]; omega) T) B := by
    ext w
    simp only [shiftedTrial, mem_inter, mem_endBlocks, mem_windowEvent, mem_threeBlockEvent]
    rw [middleWindow_middleWindow (by dsimp [b]; omega) (by dsimp [b]; omega)]
    tauto
  rw [he, density_threeBlockEvent, density_windowEvent]
  ring

/-- Exact shadow loss for a shifted middle-window selection. The term with two window tests
depends only on the central block and can therefore be bounded independently. -/
theorem density_shiftedTrial_loss {m k d h b : ℕ}
    (hs : (m + d) + b + (m + d) = k + d) (hfit : d + h ≤ b)
    (A B : Finset (Word α m)) (T : Finset (Word α h)) :
    let D := shiftedTrial (by omega : 2 * m + d + h ≤ k) A B T
    let W := endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B
    let R := residual (by omega : m ≤ k) (by omega : k ≤ k + d) A B D
    let leftPair := endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A
    let rightPair := endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) B B
    let T₀ : Finset (Word α b) := windowEvent 0 (by omega) T
    let T₁ : Finset (Word α b) := windowEvent d (by omega) T
    density (W \ R) =
      (density A * density rightPair + density leftPair * density B) * density T -
        density leftPair * density rightPair * density (T₀ ∩ T₁) := by
  dsimp only
  let D := shiftedTrial (by omega : 2 * m + d + h ≤ k) A B T
  let W := endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B
  let R := residual (by omega : m ≤ k) (by omega : k ≤ k + d) A B D
  let LA := endBlocks (by omega : m ≤ m + d) (by omega : (0 : ℕ) ≤ m + d)
    A (univ : Finset (Word α 0))
  let RB := endBlocks (by omega : (0 : ℕ) ≤ m + d) (by omega : m ≤ m + d)
    (univ : Finset (Word α 0)) B
  let L₂ := endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A
  let R₂ := endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) B B
  let T₀ : Finset (Word α b) := windowEvent 0 (by omega) T
  let T₁ : Finset (Word α b) := windowEvent d (by omega) T
  let P := W.filter fun w => front (by omega : k ≤ k + d) w ∈ D
  let S := W.filter fun w => back (by omega : k ≤ k + d) w ∈ D
  have hlu : density (univ : Finset (Word α 0)) = 1 := by simp [density, card_word]
  have hLA : density LA = density A := by
    unfold LA
    rw [density_endBlocks (by omega : m + 0 ≤ m + d), hlu, mul_one]
  have hRB : density RB = density B := by
    unfold RB
    rw [density_endBlocks (by omega : 0 + m ≤ m + d), hlu, one_mul]
  have hPW : P = threeBlockEvent hs LA T₀ R₂ := by
    ext w
    simp only [P, W, D, LA, T₀, R₂, mem_filter, mem_endBlocks, shiftedTrial, mem_inter,
      mem_windowEvent, mem_threeBlockEvent, mem_univ, and_true]
    rw [front_front, back_front_eq_front_back_left (by omega : m ≤ k), back_back,
      middleWindow_front, middleWindow_middleWindow]
    simp only [add_zero, front_front]
    tauto
  have hSW : S = threeBlockEvent hs L₂ T₁ RB := by
    ext w
    simp only [S, W, D, L₂, T₁, RB, mem_filter, mem_endBlocks, shiftedTrial, mem_inter,
      mem_windowEvent, mem_threeBlockEvent, mem_univ, true_and]
    rw [back_back, front_back_eq_back_front_right (by omega : m ≤ k), front_front,
      middleWindow_back, middleWindow_middleWindow]
    simp only [show k + d - k + (m + d) = m + d + d by omega, back_back]
    tauto
  have hjoint : P ∩ S = threeBlockEvent hs L₂ (T₀ ∩ T₁) R₂ := by
    rw [hPW, hSW]
    ext w
    simp only [LA, RB, L₂, R₂, mem_inter, mem_endBlocks, mem_threeBlockEvent, mem_univ,
      and_true, true_and]
    tauto
  have hunion : W \ R = P ∪ S := by
    ext w
    simp only [W, R, P, S, mem_sdiff, mem_union, mem_filter, mem_endBlocks, mem_residual]
    tauto
  have heq := density_union_add_inter P S
  rw [← hunion, hjoint, hPW, hSW, density_threeBlockEvent, density_threeBlockEvent,
    density_threeBlockEvent, hLA, hRB, density_windowEvent, density_windowEvent] at heq
  change density (W \ R) =
    (density A * density R₂ + density L₂ * density B) * density T -
      density L₂ * density R₂ * density (T₀ ∩ T₁)
  linear_combination heq

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.density_threeBlockEvent,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.density_shiftedTrial,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.density_shiftedTrial_loss] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
