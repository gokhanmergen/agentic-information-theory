import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.AdjacentBounds
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.AdjacentFavorable
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.TransitionDeficit
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.CyclicThresholds
import Mathlib.Data.Rat.Cast.Lemmas

/-! The exact adjacent-layer extension from finite window selection. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

private theorem kraft_nonneg' (C : List (List Bool)) : 0 ≤ kraft C := by
  unfold kraft
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  positivity

/-- The adjacent construction from a family of window tests with the prescribed overshoot and
one-letter mismatch. The remaining proof only uses exact density and Kraft identities. -/
theorem extendsBy_adjacent_of_windowTests {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hm : 1 ≤ m) (hk : 2 * m + 2 + adjacentWindow m ≤ k)
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4)
    (hTests : ∀ t : ℚ, 0 < t → t ≤ 1 →
      ∃ T : Finset (Word Bool (adjacentWindow m)),
        t ≤ density T ∧
        density T ≤ t + (adjacentWindow m : ℚ) / 2 ^ adjacentSubstring m ∧
        density T - density (jointWindowTests 1 T) ≤ (adjacentSubstring m : ℚ) / adjacentWindow m) :
    ExtendsBy C k (k + 1) r s := by
  let A := allowedLeft C m
  let B := allowedRight C m
  let p := kraft C
  let u := 1 - p
  let a := (r : ℚ) / 2 ^ k
  let g := density (endBlocks (by omega : m ≤ k) (by omega : m ≤ k)
    (adjacentFavorableLeft A) (adjacentFavorableRight B))
  let Δ := adjacentDeficit A * adjacentDeficit B
  let h := adjacentWindow m
  let l := adjacentSubstring m
  let ε₀ := (h : ℚ) / 2 ^ l
  let ε₁ := (l : ℚ) / h
  have ha₀ : 0 ≤ a := by positivity
  have hp₀ : 0 ≤ p := kraft_nonneg' C
  have hp : p ≤ 3 / 4 := by
    have hs : 0 ≤ (s : ℚ) / 2 ^ (k + 1) := by positivity
    change p + a + _ ≤ _ at hK
    linarith only [hK, ha₀, hs]
  have hu : 0 < u := by dsimp [u]; linarith only [hp]
  have hδ : Δ ≤ g := adjacentDeficit_product_le_favorable (by omega) A B
  by_cases hag : a ≤ g
  · exact extendsBy_adjacent_of_favorable_size hC hCm (by omega) (by omega) hag hK
  have hlarge : g < a := lt_of_not_ge hag
  have ha : 0 < a := (density_nonneg _).trans_lt hlarge
  have ht₀ : 0 < a / u ^ 2 := div_pos ha (sq_pos_of_pos hu)
  have ht₁ : a / u ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu), one_mul]
    have hs : 0 ≤ (s : ℚ) / 2 ^ (k + 1) := by positivity
    change p + a + _ ≤ _ at hK
    dsimp [u]
    nlinarith only [hK, hs, sq_nonneg ((1 / 2 : ℚ) - p)]
  obtain ⟨T, hTlo, hThi, hMismatch⟩ := hTests (a / u ^ 2) ht₀ ht₁
  obtain ⟨_, _, hε⟩ := adjacent_window_bounds hm
  have hA : density A = u := density_allowedLeft hC hCm
  have hB : density B = u := density_allowedRight hC hCm
  have hΔ : (u * p / (m : ℚ)) ^ 2 ≤ Δ := by
    have hh := transition_deficit_product (d := 1) (by omega : 0 < m) (by omega) A B
      (hA.trans hB.symm)
    change (density A * (1 - density A) / (↑(m ⌈/⌉ (1 : ℕ)) : ℚ)) ^ 2 ≤ Δ at hh
    rw [ceilDiv_one, hA, show 1 - u = p by simp [u]] at hh
    exact hh
  have hBudget : u ^ 2 * (ε₀ + ε₁) ≤ (1 / 2 - p) ^ 2 + Δ * a / u ^ 2 := by
    have hε' : ((ε₀ + ε₁ : ℚ) : ℝ) ≤ 1 / (256 * (m : ℝ) ^ 4) := by
      change (((h : ℚ) / (2 : ℚ) ^ l + (l : ℚ) / h : ℚ) : ℝ) ≤ _
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
      exact hε
    have hΔ' : ((1 - (p : ℝ)) * p / (m : ℝ)) ^ 2 ≤ (Δ : ℝ) := by
      have hh : ((((1 - p) * p / (m : ℚ)) ^ 2 : ℚ) : ℝ) ≤ (Δ : ℝ) :=
        Rat.cast_le.mpr hΔ
      simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
        Rat.cast_natCast] at hh
      exact hh
    have hp' : (p : ℝ) ≤ 3 / 4 := by
      have hh : (p : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr hp
      simpa using hh
    have hReal := adjacent_loss_budget (p := (p : ℝ)) (a := (a : ℝ))
      (Δ := (Δ : ℝ)) (g := (g : ℝ)) (η := ((ε₀ + ε₁ : ℚ) : ℝ)) (M := (m : ℝ))
      (by exact_mod_cast hm) (by exact_mod_cast hp₀) hp'
      (by exact_mod_cast ha₀) (by exact_mod_cast hlarge) (by exact_mod_cast hδ) hε' hΔ'
    have hh : (((1 - p) ^ 2 * (ε₀ + ε₁) : ℚ) : ℝ) ≤
        (((1 / 2 - p) ^ 2 + Δ * a / (1 - p) ^ 2 : ℚ) : ℝ) := by
      simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_one, Rat.cast_ofNat]
      simpa only [Rat.cast_add] using hReal
    exact Rat.cast_le.mp hh
  have hBudget' :
      u ^ 2 * (ε₀ + ε₁) ≤ (1 / 2 - p) ^ 2 +
        ((u - density (transitionPair 1 A)) * (u - density (transitionPair 1 B))) * a / u ^ 2 := by
    simpa only [Δ, adjacentDeficit, hA, hB, transitionPair] using hBudget
  exact extendsBy_of_windowTrial hC hCm (by decide : 0 < (1 : ℕ)) hk T ε₀ ε₁
    (by positivity) (by positivity) (by simpa using hK)
    (by simpa [a, u, ε₀] using And.intro hTlo hThi) hMismatch
    (by simpa [a, u, p, A, B] using hBudget')

/-- Atom and mismatch estimates for a window label supply the required finite tests. -/
theorem extendsBy_adjacent_of_windowLabel {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hm : 1 ≤ m) (hk : 2 * m + 2 + adjacentWindow m ≤ k)
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4)
    {Y : Type*} [LinearOrder Y] (label : Word Bool (adjacentWindow m) → Y)
    (hAtom : ∀ z, density (univ.filter fun w => label w = z) ≤
      (adjacentWindow m : ℚ) / 2 ^ adjacentSubstring m)
    (hMismatch : ∀ z, density (windowThreshold label z) -
      density (jointWindowTests 1 (windowThreshold label z)) ≤
        (adjacentSubstring m : ℚ) / adjacentWindow m) :
    ExtendsBy C k (k + 1) r s := by
  apply extendsBy_adjacent_of_windowTests hC hCm hm hk hK
  intro t ht ht₁
  obtain ⟨z, hTlo, hThi⟩ := exists_windowThreshold label ht ht₁ hAtom
  exact ⟨windowThreshold label z, hTlo, hThi, hMismatch z⟩

/-- Every fixed binary fix-free code extends at the exact three-quarters Kraft threshold
by two adjacent layers at the uniform explicit separation from the old maximum length. -/
theorem extendsBy_adjacent {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hm : 1 ≤ m) (hk : 2 * m + 2 + adjacentWindow m ≤ k)
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4) :
    ExtendsBy C k (k + 1) r s := by
  obtain ⟨hl, hh, _⟩ := adjacent_window_bounds hm
  letI : NeZero (adjacentWindow m) := ⟨by omega⟩
  refine extendsBy_adjacent_of_windowLabel hC hCm hm hk hK
    (cyclicWordLabel (α := Bool) (adjacentSubstring m)) ?_ ?_
  · intro z
    simpa using density_cyclicWordLabel_atom (α := Bool) (h := adjacentWindow m)
      (l := adjacentSubstring m) (by omega) z
  · intro z
    have he : windowThreshold (cyclicWordLabel (α := Bool) (h := adjacentWindow m)
        (adjacentSubstring m)) z = cyclicThreshold (adjacentSubstring m) z := by
      ext w
      simp [windowThreshold, cyclicThreshold]
    rw [he]
    have hd := cyclic_threshold_deficit (α := Bool) (h := adjacentWindow m)
      (d := 1) (l := adjacentSubstring m) hl (by omega) z
    simpa only [show 1 + adjacentSubstring m - 1 = adjacentSubstring m by omega] using hd

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_adjacent_of_windowTests,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_adjacent_of_windowLabel,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_adjacent] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
