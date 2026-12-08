import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.ShiftedWindowLoss
import Mathlib.Data.Finset.Max

/-! Threshold interpolation and exact trimming of a provisional window selection. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private theorem density_le_of_subset {n : ℕ} {A B : Finset (Word α n)} (h : A ⊆ B) :
    density A ≤ density B := by
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

private theorem density_all (n : ℕ) : density (univ : Finset (Word α n)) = 1 := by
  simp [density, card_word, Fintype.card_ne_zero]

def windowThreshold {h : ℕ} {Y : Type*} [LinearOrder Y] (label : Word α h → Y)
    (y : Y) : Finset (Word α h) :=
  univ.filter fun w => label w ≤ y

/-- If every atom of the distribution of the label has density at most ε, there
is a threshold whose cumulative density exceeds a positive target by at most ε. -/
theorem exists_windowThreshold {h : ℕ} {Y : Type*} [LinearOrder Y] (label : Word α h → Y)
    {target ε : ℚ} (ht : 0 < target) (ht₁ : target ≤ 1)
    (hAtom : ∀ y, density (univ.filter fun w => label w = y) ≤ ε) :
    ∃ y, target ≤ density (windowThreshold label y) ∧ density (windowThreshold label y) ≤ target + ε := by
  classical
  let V := univ.image label
  have hV : V.Nonempty := by
    have hW : Nonempty (Word α h) := Fintype.card_pos_iff.mp (by rw [card_word]; positivity)
    exact ⟨label (Classical.choice hW), mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨y, hy, hyMax⟩ := exists_max_image V id hV
  have htop : windowThreshold label y = univ := by
    ext w
    simp only [windowThreshold, mem_filter, mem_univ, true_and, iff_true]
    exact hyMax (label w) (mem_image_of_mem _ (mem_univ _))
  let U := V.filter fun y => target ≤ density (windowThreshold label y)
  have hU : U.Nonempty := ⟨y, mem_filter.mpr ⟨hy, by rw [htop, density_all]; exact ht₁⟩⟩
  let t := U.min' hU
  have htU : t ∈ U := U.min'_mem hU
  have htCut := (mem_filter.mp htU).2
  let X := univ.filter fun w => label w < t
  have hX : density X ≤ target := by
    by_cases h : (V.filter fun y => y < t).Nonempty
    · obtain ⟨b, hb, hMax⟩ := exists_max_image (V.filter fun y => y < t) id h
      have hbV := (mem_filter.mp hb).1
      have hbt := (mem_filter.mp hb).2
      have hCut : ¬ target ≤ density (windowThreshold label b) := by
        intro hle
        exact (not_le_of_gt hbt) (U.min'_le _ (mem_filter.mpr ⟨hbV, hle⟩))
      have hEq : X = windowThreshold label b := by
        ext w
        simp only [X, windowThreshold, mem_filter, mem_univ, true_and]
        exact ⟨fun h' => hMax _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), h'⟩),
          fun h' => lt_of_le_of_lt h' hbt⟩
      rw [hEq]
      exact (lt_of_not_ge hCut).le
    · have he : X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hw' := (mem_filter.mp hw).2
        exact h ⟨label w, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hw'⟩⟩
      rw [he]
      simpa [density] using ht.le
  let Y₀ := univ.filter fun w => label w = t
  have he : windowThreshold label t = X ∪ Y₀ := by
    ext w
    simp [windowThreshold, X, Y₀, le_iff_lt_or_eq]
  have hdis : Disjoint X Y₀ := by
    rw [disjoint_left]
    intro w hw hy
    exact (ne_of_lt (mem_filter.mp hw).2) (mem_filter.mp hy).2
  refine ⟨t, htCut, ?_⟩
  rw [he]
  have hd := density_union_add_inter X Y₀
  rw [disjoint_iff_inter_eq_empty.mp hdis] at hd
  simp only [density, card_empty, Nat.cast_zero, zero_div, add_zero] at hd
  change density (X ∪ Y₀) = density X + density Y₀ at hd
  rw [hd]
  exact add_le_add hX (hAtom t)

/-- The joint acceptance event for two length-h windows shifted by d. -/
def jointWindowTests {h : ℕ} (d : ℕ) (T : Finset (Word α h)) : Finset (Word α (h + d)) :=
  windowEvent 0 (by omega) T ∩ windowEvent d (by omega) T

/-- The event of accepting both ends at distance d. -/
def transitionPair {m : ℕ} (d : ℕ) (A : Finset (Word α m)) : Finset (Word α (m + d)) :=
  endBlocks (by omega) (by omega) A A

theorem density_transitionPair_le {m d : ℕ} (A : Finset (Word α m)) :
    density (transitionPair d A) ≤ density A := by
  let B : Finset (Word α (m + d)) := endBlocks (by omega : m ≤ m + d)
    (by omega : (0 : ℕ) ≤ m + d) A (univ : Finset (Word α 0))
  have hAB : transitionPair d A ⊆ B := by
    intro w hw
    exact (mem_endBlocks ..).2 ⟨((mem_endBlocks ..).1 hw).1, mem_univ _⟩
  have hB : density B = density A := by
    unfold B
    rw [density_endBlocks (by omega), density_all, mul_one]
  rw [← hB]
  exact density_le_of_subset hAB

private theorem density_jointWindowTests_lift {h d b : ℕ} (hfit : d + h ≤ b)
    (T : Finset (Word α h)) :
    density ((windowEvent 0 (by omega) T : Finset (Word α b)) ∩ windowEvent d hfit T) =
      density (jointWindowTests d T) := by
  have he : (windowEvent 0 (by omega) T : Finset (Word α b)) ∩ windowEvent d hfit T =
      windowEvent 0 (by omega) (jointWindowTests d T) := by
    ext w
    simp only [mem_inter, mem_windowEvent, jointWindowTests]
    simp only [middleWindow_middleWindow, zero_add]
  rw [he, density_windowEvent]

/-- Near-threshold coverage and a small difference between shifted tests suffice for
an exact two-layer extension. The provisional first layer is trimmed to r words. -/
theorem extendsBy_of_windowTrial {C : List (List α)} {m k d h r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hd : 0 < d) (hfit : 2 * m + 2 * d + h ≤ k)
    (T : Finset (Word α h)) (ε₀ ε₁ : ℚ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4)
    (hTrial : let u := 1 - kraft C
      let a := (r : ℚ) / (Fintype.card α : ℚ) ^ k
      a / u ^ 2 ≤ density T ∧ density T ≤ a / u ^ 2 + ε₀)
    (hMismatch : density T - density (jointWindowTests d T) ≤ ε₁)
    (hBudget : let u := 1 - kraft C
      let a := (r : ℚ) / (Fintype.card α : ℚ) ^ k
      let Δ := (u - density (transitionPair d (allowedLeft C m))) *
        (u - density (transitionPair d (allowedRight C m)))
      u ^ 2 * (ε₀ + ε₁) ≤ (1 / 2 - kraft C) ^ 2 + Δ * a / u ^ 2) :
    ExtendsBy C k (k + d) r s := by
  let A := allowedLeft C m
  let B := allowedRight C m
  let u := 1 - kraft C
  let a := (r : ℚ) / (Fintype.card α : ℚ) ^ k
  let leftMass := density (transitionPair d A)
  let rightMass := density (transitionPair d B)
  let Δ := (u - leftMass) * (u - rightMass)
  let b := k - (2 * m + d)
  let t := density T
  let D₀ := shiftedTrial (by omega : 2 * m + d + h ≤ k) A B T
  let W := endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B
  let R₀ := residual (by omega : m ≤ k) (by omega : k ≤ k + d) A B D₀
  have hu : 0 < u := by
    have hr₀ : 0 ≤ a := by dsimp [a]; positivity
    have hs₀ : 0 ≤ (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) := by positivity
    dsimp [u]
    change kraft C + a + _ ≤ _ at hK
    linarith
  have hA : density A = u := density_allowedLeft hC hCm
  have hB : density B = u := density_allowedRight hC hCm
  have hLeft : leftMass ≤ u := hA ▸ density_transitionPair_le (d := d) A
  have hRight : rightMass ≤ u := hB ▸ density_transitionPair_le (d := d) B
  have hleftMass_nonneg : 0 ≤ leftMass := density_nonneg _
  have hrightMass_nonneg : 0 ≤ rightMass := density_nonneg _
  have hΔ₀ : 0 ≤ Δ := mul_nonneg (sub_nonneg.mpr hLeft) (sub_nonneg.mpr hRight)
  have hΔ : Δ ≤ u ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (sub_le_self _ hleftMass_nonneg) (sub_le_self _ hrightMass_nonneg) (sub_nonneg.mpr hRight) hu.le
  have hLeftRight : leftMass * rightMass ≤ u ^ 2 := by rw [pow_two]; exact mul_le_mul hLeft hRight hrightMass_nonneg hu.le
  change a / u ^ 2 ≤ t ∧ t ≤ a / u ^ 2 + ε₀ at hTrial
  change u ^ 2 * (ε₀ + ε₁) ≤ (1 / 2 - kraft C) ^ 2 + Δ * a / u ^ 2 at hBudget
  have hSize : a ≤ density D₀ := by
    have ht := mul_le_mul_of_nonneg_left hTrial.1 (sq_nonneg u)
    rw [mul_div_cancel₀ _ (show u ^ 2 ≠ 0 by positivity)] at ht
    change a ≤ density (shiftedTrial _ A B T)
    rw [density_shiftedTrial, hA, hB, ← pow_two]
    exact ht
  have hEq := density_shiftedTrial_loss (m := m) (k := k) (d := d) (h := h) (b := b)
    (by dsimp [b]; omega) (by dsimp [b]; omega) A B T
  dsimp only at hEq
  rw [density_jointWindowTests_lift, hA, hB] at hEq
  change density (W \ R₀) = (u * rightMass + leftMass * u) * t -
    leftMass * rightMass * density (jointWindowTests d T) at hEq
  have hEq' : density (W \ R₀) = (u ^ 2 - Δ) * t +
      leftMass * rightMass * (t - density (jointWindowTests d T)) := by
    rw [hEq]
    dsimp [Δ]
    ring
  have hBound₁ := mul_le_mul_of_nonneg_left hTrial.2 (sub_nonneg.mpr hΔ)
  have hBound₂ : leftMass * rightMass * (t - density (jointWindowTests d T)) ≤ u ^ 2 * ε₁ :=
    (mul_le_mul_of_nonneg_left hMismatch (mul_nonneg hleftMass_nonneg hrightMass_nonneg)).trans
      (mul_le_mul_of_nonneg_right hLeftRight hε₁)
  have hBound₃ : (u ^ 2 - Δ) * (a / u ^ 2 + ε₀) + u ^ 2 * ε₁ ≤
      a - Δ * a / u ^ 2 + u ^ 2 * (ε₀ + ε₁) := by
    have hu' : u ^ 2 * (a / u ^ 2) = a := mul_div_cancel₀ _ (by positivity)
    calc
      _ = u ^ 2 * (a / u ^ 2) - Δ * (a / u ^ 2) + u ^ 2 * (ε₀ + ε₁) - Δ * ε₀ := by ring
      _ = a - Δ * a / u ^ 2 + u ^ 2 * (ε₀ + ε₁) - Δ * ε₀ := by rw [hu', mul_div_assoc]
      _ ≤ _ := sub_le_self _ (mul_nonneg hΔ₀ hε₀)
  have hLoss : density (W \ R₀) ≤ a + (1 / 2 - kraft C) ^ 2 := by
    rw [hEq']
    refine (add_le_add hBound₁ hBound₂).trans (hBound₃.trans ?_)
    linarith only [hBudget]
  obtain ⟨D, hD, hCard⟩ := exists_subset_card_eq (card_le_of_le_density hSize)
  let R := residual (by omega : m ≤ k) (by omega : k ≤ k + d) A B D
  have hR : R ⊆ W := fun w hw => (mem_endBlocks ..).2 ((mem_residual ..).1 hw).1
  have hR₀R : R₀ ⊆ R := by
    intro w hw
    obtain ⟨hw, hf, hb⟩ := (mem_residual ..).mp hw
    exact (mem_residual ..).mpr ⟨hw, fun h => hf (hD h), fun h => hb (hD h)⟩
  have hLoss' := (density_le_of_subset (show W \ R ⊆ W \ R₀ by
    intro w hw
    obtain ⟨hW, hR'⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨hW, fun h => hR' (hR₀R h)⟩)).trans hLoss
  have hSum := density_sdiff_add hR
  have hW : density W = u ^ 2 := by
    change density (endBlocks _ _ A B) = _
    rw [density_endBlocks (by omega), hA, hB, pow_two]
  rw [hW] at hSum
  have hs : (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ density R := by
    change kraft C + a + _ ≤ _ at hK
    dsimp [u] at hSum
    nlinarith only [hSum, hLoss', hK]
  obtain ⟨E, hE, hECard⟩ := exists_subset_card_eq (card_le_of_le_density hs)
  exact extendsBy_of_selection hC hCm (by omega) (by omega) D E
    (hD.trans inter_subset_left) hE hCard hECard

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
