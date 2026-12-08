import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SelectionBounds

/-! Exact integer selection in a two-by-two table of eligible words. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

def mass (Q : ℚ) (n : ℕ) : ℚ := n / Q

theorem mass_add (Q : ℚ) (a b : ℕ) : mass Q (a + b) = mass Q a + mass Q b := by
  simp [mass, add_div]

private theorem mass_le {Q : ℚ} (hQ : 0 < Q) {a b : ℕ} (h : a ≤ b) :
    mass Q a ≤ mass Q b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) hQ.le

private theorem mass_nonneg {Q : ℚ} (hQ : 0 < Q) (a : ℕ) : 0 ≤ mass Q a := by
  exact div_nonneg (Nat.cast_nonneg _) hQ.le

/-- The one-bit overlap for the four cell masses. -/
def oneBitOverlap (a b c d : ℚ) : ℚ :=
  2 * ((a + b) * (a + c) + (c + d) * (b + d))

theorem oneBitOverlap_diag (a b d : ℚ) :
    (a + b + b + d) ^ 2 ≤ oneBitOverlap a b b d := by
  unfold oneBitOverlap
  nlinarith [sq_nonneg (a - d)]

theorem oneBitOverlap_full {x₀ x₁ y₀ y₁ u : ℚ}
    (hx : x₀ + x₁ = u) (hy : y₀ + y₁ = u)
    (hx₀ : x₀ ≤ 1 / 2) (hx₁ : x₁ ≤ 1 / 2)
    (hy₀ : y₀ ≤ 1 / 2) (hy₁ : y₁ ≤ 1 / 2) :
    2 * (u - 1 / 2) * u ^ 2 ≤
      oneBitOverlap (x₀ * y₀) (x₀ * y₁) (x₁ * y₀) (x₁ * y₁) := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hy₀)
  have h₁ := mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hy₁)
  have hh : u - 1 / 2 ≤ x₀ * y₀ + x₁ * y₁ := by nlinarith
  have hi : oneBitOverlap (x₀ * y₀) (x₀ * y₁) (x₁ * y₀) (x₁ * y₁) =
      2 * ((x₀ + x₁) * (y₀ + y₁)) * (x₀ * y₀ + x₁ * y₁) := by
    unfold oneBitOverlap
    ring
  rw [hi, hx, hy]
  have hM : 0 ≤ 2 * (u * u) := mul_nonneg (by norm_num) (mul_self_nonneg u)
  have hMul := mul_le_mul_of_nonneg_left hh hM
  nlinarith

private theorem interpolated_overlap (a b d t T e : ℚ)
    (ht : 0 ≤ t) (hT : t ≤ T)
    (he : 2 * e * (a + b + (b + T) + d) - e ^ 2 ≤ oneBitOverlap a (b + T) b d) :
    2 * e * (a + b + (b + t) + d) - e ^ 2 ≤ oneBitOverlap a (b + t) b d := by
  let f := fun z => oneBitOverlap a (b + z) b d - 2 * e * (a + b + (b + z) + d) + e ^ 2
  have h0 : 0 ≤ f 0 := by
    have hh := oneBitOverlap_diag a b d
    have hs := sq_nonneg (a + b + b + d - e)
    dsimp [f]
    simp only [add_zero]
    nlinarith
  have h1 : 0 ≤ f T := by dsimp [f]; linarith
  by_cases h0' : T = 0
  · have ht' : t = 0 := by linarith
    subst t
    change 0 ≤ f 0 at h0
    dsimp [f] at h0
    linarith
  · have hT' : 0 < T := lt_of_le_of_ne (ht.trans hT) (Ne.symm h0')
    have hid : T * f t = (T - t) * f 0 + t * f T := by
      dsimp [f, oneBitOverlap]
      ring
    have hh : 0 ≤ T * f t := by
      rw [hid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hT) h0) (mul_nonneg ht h1)
    have h := nonneg_of_mul_nonneg_right hh hT'
    dsimp [f] at h
    linarith

private theorem oneBitSelection_ordered (Q e : ℚ) (A B C D n : ℕ)
    (hQ : 0 < Q) (hdiag : 1 ≤ A + D) (hCB : C ≤ B) (hn : n ≤ A + B + C + D)
    (hfull : 2 * e * mass Q (A + B + C + D) - e ^ 2 ≤
      oneBitOverlap (mass Q A) (mass Q B) (mass Q C) (mass Q D)) :
    ∃ a b c d : ℕ, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D ∧ a + b + c + d = n ∧
      2 * e * mass Q n - e ^ 2 ≤
        oneBitOverlap (mass Q a) (mass Q b) (mass Q c) (mass Q d) := by
  by_cases hsmall : n ≤ A + 2 * C + D
  · let t := min C (n / 2)
    let m := n - 2 * t
    let a := min m A
    let d := m - a
    have hm : m ≤ A + D := by
      dsimp only [m, t]
      omega
    have hsum : a + t + t + d = n := by dsimp [a, d, m, t]; omega
    refine ⟨a, t, t, d, min_le_right _ _, (min_le_left _ _).trans hCB,
      min_le_left _ _, by dsimp [a, d]; omega, hsum, ?_⟩
    rw [← hsum, mass_add, mass_add, mass_add]
    nlinarith [oneBitOverlap_diag (mass Q a) (mass Q t) (mass Q d),
      sq_nonneg (mass Q a + mass Q t + mass Q t + mass Q d - e)]
  · let v := n - (A + 2 * C + D)
    have hv : v ≤ B - C := by dsimp [v]; omega
    have hs : A + (C + v) + C + D = n := by dsimp [v]; omega
    refine ⟨A, C + v, C, D, le_rfl, by omega, le_rfl, le_rfl, hs, ?_⟩
    have hB : B = C + (B - C) := by omega
    have he : 2 * e * (mass Q A + mass Q C + (mass Q C + mass Q (B - C)) + mass Q D) -
        e ^ 2 ≤ oneBitOverlap (mass Q A) (mass Q C + mass Q (B - C)) (mass Q C) (mass Q D) := by
      have hm : mass Q B = mass Q C + mass Q (B - C) := by
        rw [← mass_add, ← hB]
      simp only [mass_add] at hfull
      rw [hm] at hfull
      linarith
    have hb := interpolated_overlap (mass Q A) (mass Q C) (mass Q D)
      (mass Q v) (mass Q (B - C)) e (mass_nonneg hQ _) (mass_le hQ hv) he
    rw [← hs]
    simp only [mass_add]
    linarith

/-- A two-by-two capacity table with at least one diagonal slot admits every integer count
and achieves the linear overlap threshold whenever the fully occupied table does. -/
theorem oneBitSelection (Q e : ℚ) (A B C D n : ℕ)
    (hQ : 0 < Q) (hdiag : 1 ≤ A + D) (hn : n ≤ A + B + C + D)
    (hfull : 2 * e * mass Q (A + B + C + D) - e ^ 2 ≤
      oneBitOverlap (mass Q A) (mass Q B) (mass Q C) (mass Q D)) :
    ∃ a b c d : ℕ, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D ∧ a + b + c + d = n ∧
      2 * e * mass Q n - e ^ 2 ≤
        oneBitOverlap (mass Q a) (mass Q b) (mass Q c) (mass Q d) := by
  rcases le_total C B with h | h
  · exact oneBitSelection_ordered Q e A B C D n hQ hdiag h hn hfull
  · have hcomm (a b c d : ℚ) : oneBitOverlap a b c d = oneBitOverlap a c b d := by
      unfold oneBitOverlap
      ring
    have hsum : A + C + B + D = A + B + C + D := by omega
    have hf := hfull
    rw [← hsum, hcomm (mass Q A) (mass Q B) (mass Q C)] at hf
    obtain ⟨a, c, b, d, ha, hc, hb, hd, hn', hh⟩ :=
      oneBitSelection_ordered Q e A C B D n hQ hdiag h (by omega) hf
    exact ⟨a, b, c, d, ha, hb, hc, hd, by omega, hh.trans_eq (hcomm (mass Q a) (mass Q c) (mass Q b) (mass Q d))⟩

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
