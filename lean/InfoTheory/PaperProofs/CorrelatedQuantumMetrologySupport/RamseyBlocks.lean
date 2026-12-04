import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exact integer block choice for the single-ancilla Ramsey guarantee. -/

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

/-- The paper's natural-integer block count at scaled noise x. -/
noncomputable def ramseyBlockCount (x : ℝ) : ℕ :=
  max 1 ⌈x⌉₊

/-- The ceiling choice loses at most a factor of e relative to the box
objective at the same weight. This covers zero noise and every real x ≥ 0. -/
theorem ramseyBlockCount_lower_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-1) / (1+x) ≤ Real.exp (-x / ramseyBlockCount x) / ramseyBlockCount x := by
  let m : ℝ := ramseyBlockCount x
  have hn : 1 ≤ ramseyBlockCount x := le_max_left _ _
  have hm₁ : 1 ≤ m := by unfold m; exact_mod_cast hn
  have hm : 0 < m := zero_lt_one.trans_le hm₁
  have hxm : x ≤ m :=
    (Nat.le_ceil x).trans (by unfold m ramseyBlockCount; exact_mod_cast (le_max_right 1 ⌈x⌉₊))
  have hm₂ : m ≤ 1+x := by
    unfold m ramseyBlockCount
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hx])
  have he : Real.exp (-1) ≤ Real.exp (-x/m) := by
    have h : x/m ≤ 1 := (div_le_iff₀ hm).2 (by simpa only [one_mul] using hxm)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  change Real.exp (-1) / (1+x) ≤ Real.exp (-x/m) / m
  exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) hm hm₂).trans
    (div_le_div_of_nonneg_right he hm.le)

/-- The unscaled Ramsey information comparison at the chosen weight,
with the manuscript normalization 4 Ω² t² and x = 4 Γ t. -/
theorem ramseyBlockCount_information_lower_bound (t Ω Γ : ℝ) (ht : 0 ≤ t) (hΓ : 0 ≤ Γ) :
    let x := 4 * Γ * t
    Real.exp (-1) * (4 * Ω^2 * t^2 / (1+x)) ≤
      (4 * Ω^2 * t^2 / ramseyBlockCount x) * Real.exp (-x / ramseyBlockCount x) := by
  dsimp only
  have h := mul_le_mul_of_nonneg_left (ramseyBlockCount_lower_bound (4*Γ*t) (by positivity))
    (show 0 ≤ 4 * Ω^2 * t^2 by positivity)
  convert h using 1 <;> ring

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
