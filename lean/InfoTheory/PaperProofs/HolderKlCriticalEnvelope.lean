import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Comparison step for the critical-radius envelope

At the critical radius of one-dimensional Hölder densities of smoothness
β ∈ (1,2], the integrated Taylor bound forces the slope to exceed `7/4 * y`
at every point `y ∈ (0,1/4]` where the density lies below `y^2/2`.
This module proves the one-variable comparison step: such a function,
nonnegative at the origin, stays at or above `y^2/2` throughout `(0,1/4]`.
-/

open Set

namespace InfoTheory.PaperProofs.HolderKlCriticalEnvelope

/-- A function nonnegative at `0` whose slope exceeds `7/4 * y` wherever it
lies at or below `y^2/2` on `(0,1/4]` satisfies `y^2/2 ≤ f y` there. -/
theorem envelope_of_slope {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 (1/4)))
    (hderiv : ∀ y ∈ Ioo (0 : ℝ) (1/4), HasDerivAt f (f' y) y)
    (h0 : 0 ≤ f 0)
    (hslope : ∀ y ∈ Ioo (0 : ℝ) (1/4), f y ≤ y^2/2 → 7/4 * y ≤ f' y) :
    ∀ x ∈ Ioc (0 : ℝ) (1/4), x^2/2 ≤ f x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  let u : ℝ → ℝ := fun y => f y - y^2/2
  have hux : u x < 0 := by simp only [u]; linarith
  have hucont : ContinuousOn u (Icc 0 x) :=
    (hcont.mono (Icc_subset_Icc_right hx.2)).sub (by fun_prop)
  let S := {y ∈ Icc 0 x | 0 ≤ u y}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hx.1.le⟩, by simp [u, h0]⟩
  have hSclosed : IsClosed S :=
    hucont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddAbove S := ⟨x, fun y hy => hy.1.2⟩
  have hSne : S.Nonempty := ⟨0, hS0⟩
  set y₁ := sSup S with hy₁
  have hy₁S : y₁ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hy₁x : y₁ < x := by
    rcases hy₁S.1.2.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hy₁S.2
      rw [h] at this
      linarith
  have hneg : ∀ z ∈ Ioc y₁ x, u z < 0 := by
    intro z hz
    by_contra hz'
    push Not at hz'
    have hzS : z ∈ S := ⟨⟨hy₁S.1.1.trans hz.1.le, hz.2⟩, hz'⟩
    have := le_csSup hSbdd hzS
    linarith [hz.1]
  have hcont' : ContinuousOn u (Icc y₁ x) :=
    hucont.mono (Icc_subset_Icc_left hy₁S.1.1)
  have hderiv' : ∀ t ∈ Ioo y₁ x, HasDerivAt u (f' t - t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hy₁S.1.1 ht.1
    have hf := hderiv t ⟨ht0, lt_of_lt_of_le ht.2 hx.2⟩
    have hp : HasDerivAt (fun y : ℝ => y^2/2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      ring
    exact hf.sub hp
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun t => f' t - t) hy₁x hcont' hderiv'
  have hξ0 : 0 < ξ := lt_of_le_of_lt hy₁S.1.1 hξ.1
  have hξq : ξ < 1/4 := lt_of_lt_of_le hξ.2 hx.2
  have huξ : u ξ < 0 := hneg ξ ⟨hξ.1, hξ.2.le⟩
  have hfξ : f ξ ≤ ξ^2/2 := by simp only [u] at huξ; linarith
  have hsl := hslope ξ ⟨hξ0, hξq⟩ hfξ
  have hpos : 0 < f' ξ - ξ := by linarith
  have hslope_neg : (u x - u y₁) / (x - y₁) < 0 := by
    apply div_neg_of_neg_of_pos
    · linarith [hy₁S.2]
    · linarith
  linarith

/-- The left boundary layer of the critical-radius envelope: if the integrated
Taylor inequality `y ≤ f y + f' y * (1/2 - y)` holds on `(0,1/4)` (the form it
takes for smoothness β ∈ (1,2] at radius at most β(β+1), using `h(y) ≥ y`),
and `f` is continuous and nonnegative at `0`, then `y^2/2 ≤ f y` on `(0,1/4]`. -/
theorem envelope_of_mass {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 (1/4)))
    (hderiv : ∀ y ∈ Ioo (0 : ℝ) (1/4), HasDerivAt f (f' y) y)
    (h0 : 0 ≤ f 0)
    (hA : ∀ y ∈ Ioo (0 : ℝ) (1/4), y ≤ f y + f' y * (1/2 - y)) :
    ∀ x ∈ Ioc (0 : ℝ) (1/4), x^2/2 ≤ f x := by
  refine envelope_of_slope hcont hderiv h0 fun y hy hfy => ?_
  have hA' := hA y hy
  have hy0 := hy.1
  have hy1 := hy.2
  by_contra hcon
  push Not at hcon
  have hq : y^2/2 ≤ y/8 := by nlinarith
  have hfac : 0 < 1/2 - y := by linarith
  rcases le_or_gt 0 (f' y) with hf' | hf'
  · have : f' y * (1/2 - y) ≤ f' y * (1/2) := by nlinarith
    nlinarith
  · nlinarith

run_cmd do
  for result in #[``envelope_of_slope, ``envelope_of_mass] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlCriticalEnvelope
