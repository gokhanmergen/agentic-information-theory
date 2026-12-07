import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # One-variable integration of power-type derivative bounds

If a function vanishes at `x₀` and its derivative is bounded by `K |t - x₀|^p`,
then the function itself is bounded by `K |x - x₀|^(p+1) / (p+1)`. Iterating
this along the derivatives of a `C^ℓ` function on `[0,1]` whose derivatives
all vanish at `x₀` gives the sharp flat Taylor bound
`|φ x| ≤ L |x - x₀|^(α+ℓ) / ((α+1)(α+2)⋯(α+ℓ))` when the `ℓ`-th derivative is
`α`-Hölder with constant `L`. The module also evaluates `∫₀¹ |x - x₀|^β`.
-/

open Set

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- A function continuous on `[a,b]` with nonnegative derivative inside is no smaller at `b`. -/
theorem le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ F' t) : F a ≤ F b := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun t ht => by rw [interior_Icc] at ht ⊢; exact (hd t ht).hasDerivWithinAt)
    (fun t ht => by rw [interior_Icc] at ht; exact hn t ht)
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem sigma_le_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * y ≤ |y| := by
  rcases hσ with rfl | rfl
  · simpa using le_abs_self y
  · simpa using neg_le_abs y

private theorem abs_le_of_sigma {y B : ℝ} (h : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * y ≤ B) :
    |y| ≤ B := by
  have h1 := h 1 (Or.inl rfl)
  have h2 := h (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- Integration to the right of a zero. -/
theorem abs_le_of_deriv_le_right {h h' : ℝ → ℝ} {a b K p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ Ioo a b, |h' t| ≤ K * (t - a)^p) (ha : h a = 0) :
    |h b| ≤ K * (b - a)^(p+1) / (p+1) := by
  have hp1 : 0 < p + 1 := by linarith
  apply abs_le_of_sigma
  intro σ hσ
  let F := fun t => K * (t - a)^(p+1) / (p+1) - σ * h t
  have hF := le_of_hasDerivAt_nonneg (F := F) (F' := fun t => K * (t-a)^p - σ * h' t) hab
    ?_ ?_ ?_
  · simp only [F, sub_self, Real.zero_rpow hp1.ne', mul_zero, zero_div, ha] at hF
    linarith
  · refine ContinuousOn.sub ?_ (continuousOn_const.mul hc)
    refine ContinuousOn.div_const (continuousOn_const.mul ?_) _
    exact (continuousOn_id.sub continuousOn_const).rpow_const (fun _ _ => Or.inr hp1.le)
  · intro t ht
    have hpos : t - a ≠ 0 := by linarith [ht.1]
    have h1 := ((hasDerivAt_id' t).sub_const a).rpow_const (p := p+1) (Or.inl hpos)
    have h2 := ((h1.const_mul K).div_const (p+1)).sub ((hd t ht).const_mul σ)
    refine h2.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
  · intro t ht
    have := hb t ht
    have := sigma_le_abs (y := h' t) hσ
    show 0 ≤ K * (t-a)^p - σ * h' t
    linarith

/-- Integration to the left of a zero. -/
theorem abs_le_of_deriv_le_left {h h' : ℝ → ℝ} {a b K p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ Ioo a b, |h' t| ≤ K * (b - t)^p) (hbz : h b = 0) :
    |h a| ≤ K * (b - a)^(p+1) / (p+1) := by
  have hp1 : 0 < p + 1 := by linarith
  apply abs_le_of_sigma
  intro σ hσ
  let F := fun t => -(K * (b - t)^(p+1) / (p+1)) + σ * h t
  have hF := le_of_hasDerivAt_nonneg (F := F) (F' := fun t => K * (b-t)^p + σ * h' t) hab
    ?_ ?_ ?_
  · simp only [F, sub_self, Real.zero_rpow hp1.ne', mul_zero, zero_div, hbz, neg_zero,
      add_zero] at hF
    have := sigma_le_abs (y := h a) hσ
    rcases hσ with rfl | rfl <;> linarith
  · refine ContinuousOn.add ?_ (continuousOn_const.mul hc)
    refine (ContinuousOn.div_const (continuousOn_const.mul ?_) _).neg
    exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hp1.le)
  · intro t ht
    have hpos : b - t ≠ 0 := by linarith [ht.2]
    have h1 := ((hasDerivAt_id' t).const_sub b).rpow_const (p := p+1) (Or.inl hpos)
    have h2 := (((h1.const_mul K).div_const (p+1)).neg).add ((hd t ht).const_mul σ)
    refine h2.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
  · intro t ht
    have := hb t ht
    have h3 : -(σ * h' t) ≤ |h' t| := by
      rcases hσ with rfl | rfl
      · simpa using neg_le_abs (h' t)
      · simpa using le_abs_self (h' t)
    show 0 ≤ K * (b-t)^p + σ * h' t
    linarith

/-- Two-sided integration of a power-type derivative bound on `[0,1]`. -/
theorem abs_le_of_deriv_le {h h' : ℝ → ℝ} {x₀ K p : ℝ} (hp : 0 ≤ p)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hc : ContinuousOn h (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |h' t| ≤ K * |t - x₀|^p) (h0 : h x₀ = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ K * |x - x₀|^(p+1) / (p+1) := by
  intro x hx
  rcases le_total x₀ x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    refine abs_le_of_deriv_le_right hle hp (hc.mono (Icc_subset_Icc hx₀.1 hx.2))
      (fun t ht => hd t ⟨lt_of_le_of_lt hx₀.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
      (fun t ht => ?_) h0
    have := hb t ⟨lt_of_le_of_lt hx₀.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ t - x₀ by linarith [ht.1])] at this
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    refine abs_le_of_deriv_le_left hle hp (hc.mono (Icc_subset_Icc hx.1 hx₀.2))
      (fun t ht => hd t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hx₀.2⟩)
      (fun t ht => ?_) h0
    have := hb t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hx₀.2⟩
    rwa [abs_of_nonpos (show t - x₀ ≤ 0 by linarith [ht.2]), neg_sub] at this

/-- Inside `[0,1]`, the derivative of an iterated derivative within `[0,1]`
is the next iterated derivative. -/
theorem hasDerivAt_iteratedDerivWithin {φ : ℝ → ℝ} {ℓ j : ℕ}
    (hφ : ContDiffOn ℝ ℓ φ (Icc 0 1)) (hj : j < ℓ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (iteratedDerivWithin j φ (Icc 0 1))
      (iteratedDerivWithin (j+1) φ (Icc 0 1) t) t := by
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hdiff := hφ.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
    (uniqueDiffOn_Icc zero_lt_one)
  have hat : DifferentiableAt ℝ (iteratedDerivWithin j φ (Icc 0 1)) t :=
    (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt hnhds
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds]
  exact hat.hasDerivAt

/-- The product `(α+1)(α+2)⋯(α+i)`. -/
noncomputable def risingFrom (α : ℝ) (i : ℕ) : ℝ := ∏ k ∈ Finset.range i, (α + k + 1)

theorem risingFrom_pos {α : ℝ} (hα : 0 < α) (i : ℕ) : 0 < risingFrom α i :=
  Finset.prod_pos fun k _ => by positivity

/-- Flat Taylor bound: if all derivatives of order at most `ℓ` vanish at `x₀`
and the `ℓ`-th derivative is `α`-Hölder with constant `L`, then
`|φ x| ≤ L |x - x₀|^(α+ℓ) / ((α+1)⋯(α+ℓ))` on `[0,1]`. -/
theorem flat_taylor_bound {φ : ℝ → ℝ} {ℓ : ℕ} {α L x₀ : ℝ} (hα : 0 < α)
    (hφ : ContDiffOn ℝ ℓ φ (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin ℓ φ (Icc 0 1) s - iteratedDerivWithin ℓ φ (Icc 0 1) t| ≤
        L * |s - t|^α)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hz : ∀ j ≤ ℓ, iteratedDerivWithin j φ (Icc 0 1) x₀ = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ L * |x - x₀|^(α + ℓ) / risingFrom α ℓ := by
  have key : ∀ i ≤ ℓ, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ℓ - i) φ (Icc 0 1) x| ≤ L * |x - x₀|^(α + i) / risingFrom α i := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      have := hH x hx x₀ hx₀
      rw [hz ℓ le_rfl, sub_zero] at this
      simpa [risingFrom] using this
    | succ i ih =>
      intro hi x hx
      have hR := risingFrom_pos hα i
      have hpi : 0 ≤ α + i := by positivity
      have hidx : ℓ - (i+1) + 1 = ℓ - i := by omega
      have hb := abs_le_of_deriv_le (h := iteratedDerivWithin (ℓ - (i+1)) φ (Icc 0 1))
        (h' := iteratedDerivWithin (ℓ - i) φ (Icc 0 1)) (K := L / risingFrom α i) hpi hx₀
        (hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast (Nat.sub_le ℓ (i+1)))
          (uniqueDiffOn_Icc zero_lt_one))
        (fun t ht => by
          have := hasDerivAt_iteratedDerivWithin hφ (j := ℓ - (i+1)) (by omega) ht
          rwa [hidx] at this)
        (fun t ht => by
          have := ih (by omega) t (Ioo_subset_Icc_self ht)
          rw [div_mul_eq_mul_div]
          exact this)
        (hz _ (Nat.sub_le ℓ (i+1))) x hx
      refine hb.trans (le_of_eq ?_)
      unfold risingFrom
      rw [Finset.prod_range_succ]
      push_cast
      field_simp
      ring_nf
  have := key ℓ le_rfl
  simpa using this

/-- `∫₀¹ |x - x₀|^β = (x₀^(β+1) + (1-x₀)^(β+1)) / (β+1)`. -/
theorem integral_abs_sub_rpow {β x₀ : ℝ} (hβ : 0 < β) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, |x - x₀|^β) = (x₀^(β+1) + (1-x₀)^(β+1)) / (β+1) := by
  have hcont : Continuous fun x : ℝ => |x - x₀|^β :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr hβ.le)
  have hβ1 : (β+1) ≠ 0 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x₀)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : (∫ x in (0 : ℝ)..x₀, |x - x₀|^β) = ∫ x in (0 : ℝ)..x₀, (x₀ - x)^β := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hx₀.1] at hx
    rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
  have h2 : (∫ x in x₀..1, |x - x₀|^β) = ∫ x in x₀..1, (x - x₀)^β := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hx₀.2] at hx
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [h1, h2, intervalIntegral.integral_comp_sub_left (fun x => x^β),
    intervalIntegral.integral_comp_sub_right (fun x => x^β)]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow hβ1]
  ring

run_cmd do
  for result in #[``le_of_hasDerivAt_nonneg, ``abs_le_of_deriv_le_right, ``abs_le_of_deriv_le_left, ``abs_le_of_deriv_le, ``hasDerivAt_iteratedDerivWithin, ``flat_taylor_bound, ``integral_abs_sub_rpow] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
