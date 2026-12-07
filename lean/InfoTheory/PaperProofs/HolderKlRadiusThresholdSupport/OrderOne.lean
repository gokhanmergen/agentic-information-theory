import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Profile

/-! # Taylor and mass inequalities for profiles of order zero and one

For a Hölder profile with `ℓ = 0` the integrated Hölder bound gives
`1 ≤ φ x + L (x^(α+1) + (1-x)^(α+1))/(α+1)`. For `ℓ = 1` the first-order Taylor
remainder is at most `L/(α+1) |y-x|^(α+1)`, and integrating it gives the mass
inequality `1 ≤ φ x + φ' x (1/2 - x) + L/((α+1)(α+2)) (x^(α+2) + (1-x)^(α+2))`.
-/

open Set

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- The boundary mass `x^q + (1-x)^q`. -/
noncomputable def boundaryMass (q x : ℝ) : ℝ := x^q + (1-x)^q

theorem boundaryMass_nonneg {q x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ boundaryMass q x :=
  add_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _)

theorem boundaryMass_symm (q x : ℝ) : boundaryMass q (1 - x) = boundaryMass q x := by
  simp only [boundaryMass, sub_sub_cancel]
  ring

private theorem rpow_le_sq_of_le_one {u q : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hq : 2 ≤ q) :
    u^q ≤ u^2 := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
    norm_num
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h hu.2 (by norm_num; linarith)

/-- For exponents at least two, `1 - (x^q + (1-x)^q) ≥ 2x(1-x)`. -/
theorem two_mul_le_one_sub_boundaryMass {q x : ℝ} (hq : 2 ≤ q) (hx : x ∈ Icc (0 : ℝ) 1) :
    2 * x * (1 - x) ≤ 1 - boundaryMass q x := by
  have h1 := rpow_le_sq_of_le_one hx hq
  have h2 := rpow_le_sq_of_le_one (u := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ hq
  unfold boundaryMass
  nlinarith

/-- For exponents at least one, `1 - (x^q + (1-x)^q) ≥ (1 - 2^(1-q)) min(x, 1-x)`. -/
theorem le_one_sub_boundaryMass {q x : ℝ} (hq : 1 ≤ q) (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - (1/2)^(q-1)) * min x (1 - x) ≤ 1 - boundaryMass q x := by
  have key : ∀ u ∈ Icc (0 : ℝ) (1/2), (1 - (1/2)^(q-1)) * u ≤ 1 - boundaryMass q u := by
    intro u hu
    have hv : (1 - u)^q ≤ 1 - u := by
      have h0 : 0 < 1 - u := by linarith [hu.2]
      have := Real.rpow_le_rpow_of_exponent_ge h0 (by linarith [hu.1]) hq
      rwa [Real.rpow_one] at this
    have hu' : u^q ≤ u * (1/2)^(q-1) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith)]
        simp
      · rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one h.ne', mul_comm, sub_add_cancel]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le hu.2 (by linarith)) h.le
    unfold boundaryMass
    nlinarith
  rcases le_total x (1/2) with h | h
  · rw [min_eq_left (by linarith)]
    exact key x ⟨hx.1, h⟩
  · rw [min_eq_right (by linarith), ← boundaryMass_symm]
    exact key (1 - x) ⟨by linarith [hx.2], by linarith⟩

/-- Order-zero mass inequality. -/
theorem mass_order_zero {α L : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} (hφ : IsHolderProfile 0 α L φ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ φ x + L * (boundaryMass (α+1) x / (α+1)) := by
  have hcont : Continuous fun y : ℝ => |y - x|^α :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr hα.le)
  have hle : (∫ y in (0 : ℝ)..1, φ y) ≤ ∫ y in (0 : ℝ)..1, (φ x + L * |y - x|^α) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hφ.contDiff.continuousOn).intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.add (continuous_const.mul hcont)).intervalIntegrable _ _) fun y hy => ?_
    have h := hφ.holder y hy x hx
    simp only [iteratedDerivWithin_zero] at h
    linarith [(abs_le.mp h).2]
  have hI : (∫ y in (0 : ℝ)..1, (φ x + L * |y - x|^α)) =
      φ x + L * (boundaryMass (α+1) x / (α+1)) := by
    rw [intervalIntegral.integral_add (f := fun _ => φ x) (g := fun y => L * |y - x|^α)
      intervalIntegrable_const ((continuous_const.mul hcont).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_abs_sub_rpow hα hx,
      intervalIntegral.integral_const]
    simp [boundaryMass]
  rw [hφ.integral, hI] at hle
  exact hle

/-- Inside `[0,1]` a profile of order one has derivative `iteratedDerivWithin 1`. -/
theorem hasDerivAt_profile_one {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt φ (iteratedDerivWithin 1 φ (Icc 0 1) t) t := by
  have h := hasDerivAt_iteratedDerivWithin hφ.contDiff (j := 0) (by norm_num) ht
  simpa only [iteratedDerivWithin_zero, zero_add] using h

/-- First-order Taylor bound for profiles of order one. -/
theorem taylor_order_one {α L : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |φ y - φ x - iteratedDerivWithin 1 φ (Icc 0 1) x * (y - x)| ≤
      L / (α+1) * |y - x|^(α+1) := by
  set D := iteratedDerivWithin 1 φ (Icc 0 1)
  have h := abs_le_of_deriv_le (h := fun y => φ y - φ x - D x * (y - x))
    (h' := fun t => D t - D x) (K := L) hα.le hx
    ((hφ.contDiff.continuousOn.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (fun t ht => by
      have h1 := ((hasDerivAt_profile_one hφ ht).sub_const (φ x)).sub
        (((hasDerivAt_id' t).sub_const x).const_mul (D x))
      refine h1.congr_deriv ?_
      ring)
    (fun t ht => hφ.holder t (Ioo_subset_Icc_self ht) x hx)
    (by simp) y hy
  refine h.trans (le_of_eq ?_)
  ring

/-- Order-one mass inequality. -/
theorem mass_order_one {α L : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ φ x + iteratedDerivWithin 1 φ (Icc 0 1) x * (1/2 - x) +
      L / (α+1) * (boundaryMass (α+2) x / (α+2)) := by
  set D := iteratedDerivWithin 1 φ (Icc 0 1)
  have hα1 : 0 < α + 1 := by linarith
  have hcont : Continuous fun y : ℝ => |y - x|^(α+1) :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr hα1.le)
  have hlin : Continuous fun y : ℝ => D x * (y - x) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hle : (∫ y in (0 : ℝ)..1, φ y) ≤
      ∫ y in (0 : ℝ)..1, ((φ x + D x * (y - x)) + L / (α+1) * |y - x|^(α+1)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hφ.contDiff.continuousOn).intervalIntegrable_of_Icc zero_le_one)
      (((continuous_const.add hlin).add (continuous_const.mul hcont)).intervalIntegrable _ _)
      fun y hy => ?_
    have h := taylor_order_one hα hφ hx hy
    linarith [(abs_le.mp h).2]
  have hI : (∫ y in (0 : ℝ)..1, ((φ x + D x * (y - x)) + L / (α+1) * |y - x|^(α+1))) =
      φ x + D x * (1/2 - x) + L / (α+1) * (boundaryMass (α+2) x / (α+2)) := by
    rw [intervalIntegral.integral_add (f := fun y => φ x + D x * (y - x))
      (g := fun y => L / (α+1) * |y - x|^(α+1))
      ((continuous_const.add hlin).intervalIntegrable 0 1)
      ((continuous_const.mul hcont).intervalIntegrable 0 1),
      intervalIntegral.integral_add (f := fun _ => φ x) (g := fun y => D x * (y - x))
      intervalIntegrable_const (hlin.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_abs_sub_rpow hα1 hx,
      intervalIntegral.integral_sub (f := fun y => y) (g := fun _ => x) (continuous_id.intervalIntegrable 0 1)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    have e : α + 1 + 1 = α + 2 := by ring
    rw [e]
    simp only [boundaryMass]
    norm_num
  rw [hφ.integral, hI] at hle
  exact hle

run_cmd do
  for result in #[``two_mul_le_one_sub_boundaryMass, ``le_one_sub_boundaryMass,
      ``mass_order_zero, ``hasDerivAt_profile_one, ``taylor_order_one, ``mass_order_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
