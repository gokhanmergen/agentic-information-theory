import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Profile
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Truncated powers and the extremal densities

The truncated power `(x - a)₊^p` is `C^k` on the line for every natural
`k < p`, with `k`-th derivative `p(p-1)⋯(p-k+1) (x - a)₊^(p-k)`. For smoothness
`β = ℓ + α` with `ℓ = ⌈β⌉ - 1` and `α ∈ (0,1]`, the density
`g_a(x) = (β+1)(x-a)₊^β / (1-a)^(β+1)` on `[0,1]` therefore lies in the
one-dimensional Hölder class of radius `L₀(β) / (1-a)^(β+1)`, where
`L₀(β) = (β+1)(α+1)(α+2)⋯(α+ℓ) = Γ(β+2)/Γ(α+1)`. It vanishes on `[0,a]`.
-/

open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- The truncated power `(x - a)₊^p`. -/
noncomputable def truncPow (a p x : ℝ) : ℝ := (max (x - a) 0)^p

theorem truncPow_nonneg (a p x : ℝ) : 0 ≤ truncPow a p x :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem continuous_truncPow (a : ℝ) {p : ℝ} (hp : 0 ≤ p) : Continuous (truncPow a p) :=
  ((continuous_id.sub continuous_const).max continuous_const).rpow_const (fun _ => Or.inr hp)

theorem truncPow_of_le {a p x : ℝ} (hp : p ≠ 0) (hx : x ≤ a) : truncPow a p x = 0 := by
  simp [truncPow, max_eq_right (sub_nonpos.mpr hx), Real.zero_rpow hp]

theorem truncPow_of_ge {a p x : ℝ} (hx : a ≤ x) : truncPow a p x = (x - a)^p := by
  simp [truncPow, max_eq_left (sub_nonneg.mpr hx)]

theorem hasDerivAt_truncPow (a : ℝ) {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (truncPow a p) (p * truncPow a (p-1) x) x := by
  rcases lt_trichotomy x a with hlt | heq | hgt
  · have hev : truncPow a p =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact truncPow_of_le (by linarith) hy.le
    rw [truncPow_of_le (by linarith) hlt.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst heq
    rw [hasDerivAt_iff_tendsto_slope_zero, truncPow_of_le (p := p) (by linarith) le_rfl,
      truncPow_of_le (p := p - 1) (by linarith) le_rfl, mul_zero]
    have hlim : Tendsto (fun t : ℝ => |t|^(p-1)) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => |t|^(p-1)) (𝓝 0) (𝓝 (|0|^(p-1))) :=
        (continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).tendsto 0
      rw [abs_zero, Real.zero_rpow (by linarith)] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hlim
    simp only [truncPow, add_sub_cancel_left, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, Real.zero_rpow (by linarith), mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · rw [max_eq_left ht.le, abs_mul, abs_inv, abs_of_pos ht,
        abs_of_pos (Real.rpow_pos_of_pos ht _), Real.rpow_sub_one ht.ne']
      rw [inv_mul_eq_div]
  · have hev : truncPow a p =ᶠ[𝓝 x] fun y => (y - a)^p := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact truncPow_of_ge hy.le
    have hd := ((hasDerivAt_id' x).sub_const a).rpow_const (p := p) (Or.inl (by linarith))
    rw [truncPow_of_ge hgt.le]
    exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Iterated derivatives of a multiple of a truncated power. -/
theorem contDiff_iteratedDeriv_truncPow (a : ℝ) : ∀ (k : ℕ) (p c : ℝ), (k : ℝ) < p →
    ContDiff ℝ k (fun x => c * truncPow a p x) ∧
    iteratedDeriv k (fun x => c * truncPow a p x) =
      fun x => (c * ∏ i ∈ Finset.range k, (p - i)) * truncPow a (p - k) x
  | 0, p, c, hp => by
    refine ⟨contDiff_zero.mpr (continuous_const.mul (continuous_truncPow a (by simpa using hp.le))),
      ?_⟩
    simp
  | k+1, p, c, hp => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast at hp
    have hp1 : 1 < p := by linarith
    have hderiv : deriv (fun x => c * truncPow a p x) = fun x => (c * p) * truncPow a (p-1) x := by
      funext x
      rw [((hasDerivAt_truncPow a hp1 x).const_mul c).deriv]
      ring
    obtain ⟨ih1, ih2⟩ := contDiff_iteratedDeriv_truncPow a k (p-1) (c*p) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => ((hasDerivAt_truncPow a hp1 x).const_mul c).differentiableAt,
        by simp, ?_⟩
      rw [hderiv]
      exact ih1
    · rw [iteratedDeriv_succ', hderiv, ih2]
      funext x
      have hprod : ∏ i ∈ Finset.range k, (p - ((i + 1 : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range k, (p - 1 - (i : ℝ)) :=
        Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [Finset.prod_range_succ', hprod, show p - ((k + 1 : ℕ) : ℝ) = p - 1 - k by push_cast; ring]
      simp only [Nat.cast_zero, sub_zero]
      ring

/-- `v^α - u^α ≤ (v-u)^α` for `0 ≤ u ≤ v` and `0 ≤ α ≤ 1`. -/
theorem rpow_sub_rpow_le {u v α : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    v^α - u^α ≤ (v - u)^α := by
  have h := Real.rpow_add_le_add_rpow hu (sub_nonneg.mpr huv) hα hα₁
  rw [add_sub_cancel] at h
  linarith

/-- Truncated powers of order `α ∈ (0,1]` are `α`-Hölder with constant one. -/
theorem abs_truncPow_sub_le (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (s t : ℝ) :
    |truncPow a α s - truncPow a α t| ≤ |s - t|^α := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this t s (le_of_not_ge hst)
  have hm : max (s - a) 0 ≤ max (t - a) 0 := max_le_max (by linarith) le_rfl
  have hd : max (t - a) 0 - max (s - a) 0 ≤ t - s := by
    rcases le_total (s - a) 0 with h1 | h1 <;> rcases le_total (t - a) 0 with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith
  unfold truncPow
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (le_max_right _ _) hm hα)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (rpow_sub_rpow_le (le_max_right _ _) hm hα hα₁).trans
    (Real.rpow_le_rpow (sub_nonneg.mpr hm) hd hα)

/-- `∫₀¹ (x-a)₊^β = (1-a)^(β+1)/(β+1)` for `a ∈ [0,1]`. -/
theorem integral_truncPow {a β : ℝ} (hβ : 0 < β) (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, truncPow a β x) = (1 - a)^(β+1) / (β+1) := by
  have hcont := continuous_truncPow a hβ.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : (∫ x in (0 : ℝ)..a, truncPow a β x) = ∫ _x in (0 : ℝ)..a, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha.1] at hx
    exact truncPow_of_le hβ.ne' hx.2
  have h2 : (∫ x in a..1, truncPow a β x) = ∫ x in a..1, (x - a)^β := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha.2] at hx
    exact truncPow_of_ge hx.1
  rw [h1, h2, intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_comp_sub_right (fun x => x^β), sub_self,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

/-! ### Smoothness index and the critical radius -/

theorem holderFraction_pos' {β : ℝ} (hβ : 0 < β) : 0 < holderFraction β := by
  have hceil : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  have hlt := Nat.ceil_lt_add_one hβ.le
  unfold holderFraction holderOrder
  rw [Nat.cast_sub hceil, Nat.cast_one]
  linarith

theorem holderFraction_le_one' {β : ℝ} (hβ : 0 < β) : holderFraction β ≤ 1 := by
  have hceil : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  have hle := Nat.le_ceil β
  unfold holderFraction holderOrder
  rw [Nat.cast_sub hceil, Nat.cast_one]
  linarith

theorem holderOrder_add_fraction' (β : ℝ) : (holderOrder β : ℝ) + holderFraction β = β := by
  unfold holderFraction
  ring

/-- The critical radius `L₀(β) = (β+1)(α+1)(α+2)⋯(α+ℓ)` with `ℓ = ⌈β⌉ - 1`
and `α = β - ℓ`. -/
noncomputable def criticalRadius (β : ℝ) : ℝ :=
  (β + 1) * risingFrom (holderFraction β) (holderOrder β)

theorem criticalRadius_pos {β : ℝ} (hβ : 0 < β) : 0 < criticalRadius β :=
  mul_pos (by linarith) (risingFrom_pos (holderFraction_pos' hβ) _)

/-- Reversing the falling product: `∏_{i<n} (α + n - i) = (α+1)⋯(α+n)`. -/
theorem prod_falling_eq_risingFrom (α : ℝ) : ∀ n : ℕ,
    ∏ i ∈ Finset.range n, (α + n - i) = risingFrom α n
  | 0 => by simp [risingFrom]
  | n+1 => by
    rw [Finset.prod_range_succ', risingFrom, Finset.prod_range_succ, ← risingFrom,
      ← prod_falling_eq_risingFrom α n]
    push_cast
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by ring
    · ring

/-- `L₀(β) = Γ(β+2)/Γ(α+1)`. -/
theorem criticalRadius_eq_gamma {β : ℝ} (hβ : 0 < β) :
    criticalRadius β = Real.Gamma (β + 2) / Real.Gamma (holderFraction β + 1) := by
  have hα := holderFraction_pos' hβ
  have hG : ∀ n : ℕ, Real.Gamma (holderFraction β + 1 + n) =
      risingFrom (holderFraction β) n * Real.Gamma (holderFraction β + 1) := by
    intro n
    induction n with
    | zero => simp [risingFrom]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
      simp only [risingFrom, Finset.prod_range_succ]
      ring
  have hpos : 0 < Real.Gamma (holderFraction β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : β + 2 = (holderFraction β + 1 + (holderOrder β : ℝ)) + 1 := by
    have := holderOrder_add_fraction' β
    linarith
  rw [h2, Real.Gamma_add_one (by positivity), hG, criticalRadius, eq_div_iff hpos.ne']
  have := holderOrder_add_fraction' β
  rw [show holderFraction β + 1 + (holderOrder β : ℝ) = β + 1 by linarith]
  ring

theorem holderOrder_of_le_one {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) : holderOrder β = 0 := by
  have : ⌈β⌉₊ = 1 := Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num; exact hβ, by simpa⟩
  simp [holderOrder, this]

theorem holderOrder_of_le_two {β : ℝ} (hβ : 1 < β) (hβ₂ : β ≤ 2) : holderOrder β = 1 := by
  have : ⌈β⌉₊ = 2 := Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num; exact hβ, by simpa⟩
  simp [holderOrder, this]

/-- For `0 < β ≤ 1`, `L₀(β) = β + 1`. -/
theorem criticalRadius_of_le_one {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) :
    criticalRadius β = β + 1 := by
  simp [criticalRadius, holderOrder_of_le_one hβ hβ₁, risingFrom]

/-- For `1 < β ≤ 2`, `L₀(β) = β(β+1)`. -/
theorem criticalRadius_of_le_two {β : ℝ} (hβ : 1 < β) (hβ₂ : β ≤ 2) :
    criticalRadius β = β * (β + 1) := by
  have h := holderOrder_add_fraction' β
  rw [holderOrder_of_le_two hβ hβ₂] at h
  simp only [criticalRadius, holderOrder_of_le_two hβ hβ₂, risingFrom, Finset.prod_range_one,
    Nat.cast_zero, add_zero]
  push_cast at h
  rw [show holderFraction β + 1 = β by linarith]
  ring

/-! ### The extremal densities -/

/-- The profile `(β+1)(x-a)₊^β/(1-a)^(β+1)`. -/
noncomputable def extremalProfile (β a x : ℝ) : ℝ :=
  (β + 1) / (1 - a)^(β+1) * truncPow a β x

/-- The extremal density `g_a`, vanishing on `[0,a]`. -/
noncomputable def extremalDensity (β a : ℝ) : UnitCube 1 → ℝ :=
  fun x => extremalProfile β a (x.1 0)

theorem extremalProfile_isHolderProfile {β a : ℝ} (hβ : 0 < β) (ha : a ∈ Ico (0 : ℝ) 1) :
    IsHolderProfile (holderOrder β) (holderFraction β)
      (criticalRadius β / (1 - a)^(β+1)) (extremalProfile β a) := by
  set ℓ := holderOrder β
  set α := holderFraction β
  have hα := holderFraction_pos' hβ
  have hα₁ := holderFraction_le_one' hβ
  have hsum : (ℓ : ℝ) + α = β := holderOrder_add_fraction' β
  have h1a : 0 < 1 - a := by linarith [ha.2]
  set A := (β + 1) / (1 - a)^(β+1)
  obtain ⟨hC, hD⟩ := contDiff_iteratedDeriv_truncPow a ℓ β A (by linarith)
  have hfun : extremalProfile β a = fun x => A * truncPow a β x := rfl
  have hiter : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin ℓ (extremalProfile β a) (Icc 0 1) x =
      criticalRadius β / (1 - a)^(β+1) * truncPow a α x := by
    intro x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hfun ▸ hC.contDiffAt) hx, hfun, hD]
    have hprod : ∏ i ∈ Finset.range ℓ, (β - i) = risingFrom α ℓ := by
      rw [← prod_falling_eq_risingFrom]
      exact Finset.prod_congr rfl fun i _ => by rw [← hsum]; ring
    rw [hprod, show β - ℓ = α by linarith, criticalRadius]
    simp only [A]
    ring
  refine ⟨hfun ▸ hC.contDiffOn, ?_, ?_, ?_⟩
  · intro s hs t ht
    rw [hiter s hs, hiter t ht, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg (criticalRadius_pos hβ).le (by positivity))]
    exact mul_le_mul_of_nonneg_left (abs_truncPow_sub_le a hα.le hα₁ s t)
      (div_nonneg (criticalRadius_pos hβ).le (by positivity))
  · intro t _
    exact mul_nonneg (by positivity) (truncPow_nonneg _ _ _)
  · rw [hfun, intervalIntegral.integral_const_mul, integral_truncPow hβ ⟨ha.1, ha.2.le⟩]
    simp only [A]
    field_simp

/-- The extremal density lies in the one-dimensional Hölder class of radius
`L₀(β)/(1-a)^(β+1)`. -/
theorem extremalDensity_mem {β a : ℝ} (hβ : 0 < β) (ha : a ∈ Ico (0 : ℝ) 1) :
    extremalDensity β a ∈ holderClass 1 β (criticalRadius β / (1 - a)^(β+1)) :=
  mem_of_isHolderProfile (extremalProfile_isHolderProfile hβ ha)

theorem extremalDensity_eq_zero {β a : ℝ} (hβ : 0 < β) (x : UnitCube 1) (hx : x.1 0 ≤ a) :
    extremalDensity β a x = 0 := by
  simp [extremalDensity, extremalProfile, truncPow_of_le hβ.ne' hx]

run_cmd do
  for result in #[``hasDerivAt_truncPow, ``contDiff_iteratedDeriv_truncPow, ``abs_truncPow_sub_le, ``integral_truncPow, ``criticalRadius_eq_gamma, ``criticalRadius_of_le_one, ``criticalRadius_of_le_two, ``extremalProfile_isHolderProfile, ``extremalDensity_mem, ``extremalDensity_eq_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
