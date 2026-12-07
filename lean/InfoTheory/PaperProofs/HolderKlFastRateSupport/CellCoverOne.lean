import InfoTheory.PaperProofs.HolderKlFastRateSupport.CellCover
import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.OrderOne

/-! # Cell-wise covers of the one-dimensional Hölder class, order one

For `0 < α ≤ 1` and the class `holderDensities 1 1 α L` (densities on `[0,1]`
whose derivative is `α`-Hölder with constant `L`), the restrictions to a cell
`[a, a+h] ⊆ [0,1]` have a sup-norm `δ`-cover with

  `log T ≤ A (h δ^(-1/(α+1)) + log (1/δ) + 1)`,

with `A` depending only on `α, L`. The proof rescales with the linear Taylor
polynomial subtracted: with `D = φ'` and `E = L/(α+1)`,

  `u(t) = (φ(a+ht) - φ(a) - D(a) h t)/h^(α+1) + E + 1 ∈ [1, 2E+1]`,

`u'(t) = (D(a+ht) - D(a))/h^α` is `α`-Hölder with constant `L`, so `u / ∫u` is
again a density of `holderDensities 1 1 α L` and the global uniform-entropy
bound of the suite applies at accuracy `≍ δ/h^(α+1)`. The scalars `φ(a)`,
`D(a)` and `∫u` are quantized on grids; `|D| ≤ 2B + 2E` uniformly.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- The derivative within `[0,1]` of a profile of order one. -/
theorem hasDerivWithinAt_profile_one {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt φ (iteratedDerivWithin 1 φ (Icc 0 1) t) (Icc 0 1) t := by
  rw [iteratedDerivWithin_one]
  exact ((hφ.contDiff.differentiableOn (by norm_num)) t ht).hasDerivWithinAt

/-- Uniform bound on the derivative of a bounded profile of order one. -/
theorem abs_deriv_le_of_profile_one {α L B : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile 1 α L φ) (hB : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin 1 φ (Icc 0 1) x| ≤ 2*B + 2*(L/(α+1)) := by
  set D := iteratedDerivWithin 1 φ (Icc 0 1)
  have hE : 0 ≤ L/(α+1) := div_nonneg hL (by linarith)
  have key : ∀ y ∈ Icc (0 : ℝ) 1, |y - x| = 1/2 → |D x| ≤ 2*B + 2*(L/(α+1)) := by
    intro y hy hyx
    have h := taylor_order_one hα hφ hx hy
    rw [hyx] at h
    have hp : (1/2 : ℝ)^(α+1) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h2 : L/(α+1) * (1/2)^(α+1) ≤ L/(α+1) := mul_le_of_le_one_right hE hp
    have hxy : |D x * (y - x)| = |D x| * (1/2) := by rw [abs_mul, hyx]
    have tri : |D x * (y - x)| ≤ |φ y - φ x - D x * (y - x)| + |φ y - φ x| := by
      calc |D x * (y - x)| = |(φ y - φ x) - (φ y - φ x - D x * (y - x))| := by ring_nf
        _ ≤ |φ y - φ x| + |φ y - φ x - D x * (y - x)| := abs_sub _ _
        _ = _ := add_comm _ _
    have hφy : |φ y - φ x| ≤ B := by
      rw [abs_le]
      constructor <;> linarith [hφ.nonneg x hx, hφ.nonneg y hy, hB x hx, hB y hy]
    linarith
  rcases le_total x (1/2) with h | h
  · exact key (x + 1/2) ⟨by linarith [hx.1], by linarith⟩
      (by rw [show x + 1/2 - x = 1/2 by ring]; norm_num)
  · exact key (x - 1/2) ⟨by linarith, by linarith [hx.2]⟩
      (by rw [show x - 1/2 - x = -(1/2) by ring, abs_neg]; norm_num)

/-- The rescaled restriction to `[a, a+h]` with the linear Taylor part removed. -/
noncomputable def rescaleOne (φ : ℝ → ℝ) (a h α L : ℝ) (t : ℝ) : ℝ :=
  (φ (a + h*t) - φ a - iteratedDerivWithin 1 φ (Icc 0 1) a * (h*t)) / h^(α+1) + L/(α+1) + 1

theorem rescaleOne_hasDerivWithinAt {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (rescaleOne φ a h α L)
      ((iteratedDerivWithin 1 φ (Icc 0 1) (a + h*t) - iteratedDerivWithin 1 φ (Icc 0 1) a) / h^α)
      (Icc 0 1) t := by
  set D := iteratedDerivWithin 1 φ (Icc 0 1)
  have haff : HasDerivWithinAt (fun t : ℝ => a + h*t) h (Icc 0 1) t := by
    have h0 : HasDerivWithinAt (fun t : ℝ => h*t) (h*1) (Icc 0 1) t :=
      (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul h
    rw [mul_one] at h0
    exact h0.const_add a
  have h1 : HasDerivWithinAt (fun t => φ (a + h*t)) (D (a + h*t) * h) (Icc 0 1) t :=
    HasDerivWithinAt.comp (h₂ := φ) (h := fun t : ℝ => a + h*t) t
      (hasDerivWithinAt_profile_one hφ (affine_mem ha hh hah ht)) haff
      (fun s hs => affine_mem ha hh hah hs)
  have hlin : HasDerivWithinAt (fun t : ℝ => D a * (h*t)) (D a * (h*1)) (Icc 0 1) t :=
    ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul h).const_mul (D a)
  have h2 : HasDerivWithinAt (rescaleOne φ a h α L)
      ((D (a + h*t) * h - D a * (h*1)) / h^(α+1)) (Icc 0 1) t :=
    ((((h1.sub_const (φ a)).sub hlin).div_const (h^(α+1))).add_const (L/(α+1))).add_const 1
  refine h2.congr_deriv ?_
  have hhα : 0 < h^α := Real.rpow_pos_of_pos hh α
  have hsplit : h^(α+1) = h^α * h := Real.rpow_add_one hh.ne' α
  rw [hsplit, mul_one, ← sub_mul, mul_div_mul_right _ _ hh.ne']

theorem rescaleOne_bounds {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile 1 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ rescaleOne φ a h α L t ∧ rescaleOne φ a h α L t ≤ 2*(L/(α+1)) + 1 := by
  have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have h1 := taylor_order_one hα hφ hamem (affine_mem ha hh hah ht)
  rw [show a + h*t - a = h*t by ring] at h1
  have hht : 0 ≤ h*t := mul_nonneg hh.le ht.1
  have hht' : h*t ≤ h := by nlinarith [ht.2]
  have hpow : |h*t|^(α+1) ≤ h^(α+1) := by
    rw [abs_of_nonneg hht]
    exact Real.rpow_le_rpow hht hht' (by linarith)
  have hE : 0 ≤ L/(α+1) := div_nonneg hL (by linarith)
  have hβ : 0 < h^(α+1) := Real.rpow_pos_of_pos hh _
  have h2 : |φ (a + h*t) - φ a - iteratedDerivWithin 1 φ (Icc 0 1) a * (h*t)| ≤
      L/(α+1) * h^(α+1) := h1.trans (mul_le_mul_of_nonneg_left hpow hE)
  have h3 : |(φ (a + h*t) - φ a - iteratedDerivWithin 1 φ (Icc 0 1) a * (h*t)) / h^(α+1)| ≤
      L/(α+1) := by
    rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
    exact h2
  have := abs_le.mp h3
  unfold rescaleOne
  constructor <;> linarith

theorem continuousOn_rescaleOne {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) :
    ContinuousOn (rescaleOne φ a h α L) (Icc 0 1) :=
  fun t ht => (rescaleOne_hasDerivWithinAt hφ ha hh hah ht).continuousWithinAt

theorem contDiffOn_rescaleOne {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 1 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) :
    ContDiffOn ℝ 1 (rescaleOne φ a h α L) (Icc 0 1) := by
  have haff : ContDiff ℝ 1 (fun t : ℝ => a + h*t) := by fun_prop
  have hcomp : ContDiffOn ℝ 1 (fun t => φ (a + h*t)) (Icc 0 1) :=
    hφ.contDiff.comp haff.contDiffOn (fun s hs => affine_mem ha hh hah hs)
  have hlin : ContDiff ℝ 1 (fun t : ℝ => iteratedDerivWithin 1 φ (Icc 0 1) a * (h*t)) := by
    fun_prop
  unfold rescaleOne
  exact (((hcomp.sub contDiffOn_const).sub hlin.contDiffOn).div_const _).add contDiffOn_const
    |>.add contDiffOn_const

/-- The normalized rescaling is again a Hölder profile of order one and radius `L`. -/
theorem rescaleOne_profile {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile 1 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) :
    1 ≤ (∫ t in (0 : ℝ)..1, rescaleOne φ a h α L t) ∧
      (∫ t in (0 : ℝ)..1, rescaleOne φ a h α L t) ≤ 2*(L/(α+1)) + 1 ∧
      IsHolderProfile 1 α L
        (fun t => rescaleOne φ a h α L t / ∫ t in (0 : ℝ)..1, rescaleOne φ a h α L t) := by
  set u := rescaleOne φ a h α L
  set s := ∫ t in (0 : ℝ)..1, u t
  set D := iteratedDerivWithin 1 φ (Icc 0 1)
  have hcu := continuousOn_rescaleOne hφ ha hh hah
  have hui : IntervalIntegrable u MeasureTheory.volume 0 1 :=
    hcu.intervalIntegrable_of_Icc zero_le_one
  have hs1 : 1 ≤ s := by
    have h := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hui
      (fun t ht => (rescaleOne_bounds hα hL hφ ha hh hah ht).1)
    simpa using h
  have hs2 : s ≤ 2*(L/(α+1)) + 1 := by
    have h := intervalIntegral.integral_mono_on zero_le_one hui intervalIntegrable_const
      (fun t ht => (rescaleOne_bounds hα hL hφ ha hh hah ht).2)
    simpa using h
  have hsp : 0 < s := by linarith
  have hhα : 0 < h^α := Real.rpow_pos_of_pos hh α
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 1 (fun t => u t / s) (Icc 0 1) t =
      (D (a + h*t) - D a) / h^α / s := by
    intro t ht
    rw [iteratedDerivWithin_one]
    exact ((rescaleOne_hasDerivWithinAt hφ ha hh hah ht).div_const s).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  refine ⟨hs1, hs2, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_rescaleOne hφ ha hh hah).div_const _
  · intro t ht t' ht'
    rw [hderiv t ht, hderiv t' ht']
    have h1 := hφ.holder _ (affine_mem ha hh hah ht) _ (affine_mem ha hh hah ht')
    have hd : |a + h*t - (a + h*t')|^α = h^α * |t - t'|^α := by
      rw [show a + h*t - (a + h*t') = h * (t - t') by ring, abs_mul, abs_of_pos hh,
        Real.mul_rpow hh.le (abs_nonneg _)]
    rw [hd] at h1
    have he : (D (a + h*t) - D a) / h^α / s - (D (a + h*t') - D a) / h^α / s =
        (D (a + h*t) - D (a + h*t')) / h^α / s := by
      field_simp
      ring
    rw [he, abs_div, abs_div, abs_of_pos hhα, abs_of_pos hsp, div_div,
      div_le_iff₀ (mul_pos hhα hsp)]
    have hLt : 0 ≤ L * |t - t'|^α := mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)
    have : L * (h^α * |t - t'|^α) ≤ L * |t - t'|^α * (h^α * s) := by
      have : h^α * 1 ≤ h^α * s := mul_le_mul_of_nonneg_left hs1 hhα.le
      nlinarith
    linarith
  · intro t ht
    exact div_nonneg (by linarith [(rescaleOne_bounds hα hL hφ ha hh hah ht).1]) hsp.le
  · rw [intervalIntegral.integral_div]
    exact div_self hsp.ne'

set_option maxHeartbeats 800000 in
/-- **Cell-wise entropy, order one.** -/
theorem cellEntropy_order_one {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    ∃ A > 0, ∀ a h δ : ℝ, 0 ≤ a → 0 < h → a + h ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ T : ℕ, 0 < T ∧ ∃ g : Fin T → UnitCube 1 → ℝ, (∀ i, Measurable (g i)) ∧
        Real.log T ≤ A * (h * δ^(-(1/(α+1)))) + A * Real.log (1/δ) + A ∧
        ∀ f ∈ holderDensities 1 1 α L, ∃ i, ∀ x : UnitCube 1, x.1 0 ∈ Icc a (a+h) →
          |f x - g i x| ≤ δ := by
  obtain ⟨K₀, hK₀, hCover⟩ := holderDensities_uniformEntropy (d := 1) (l := 1) one_pos hα hL
  obtain ⟨B₀, hB₀⟩ := holderDensity_bounded_of_uniformEntropy hCover
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBf : ∀ f ∈ holderDensities 1 1 α L, ∀ x, f x ≤ B := fun f hf x =>
    (hB₀ f hf x).trans (le_max_left _ _)
  have hexp : ((1 : ℕ) : ℝ) / ((1 : ℕ) + α) = 1/(α+1) := by push_cast; ring
  rw [hexp] at hCover
  set β := α + 1 with hβdef
  have hβ : 0 < β := by linarith
  set E := L/(α+1) with hEdef
  have hE : 0 ≤ E := div_nonneg hL.le (by linarith)
  set M := 2*B + 2*E with hMdef
  have hM1 : 1 ≤ M := by linarith
  set c := 4 * (2*E+2) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set A := max (K₀ * c^(1/β)) (max 3 (Real.log (5*B) + Real.log (9*M) +
    Real.log ((8*E+5)*B) + K₀ * 2^(1/β))) with hAdef
  have hA1 : K₀ * c^(1/β) ≤ A := le_max_left _ _
  have hA2 : 3 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : Real.log (5*B) + Real.log (9*M) + Real.log ((8*E+5)*B) + K₀ * 2^(1/β) ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, by linarith, fun a h δ ha hh hah hδ hδ1 => ?_⟩
  have hhβ : 0 < h^β := Real.rpow_pos_of_pos hh β
  have hhβ1 : h^β ≤ 1 := Real.rpow_le_one hh.le (by linarith) hβ.le
  have hBδ : 1 ≤ B/δ := by rw [le_div_iff₀ hδ]; linarith
  -- grids
  obtain ⟨m₁, hm₁, hm₁c, -, hm₁g⟩ := grid_cover (A := B) (η := δ/4) (by linarith) (by positivity)
  obtain ⟨m₂, hm₂, hm₂c, hm₂v, hm₂g⟩ := grid_cover (A := 2*M) (η := δ/4) (by linarith)
    (by positivity)
  obtain ⟨m₃, hm₃, hm₃c, hm₃v, hm₃g⟩ := grid_cover (A := 2*E+1) (η := δ/(4*B))
    (by linarith) (by positivity)
  -- global cover
  set ε := min (1/2) (δ / (c * h^β)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨T₄, hT₄, G, hG, hlogG, hnetG⟩ := hCover ε hε (min_le_left _ _)
  have hGc (i : Fin T₄) : Continuous (G i) := continuous_holderDensity (hG i)
  -- centres
  let e : Fin (m₁ * (m₂ * (m₃ * T₄))) ≃ Fin m₁ × (Fin m₂ × (Fin m₃ × Fin T₄)) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)))
  let center : Fin m₁ × (Fin m₂ × (Fin m₃ × Fin T₄)) → UnitCube 1 → ℝ := fun j x =>
    ((j.1 : ℕ) : ℝ) * (δ/4) + (((j.2.1 : ℕ) : ℝ) * (δ/4) - M) * (x.1 0 - a) +
      h^β * (((j.2.2.1 : ℕ) : ℝ) * (δ/(4*B)) * G j.2.2.2 (clampPoint ((x.1 0 - a)/h)) - E - 1)
  refine ⟨m₁ * (m₂ * (m₃ * T₄)), by positivity, fun i => center (e i), fun i => ?_, ?_, ?_⟩
  · have hc0 : Continuous fun x : UnitCube 1 => x.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    have hcont : Continuous fun x : UnitCube 1 => (x.1 0 - a)/h :=
      (hc0.sub continuous_const).div_const h
    exact ((continuous_const.add (continuous_const.mul (hc0.sub continuous_const))).add
      (continuous_const.mul (((continuous_const.mul
      ((hGc _).comp (continuous_clampPoint.comp hcont))).sub continuous_const).sub
        continuous_const))).measurable
  · -- cardinality
    have hlog : Real.log ((m₁ * (m₂ * (m₃ * T₄)) : ℕ) : ℝ) =
        Real.log m₁ + Real.log m₂ + Real.log m₃ + Real.log T₄ := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hlog]
    have hl1 : Real.log m₁ ≤ Real.log (5*B) + Real.log (1/δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast hm₁) (hm₁c.trans ?_)
      rw [show B/(δ/4) = 4*(B/δ) by field_simp, show 5*B*(1/δ) = 5*(B/δ) by ring]
      linarith
    have hl2 : Real.log m₂ ≤ Real.log (9*M) + Real.log (1/δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast hm₂) (hm₂c.trans ?_)
      have hMδ : 1 ≤ M/δ := by rw [le_div_iff₀ hδ]; linarith
      rw [show 2*M/(δ/4) = 8*(M/δ) by field_simp; ring, show 9*M*(1/δ) = 9*(M/δ) by ring]
      linarith
    have hl3 : Real.log m₃ ≤ Real.log ((8*E+5)*B) + Real.log (1/δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast hm₃) (hm₃c.trans ?_)
      rw [show (2*E+1)/(δ/(4*B)) = (8*E+4)*(B/δ) by field_simp; ring,
        show (8*E+5)*B*(1/δ) = (8*E+5)*(B/δ) by ring]
      nlinarith
    have hεpow : ε^(-(1/β)) ≤ 2^(1/β) + c^(1/β) * (h * δ^(-(1/β))) := by
      have hp : 0 < 1/β := by positivity
      rcases min_choice (1/2 : ℝ) (δ / (c * h^β)) with hmin | hmin
      · rw [← hεdef] at hmin
        rw [hmin, Real.rpow_neg (by norm_num), one_div 2, Real.inv_rpow (by norm_num), inv_inv]
        have : 0 ≤ c^(1/β) * (h * δ^(-(1/β))) := by positivity
        linarith
      · rw [← hεdef] at hmin
        rw [hmin]
        have hval : (δ / (c * h^β))^(-(1/β)) = c^(1/β) * (h * δ^(-(1/β))) := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow hδ.le (by positivity),
            Real.mul_rpow hc.le hhβ.le, ← Real.rpow_mul hh.le, mul_one_div_cancel hβ.ne',
            Real.rpow_one, Real.rpow_neg hδ.le]
          field_simp
        rw [hval]
        have : 0 ≤ (2:ℝ)^(1/β) := by positivity
        linarith
    have hl4 : Real.log T₄ ≤ K₀ * 2^(1/β) + K₀ * c^(1/β) * (h * δ^(-(1/β))) := by
      refine hlogG.trans ?_
      have := mul_le_mul_of_nonneg_left hεpow hK₀.le
      linarith
    have hlogδ : 0 ≤ Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hX : 0 ≤ h * δ^(-(1/β)) := by positivity
    have hA1' := mul_le_mul_of_nonneg_right hA1 hX
    have hA2' := mul_le_mul_of_nonneg_right hA2 hlogδ
    nlinarith
  · -- covering
    intro f hf
    obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
    obtain ⟨hs1, hs2, hψ⟩ := rescaleOne_profile hα hL.le hφ ha hh hah
    set D := iteratedDerivWithin 1 φ (Icc 0 1) with hDdef
    set s := ∫ t in (0 : ℝ)..1, rescaleOne φ a h α L t with hsdef
    set Ψ := fun x : UnitCube 1 => rescaleOne φ a h α L (x.1 0) / s with hΨdef
    have hΨ : Ψ ∈ holderDensities 1 1 α L := mem_of_isHolderProfile hψ
    obtain ⟨j₄, hj₄⟩ := hnetG Ψ hΨ
    have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have hφB : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ B := fun t ht => by
      have := hBf f hf (linePoint ht)
      rwa [hval, linePoint_coord] at this
    have hva : 0 ≤ φ a ∧ φ a ≤ B := ⟨hφ.nonneg a hamem, hφB a hamem⟩
    have hDa : |D a| ≤ M := abs_deriv_le_of_profile_one hα hL.le hφ hφB hamem
    obtain ⟨j₁, hj₁⟩ := hm₁g (φ a) hva.1 hva.2
    obtain ⟨j₂, hj₂⟩ := hm₂g (D a + M) (by linarith [(abs_le.mp hDa).1])
      (by linarith [(abs_le.mp hDa).2])
    obtain ⟨j₃, hj₃⟩ := hm₃g s (by linarith) hs2
    refine ⟨e.symm (j₁, (j₂, (j₃, j₄))), fun x hx => ?_⟩
    simp only [Equiv.apply_symm_apply]
    set t := (x.1 0 - a)/h with htdef
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rw [htdef]
      constructor
      · exact div_nonneg (by linarith [hx.1]) hh.le
      · rw [div_le_one hh]; linarith [hx.2]
    have hxa : x.1 0 - a = h * t := by rw [htdef]; field_simp
    have hxt : x.1 0 = a + h * t := by linarith
    have hcoord := clampPoint_coord ht
    have hΨt : Ψ (clampPoint t) = rescaleOne φ a h α L t / s := by
      simp only [hΨdef, hcoord]
    have hfx : f x = φ a + D a * (h*t) + h^β * (s * Ψ (clampPoint t) - E - 1) := by
      have hu : rescaleOne φ a h α L t = (φ (a + h*t) - φ a - D a * (h*t)) / h^β + E + 1 := rfl
      rw [hΨt, hval, hxt, mul_div_cancel₀ _ (by linarith : s ≠ 0), hu]
      field_simp
      ring
    have hΨb : Ψ (clampPoint t) ≤ B := hBf Ψ hΨ _
    have hΨn : 0 ≤ Ψ (clampPoint t) := hΨ.1.nonneg _
    have hG4 := hj₄ (clampPoint t)
    set c₁ := ((j₁ : ℕ) : ℝ) * (δ/4)
    set c₂ := ((j₂ : ℕ) : ℝ) * (δ/4)
    set c₃ := ((j₃ : ℕ) : ℝ) * (δ/(4*B))
    have hc₃ : 0 ≤ c₃ := by positivity
    have hc₃' : c₃ ≤ 2*E+2 := by
      have h1 := hm₃v j₃
      linarith
    have hεc : h^β * ((2*E+2) * ε) ≤ δ/4 := by
      have hεle : ε ≤ δ / (c * h^β) := min_le_right _ _
      have : h^β * ((2*E+2) * (δ / (c * h^β))) = δ/4 := by rw [hcdef]; field_simp
      rw [← this]
      gcongr
    change |f x - (c₁ + (c₂ - M) * (x.1 0 - a) +
      h^β * (c₃ * G j₄ (clampPoint ((x.1 0 - a)/h)) - E - 1))| ≤ δ
    rw [← htdef, hfx, hxa]
    have hsplit : φ a + D a * (h*t) + h^β * (s * Ψ (clampPoint t) - E - 1) -
        (c₁ + (c₂ - M) * (h*t) + h^β * (c₃ * G j₄ (clampPoint t) - E - 1)) =
        (φ a - c₁) + (D a + M - c₂) * (h*t) + h^β * ((s - c₃) * Ψ (clampPoint t) +
          c₃ * (Ψ (clampPoint t) - G j₄ (clampPoint t))) := by ring
    rw [hsplit]
    have hht : 0 ≤ h*t := mul_nonneg hh.le ht.1
    have hht1 : h*t ≤ 1 := by nlinarith [ht.2]
    have e0 : |(D a + M - c₂) * (h*t)| ≤ δ/4 := by
      rw [abs_mul, abs_of_nonneg hht]
      calc |D a + M - c₂| * (h*t) ≤ δ/4 * 1 := mul_le_mul hj₂ hht1 hht (by positivity)
        _ = δ/4 := mul_one _
    have e1 : |(s - c₃) * Ψ (clampPoint t)| ≤ δ/(4*B) * B := by
      rw [abs_mul, abs_of_nonneg hΨn]
      exact mul_le_mul hj₃ hΨb hΨn (by positivity)
    have e2 : |c₃ * (Ψ (clampPoint t) - G j₄ (clampPoint t))| ≤ (2*E+2) * ε := by
      rw [abs_mul, abs_of_nonneg hc₃]
      exact mul_le_mul hc₃' hG4 (abs_nonneg _) (by linarith)
    have e3 : δ/(4*B) * B = δ/4 := by field_simp
    calc |(φ a - c₁) + (D a + M - c₂) * (h*t) + h^β * ((s - c₃) * Ψ (clampPoint t) +
          c₃ * (Ψ (clampPoint t) - G j₄ (clampPoint t)))|
        ≤ |φ a - c₁| + |(D a + M - c₂) * (h*t)| + h^β * (|(s - c₃) * Ψ (clampPoint t)| +
          |c₃ * (Ψ (clampPoint t) - G j₄ (clampPoint t))|) := by
          refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
          rw [abs_mul, abs_of_pos hhβ]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hhβ.le
      _ ≤ δ/4 + δ/4 + h^β * (δ/4 + (2*E+2) * ε) :=
          add_le_add (add_le_add hj₁ e0)
            (mul_le_mul_of_nonneg_left (add_le_add (e3 ▸ e1) e2) hhβ.le)
      _ ≤ δ/4 + δ/4 + (δ/4 + δ/4) := by
          have : h^β * (δ/4) ≤ δ/4 := by
            have := mul_le_mul_of_nonneg_right hhβ1 (by positivity : (0:ℝ) ≤ δ/4)
            linarith
          have hsplit2 : h^β * (δ/4 + (2*E+2) * ε) = h^β * (δ/4) + h^β * ((2*E+2) * ε) := by ring
          rw [hsplit2]
          linarith
      _ = δ := by ring

run_cmd do
  for result in #[``hasDerivWithinAt_profile_one, ``abs_deriv_le_of_profile_one,
      ``rescaleOne_hasDerivWithinAt, ``rescaleOne_bounds, ``rescaleOne_profile,
      ``cellEntropy_order_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
