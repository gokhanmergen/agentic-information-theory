import InfoTheory.PaperProofs.HolderKlFastRateSupport.ProductCover
import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Profile

/-! # Cell-wise covers of the one-dimensional Hölder class, order zero

For `0 < α` and the class `holderDensities 1 0 α L` (α-Hölder densities on
`[0,1]`), the restrictions to a cell `[a, a+h] ⊆ [0,1]` have a sup-norm
`δ`-cover with

  `log T ≤ A (h δ^(-1/α) + log (1/δ) + 1)`,

with `A` depending only on `α, L`. The proof rescales: with `v = φ(a)` and
`u(t) = (φ(a+ht) - v)/h^α + L + 1 ∈ [1, 2L+1]`, the normalized profile
`u / ∫u` is again a density of `holderDensities 1 0 α L`, so the global
uniform-entropy bound of the suite applies at accuracy `≍ δ/h^α`; the scalars
`v` and `∫u` are quantized on grids.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- A uniform grid on `[0, A]` with spacing `η`. -/
theorem grid_cover {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A/η + 1 ∧ (∀ j : Fin m, (j : ℝ) * η ≤ A) ∧
      ∀ v, 0 ≤ v → v ≤ A → ∃ j : Fin m, |v - (j : ℝ) * η| ≤ η := by
  refine ⟨⌊A/η⌋₊ + 1, Nat.succ_pos _, ?_, ?_, ?_⟩
  · push_cast
    linarith [Nat.floor_le (div_nonneg hA hη.le)]
  · intro j
    have hj : (j : ℕ) ≤ ⌊A/η⌋₊ := Nat.lt_succ_iff.mp j.2
    have h1 : ((j : ℕ) : ℝ) ≤ A/η := (Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hA hη.le))
    calc ((j : ℕ) : ℝ) * η ≤ A/η * η := mul_le_mul_of_nonneg_right h1 hη.le
      _ = A := div_mul_cancel₀ A hη.ne'
  · intro v hv hvA
    have hfl : ⌊v/η⌋₊ < ⌊A/η⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right hvA hη.le))
    refine ⟨⟨⌊v/η⌋₊, hfl⟩, ?_⟩
    have h1 := Nat.floor_le (div_nonneg hv hη.le)
    have h2 := Nat.lt_floor_add_one (v/η)
    simp only
    rw [abs_le]
    have e1 : (⌊v/η⌋₊ : ℝ) * η ≤ v := by
      calc (⌊v/η⌋₊ : ℝ) * η ≤ v/η * η := mul_le_mul_of_nonneg_right h1 hη.le
        _ = v := div_mul_cancel₀ v hη.ne'
    have e2 : v < (⌊v/η⌋₊ : ℝ) * η + η := by
      have := mul_lt_mul_of_pos_right h2 hη
      rw [div_mul_cancel₀ v hη.ne', add_mul, one_mul] at this
      exact this
    constructor <;> linarith

/-- The rescaled, recentred and shifted restriction of a profile to `[a, a+h]`. -/
noncomputable def rescaleZero (φ : ℝ → ℝ) (a h α L : ℝ) (t : ℝ) : ℝ :=
  (φ (a + h*t) - φ a) / h^α + L + 1

theorem affine_mem {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : a + h*t ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem rescaleZero_holder {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 0 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    |rescaleZero φ a h α L t - rescaleZero φ a h α L t'| ≤ L * |t - t'|^α := by
  have hhα : 0 < h^α := Real.rpow_pos_of_pos hh α
  have h1 := hφ.holder _ (affine_mem ha hh hah ht) _ (affine_mem ha hh hah ht')
  simp only [iteratedDerivWithin_zero] at h1
  have he : rescaleZero φ a h α L t - rescaleZero φ a h α L t' =
      (φ (a + h*t) - φ (a + h*t')) / h^α := by
    unfold rescaleZero; field_simp; ring
  rw [he, abs_div, abs_of_pos hhα, div_le_iff₀ hhα]
  have hd : |a + h*t - (a + h*t')| ^ α = h^α * |t - t'|^α := by
    rw [show a + h*t - (a + h*t') = h * (t - t') by ring, abs_mul, abs_of_pos hh,
      Real.mul_rpow hh.le (abs_nonneg _)]
  rw [hd] at h1
  linarith

theorem rescaleZero_bounds {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : IsHolderProfile 0 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ rescaleZero φ a h α L t ∧ rescaleZero φ a h α L t ≤ 2*L + 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := rescaleZero_holder hφ ha hh hah ht h0
  have hz : rescaleZero φ a h α L 0 = L + 1 := by simp [rescaleZero]
  rw [hz, sub_zero, abs_of_nonneg ht.1] at h1
  have htα : t^α ≤ 1 := Real.rpow_le_one ht.1 ht.2 hα.le
  have := abs_le.mp h1
  constructor <;> nlinarith

theorem continuousOn_rescaleZero {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile 0 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) :
    ContinuousOn (rescaleZero φ a h α L) (Icc 0 1) := by
  have hc : ContinuousOn φ (Icc 0 1) := hφ.contDiff.continuousOn
  have hcomp : ContinuousOn (fun t => φ (a + h*t)) (Icc 0 1) :=
    hc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun t ht => affine_mem ha hh hah ht)
  exact ((hcomp.sub continuousOn_const).div_const _).add continuousOn_const |>.add continuousOn_const

/-- The normalized rescaling is again a Hölder profile of the same order and radius. -/
theorem rescaleZero_profile {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : IsHolderProfile 0 α L φ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a + h ≤ 1) :
    1 ≤ (∫ t in (0 : ℝ)..1, rescaleZero φ a h α L t) ∧
      (∫ t in (0 : ℝ)..1, rescaleZero φ a h α L t) ≤ 2*L + 1 ∧
      IsHolderProfile 0 α L
        (fun t => rescaleZero φ a h α L t / ∫ t in (0 : ℝ)..1, rescaleZero φ a h α L t) := by
  set u := rescaleZero φ a h α L
  set s := ∫ t in (0 : ℝ)..1, u t
  have hcu := continuousOn_rescaleZero hφ ha hh hah
  have hui : IntervalIntegrable u MeasureTheory.volume 0 1 :=
    hcu.intervalIntegrable_of_Icc zero_le_one
  have hs1 : 1 ≤ s := by
    have h := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hui
      (fun t ht => (rescaleZero_bounds hα hL hφ ha hh hah ht).1)
    simpa using h
  have hs2 : s ≤ 2*L + 1 := by
    have h := intervalIntegral.integral_mono_on zero_le_one hui intervalIntegrable_const
      (fun t ht => (rescaleZero_bounds hα hL hφ ha hh hah ht).2)
    simpa using h
  have hsp : 0 < s := by linarith
  refine ⟨hs1, hs2, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_zero.mpr (hcu.div_const _)
  · intro t ht t' ht'
    simp only [iteratedDerivWithin_zero]
    rw [← sub_div, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
    have h1 := rescaleZero_holder hφ ha hh hah ht ht'
    have hL : 0 ≤ L * |t - t'|^α := (abs_nonneg _).trans h1
    nlinarith
  · intro t ht
    exact div_nonneg (by linarith [(rescaleZero_bounds hα hL hφ ha hh hah ht).1]) hsp.le
  · rw [intervalIntegral.integral_div]
    exact div_self hsp.ne'

/-- The point of the one-dimensional cube nearest to `t`. -/
noncomputable def clampPoint (t : ℝ) : UnitCube 1 :=
  linePoint (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

theorem continuous_clampPoint : Continuous clampPoint := by
  unfold clampPoint linePoint
  exact Continuous.subtype_mk (lineEquiv.symm.continuous.comp
    (continuous_subtype_val.comp continuous_projIcc)) _

theorem clampPoint_coord {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clampPoint t).1 0 = t := by
  unfold clampPoint
  rw [linePoint_coord, Set.projIcc_of_mem _ ht]

/-- **Cell-wise entropy, order zero.** -/
theorem cellEntropy_order_zero {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    ∃ A > 0, ∀ a h δ : ℝ, 0 ≤ a → 0 < h → a + h ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ T : ℕ, 0 < T ∧ ∃ g : Fin T → UnitCube 1 → ℝ, (∀ i, Measurable (g i)) ∧
        Real.log T ≤ A * (h * δ^(-(1/α))) + A * Real.log (1/δ) + A ∧
        ∀ f ∈ holderDensities 1 0 α L, ∃ i, ∀ x : UnitCube 1, x.1 0 ∈ Icc a (a+h) →
          |f x - g i x| ≤ δ := by
  obtain ⟨K₀, hK₀, hCover⟩ := holderDensities_uniformEntropy (d := 1) (l := 0) one_pos hα hL
  obtain ⟨B₀, hB₀⟩ := holderDensity_bounded_of_uniformEntropy hCover
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBf : ∀ f ∈ holderDensities 1 0 α L, ∀ x, f x ≤ B := fun f hf x =>
    (hB₀ f hf x).trans (le_max_left _ _)
  have hexp : ((1 : ℕ) : ℝ) / ((0 : ℕ) + α) = 1/α := by simp
  rw [hexp] at hCover
  set c := 3 * (2*L+2) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set A := max (K₀ * c^(1/α)) (max 2 (Real.log (4*B) + Real.log (c*B) + K₀ * 2^(1/α))) with hAdef
  have hA1 : K₀ * c^(1/α) ≤ A := le_max_left _ _
  have hA2 : 2 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : Real.log (4*B) + Real.log (c*B) + K₀ * 2^(1/α) ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, by linarith, fun a h δ ha hh hah hδ hδ1 => ?_⟩
  have hhα : 0 < h^α := Real.rpow_pos_of_pos hh α
  have hhα1 : h^α ≤ 1 := Real.rpow_le_one hh.le (by linarith) hα.le
  -- grids
  obtain ⟨m₁, hm₁, hm₁c, hm₁v, hm₁g⟩ := grid_cover (A := B) (η := δ/3) (by linarith) (by positivity)
  obtain ⟨m₂, hm₂, hm₂c, hm₂v, hm₂g⟩ := grid_cover (A := 2*L+1) (η := δ/(3*B))
    (by linarith) (by positivity)
  -- global cover
  set ε := min (1/2) (δ / (c * h^α)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨T₃, hT₃, G, hG, hlogG, hnetG⟩ := hCover ε hε (min_le_left _ _)
  have hGc (i : Fin T₃) : Continuous (G i) := continuous_holderDensity (hG i)
  -- centres
  let e : Fin (m₁ * (m₂ * T₃)) ≃ Fin m₁ × (Fin m₂ × Fin T₃) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let center : Fin m₁ × (Fin m₂ × Fin T₃) → UnitCube 1 → ℝ := fun j x =>
    ((j.1 : ℕ) : ℝ) * (δ/3) + h^α * (((j.2.1 : ℕ) : ℝ) * (δ/(3*B)) *
      G j.2.2 (clampPoint ((x.1 0 - a)/h)) - L - 1)
  refine ⟨m₁ * (m₂ * T₃), by positivity, fun i => center (e i), fun i => ?_, ?_, ?_⟩
  · have hc0 : Continuous fun x : UnitCube 1 => x.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    have hcont : Continuous fun x : UnitCube 1 => (x.1 0 - a)/h :=
      (hc0.sub continuous_const).div_const h
    exact (continuous_const.add (continuous_const.mul (((continuous_const.mul
      ((hGc _).comp (continuous_clampPoint.comp hcont))).sub continuous_const).sub
        continuous_const))).measurable
  · -- cardinality
    have hlog : Real.log ((m₁ * (m₂ * T₃) : ℕ) : ℝ) =
        Real.log m₁ + Real.log m₂ + Real.log T₃ := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hlog]
    have hl1 : Real.log m₁ ≤ Real.log (4*B) + Real.log (1/δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast hm₁) (hm₁c.trans ?_)
      have : 1 ≤ B/δ := by rw [le_div_iff₀ hδ]; linarith
      rw [show B/(δ/3) = 3*(B/δ) by field_simp, show 4*B*(1/δ) = 4*(B/δ) by ring]
      linarith
    have hl2 : Real.log m₂ ≤ Real.log (c*B) + Real.log (1/δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast hm₂) (hm₂c.trans ?_)
      have : 1 ≤ B/δ := by rw [le_div_iff₀ hδ]; linarith
      have hcB : c * B * (1/δ) = (6*L+6) * (B/δ) := by rw [hcdef]; ring
      rw [hcB, show (2*L+1)/(δ/(3*B)) = (6*L+3)*(B/δ) by field_simp; ring]
      nlinarith
    have hεpow : ε^(-(1/α)) ≤ 2^(1/α) + c^(1/α) * (h * δ^(-(1/α))) := by
      have hp : 0 < 1/α := by positivity
      rcases min_choice (1/2 : ℝ) (δ / (c * h^α)) with hmin | hmin
      · rw [← hεdef] at hmin
        rw [hmin, Real.rpow_neg (by norm_num), one_div 2, Real.inv_rpow (by norm_num), inv_inv]
        have : 0 ≤ c^(1/α) * (h * δ^(-(1/α))) := by positivity
        linarith
      · rw [← hεdef] at hmin
        rw [hmin]
        have hval : (δ / (c * h^α))^(-(1/α)) = c^(1/α) * (h * δ^(-(1/α))) := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow hδ.le (by positivity),
            Real.mul_rpow hc.le hhα.le, ← Real.rpow_mul hh.le, mul_one_div_cancel hα.ne',
            Real.rpow_one, Real.rpow_neg hδ.le]
          field_simp
        rw [hval]
        have : 0 ≤ (2:ℝ)^(1/α) := by positivity
        linarith
    have hl3 : Real.log T₃ ≤ K₀ * 2^(1/α) + K₀ * c^(1/α) * (h * δ^(-(1/α))) := by
      refine hlogG.trans ?_
      have := mul_le_mul_of_nonneg_left hεpow hK₀.le
      linarith
    have hlogδ : 0 ≤ Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hX : 0 ≤ h * δ^(-(1/α)) := by positivity
    have hA1' := mul_le_mul_of_nonneg_right hA1 hX
    nlinarith
  · -- covering
    intro f hf
    obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
    obtain ⟨hs1, hs2, hψ⟩ := rescaleZero_profile hα hL.le hφ ha hh hah
    set s := ∫ t in (0 : ℝ)..1, rescaleZero φ a h α L t with hsdef
    set Ψ := fun x : UnitCube 1 => rescaleZero φ a h α L (x.1 0) / s with hΨdef
    have hΨ : Ψ ∈ holderDensities 1 0 α L := mem_of_isHolderProfile hψ
    obtain ⟨j₃, hj₃⟩ := hnetG Ψ hΨ
    have hva : 0 ≤ φ a ∧ φ a ≤ B := by
      have hmem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have := hBf f hf (linePoint hmem)
      rw [hval, linePoint_coord] at this
      exact ⟨hφ.nonneg a hmem, this⟩
    obtain ⟨j₁, hj₁⟩ := hm₁g (φ a) hva.1 hva.2
    obtain ⟨j₂, hj₂⟩ := hm₂g s (by linarith) hs2
    refine ⟨e.symm (j₁, (j₂, j₃)), fun x hx => ?_⟩
    simp only [Equiv.apply_symm_apply]
    set t := (x.1 0 - a)/h with htdef
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rw [htdef]
      constructor
      · exact div_nonneg (by linarith [hx.1]) hh.le
      · rw [div_le_one hh]; linarith [hx.2]
    have hxt : x.1 0 = a + h * t := by rw [htdef]; field_simp; ring
    have hcoord := clampPoint_coord ht
    have hΨt : Ψ (clampPoint t) = rescaleZero φ a h α L t / s := by
      simp only [hΨdef, hcoord]
    have hfx : f x = φ a + h^α * (s * Ψ (clampPoint t) - L - 1) := by
      rw [hΨt, hval, hxt, mul_div_cancel₀ _ (by linarith : s ≠ 0)]
      unfold rescaleZero
      field_simp
      ring
    have hΨb : Ψ (clampPoint t) ≤ B := hBf Ψ hΨ _
    have hΨn : 0 ≤ Ψ (clampPoint t) := hΨ.1.nonneg _
    have hG3 := hj₃ (clampPoint t)
    set c₁ := ((j₁ : ℕ) : ℝ) * (δ/3)
    set c₂ := ((j₂ : ℕ) : ℝ) * (δ/(3*B))
    have hc₂ : 0 ≤ c₂ := by positivity
    have hc₂' : c₂ ≤ 2*L+2 := by
      have h1 := hm₂v j₂
      linarith
    have hεc : h^α * ((2*L+2) * ε) ≤ δ/3 := by
      have hεle : ε ≤ δ / (c * h^α) := min_le_right _ _
      have : h^α * ((2*L+2) * (δ / (c * h^α))) = δ/3 := by rw [hcdef]; field_simp
      rw [← this]
      gcongr
    change |f x - (c₁ + h^α * (c₂ * G j₃ (clampPoint ((x.1 0 - a)/h)) - L - 1))| ≤ δ
    rw [← htdef, hfx]
    have hsplit : φ a + h^α * (s * Ψ (clampPoint t) - L - 1) -
        (c₁ + h^α * (c₂ * G j₃ (clampPoint t) - L - 1)) =
        (φ a - c₁) + h^α * ((s - c₂) * Ψ (clampPoint t) +
          c₂ * (Ψ (clampPoint t) - G j₃ (clampPoint t))) := by ring
    rw [hsplit]
    have e1 : |(s - c₂) * Ψ (clampPoint t)| ≤ δ/(3*B) * B := by
      rw [abs_mul, abs_of_nonneg hΨn]
      exact mul_le_mul hj₂ hΨb hΨn (by positivity)
    have e2 : |c₂ * (Ψ (clampPoint t) - G j₃ (clampPoint t))| ≤ (2*L+2) * ε := by
      rw [abs_mul, abs_of_nonneg hc₂]
      exact mul_le_mul hc₂' hG3 (abs_nonneg _) (by linarith)
    have e3 : δ/(3*B) * B = δ/3 := by field_simp
    calc |(φ a - c₁) + h^α * ((s - c₂) * Ψ (clampPoint t) +
          c₂ * (Ψ (clampPoint t) - G j₃ (clampPoint t)))|
        ≤ |φ a - c₁| + h^α * (|(s - c₂) * Ψ (clampPoint t)| +
          |c₂ * (Ψ (clampPoint t) - G j₃ (clampPoint t))|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_pos hhα]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hhα.le
      _ ≤ δ/3 + h^α * (δ/3 + (2*L+2) * ε) :=
          add_le_add hj₁ (mul_le_mul_of_nonneg_left (add_le_add (e3 ▸ e1) e2) hhα.le)
      _ ≤ δ/3 + (δ/3 + δ/3) := by
          have : h^α * (δ/3) ≤ δ/3 := by
            have := mul_le_mul_of_nonneg_right hhα1 (by positivity : (0:ℝ) ≤ δ/3)
            linarith
          have hsplit2 : h^α * (δ/3 + (2*L+2) * ε) = h^α * (δ/3) + h^α * ((2*L+2) * ε) := by ring
          rw [hsplit2]
          linarith
      _ = δ := by ring

run_cmd do
  for result in #[``grid_cover, ``rescaleZero_profile, ``cellEntropy_order_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
