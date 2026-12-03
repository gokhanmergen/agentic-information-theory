import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CurvatureComparison

/-! Derivative bounds for the CF kernel at crossover probabilities below the SDPI threshold. -/

open InfoTheory InfoTheory.Known
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

set_option maxHeartbeats 1500000

private lemma cf_curvature_arith {p π t k w μ vμ vπ α δ u q vt vx vy N : ℝ}
    (hp0 : 0 < p) (hπ0 : 0 < π) (hπ1 : π < 1) (ht0 : 0 < t)
    (hk_pos : 0 < k) (hw_pos : 0 < w) (hμ0 : 0 < μ) (h1μ_pos : 0 < 1 - μ)
    (hvμ_pos : 0 < vμ) (hα_pos : 0 < α) (hδ_nonneg : 0 ≤ δ) (hq_pos : 0 < q)
    (hvt_pos : 0 < vt) (hvx_pos : 0 < vx) (hvy_pos : 0 < vy)
    (hw_eq : w = p * (1 - p)) (hvμ_eq : vμ = μ * (1 - μ))
    (hvπ_eq : π * (1 - π) = vπ) (hα_eq : α = π * (1 - π) / (μ * (1 - μ)))
    (hu_eq : u = μ - t) (hvx_eq : vx = w * α * q + k ^ 2 * α ^ 2 * vt)
    (hvy_eq : vy = w + k ^ 2 * vx)
    (hleft : t ≤ μ → k * α * t * (1 - π) ≤ vx ∧ p * (1 - μ) ≤ vy)
    (hnum : N = α * w ^ 2 *
      ((2 * k ^ 3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2 -
        (4 * δ ^ 2 / vμ) * vt - ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2)) :
    let s := k ^ 2 / (1 + k ^ 2)
    let A := 2 * s * k ^ 2 * (1 - p) * δ * π / ((1 - μ)^3 * μ^2)
    let B := s * δ^2 / (4 * vπ^2)
    (μ ≤ t → s * (N / (vt * vx * vy)) ≤ 0) ∧
      (t ≤ μ → s * (N / (vt * vx * vy)) ≤ A * ((μ - t) / t)) ∧
      (t ≤ μ → s * (N / (vt * vx * vy)) ≤ B * (1 / vt)) := by
  dsimp only
  set s := k ^ 2 / (1 + k ^ 2)
  set A := 2 * s * k ^ 2 * (1 - p) * δ * π / ((1 - μ)^3 * μ^2)
  set B := s * δ^2 / (4 * vπ^2)
  have hs0 : 0 ≤ s := by positivity
  have hvprod : 0 < vt * vx * vy := by positivity
  have hdropped : N ≤ (2 * k^3 * α^2 * w * δ * u / vμ) * vt - 4 * α^2 * w^2 * u^2 := by
    rw [hnum]
    calc
      _ ≤ α * w ^ 2 * ((2 * k^3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : 0 ≤ (4 * δ ^ 2 / vμ) * vt := by positivity
        have h2 : 0 ≤ ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2 := by positivity
        linarith
      _ = _ := by field_simp [hw_pos.ne', hvμ_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · intro hμt
    have hu : u ≤ 0 := by rw [hu_eq]; exact sub_nonpos.mpr hμt
    have h1 : (2 * k^3 * α^2 * w * δ * u / vμ) * vt ≤ 0 := by
      have hh : 0 ≤ 2 * k^3 * α^2 * w * δ := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hh hu) hvμ_pos.le)
        hvt_pos.le
    have h2 : 0 ≤ 4 * α ^ 2 * w ^ 2 * u ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hs0
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hdropped, h1, h2]) hvprod.le)
  · intro htμ
    have hu : 0 ≤ u := by rw [hu_eq]; exact sub_nonneg.mpr htμ
    have hvxl := (hleft htμ).1
    have hvyl := (hleft htμ).2
    have hden : 0 < k * α * t * (1 - π) * (p * (1 - μ)) := by
      have : 0 < 1 - π := sub_pos.mpr hπ1
      positivity
    have hNu : N / vt ≤ 2 * k^3 * α^2 * w * δ * u / vμ := by
      apply (div_le_iff₀ hvt_pos).mpr
      linarith only [hdropped, show 0 ≤ 4 * α^2 * w^2 * u^2 by positivity]
    have h1 : N / (vt * vx * vy) = (N / vt) / (vx * vy) := by
      rw [div_div, mul_assoc]
    rw [h1]
    calc
      _ ≤ s * ((2 * k^3 * α^2 * w * δ * u / vμ) / (vx * vy)) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNu (by positivity)) hs0
      _ ≤ s * ((2 * k^3 * α^2 * w * δ * u / vμ) /
          (k * α * t * (1 - π) * (p * (1 - μ)))) := by
        apply mul_le_mul_of_nonneg_left _ hs0
        exact div_le_div_of_nonneg_left (by positivity) hden
          (mul_le_mul hvxl hvyl (by positivity) hvx_pos.le)
      _ = A * ((μ - t) / t) := by
        rw [← hu_eq]
        have hπ' : 1 - π ≠ 0 := (sub_pos.mpr hπ1).ne'
        dsimp only [A]
        rw [hα_eq, hw_eq, hvμ_eq]
        field_simp [hμ0.ne', h1μ_pos.ne', hp0.ne', hπ0.ne', hπ', hk_pos.ne', ht0.ne']
  · intro _
    have hN : N ≤ (k^6 * α^2 * δ^2 / (4 * vμ^2)) * vt^2 := by
      have hsquare : 0 ≤ α^2 * (4 * w * vμ * u - k^3 * δ * vt)^2 := by positivity
      have hbound : (2 * k^3 * α^2 * w * δ * u / vμ) * vt - 4 * α^2 * w^2 * u^2 ≤
          (k^6 * α^2 * δ^2 / (4 * vμ^2)) * vt^2 := by
        field_simp [hvμ_pos.ne']
        nlinarith only [hsquare]
      exact hdropped.trans hbound
    have hxl : k ^ 2 * α ^ 2 * vt ≤ vx := by
      linarith only [hvx_eq, show 0 ≤ w * α * q by positivity]
    have hyl : k ^ 4 * α ^ 2 * vt ≤ vy := by
      have h := mul_le_mul_of_nonneg_left hxl (sq_nonneg k)
      nlinarith only [hvy_eq, h, hw_pos]
    have hden : 0 < vt * (k ^ 2 * α ^ 2 * vt) * (k ^ 4 * α ^ 2 * vt) := by positivity
    calc
      _ ≤ s * (((k^6 * α^2 * δ^2 / (4 * vμ^2)) * vt^2) / (vt * vx * vy)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN hvprod.le) hs0
      _ ≤ s * (((k^6 * α^2 * δ^2 / (4 * vμ^2)) * vt^2) /
          (vt * (k ^ 2 * α ^ 2 * vt) * (k ^ 4 * α ^ 2 * vt))) := by
        apply mul_le_mul_of_nonneg_left _ hs0
        exact div_le_div_of_nonneg_left (by positivity) hden
          (mul_le_mul (mul_le_mul_of_nonneg_left hxl hvt_pos.le) hyl (by positivity)
            (mul_nonneg hvt_pos.le hvx_pos.le))
      _ = B * (1 / vt) := by
        have hαv : α * vμ = vπ := by
          rw [hα_eq, ← hvμ_eq, div_mul_cancel₀ _ hvμ_pos.ne', hvπ_eq]
        dsimp only [B]
        rw [← hαv]
        field_simp [hk_pos.ne', hα_pos.ne', hvμ_pos.ne', hvt_pos.ne']


/-- Bounds for the second derivative of the Lagrangian kernel. The two cases below the prior
use comparison functions with second derivative `(μ-t)/t` and `1/(t(1-t))`, respectively. -/
lemma cf_curvature_bounds {p π t : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hπ0 : 0 < π) (hπ_half : π ≤ 1 / 2) (ht0 : 0 < t) (ht1 : t < 1) :
    let k := 1 - 2 * p
    let s := k ^ 2 / (1 + k ^ 2)
    let μ := p + k * π
    let r₀ := π * p / (1 - μ)
    let r₁ := π * (1 - p) / μ
    let x := (1 - t) * r₀ + t * r₁
    let y := p + k * x
    let dd := (r₁ - r₀) ^ 2 / (x * (1 - x)) -
      (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y * (1 - y)) -
      s / (t * (1 - t))
    let δ := 1 / 2 - π
    let A := 2 * s * k ^ 2 * (1 - p) * δ * π / ((1 - μ)^3 * μ^2)
    let B := s * δ^2 / (4 * (π * (1 - π))^2)
    (μ ≤ t → dd ≤ 0) ∧
      (t ≤ μ → dd ≤ A * ((μ - t) / t)) ∧
      (t ≤ μ → dd ≤ B * (1 / (t * (1 - t)))) := by
  dsimp only
  set k : ℝ := 1 - 2 * p
  set w : ℝ := (1 - k ^ 2) / 4
  set δ : ℝ := 1 / 2 - π
  set μ : ℝ := p + k * π
  set vμ : ℝ := (1 / 4 : ℝ) - k ^ 2 * δ ^ 2
  set α : ℝ := ((1 / 4 : ℝ) - δ ^ 2) / vμ
  set u : ℝ := μ - t
  set q : ℝ := 1 - 2 * k * δ * u / vμ
  set r₀ : ℝ := π * p / (1 - μ)
  set r₁ : ℝ := π * (1 - p) / μ
  set x : ℝ := (1 - t) * r₀ + t * r₁
  set y : ℝ := p + k * x
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hk_lt1 : k < 1 := by dsimp [k]; linarith
  have h1k2_pos : 0 < 1 + k ^ 2 := by positivity
  have hw_eq : w = p * (1 - p) := by dsimp [w, k]; ring
  have hw_pos : 0 < w := by rw [hw_eq]; nlinarith
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; linarith
  have hμ_id : μ = 1 / 2 - k * δ := by dsimp [μ, k, δ]; ring
  have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
  have hμ_half : μ ≤ 1 / 2 := by rw [hμ_id]; nlinarith
  have h1μ_pos : 0 < 1 - μ := by linarith
  have hvμ_eq : vμ = μ * (1 - μ) := by dsimp [vμ]; rw [hμ_id]; ring
  have hvμ_pos : 0 < vμ := by rw [hvμ_eq]; positivity
  have hvπ_eq : (1 / 4 : ℝ) - δ ^ 2 = π * (1 - π) := by dsimp [δ]; ring
  have hvπ_pos : 0 < (1 / 4 : ℝ) - δ ^ 2 := by rw [hvπ_eq]; nlinarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hvμ_pos]
    dsimp [vμ]
    nlinarith [sq_nonneg δ]
  have hr_diff : r₁ - r₀ = k * α := by
    dsimp [r₁, r₀, α]
    rw [hvμ_eq, hvπ_eq]
    field_simp [hμ0.ne', h1μ_pos.ne']
    dsimp [μ, k]
    ring
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁_lt1 : r₁ < 1 := by
    dsimp [r₁]
    rw [div_lt_one hμ0]
    dsimp [μ, k]
    nlinarith
  have hr₀_le_r₁ : r₀ ≤ r₁ := by linarith [mul_pos hk_pos hα_pos]
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₀_le_r₁
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt hr₀_le_r₁ hr₁_lt1
  have hx0 : 0 < x := add_pos (mul_pos (by linarith) hr₀_pos) (mul_pos ht0 hr₁_pos)
  have hx1 : x < 1 := by
    have h1 : (1 - t) * r₀ < (1 - t) * 1 := mul_lt_mul_of_pos_left hr₀_lt1 (by linarith)
    have h2 : t * r₁ < t * 1 := mul_lt_mul_of_pos_left hr₁_lt1 ht0
    dsimp only [x]; linarith
  have hy0 : 0 < y := add_pos hp0 (mul_pos hk_pos hx0)
  have hy1 : y < 1 := by
    have h1 : k * x < k * 1 := mul_lt_mul_of_pos_left hx1 hk_pos
    dsimp only [y, k] at h1 ⊢; linarith
  have hvt_pos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hvx_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have hvy_pos : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have hvμq : vμ * q = vμ - 2 * k * δ * u := by
    dsimp [q]; field_simp [hvμ_pos.ne']
  have hvt_eq : t * (1 - t) = vμ * q - u ^ 2 := by
    rw [hvμq, hvμ_eq]
    have ht_sub : t = μ - u := by dsimp [u]; ring
    rw [ht_sub, hμ_id]
    ring
  have hvx_eq : x * (1 - x) = w * α * q + k ^ 2 * α ^ 2 * (vμ * q - u ^ 2) := by
    have hx_lin : x = π - k * α * u := by
      have hxμ : (1 - μ) * r₀ + μ * r₁ = π := by
        dsimp [r₀, r₁]; field_simp [hμ0.ne', h1μ_pos.ne']; ring
      have h1 : x = (1 - μ) * r₀ + μ * r₁ - (r₁ - r₀) * u := by
        dsimp [x, u]; ring
      rw [h1, hxμ, hr_diff]
    have hαvμ : α * vμ = (1 / 4 : ℝ) - δ ^ 2 := div_mul_cancel₀ _ hvμ_pos.ne'
    have hwk : w + k ^ 2 * ((1 / 4 : ℝ) - δ ^ 2) = vμ := by dsimp [w, vμ]; ring
    rw [hx_lin]
    have hπ_sub : π = 1 / 2 - δ := by dsimp [δ]; ring
    rw [hπ_sub]
    calc (1 / 2 - δ - k * α * u) * (1 - (1 / 2 - δ - k * α * u))
      _ = ((1 / 4 : ℝ) - δ ^ 2) - 2 * k * α * δ * u - k ^ 2 * α ^ 2 * u ^ 2 := by ring
      _ = α * (vμ - 2 * k * δ * u) - k ^ 2 * α ^ 2 * u ^ 2 := by rw [← hαvμ]; ring
      _ = α * (vμ * q) - k ^ 2 * α ^ 2 * u ^ 2 := by rw [hvμq]
      _ = α * ((w + k ^ 2 * ((1 / 4 : ℝ) - δ ^ 2)) * q) - k ^ 2 * α ^ 2 * u ^ 2 := by rw [hwk]
      _ = α * ((w + k ^ 2 * (α * vμ)) * q) - k ^ 2 * α ^ 2 * u ^ 2 := by rw [hαvμ]
      _ = w * α * q + k ^ 2 * α ^ 2 * (vμ * q - u ^ 2) := by ring
  have hvy_eq : y * (1 - y) = w + k ^ 2 * (x * (1 - x)) := by
    dsimp [y]
    rw [hw_eq]
    dsimp [k]
    ring
  have hq_pos : 0 < q := by
    have hvμq_pos : 0 < vμ * q := by linarith [hvt_eq, hvt_pos, sq_nonneg u]
    exact pos_of_mul_pos_right hvμq_pos hvμ_pos.le
  set vt := t * (1 - t)
  set vx := x * (1 - x)
  set vy := y * (1 - y)
  set vπ := π * (1 - π)
  set s := k ^ 2 / (1 + k ^ 2)
  set N := α ^ 2 * (1 + k ^ 2) * vt * vy - k ^ 2 * α ^ 2 * vt * vx - vx * vy
  have hnum : N = α * w ^ 2 *
        ((2 * k ^ 3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2 -
          (4 * δ ^ 2 / vμ) * vt - ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2) := by
    have hvx' : vx = w * α * q + k ^ 2 * α ^ 2 * vt := by rw [hvt_eq]; exact hvx_eq
    exact cfGnat_poly_identity rfl rfl rfl rfl hvt_eq hvx' hvy_eq hvμ_pos.ne' hw_pos.ne'
  rw [hr_diff]
  have hdd :
      (k * α) ^ 2 / vx - (1 - s) * (k * (k * α)) ^ 2 / vy - s / vt =
        s * (N / (vt * vx * vy)) := by
    dsimp only [s, N]
    field_simp [h1k2_pos.ne', hvt_pos.ne', hvx_pos.ne', hvy_pos.ne']
    ring
  rw [hdd]
  have hvx' : vx = w * α * q + k ^ 2 * α ^ 2 * vt := by rw [hvt_eq]; exact hvx_eq
  have hα' : α = π * (1 - π) / (μ * (1 - μ)) := by
    dsimp only [α]; rw [hvμ_eq, hvπ_eq]
  have hleft (htμ : t ≤ μ) : k * α * t * (1 - π) ≤ vx ∧ p * (1 - μ) ≤ vy := by
    have hu : 0 ≤ u := sub_nonneg.mpr htμ
    have hxμ : (1 - μ) * r₀ + μ * r₁ = π := by
      dsimp [r₀, r₁]; field_simp [hμ0.ne', h1μ_pos.ne']; ring
    have hx_lin : x = π - k * α * u := calc
      x = (1 - μ) * r₀ + μ * r₁ - (r₁ - r₀) * u := by dsimp [x, u]; ring
      _ = _ := by rw [hxμ, hr_diff]
    have hx_le : x ≤ π := by
      rw [hx_lin]
      exact sub_le_self _ (mul_nonneg (mul_pos hk_pos hα_pos).le hu)
    have hx_lb : k * α * t ≤ x := by
      have hx' : x = r₀ + (r₁ - r₀) * t := by dsimp [x]; ring
      rw [hx', hr_diff]
      linarith only [hr₀_pos]
    have hyl : p ≤ y := le_add_of_nonneg_right (mul_pos hk_pos hx0).le
    have hyu : y ≤ μ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_le hk_pos.le)
    exact ⟨mul_le_mul hx_lb (by linarith only [hx_le]) (by linarith only [hπ_half]) hx0.le,
      mul_le_mul hyl (by linarith only [hyu]) h1μ_pos.le hy0.le⟩
  exact cf_curvature_arith hp0 hπ0 (by linarith only [hπ_half]) ht0
    hk_pos hw_pos hμ0 h1μ_pos hvμ_pos hα_pos hδ_nonneg hq_pos
    hvt_pos hvx_pos hvy_pos hw_eq hvμ_eq rfl hα' rfl hvx' hvy_eq hleft hnum

end InfoTheory.PaperProofs.PrimitiveBscRelay
