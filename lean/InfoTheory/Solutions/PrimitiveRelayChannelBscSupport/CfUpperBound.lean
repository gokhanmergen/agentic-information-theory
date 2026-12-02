import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Known
import InfoTheory.Bridge
import InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear Tangent Upper Bound on Time-Shared Single-Letter Compress-and-Forward

For any symmetric primitive BSC relay channel with crossover probability `p ∈ (0, 1/2)` satisfying
`k^3 + k^2 ≤ 1` (where `k = 1 - 2 p`, so `p ≥ (1 - k₀)/2 ≈ 0.12256`), we prove that
single-letter and time-shared compress-and-forward satisfy

  `primitiveBscCFRate p p R₀ ≤ 1 - binaryEntropy p + s_p * R₀`
  `primitiveBscCFRateConcave p p R₀ ≤ 1 - binaryEntropy p + s_p * R₀`

for all `R₀ ≥ 0`, where `s_p = k^2 / (1 + k^2)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  congr
  funext a
  exact h a

/-! ### 1. Smooth binary KL divergence in nats (using `0 * log 0 = 0`) -/

/-- Binary KL divergence in nats: `a ln(a/b) + (1-a) ln((1-a)/(1-b))` written in expanded form
    so it is continuous on all of `ℝ` via `Real.continuous_mul_log`. -/
noncomputable def klNat (a b : ℝ) : ℝ :=
  a * Real.log a + (1 - a) * Real.log (1 - a) - a * Real.log b - (1 - a) * Real.log (1 - b)

lemma klNat_self (b : ℝ) : klNat b b = 0 := by
  unfold klNat; ring

lemma klNat_symm (a b : ℝ) : klNat (1 - a) (1 - b) = klNat a b := by
  unfold klNat
  have h1 : 1 - (1 - a) = a := by ring
  have h2 : 1 - (1 - b) = b := by ring
  rw [h1, h2]
  ring

lemma continuous_klNat_left (b : ℝ) : Continuous (fun a => klNat a b) := by
  unfold klNat
  have h1 : Continuous (fun a : ℝ => a * Real.log a) := Real.continuous_mul_log
  have h2 : Continuous (fun a : ℝ => (1 - a) * Real.log (1 - a)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun a : ℝ => a * Real.log b) := continuous_id.mul continuous_const
  have h4 : Continuous (fun a : ℝ => (1 - a) * Real.log (1 - b)) :=
    (continuous_const.sub continuous_id).mul continuous_const
  exact ((h1.add h2).sub h3).sub h4

lemma hasDerivAt_klNat_left {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun t => klNat t b)
      (Real.log a - Real.log (1 - a) - Real.log b + Real.log (1 - b)) a := by
  unfold klNat
  have h1a : 1 - a ≠ 0 := by linarith
  have hid : HasDerivAt (fun t : ℝ => t) 1 a := hasDerivAt_id' a
  have h1sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
    simpa using (hasDerivAt_id' a).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log a + 1) a := by
    have h := hid.mul (hid.log ha0.ne')
    convert h using 1
    field_simp [ha0.ne']
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - a) - 1) a := by
    have h := h1sub.mul (h1sub.log h1a)
    convert h using 1
    field_simp [h1a]
    ring
  have hd3 : HasDerivAt (fun t : ℝ => t * Real.log b) (Real.log b) a := by
    simpa using hid.mul_const (Real.log b)
  have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - b)) (-Real.log (1 - b)) a := by
    simpa using h1sub.mul_const (Real.log (1 - b))
  have hcomb := ((hd1.add hd2).sub hd3).sub hd4
  convert hcomb using 1
  ring

lemma hasDerivAt_klNat_deriv_left {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun t => Real.log t - Real.log (1 - t) - Real.log b + Real.log (1 - b))
      (1 / (a * (1 - a))) a := by
  have h1a : 1 - a ≠ 0 := by linarith
  have hid : HasDerivAt (fun t : ℝ => t) 1 a := hasDerivAt_id' a
  have h1sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
    simpa using (hasDerivAt_id' a).const_sub (1 : ℝ)
  have hd := (((hid.log ha0.ne').sub (h1sub.log h1a)).sub (hasDerivAt_const a (Real.log b))).add
    (hasDerivAt_const a (Real.log (1 - b)))
  convert hd using 1
  field_simp [ha0.ne', h1a]
  ring

/-! ### 2. Pure polynomial factorization for `cfGnat''` -/

/-- Pure polynomial version of the numerator identity (zero divisions, closed by `ring`). -/
private lemma cfGnat_poly_cleared (k δ u : ℝ) :
    let w := (1 - k ^ 2) / 4
    let d := (1 / 4 : ℝ) - k ^ 2 * δ ^ 2
    let v := (1 / 4 : ℝ) - δ ^ 2
    let dq := d - 2 * k * δ * u
    let vt := dq - u ^ 2
    let d2vx := w * v * dq + k ^ 2 * v ^ 2 * vt
    let d2vy := d ^ 2 * w + k ^ 2 * d2vx
    v ^ 2 * (1 + k ^ 2) * vt * d2vy - k ^ 2 * v ^ 2 * vt * d2vx - d2vx * d2vy =
      v * w *
        (2 * k ^ 3 * v * δ * u * d * vt - 4 * w * v * d ^ 2 * u ^ 2 -
          4 * w * δ ^ 2 * d ^ 2 * vt - w * (4 * δ ^ 2 * d ^ 2 + v * k ^ 2 * dq) * u ^ 2) := by
  dsimp only
  ring

/-- Exact rational identity for the numerator `N(μ - u)` of the second derivative of `cfGnat`. -/
private lemma cfGnat_poly_identity {k δ u w vμ α q vt vx vy : ℝ}
    (hw : w = (1 - k ^ 2) / 4) (hvμ : vμ = (1 / 4 : ℝ) - k ^ 2 * δ ^ 2)
    (hα : α = ((1 / 4 : ℝ) - δ ^ 2) / vμ) (hq : q = 1 - 2 * k * δ * u / vμ)
    (hvt : vt = vμ * q - u ^ 2) (hvx : vx = w * α * q + k ^ 2 * α ^ 2 * vt)
    (hvy : vy = w + k ^ 2 * vx)
    (hden : vμ ≠ 0) (hw_ne : w ≠ 0) :
    α ^ 2 * (1 + k ^ 2) * vt * vy - k ^ 2 * α ^ 2 * vt * vx - vx * vy =
      α * w ^ 2 *
        ((2 * k ^ 3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2 -
          (4 * δ ^ 2 / vμ) * vt - ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2) := by
  subst hvy hvx hvt hq hα hvμ hw
  set w : ℝ := (1 - k ^ 2) / 4
  set d : ℝ := (1 / 4 : ℝ) - k ^ 2 * δ ^ 2
  set v : ℝ := (1 / 4 : ℝ) - δ ^ 2
  set dq : ℝ := d - 2 * k * δ * u
  set vt : ℝ := dq - u ^ 2
  set d2vx : ℝ := w * v * dq + k ^ 2 * v ^ 2 * vt
  set d2vy : ℝ := d ^ 2 * w + k ^ 2 * d2vx
  have h1 : d * (1 - 2 * k * δ * u / d) - u ^ 2 = vt := by
    dsimp [vt, dq]; field_simp [hden]
  have h2 : w * (v / d) * (1 - 2 * k * δ * u / d) + k ^ 2 * (v / d) ^ 2 * vt = d2vx / d ^ 2 := by
    dsimp [d2vx, dq]; field_simp [hden]
  have h3 : w + k ^ 2 * (d2vx / d ^ 2) = d2vy / d ^ 2 := by
    dsimp [d2vy]; field_simp [hden]
  have h4 :
      (v / d) ^ 2 * (1 + k ^ 2) * vt * (d2vy / d ^ 2) -
        k ^ 2 * (v / d) ^ 2 * vt * (d2vx / d ^ 2) - (d2vx / d ^ 2) * (d2vy / d ^ 2) =
      (v ^ 2 * (1 + k ^ 2) * vt * d2vy - k ^ 2 * v ^ 2 * vt * d2vx - d2vx * d2vy) / d ^ 4 := by
    field_simp [hden]
  have h5 :
      (v / d) * w ^ 2 *
        ((2 * k ^ 3 * (v / d) * δ * u) / (w * d) * vt - 4 * (v / d) * u ^ 2 -
          (4 * δ ^ 2 / d) * vt -
          ((4 * δ ^ 2 + (v / d) * k ^ 2 * (1 - 2 * k * δ * u / d)) / d) * u ^ 2) =
      (v * w *
        (2 * k ^ 3 * v * δ * u * d * vt - 4 * w * v * d ^ 2 * u ^ 2 -
          4 * w * δ ^ 2 * d ^ 2 * vt - w * (4 * δ ^ 2 * d ^ 2 + v * k ^ 2 * dq) * u ^ 2)) /
        d ^ 4 := by
    have hq_rew : 1 - 2 * k * δ * u / d = dq / d := by
      dsimp [dq]; field_simp [hden]
    rw [hq_rew]
    field_simp [hden, hw_ne]
  rw [h1, h2, h3, h4, h5, cfGnat_poly_cleared k δ u]

/-! ### 3. Pointwise inequality `cfGnat p π θ ≤ 0` for `k^3 + k^2 ≤ 1` -/

/-- Auxiliary CF Lagrangian kernel in nats:
    `cfGnat p π θ = klNat (x(θ)) π - (1 - s_p) klNat (y(θ)) μ - s_p klNat θ μ`,
    where `x(θ) = (1 - θ) r₀ + θ r₁` and `y(θ) = p + (1 - 2p) x(θ)`. -/
noncomputable def cfGnat (p π θ : ℝ) : ℝ :=
  let k := 1 - 2 * p
  let s := k ^ 2 / (1 + k ^ 2)
  let μ := p + k * π
  let r₀ := π * p / (1 - μ)
  let r₁ := π * (1 - p) / μ
  let x := (1 - θ) * r₀ + θ * r₁
  let y := p + k * x
  klNat x π - (1 - s) * klNat y μ - s * klNat θ μ

lemma cfGnat_symm (p π θ : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hπ0 : 0 < π) (hπ1 : π < 1) :
    cfGnat p (1 - π) (1 - θ) = cfGnat p π θ := by
  unfold cfGnat
  dsimp only
  set k := 1 - 2 * p
  set μ := p + k * π
  have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
  have hμ1 : μ < 1 := by dsimp [μ, k]; nlinarith
  have hμ' : p + k * (1 - π) = 1 - μ := by dsimp [μ, k]; ring
  have h1μ_ne : 1 - μ ≠ 0 := by linarith
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  have hx' :
      (1 - (1 - θ)) * ((1 - π) * p / (1 - (p + k * (1 - π)))) +
        (1 - θ) * ((1 - π) * (1 - p) / (p + k * (1 - π))) =
      1 - ((1 - θ) * (π * p / (1 - μ)) + θ * (π * (1 - p) / μ)) := by
    rw [hμ']
    have h11 : 1 - (1 - μ) = μ := by ring
    rw [h11]
    field_simp [hμ_ne, h1μ_ne]
    dsimp [μ, k]
    ring
  have hy' :
      p + k * ((1 - (1 - θ)) * ((1 - π) * p / (1 - (p + k * (1 - π)))) +
        (1 - θ) * ((1 - π) * (1 - p) / (p + k * (1 - π)))) =
      1 - (p + k * ((1 - θ) * (π * p / (1 - μ)) + θ * (π * (1 - p) / μ))) := by
    rw [hx']
    dsimp [k]
    ring
  rw [hy', hx', hμ', klNat_symm, klNat_symm, klNat_symm]

/-- Nonpositivity of the factored bracket in `cfGnat''` via `(α u - δ)^2 ≥ 0`. -/
private lemma cfGnat_bracket_nonpos {k w δ vμ α u q vt : ℝ}
    (hk_pos : 0 < k) (hw_pos : 0 < w) (hw_k3 : k ^ 3 ≤ 4 * w)
    (hδ_nonneg : 0 ≤ δ) (hvμ_pos : 0 < vμ) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hq_pos : 0 < q) (hvt_pos : 0 < vt) (hvt_le : 0 < u → vt ≤ vμ) :
    (2 * k ^ 3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2 -
      (4 * δ ^ 2 / vμ) * vt - ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2 ≤ 0 := by
  have hterm4 : 0 ≤ ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2 := by positivity
  by_cases hu : u ≤ 0
  · have hterm1 : (2 * k ^ 3 * α * δ * u) / (w * vμ) * vt ≤ 0 := by
      have h1 : 2 * k ^ 3 * α * δ * u ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h1 (by positivity))
        hvt_pos.le
    have hterm2 : 0 ≤ 4 * α * u ^ 2 := by positivity
    have hterm3 : 0 ≤ (4 * δ ^ 2 / vμ) * vt := by positivity
    linarith
  · push Not at hu
    have hvt_le_vμ : vt ≤ vμ := hvt_le hu
    have hk3_w : 2 * k ^ 3 / w ≤ 8 := by
      rw [div_le_iff₀ hw_pos]; linarith
    have hterm1_le : (2 * k ^ 3 * α * δ * u) / (w * vμ) * vt ≤ 8 * α * δ * u * vt / vμ := by
      have hrew : (2 * k ^ 3 * α * δ * u) / (w * vμ) * vt =
          (2 * k ^ 3 / w) * (α * δ * u * vt / vμ) := by
        field_simp [hw_pos.ne', hvμ_pos.ne']
      have hrew2 : 8 * α * δ * u * vt / vμ = 8 * (α * δ * u * vt / vμ) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right hk3_w (by positivity)
    have hamgm : 8 * α * δ * u * vt / vμ ≤ 4 * α * u ^ 2 + (4 * δ ^ 2 / vμ) * vt := by
      rw [div_le_iff₀ hvμ_pos]
      have hrhs : (4 * α * u ^ 2 + (4 * δ ^ 2 / vμ) * vt) * vμ =
          4 * α * u ^ 2 * vμ + 4 * δ ^ 2 * vt := by
        field_simp [hvμ_pos.ne']
      rw [hrhs]
      have hαv : α ^ 2 * vt ≤ α * vμ := by
        calc α ^ 2 * vt = α * (α * vt) := by ring
          _ ≤ α * (1 * vμ) := mul_le_mul_of_nonneg_left
              (mul_le_mul hα_le1 hvt_le_vμ hvt_pos.le zero_le_one) hα_pos.le
          _ = α * vμ := by ring
      have h1 : 4 * u ^ 2 * (α ^ 2 * vt) ≤ 4 * u ^ 2 * (α * vμ) :=
        mul_le_mul_of_nonneg_left hαv (by positivity)
      have hsq : 0 ≤ 4 * vt * (α * u - δ) ^ 2 := by positivity
      linarith [h1, hsq, show 4 * u ^ 2 * (α ^ 2 * vt) + 4 * δ ^ 2 * vt - 8 * α * δ * u * vt =
        4 * vt * (α * u - δ) ^ 2 by ring,
        show 4 * u ^ 2 * (α * vμ) = 4 * α * u ^ 2 * vμ by ring]
    linarith

/-- Core denominator-combining and nonpositivity step with opaque real parameters (no `let` explosion). -/
private lemma cfGnat_second_deriv_core {k w δ vμ α u q vt vx vy : ℝ}
    (hk_pos : 0 < k) (hw_pos : 0 < w) (hw_k3 : k ^ 3 ≤ 4 * w)
    (hδ_nonneg : 0 ≤ δ) (hvμ_pos : 0 < vμ) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hq_pos : 0 < q) (hvt_pos : 0 < vt) (hvx_pos : 0 < vx) (hvy_pos : 0 < vy)
    (hvt_le : 0 < u → vt ≤ vμ)
    (hnum : α ^ 2 * (1 + k ^ 2) * vt * vy - k ^ 2 * α ^ 2 * vt * vx - vx * vy =
      α * w ^ 2 *
        ((2 * k ^ 3 * α * δ * u) / (w * vμ) * vt - 4 * α * u ^ 2 -
          (4 * δ ^ 2 / vμ) * vt - ((4 * δ ^ 2 + α * k ^ 2 * q) / vμ) * u ^ 2)) :
    (k * α) ^ 2 / vx - (1 - k ^ 2 / (1 + k ^ 2)) * (k * (k * α)) ^ 2 / vy -
      k ^ 2 / (1 + k ^ 2) / vt ≤ 0 := by
  have h1k2_pos : 0 < 1 + k ^ 2 := by positivity
  have hcommon :
      (k * α) ^ 2 / vx - (1 - k ^ 2 / (1 + k ^ 2)) * (k * (k * α)) ^ 2 / vy -
        k ^ 2 / (1 + k ^ 2) / vt =
      (k ^ 2 / ((1 + k ^ 2) * vt * vx * vy)) *
        (α ^ 2 * (1 + k ^ 2) * vt * vy - k ^ 2 * α ^ 2 * vt * vx - vx * vy) := by
    field_simp [h1k2_pos.ne', hvt_pos.ne', hvx_pos.ne', hvy_pos.ne']
    ring
  rw [hcommon, hnum]
  have hpref : 0 ≤ (k ^ 2 / ((1 + k ^ 2) * vt * vx * vy)) * (α * w ^ 2) := by positivity
  rw [← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos hpref
    (cfGnat_bracket_nonpos hk_pos hw_pos hw_k3 hδ_nonneg hvμ_pos hα_pos hα_le1 hq_pos hvt_pos hvt_le)

/-- Core algebraic inequality: the second derivative of `cfGnat` is `≤ 0` on `(0, 1)`
    whenever `k^3 + k^2 ≤ 1` and `0 < π ≤ 1/2`. -/
private lemma cfGnat_second_deriv_nonpos {p π t : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1)
    (hπ0 : 0 < π) (hπ_half : π ≤ 1 / 2) (ht0 : 0 < t) (ht1 : t < 1) :
    let k := 1 - 2 * p
    let s := k ^ 2 / (1 + k ^ 2)
    let μ := p + k * π
    let r₀ := π * p / (1 - μ)
    let r₁ := π * (1 - p) / μ
    let x := (1 - t) * r₀ + t * r₁
    let y := p + k * x
    (r₁ - r₀) ^ 2 / (x * (1 - x)) -
      (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y * (1 - y)) -
      s / (t * (1 - t)) ≤ 0 := by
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
  rw [hr_diff]
  refine cfGnat_second_deriv_core (u := u) hk_pos hw_pos (by dsimp [w]; linarith [hk3]) hδ_nonneg
    hvμ_pos hα_pos hα_le1 hq_pos hvt_pos hvx_pos hvy_pos (fun hu => ?_) ?_
  · rw [hvμ_eq]
    have hdiff : μ * (1 - μ) - t * (1 - t) = (μ - t) * (1 - μ - t) := by ring
    have h2 : 0 < μ - t := hu
    have h1 : 0 < 1 - μ - t := by linarith [hμ_half, h2]
    exact sub_nonneg.mp (hdiff.symm ▸ (mul_pos h2 h1).le)
  · have hvx_eq' : x * (1 - x) = w * α * q + k ^ 2 * α ^ 2 * (t * (1 - t)) := by
      rw [hvt_eq]; exact hvx_eq
    exact cfGnat_poly_identity rfl rfl rfl rfl hvt_eq hvx_eq' hvy_eq hvμ_pos.ne' hw_pos.ne'

/-- For `p ∈ (0, 1/2)` with `(1 - 2p)^3 + (1 - 2p)^2 ≤ 1`, `π ∈ (0, 1/2]`, and `θ ∈ [0, 1]`,
    the pointwise CF kernel satisfies `cfGnat p π θ ≤ 0`. -/
theorem cfGnat_nonpos_of_le_half {p π θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1)
    (hπ0 : 0 < π) (hπ_half : π ≤ 1 / 2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cfGnat p π θ ≤ 0 := by
  set k : ℝ := 1 - 2 * p
  set s : ℝ := k ^ 2 / (1 + k ^ 2)
  set μ : ℝ := p + k * π
  set r₀ : ℝ := π * p / (1 - μ)
  set r₁ : ℝ := π * (1 - p) / μ
  let x : ℝ → ℝ := fun t => (1 - t) * r₀ + t * r₁
  let y : ℝ → ℝ := fun t => p + k * x t
  let g : ℝ → ℝ := fun t => klNat (x t) π - (1 - s) * klNat (y t) μ - s * klNat t μ
  let g' : ℝ → ℝ := fun t =>
    (r₁ - r₀) * (Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) -
    (1 - s) * (k * (r₁ - r₀)) *
      (Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) -
    s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ))
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
  have hμ1 : μ < 1 := by dsimp [μ, k]; nlinarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁_lt1 : r₁ < 1 := by
    dsimp [r₁]
    rw [div_lt_one hμ0]
    dsimp [μ, k]; nlinarith
  have hr₀_le_r₁ : r₀ ≤ r₁ := by
    dsimp [r₀, r₁]
    rw [div_le_div_iff₀ (by linarith) hμ0]
    have hdiff : π * (1 - p) * (1 - μ) - π * p * μ = π * (1 - π) * k := by
      dsimp [μ, k]; ring
    have hpos : 0 < π * (1 - π) * k := mul_pos (mul_pos hπ0 (by linarith)) hk_pos
    linarith
  have hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < x t ∧ x t < 1 := fun t ht => by
    dsimp [x]; constructor <;> nlinarith [ht.1, ht.2]
  have hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < y t ∧ y t < 1 := fun t ht => by
    obtain ⟨hx0, hx1⟩ := hx_mem t ht
    dsimp [y, k]; constructor <;> nlinarith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (r₁ - r₀) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * r₀) (-r₀) t := by
      have h := ((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const r₀
      convert h using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => u * r₁) r₁ t := by
      simpa using (hasDerivAt_id' t).mul_const r₁
    have h := h1.add h2
    convert h using 1; ring
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (k * (r₁ - r₀)) t := fun t =>
    ((hx_deriv t).const_mul k).const_add p
  have hg_cont : Continuous g := by
    have hx_cont : Continuous x :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hy_cont : Continuous y := continuous_const.add (continuous_const.mul hx_cont)
    exact (((continuous_klNat_left π).comp hx_cont).sub
      (continuous_const.mul ((continuous_klNat_left μ).comp hy_cont))).sub
      (continuous_const.mul (continuous_klNat_left μ))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hx0, hx1⟩ := hx_mem t htIcc
    obtain ⟨hy0, hy1⟩ := hy_mem t htIcc
    have hd1 : HasDerivAt (fun u => klNat (x u) π)
        ((Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) * (r₁ - r₀)) t :=
      (hasDerivAt_klNat_left (b := π) hx0 hx1).comp t (hx_deriv t)
    have hd2 : HasDerivAt (fun u => (1 - s) * klNat (y u) μ)
        ((1 - s) * ((Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) *
          (k * (r₁ - r₀)))) t :=
      ((hasDerivAt_klNat_left (b := μ) hy0 hy1).comp t (hy_deriv t)).const_mul (1 - s)
    have hd3 : HasDerivAt (fun u => s * klNat u μ)
        (s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ))) t :=
      (hasDerivAt_klNat_left (b := μ) ht.1 ht.2).const_mul s
    have hcomb := (hd1.sub hd2).sub hd3
    have hder :
        (Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) * (r₁ - r₀) -
        (1 - s) * ((Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) *
          (k * (r₁ - r₀))) -
        s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ)) = g' t := by
      dsimp only [g']; ring
    rw [hder] at hcomb
    exact hcomb
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g'
        ((r₁ - r₀) ^ 2 / (x t * (1 - x t)) -
          (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y t * (1 - y t)) -
          s / (t * (1 - t))) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hx0, hx1⟩ := hx_mem t htIcc
    obtain ⟨hy0, hy1⟩ := hy_mem t htIcc
    have hd1 : HasDerivAt
        (fun u => (r₁ - r₀) * (Real.log (x u) - Real.log (1 - x u) - Real.log π + Real.log (1 - π)))
        ((r₁ - r₀) * (1 / (x t * (1 - x t)) * (r₁ - r₀))) t :=
      ((hasDerivAt_klNat_deriv_left (b := π) hx0 hx1).comp t (hx_deriv t)).const_mul (r₁ - r₀)
    have hd2 : HasDerivAt
        (fun u => (1 - s) * (k * (r₁ - r₀)) *
          (Real.log (y u) - Real.log (1 - y u) - Real.log μ + Real.log (1 - μ)))
        ((1 - s) * (k * (r₁ - r₀)) * (1 / (y t * (1 - y t)) * (k * (r₁ - r₀)))) t :=
      ((hasDerivAt_klNat_deriv_left (b := μ) hy0 hy1).comp t (hy_deriv t)).const_mul
        ((1 - s) * (k * (r₁ - r₀)))
    have hd3 : HasDerivAt
        (fun u => s * (Real.log u - Real.log (1 - u) - Real.log μ + Real.log (1 - μ)))
        (s * (1 / (t * (1 - t)))) t :=
      (hasDerivAt_klNat_deriv_left (b := μ) ht.1 ht.2).const_mul s
    have hcomb := (hd1.sub hd2).sub hd3
    have hder :
        (r₁ - r₀) * (1 / (x t * (1 - x t)) * (r₁ - r₀)) -
        (1 - s) * (k * (r₁ - r₀)) * (1 / (y t * (1 - y t)) * (k * (r₁ - r₀))) -
        s * (1 / (t * (1 - t))) =
        (r₁ - r₀) ^ 2 / (x t * (1 - x t)) -
          (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y t * (1 - y t)) -
          s / (t * (1 - t)) := by ring
    rw [hder] at hcomb
    exact hcomb
  have hg'_anti : AntitoneOn g' (Set.Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg'_deriv t ht').deriv]
      exact cfGnat_second_deriv_nonpos hp0 hp1 hk3 hπ0 hπ_half ht'.1 ht'.2
  have hxμ : x μ = π := by
    dsimp [x, r₀, r₁]
    field_simp [hμ0.ne', (show 1 - μ ≠ 0 by linarith)]
    ring
  have hyμ : y μ = μ := by
    dsimp [y]; rw [hxμ]
  have hgμ : g μ = 0 := by
    dsimp [g]; rw [hxμ, hyμ, klNat_self, klNat_self]; ring
  have hg'μ : g' μ = 0 := by
    dsimp [g']; rw [hxμ, hyμ]; ring
  change g θ ≤ 0
  rw [← hgμ]
  by_cases hθμ : θ ≤ μ
  · have hg_mono : MonotoneOn g (Set.Icc 0 μ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 μ)
      · exact hg_cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1, lt_trans ht.2 hμ1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hμ1⟩
        rw [(hg_deriv t ht_oo).deriv]
        rw [← hg'μ]
        exact hg'_anti ht_oo ⟨hμ0, hμ1⟩ ht.2.le
    exact hg_mono ⟨hθ0, hθμ⟩ ⟨hμ0.le, le_rfl⟩ hθμ
  · push Not at hθμ
    have hg_anti : AntitoneOn g (Set.Icc μ 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc μ 1)
      · exact hg_cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨lt_trans hμ0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hμ0 ht.1, ht.2⟩
        rw [(hg_deriv t ht_oo).deriv]
        rw [← hg'μ]
        exact hg'_anti ⟨hμ0, hμ1⟩ ht_oo ht.1.le
    exact hg_anti ⟨le_rfl, hμ1.le⟩ ⟨hθμ.le, hθ1⟩ hθμ.le

/-- Full pointwise CF kernel bound for ALL `π ∈ (0, 1)` and `θ ∈ [0, 1]` when `k^3 + k^2 ≤ 1`. -/
theorem cfGnat_nonpos {p π θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cfGnat p π θ ≤ 0 := by
  by_cases hhalf : π ≤ 1 / 2
  · exact cfGnat_nonpos_of_le_half hp0 hp1 hk3 hπ0 hhalf hθ0 hθ1
  · push Not at hhalf
    rw [← cfGnat_symm p π θ hp0 hp1 hπ0 hπ1]
    exact cfGnat_nonpos_of_le_half hp0 hp1 hk3 (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### 4. Modular Shannon entropy identities for the CF joint law -/

private lemma negPLogP_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [negPLogP]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [negPLogP]
    · have hab : 0 < a * b := mul_pos ha_pos hb_pos
      unfold negPLogP log2
      rw [ite_eq_right (not_le.mpr hab), ite_eq_right (not_le.mpr ha_pos),
          ite_eq_right (not_le.mpr hb_pos), Real.log_mul ha_pos.ne' hb_pos.ne']
      ring

private lemma shannonEntropy_dmc_joint {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (K : DMC α β) :
    shannonEntropy (K.joint P) =
      shannonEntropy P + ∑ a : α, P.pmf a * ∑ b : β, negPLogP (K.trans a b) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : α,
      ∑ b : β, negPLogP ((K.joint P).pmf (a, b)) =
        negPLogP (P.pmf a) + P.pmf a * ∑ b : β, negPLogP (K.trans a b) := fun a => by
    have h1 : ∀ b : β, negPLogP ((K.joint P).pmf (a, b)) =
        P.pmf a * negPLogP (K.trans a b) + K.trans a b * negPLogP (P.pmf a) := fun b =>
      negPLogP_mul_nonneg (P.nonneg a) (K.nonneg a b)
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, K.sum_one, one_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

private lemma negPLogP_eq_neg_mul_log {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x = -(x * Real.log x) / Real.log 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [negPLogP]
  · unfold negPLogP log2
    rw [ite_eq_right (not_le.mpr hx_pos)]
    ring

private lemma binaryEntropy_eq_neg_div_log2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
  unfold binaryEntropy
  rw [negPLogP_eq_neg_mul_log hx0, negPLogP_eq_neg_mul_log (by linarith)]
  ring

private lemma binaryEntropy_sub_weighted_eq_klNat {ι : Type*} [Fintype ι]
    (w r : ι → ℝ) (b : ℝ) (hw1 : ∑ i : ι, w i = 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hmean : ∑ i : ι, w i * r i = b) :
    binaryEntropy b - ∑ i : ι, w i * binaryEntropy (r i) =
      (1 / Real.log 2) * ∑ i : ι, w i * klNat (r i) b := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binaryEntropy_eq_neg_div_log2 hb0.le hb1.le]
  have hsum_h :
      ∑ i : ι, w i * binaryEntropy (r i) =
      -(∑ i : ι, w i * (r i * Real.log (r i) + (1 - r i) * Real.log (1 - r i))) / Real.log 2 := by
    have hterm : ∀ i : ι, w i * binaryEntropy (r i) =
        -(w i * (r i * Real.log (r i) + (1 - r i) * Real.log (1 - r i))) / Real.log 2 := fun i => by
      rw [binaryEntropy_eq_neg_div_log2 (hr0 i) (hr1 i)]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum_h]
  have hmean1 : ∑ i : ι, w i * (1 - r i) = 1 - b := by
    have : ∑ i : ι, w i * (1 - r i) = (∑ i : ι, w i) - ∑ i : ι, w i * r i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hkl :
      ∑ i : ι, w i * klNat (r i) b =
        (∑ i : ι, w i * (r i * Real.log (r i) + (1 - r i) * Real.log (1 - r i))) -
        (b * Real.log b + (1 - b) * Real.log (1 - b)) := by
    have hsplit : ∀ i : ι, w i * klNat (r i) b =
        w i * (r i * Real.log (r i) + (1 - r i) * Real.log (1 - r i)) -
        (w i * r i) * Real.log b - (w i * (1 - r i)) * Real.log (1 - b) := fun i => by
      unfold klNat; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hmean1]
    ring
  rw [hkl]
  field_simp [hlog2]
  ring

private lemma shannonEntropy_bool_pair_sub {ι : Type*} [Fintype ι]
    (P : ProbDist (Bool × ι)) (r : ι → ℝ)
    (hr0 : ∀ u, 0 ≤ r u) (hr1 : ∀ u, r u ≤ 1)
    (hpmf_true : ∀ u, P.pmf (true, u) = P.snd.pmf u * r u)
    (hpmf_false : ∀ u, P.pmf (false, u) = P.snd.pmf u * (1 - r u)) :
    shannonEntropy P - shannonEntropy P.snd = ∑ u : ι, P.snd.pmf u * binaryEntropy (r u) := by
  have hsum : shannonEntropy P =
      shannonEntropy P.snd + ∑ u : ι, P.snd.pmf u * binaryEntropy (r u) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ u : ι,
        ∑ b : Bool, negPLogP (P.pmf (b, u)) =
          negPLogP (P.snd.pmf u) + P.snd.pmf u * binaryEntropy (r u) := fun u => by
      rw [Fintype.sum_bool, hpmf_true u, hpmf_false u,
          negPLogP_mul_nonneg (P.snd.nonneg u) (hr0 u),
          negPLogP_mul_nonneg (P.snd.nonneg u) (by linarith [hr1 u])]
      unfold binaryEntropy
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  linarith

private lemma map_fst_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).fst = P.map f := by
  classical
  refine probDist_ext fun b => ?_
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : f a = b
  · simp [hb]
  · simp [hb]

private lemma map_snd_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).snd = P.map g := by
  classical
  refine probDist_ext fun c => ?_
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : g a = c
  · simp [hc]
  · simp [hc]

/-! ### 5. CF joint distribution helpers (split for fast elaboration) -/

/-- The single-letter CF joint distribution on `Bool × (Bool × Bool) × Fin kU`. -/
private def cfJoint (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    ProbDist (Bool × (Bool × Bool) × Fin kU) where
  pmf := fun t =>
    Px.pmf t.1 * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans t.1 t.2.1 * Q.trans t.2.1.2 t.2.2
  nonneg := fun t =>
    mul_nonneg (mul_nonneg (Px.nonneg _) ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).nonneg _ _))
      (Q.nonneg _ _)
  sum_one := by
    set W := bscRelayBroadcast p p hp0 hp1 hp0 hp1
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]
    have hW : ∀ x, ∑ y : Bool, ∑ yr : Bool, W.trans x (y, yr) = 1 := fun x => by
      rw [← Fintype.sum_prod_type]; exact W.sum_one x
    simp_rw [← Finset.mul_sum, hW, mul_one, Px.sum_one]

private lemma cfJoint_map_x {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    (cfJoint p hp0 hp1 Px Q).map (fun t => t.1) = Px := by
  classical
  refine probDist_ext fun x => ?_
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hQ := Q.sum_one
  cases x <;> simp [bscRelayBroadcast, ← Finset.mul_sum, hQ] <;> ring

private lemma cfJoint_map_y_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) (y : Bool) :
    ((cfJoint p hp0 hp1 Px Q).map (fun t => t.2.1.1)).pmf y =
      if y then p + (1 - 2 * p) * Px.pmf true else 1 - (p + (1 - 2 * p) * Px.pmf true) := by
  classical
  have hfalse : Px.pmf false = 1 - Px.pmf true := by
    have h := Px.sum_one; rw [Fintype.sum_bool] at h; linarith
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hQ := Q.sum_one
  cases y <;> simp [bscRelayBroadcast, ← Finset.mul_sum, hQ, hfalse] <;> ring

private lemma cfJoint_map_yr_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) (yr : Bool) :
    ((cfJoint p hp0 hp1 Px Q).map (fun t => t.2.1.2)).pmf yr =
      if yr then p + (1 - 2 * p) * Px.pmf true else 1 - (p + (1 - 2 * p) * Px.pmf true) := by
  classical
  have hfalse : Px.pmf false = 1 - Px.pmf true := by
    have h := Px.sum_one; rw [Fintype.sum_bool] at h; linarith
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hQ := Q.sum_one
  cases yr <;> simp [bscRelayBroadcast, ← Finset.mul_sum, hQ, hfalse] <;> ring

private lemma cfJoint_map_yru_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) (yr : Bool) (u : Fin kU) :
    ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.2.1.2, t.2.2))).pmf (yr, u) =
      (if yr then p + (1 - 2 * p) * Px.pmf true else 1 - (p + (1 - 2 * p) * Px.pmf true)) *
        Q.trans yr u := by
  classical
  have hfalse : Px.pmf false = 1 - Px.pmf true := by
    have h := Px.sum_one; rw [Fintype.sum_bool] at h; linarith
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcol : ∀ (a b c : Bool),
      ∑ u' : Fin kU,
        (if (c, u') = (yr, u) then
          Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u'
        else 0) =
      if c = yr then
        Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u
      else 0 := fun a b c => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  cases yr <;> simp [bscRelayBroadcast, hfalse] <;> ring

private lemma cfJoint_map_xu_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) (x : Bool) (u : Fin kU) :
    ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.1, t.2.2))).pmf (x, u) =
      Px.pmf x * ((if x = false then 1 - p else p) * Q.trans false u +
        (if x = true then 1 - p else p) * Q.trans true u) := by
  classical
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcol : ∀ (a b c : Bool),
      ∑ u' : Fin kU,
        (if (a, u') = (x, u) then
          Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u'
        else 0) =
      if a = x then
        Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u
      else 0 := fun a b c => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  cases x <;> simp [bscRelayBroadcast] <;> ring

private lemma cfJoint_map_yu_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) (u : Fin kU) :
    ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.2.1.1, t.2.2))).pmf (true, u) =
      p * ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.1, t.2.2))).pmf (false, u) +
      (1 - p) * ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.1, t.2.2))).pmf (true, u) := by
  classical
  rw [cfJoint_map_xu_pmf hp0 hp1 Px Q false u, cfJoint_map_xu_pmf hp0 hp1 Px Q true u]
  simp only [ProbDist.map, cfJoint, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcol : ∀ (a b c : Bool),
      ∑ u' : Fin kU,
        (if (b, u') = (true, u) then
          Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u'
        else 0) =
      if b = true then
        Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u
      else 0 := fun a b c => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  simp [bscRelayBroadcast]
  ring

private lemma cfJoint_markov_Q {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0 hp1 Px Q
    let PUYrXY := J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))
    let PYrU := J.map (fun t => (t.2.1.2, t.2.2))
    shannonEntropy (PUYrXY.map (fun t => (t.2.1, t.2.2))) - shannonEntropy PUYrXY =
      shannonEntropy PYrU.fst - shannonEntropy PYrU := by
  classical
  dsimp only
  set J := cfJoint p hp0 hp1 Px Q
  set PUYrXY := J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))
  set PYrU := J.map (fun t => (t.2.1.2, t.2.2))
  set PXYrY := J.map (fun t => (t.1, t.2.1))
  let K_Q : DMC (Bool × (Bool × Bool)) (Fin kU) :=
    { trans := fun xyy u => Q.trans xyy.2.2 u
      nonneg := fun xyy u => Q.nonneg xyy.2.2 u
      sum_one := fun xyy => Q.sum_one xyy.2.2 }
  have hPXYrY_pmf : ∀ x y yr : Bool,
      PXYrY.pmf (x, (y, yr)) =
        Px.pmf x * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans x (y, yr) := fun x y yr => by
    simp only [ProbDist.map, PXYrY, J, cfJoint, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single yr]
        · simp [← Finset.mul_sum, Q.sum_one]
        · intro yr' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hKQ_joint : K_Q.joint PXYrY =
      PUYrXY.map (fun t => ((t.2.2.1, (t.2.2.2, t.2.1)), t.1)) := by
    refine probDist_ext fun s => ?_
    rcases s with ⟨⟨x, ⟨y, yr⟩⟩, u⟩
    rw [DMC.joint]
    dsimp only [K_Q]
    rw [hPXYrY_pmf x y yr, map_comp_eq]
    simp only [ProbDist.map, J, cfJoint]
    rw [Finset.sum_eq_single (x, (y, yr), u)]
    · simp
    · intro t _ hne
      have : ((t.1, (t.2.1.1, t.2.1.2)), t.2.2) ≠ ((x, (y, yr)), u) := by
        intro heq; apply hne
        rcases t with ⟨tx, ⟨ty, tyr⟩, tu⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        rfl
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hH_PUYrXY : shannonEntropy PUYrXY = shannonEntropy (K_Q.joint PXYrY) := by
    rw [hKQ_joint]
    let e : Fin kU × Bool × (Bool × Bool) ≃ (Bool × (Bool × Bool)) × Fin kU :=
      { toFun := fun t => ((t.2.2.1, (t.2.2.2, t.2.1)), t.1)
        invFun := fun s => (s.2, s.1.2.2, (s.1.1, s.1.2.1))
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    exact (shannonEntropy_map_equiv e PUYrXY).symm
  have hH_PXYrY : shannonEntropy (PUYrXY.map (fun t => (t.2.1, t.2.2))) =
      shannonEntropy PXYrY := by
    let e : Bool × (Bool × Bool) ≃ Bool × (Bool × Bool) :=
      { toFun := fun t => (t.2.1, (t.2.2, t.1))
        invFun := fun s => (s.2.2, (s.1, s.2.1))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e]
    congr 1
    refine probDist_ext fun s => ?_
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hPYrU_eq : Q.joint PYrU.fst = PYrU := by
    refine probDist_ext fun yru => ?_
    rcases yru with ⟨yr, u⟩
    rw [DMC.joint]
    dsimp only
    rw [map_fst_eq, cfJoint_map_yr_pmf hp0 hp1 Px Q yr, cfJoint_map_yru_pmf hp0 hp1 Px Q yr u]
  have hH_PYrU := shannonEntropy_dmc_joint PYrU.fst Q
  rw [hPYrU_eq] at hH_PYrU
  rw [hH_PXYrY, hH_PUYrXY, shannonEntropy_dmc_joint PXYrY K_Q, hH_PYrU]
  have hsum_eq :
      ∑ xyy : Bool × (Bool × Bool), PXYrY.pmf xyy * ∑ u : Fin kU, negPLogP (K_Q.trans xyy u) =
      ∑ yr : Bool, PYrU.fst.pmf yr * ∑ u : Fin kU, negPLogP (Q.trans yr u) := by
    have hmarg : ∀ yr : Bool,
        ∑ x : Bool, ∑ y : Bool, PXYrY.pmf (x, (y, yr)) = PYrU.fst.pmf yr := fun yr => by
      rw [map_fst_eq, cfJoint_map_yr_pmf hp0 hp1 Px Q yr]
      have hfalse : Px.pmf false = 1 - Px.pmf true := by
        have h := Px.sum_one; rw [Fintype.sum_bool] at h; linarith
      simp_rw [hPXYrY_pmf, Fintype.sum_bool]
      cases yr <;> simp [bscRelayBroadcast, hfalse] <;> ring
    simp only [K_Q, Fintype.sum_prod_type]
    calc ∑ x : Bool, ∑ y : Bool, ∑ yr : Bool,
          PXYrY.pmf (x, (y, yr)) * ∑ u : Fin kU, negPLogP (Q.trans yr u)
      _ = ∑ yr : Bool, (∑ x : Bool, ∑ y : Bool, PXYrY.pmf (x, (y, yr))) *
          ∑ u : Fin kU, negPLogP (Q.trans yr u) := by
          simp only [Fintype.sum_bool]; ring
      _ = ∑ yr : Bool, PYrU.fst.pmf yr * ∑ u : Fin kU, negPLogP (Q.trans yr u) := by
          simp_rw [hmarg]
  rw [hsum_eq]
  ring

private lemma cfJoint_H_PXYU {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0 hp1 Px Q
    shannonEntropy (J.map (fun t => (t.1, (t.2.1.1, t.2.2)))) =
      shannonEntropy (J.map (fun t => (t.1, t.2.2))) + binaryEntropy p := by
  classical
  dsimp only
  set J := cfJoint p hp0 hp1 Px Q
  set PXYU := J.map (fun t => (t.1, (t.2.1.1, t.2.2)))
  set PXU := J.map (fun t => (t.1, t.2.2))
  let K_Y : DMC (Bool × Fin kU) Bool :=
    { trans := fun xu y => if xu.1 = y then 1 - p else p
      nonneg := fun xu y => by split_ifs <;> linarith
      sum_one := fun xu => by cases xu.1 <;> simp }
  have hjoint_eq : K_Y.joint PXU = PXYU.map (fun t => ((t.1, t.2.2), t.2.1)) := by
    refine probDist_ext fun xuy => ?_
    rcases xuy with ⟨⟨x, u⟩, y⟩
    rw [DMC.joint]
    dsimp only [K_Y]
    rw [cfJoint_map_xu_pmf hp0 hp1 Px Q x u, map_comp_eq]
    simp only [ProbDist.map, J, cfJoint, Function.comp_apply, Fintype.sum_prod_type]
    have hcol : ∀ (a b c : Bool),
        ∑ u' : Fin kU,
          (if ((a, u'), b) = ((x, u), y) then
            Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u'
          else 0) =
        if a = x ∧ b = y then
          Px.pmf a * (bscRelayBroadcast p p hp0 hp1 hp0 hp1).trans a (b, c) * Q.trans c u
        else 0 := fun a b c => by
      rw [Finset.sum_eq_single u]
      · simp [Prod.mk.injEq, and_comm]
      · intro u' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcol, Fintype.sum_bool]
    cases x <;> cases y <;> simp [bscRelayBroadcast] <;> ring
  have hH_equiv : shannonEntropy PXYU = shannonEntropy (K_Y.joint PXU) := by
    rw [hjoint_eq]
    let e : Bool × (Bool × Fin kU) ≃ (Bool × Fin kU) × Bool :=
      { toFun := fun t => ((t.1, t.2.2), t.2.1)
        invFun := fun s => (s.1.1, (s.2, s.1.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact (shannonEntropy_map_equiv e PXYU).symm
  rw [hH_equiv, shannonEntropy_dmc_joint PXU K_Y]
  have hrow : ∀ xu : Bool × Fin kU, ∑ y : Bool, negPLogP (K_Y.trans xu y) = binaryEntropy p := by
    rintro ⟨x, u⟩
    rw [Fintype.sum_bool]
    unfold K_Y binaryEntropy
    cases x
    · simp
    · simp [add_comm]
  simp_rw [hrow, ← Finset.sum_mul, PXU.sum_one, one_mul]

/-! ### 6. Single-letter and time-shared CF linear upper bound -/

/-- For `p ∈ (0, 1/2)` with `(1 - 2p)^3 + (1 - 2p)^2 ≤ 1`, every single-letter CF tuple
    `(kU, Px, Q)` satisfies `min b1 b2 ≤ 1 - h(p) + s_p * R₀`. -/
theorem cf_single_letter_le_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1) (hR₀ : 0 ≤ R₀)
    (kU : ℕ) (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    let b1 := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
    let b2 := mutualInfo (J.map (fun t => (t.1, t.2.1.1))) + R₀ -
              condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
    min b1 b2 ≤ 1 - binaryEntropy p + ((1 - 2 * p) ^ 2 / (1 + (1 - 2 * p) ^ 2)) * R₀ := by
  classical
  dsimp only
  have hp1_le : p ≤ 1 := by linarith
  set J := cfJoint p hp0.le hp1_le Px Q
  set PXYU := J.map (fun t => (t.1, (t.2.1.1, t.2.2)))
  set PXY := J.map (fun t => (t.1, t.2.1.1))
  set PUYrXY := J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))
  set PXU := J.map (fun t => (t.1, t.2.2))
  set PYU := J.map (fun t => (t.2.1.1, t.2.2))
  set PYrU := J.map (fun t => (t.2.1.2, t.2.2))
  set PU := J.map (fun t => t.2.2)
  set b1 := mutualInfo PXYU
  set b2 := mutualInfo PXY + R₀ - condMutualInfo PUYrXY
  set k : ℝ := 1 - 2 * p
  set s : ℝ := k ^ 2 / (1 + k ^ 2)
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by positivity)]; linarith
  have h1hp_nonneg : 0 ≤ 1 - binaryEntropy p := by
    linarith [binaryEntropy_le_one hp0.le hp1_le]
  set π : ℝ := Px.pmf true
  have hPx_false : Px.pmf false = 1 - π := by
    have hsum := Px.sum_one; rw [Fintype.sum_bool] at hsum; dsimp [π]; linarith
  have hπ0_le : 0 ≤ π := Px.nonneg true
  have hπ1_le : π ≤ 1 := by linarith [Px.nonneg false]
  -- Boundary cases: `π = 0` or `π = 1` give `H(X) = 0`, so `b1 ≤ 0 ≤ 1 - h(p) + s R₀`
  by_cases hπ_bdry : π = 0 ∨ π = 1
  · have hHX0 : shannonEntropy PXYU.fst = 0 := by
      have hfst_eq : PXYU.fst = Px := by
        rw [map_fst_eq]; exact cfJoint_map_x hp0.le hp1_le Px Q
      rw [hfst_eq]
      unfold shannonEntropy
      rw [Fintype.sum_bool, hPx_false]
      rcases hπ_bdry with h | h <;> simp [π, h, negPLogP, log2]
    have hb1_le : b1 ≤ 0 := (mutualInfo_le_entropy_fst PXYU).trans (le_of_eq hHX0)
    have hmin_le : min b1 b2 ≤ b1 := min_le_left b1 b2
    have hsR0 : 0 ≤ s * R₀ := mul_nonneg hs0 hR₀
    linarith
  · push Not at hπ_bdry
    have hπ0 : 0 < π := lt_of_le_of_ne hπ0_le (Ne.symm hπ_bdry.1)
    have hπ1 : π < 1 := lt_of_le_of_ne hπ1_le hπ_bdry.2
    have hmin_le : min b1 b2 ≤ (1 - s) * b1 + s * b2 := by
      have h1 : (1 - s) * min b1 b2 ≤ (1 - s) * b1 :=
        mul_le_mul_of_nonneg_left (min_le_left b1 b2) (by linarith)
      have h2 : s * min b1 b2 ≤ s * b2 :=
        mul_le_mul_of_nonneg_left (min_le_right b1 b2) hs0
      linarith
    suffices hcomb : (1 - s) * b1 + s * (b2 - R₀) ≤ 1 - binaryEntropy p by linarith
    set μ : ℝ := p + k * π
    have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
    have hμ1 : μ < 1 := by dsimp [μ, k]; nlinarith
    have hPXYU_fst : PXYU.fst = Px := by rw [map_fst_eq]; exact cfJoint_map_x hp0.le hp1_le Px Q
    have hPXY_fst : PXY.fst = Px := by rw [map_fst_eq]; exact cfJoint_map_x hp0.le hp1_le Px Q
    have hPXYU_snd : PXYU.snd = PYU := map_snd_eq J _ _
    have hPYrU_snd : PYrU.snd = PU := map_snd_eq J _ _
    have hPXU_snd : PXU.snd = PU := map_snd_eq J _ _
    have hPYU_snd : PYU.snd = PU := map_snd_eq J _ _
    have hH_Y : shannonEntropy PXY.snd = binaryEntropy μ := by
      rw [map_snd_eq]
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, cfJoint_map_y_pmf hp0.le hp1_le Px Q false,
          cfJoint_map_y_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hH_Yr : shannonEntropy PYrU.fst = binaryEntropy μ := by
      rw [map_fst_eq]
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, cfJoint_map_yr_pmf hp0.le hp1_le Px Q false,
          cfJoint_map_yr_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hH_X : shannonEntropy Px = binaryEntropy π := by
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, hPx_false]
    have hH_UXY : shannonEntropy (PUYrXY.map (fun t => (t.1, t.2.2))) = shannonEntropy PXYU := by
      let e : Fin kU × (Bool × Bool) ≃ Bool × (Bool × Fin kU) :=
        { toFun := fun t => (t.2.1, (t.2.2, t.1))
          invFun := fun s => (s.2.2, (s.1, s.2.1))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv e]
      congr 1
      refine probDist_ext fun _ => ?_
      rw [map_comp_eq, map_comp_eq]
      rfl
    have hH_PXY_eq : shannonEntropy (PUYrXY.map (fun t => t.2.2)) = shannonEntropy PXY := by
      congr 1
      refine probDist_ext fun _ => ?_
      rw [map_comp_eq]
      rfl
    have hMarkov := cfJoint_markov_Q hp0.le hp1_le Px Q
    have hH_PXYU := cfJoint_H_PXYU hp0.le hp1_le Px Q
    have hcomb_eq :
        (1 - s) * b1 + s * (b2 - R₀) =
          binaryEntropy π - binaryEntropy p +
            (1 - s) * (shannonEntropy PYU - shannonEntropy PU) +
            s * (shannonEntropy PYrU - shannonEntropy PU) -
            (shannonEntropy PXU - shannonEntropy PU) := by
      have hb1_def :
          b1 = shannonEntropy Px + shannonEntropy PYU - (shannonEntropy PXU + binaryEntropy p) := by
        dsimp only [b1]
        unfold mutualInfo
        rw [hPXYU_fst, hPXYU_snd, hH_PXYU]
      have hb2_def :
          b2 - R₀ =
            shannonEntropy Px + shannonEntropy PYrU - (shannonEntropy PXU + binaryEntropy p) := by
        dsimp only [b2]
        unfold mutualInfo condMutualInfo
        dsimp only
        rw [hPXY_fst, hH_UXY, hH_PXY_eq, hH_PXYU]
        linarith [hMarkov, hH_Y, hH_Yr]
      rw [hb1_def, hb2_def, hH_X]
      ring
    -- Conditional distributions given `U = u`
    let r₀ : ℝ := π * p / (1 - μ)
    let r₁ : ℝ := π * (1 - p) / μ
    let θ : Fin kU → ℝ := fun u => if PU.pmf u = 0 then μ else PYrU.pmf (true, u) / PU.pmf u
    let xθ : Fin kU → ℝ := fun u => (1 - θ u) * r₀ + θ u * r₁
    let yθ : Fin kU → ℝ := fun u => p + k * xθ u
    have hPYrU_pmf : ∀ (yr : Bool) (u : Fin kU),
        PYrU.pmf (yr, u) = (if yr then μ else 1 - μ) * Q.trans yr u := fun yr u =>
      cfJoint_map_yru_pmf hp0.le hp1_le Px Q yr u
    have hPU_pmf : ∀ u : Fin kU, PU.pmf u = (1 - μ) * Q.trans false u + μ * Q.trans true u := fun u => by
      rw [← hPYrU_snd]
      simp only [ProbDist.snd, Fintype.sum_bool, hPYrU_pmf]
      simp [add_comm]
    have hθ_bounds : ∀ u : Fin kU, 0 ≤ θ u ∧ θ u ≤ 1 := fun u => by
      dsimp only [θ]
      by_cases hpu : PU.pmf u = 0
      · rw [ite_eq_left hpu]; exact ⟨hμ0.le, hμ1.le⟩
      · rw [ite_eq_right hpu]
        have hpu_pos : 0 < PU.pmf u := lt_of_le_of_ne (PU.nonneg u) (Ne.symm hpu)
        constructor
        · exact div_nonneg (PYrU.nonneg (true, u)) hpu_pos.le
        · rw [div_le_one hpu_pos, hPYrU_pmf true u, hPU_pmf u]
          have : 0 ≤ (1 - μ) * Q.trans false u := mul_nonneg (by linarith) (Q.nonneg false u)
          simp; linarith
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hr₁_lt1 : r₁ < 1 := by
      dsimp [r₁]; rw [div_lt_one hμ0]; dsimp [μ, k]; nlinarith
    have hr₀_le_r₁ : r₀ ≤ r₁ := by
      dsimp [r₀, r₁]; rw [div_le_div_iff₀ (by linarith) hμ0]
      have hdiff : π * (1 - p) * (1 - μ) - π * p * μ = π * (1 - π) * k := by dsimp [μ, k]; ring
      have hpos : 0 < π * (1 - π) * k := mul_pos (mul_pos hπ0 (by linarith)) hk_pos
      linarith
    have hxθ_bounds : ∀ u : Fin kU, 0 ≤ xθ u ∧ xθ u ≤ 1 := fun u => by
      obtain ⟨h0, h1⟩ := hθ_bounds u
      have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₀_le_r₁
      have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt hr₀_le_r₁ hr₁_lt1
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) hr₀_pos.le) (mul_nonneg h0 hr₁_pos.le)
      · have hle1 : (1 - θ u) * r₀ ≤ (1 - θ u) * 1 :=
          mul_le_mul_of_nonneg_left hr₀_lt1.le (by linarith)
        have hle2 : θ u * r₁ ≤ θ u * 1 := mul_le_mul_of_nonneg_left hr₁_lt1.le h0
        dsimp only [xθ]
        linarith
    have hyθ_bounds : ∀ u : Fin kU, 0 ≤ yθ u ∧ yθ u ≤ 1 := fun u => by
      obtain ⟨h0, h1⟩ := hxθ_bounds u
      constructor
      · exact add_nonneg hp0.le (mul_nonneg hk_pos.le h0)
      · have hle : k * xθ u ≤ k * 1 := mul_le_mul_of_nonneg_left h1 hk_pos.le
        dsimp only [yθ, k] at hle ⊢
        linarith
    have hPYrU_true : ∀ u, PYrU.pmf (true, u) = PYrU.snd.pmf u * θ u := fun u => by
      rw [hPYrU_snd]
      dsimp only [θ]
      by_cases hpu : PU.pmf u = 0
      · rw [ite_eq_left hpu, hpu, zero_mul]
        have h0 := hPU_pmf u
        rw [hpu] at h0
        have h1 : 0 ≤ (1 - μ) * Q.trans false u := mul_nonneg (by linarith) (Q.nonneg false u)
        have h2 : 0 ≤ μ * Q.trans true u := mul_nonneg hμ0.le (Q.nonneg true u)
        have h3 : PYrU.pmf (true, u) = μ * Q.trans true u := by
          rw [hPYrU_pmf true u]; simp
        linarith
      · rw [ite_eq_right hpu, mul_div_cancel₀ _ hpu]
    have hPYrU_false : ∀ u, PYrU.pmf (false, u) = PYrU.snd.pmf u * (1 - θ u) := fun u => by
      have hsum : PYrU.pmf (true, u) + PYrU.pmf (false, u) = PYrU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPYrU_true u]
    have hPXU_true : ∀ u, PXU.pmf (true, u) = PXU.snd.pmf u * xθ u := fun u => by
      rw [hPXU_snd, cfJoint_map_xu_pmf hp0.le hp1_le Px Q true u]
      have h3 : PU.pmf u * (1 - θ u) = (1 - μ) * Q.trans false u := by
        have h := hPYrU_false u
        rw [hPYrU_snd, hPYrU_pmf false u] at h
        simpa using h.symm
      have h4 : PU.pmf u * θ u = μ * Q.trans true u := by
        have h := hPYrU_true u
        rw [hPYrU_snd, hPYrU_pmf true u] at h
        simpa using h.symm
      have hQ0 : Q.trans false u = PU.pmf u * (1 - θ u) / (1 - μ) := by
        field_simp [(show 1 - μ ≠ 0 by linarith)]; linarith
      have hQ1 : Q.trans true u = PU.pmf u * θ u / μ := by
        field_simp [hμ0.ne']; linarith
      dsimp only [xθ, r₀, r₁]
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [hQ0, hQ1]
      change π * (p * (PU.pmf u * (1 - θ u) / (1 - μ)) + (1 - p) * (PU.pmf u * θ u / μ)) =
        PU.pmf u * ((1 - θ u) * (π * p / (1 - μ)) + θ u * (π * (1 - p) / μ))
      field_simp [(show 1 - μ ≠ 0 by linarith), hμ0.ne']
    have hPXU_false : ∀ u, PXU.pmf (false, u) = PXU.snd.pmf u * (1 - xθ u) := fun u => by
      have hsum : PXU.pmf (true, u) + PXU.pmf (false, u) = PXU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPXU_true u]
    have hPYU_true : ∀ u, PYU.pmf (true, u) = PYU.snd.pmf u * yθ u := fun u => by
      rw [cfJoint_map_yu_pmf hp0.le hp1_le Px Q u, hPXU_false u, hPXU_true u, hPXU_snd, hPYU_snd]
      dsimp [yθ, k]
      ring
    have hPYU_false : ∀ u, PYU.pmf (false, u) = PYU.snd.pmf u * (1 - yθ u) := fun u => by
      have hsum : PYU.pmf (true, u) + PYU.pmf (false, u) = PYU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPYU_true u]
    have hmean_θ : ∑ u : Fin kU, PU.pmf u * θ u = μ := by
      have h1 : ∀ u, PU.pmf u * θ u = PYrU.pmf (true, u) := fun u => by
        rw [← hPYrU_snd, hPYrU_true u]
      simp_rw [h1]
      change PYrU.fst.pmf true = μ
      rw [map_fst_eq, cfJoint_map_yr_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hmean_xθ : ∑ u : Fin kU, PU.pmf u * xθ u = π := by
      have h1 : ∀ u, PU.pmf u * xθ u = PXU.pmf (true, u) := fun u => by
        rw [← hPXU_snd, hPXU_true u]
      simp_rw [h1]
      change PXU.fst.pmf true = π
      rw [map_fst_eq, cfJoint_map_x hp0.le hp1_le Px Q]
    have hmean_yθ : ∑ u : Fin kU, PU.pmf u * yθ u = μ := by
      have : ∑ u : Fin kU, PU.pmf u * yθ u =
          p * (∑ u : Fin kU, PU.pmf u) + k * (∑ u : Fin kU, PU.pmf u * xθ u) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by dsimp [yθ]; ring
      rw [this, PU.sum_one, hmean_xθ]
      dsimp [μ]; ring
    have hHYrU := shannonEntropy_bool_pair_sub PYrU θ (fun u => (hθ_bounds u).1)
      (fun u => (hθ_bounds u).2) hPYrU_true hPYrU_false
    have hHXU := shannonEntropy_bool_pair_sub PXU xθ (fun u => (hxθ_bounds u).1)
      (fun u => (hxθ_bounds u).2) hPXU_true hPXU_false
    have hHYU := shannonEntropy_bool_pair_sub PYU yθ (fun u => (hyθ_bounds u).1)
      (fun u => (hyθ_bounds u).2) hPYU_true hPYU_false
    rw [hPYrU_snd] at hHYrU
    rw [hPXU_snd] at hHXU
    rw [hPYU_snd] at hHYU
    have hkl_x := binaryEntropy_sub_weighted_eq_klNat PU.pmf xθ π PU.sum_one
      (fun u => (hxθ_bounds u).1) (fun u => (hxθ_bounds u).2) hπ0 hπ1 hmean_xθ
    have hkl_y := binaryEntropy_sub_weighted_eq_klNat PU.pmf yθ μ PU.sum_one
      (fun u => (hyθ_bounds u).1) (fun u => (hyθ_bounds u).2) hμ0 hμ1 hmean_yθ
    have hkl_θ := binaryEntropy_sub_weighted_eq_klNat PU.pmf θ μ PU.sum_one
      (fun u => (hθ_bounds u).1) (fun u => (hθ_bounds u).2) hμ0 hμ1 hmean_θ
    have hfinal_id :
        (1 - s) * b1 + s * (b2 - R₀) =
          (binaryEntropy μ - binaryEntropy p) +
          (1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) := by
      have hGsum :
          ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) =
            (∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
            (1 - s) * (∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
            s * (∑ u : Fin kU, PU.pmf u * klNat (θ u) μ) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          unfold cfGnat; dsimp only [xθ, yθ, r₀, r₁, μ, s, k]; ring
      rw [hcomb_eq, hHYU, hHYrU, hHXU, hGsum]
      have hdist :
          (1 / Real.log 2) *
            ((∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
              (1 - s) * (∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
              s * (∑ u : Fin kU, PU.pmf u * klNat (θ u) μ)) =
          ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
          (1 - s) * ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
          s * ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (θ u) μ) := by
        ring
      rw [hdist, ← hkl_x, ← hkl_y, ← hkl_θ]
      ring
    rw [hfinal_id]
    have hG_nonpos : ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) ≤ 0 :=
      Finset.sum_nonpos fun u _ =>
        mul_nonpos_of_nonneg_of_nonpos (PU.nonneg u)
          (cfGnat_nonpos hp0 hp1 hk3 hπ0 hπ1 (hθ_bounds u).1 (hθ_bounds u).2)
    have hdiv_nonpos : (1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity [Real.log_pos one_lt_two]) hG_nonpos
    have hμ_le1 : binaryEntropy μ ≤ 1 := binaryEntropy_le_one hμ0.le hμ1.le
    linarith

theorem primitiveBscCFRate_le_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1) (hR₀ : 0 ≤ R₀) :
    primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith) R₀ ≤
      1 - binaryEntropy p + ((1 - 2 * p) ^ 2 / (1 + (1 - 2 * p) ^ 2)) * R₀ := by
  unfold primitiveBscCFRate
  refine csSup_le ⟨_, 1, ProbDist.uniform, trivialTest Bool, rfl⟩ fun r hr => ?_
  obtain ⟨kU, Px, Q, rfl⟩ := hr
  exact cf_single_letter_le_tangent hp0 hp1 hk3 hR₀ kU Px Q

/-- Time-shared compress-and-forward satisfies the exact linear upper bound
    `primitiveBscCFRateConcave p p R₀ ≤ 1 - h(p) + s_p * R₀` for all `R₀ ≥ 0`
    whenever `p ∈ (0, 1/2)` and `(1 - 2p)^3 + (1 - 2p)^2 ≤ 1`. -/
theorem primitiveBscCFRateConcave_le_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2 * p) ^ 3 + (1 - 2 * p) ^ 2 ≤ 1) (hR₀ : 0 ≤ R₀) :
    primitiveBscCFRateConcave p p hp0.le (by linarith) hp0.le (by linarith) R₀ ≤
      1 - binaryEntropy p + ((1 - 2 * p) ^ 2 / (1 + (1 - 2 * p) ^ 2)) * R₀ := by
  unfold primitiveBscCFRateConcave
  set s : ℝ := (1 - 2 * p) ^ 2 / (1 + (1 - 2 * p) ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  refine csSup_le
    ⟨_, 1, fun _ => 1, fun _ => R₀, fun _ => zero_le_one, by simp, fun _ => hR₀, by simp, rfl⟩
    fun r hr => ?_
  obtain ⟨m, w, Rs, hw0, hw1, hRs0, hsum, rfl⟩ := hr
  calc ∑ i : Fin m, w i * primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith) (Rs i)
    _ ≤ ∑ i : Fin m, w i * (1 - binaryEntropy p + s * Rs i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (primitiveBscCFRate_le_tangent hp0 hp1 hk3 (hRs0 i)) (hw0 i)
    _ = (∑ i : Fin m, w i) * (1 - binaryEntropy p) + s * (∑ i : Fin m, w i * Rs i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 * (1 - binaryEntropy p) + s * R₀ := by
        rw [hw1]
        linarith [mul_le_mul_of_nonneg_left hsum hs0]
    _ = 1 - binaryEntropy p + s * R₀ := by ring

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
