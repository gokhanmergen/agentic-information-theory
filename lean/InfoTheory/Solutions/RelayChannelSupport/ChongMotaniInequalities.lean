import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Analytic and Entropy Inequalities for Chong–Motani Analysis

Self-contained calculus and entropy inequalities used by both `ChongMotaniChannelK` and
`ChongMotaniWCSI`:

1. **Rational `artanh` logarithm bounds**: `log_ge_artanh`, `log_le_artanh`, `log_two_bounds`.
2. **Binary entropy calculus**: `hasDerivAt_binaryEntropy`, `continuousOn_binaryEntropy`,
   `concaveOn_binaryEntropy`, `secant_le_of_deriv_antitone`.
3. **Channel `K` bounds**:
   * `binaryEntropy_le_linear_var`: `h(p) ≤ 2 - (9/8) log₂ 3 + (2 log₂ 3) p (1 - p)`
   * `binaryEntropy_add_one_sub_antitone`: `α ↦ h(α) + 1 - α` is antitone on `[1/3, 1]`
   * `shannonEntropy_fin3_le`: `H(P) ≤ h(P(1)) + 1 - P(1)` on `Fin 3`
   * `f1_nine_twentyfifths_lt_log2_three`, `linear_nine_twentyfifths_lt_log2_three`
   * `two_mul_binaryEntropy_19_80_gt`, `c1_19_80_gt`
4. **Universal independent-Bernoulli sum-entropy bound** (4-line elementary proof):
   * `binaryEntropy_le_two_sqrt`: `h(r) ≤ 2 √(r (1 - r))`
   * `four_mul_le_binaryEntropy`: `4 p (1 - p) ≤ h(p)`
   * `indep_bernoulli_sum_entropy_le`:
     `H(Bern(p) + Bern(q)) ≤ 1 + (1/4) h(p) + (1/4) h(q)`
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.Solutions.RelayChannelSupport.ChongMotani

/-! ### 1. Rational `artanh` Logarithm Bounds -/

/-- Lower bound `2(t + t³/3 + t⁵/5) ≤ log((1 + t)/(1 - t))` for `0 ≤ t < 1`. -/
lemma artanh_log_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun s =>
    Real.log (1 + s) - Real.log (1 - s) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * s ^ 6 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
      simpa [one_div] using ha.log hs1
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
      simpa [neg_div, one_div] using hb.log hs2
    have h3 : HasDerivAt (fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5))
        (2 * (1 + s ^ 2 + s ^ 4)) s := by
      have hp1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' s
      have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
      have hp5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (s ^ 4) s := by
        convert (hasDerivAt_pow 5 s).div_const (5 : ℝ) using 1; ring
      exact ((hp1.add hp3).add hp5).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    have hsq : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    rw [hsq]
    field_simp [hs1, hs2]
    ring
  have hcont : ContinuousOn f (Set.Icc 0 t) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hss := Set.Ioo_subset_Icc_self hs
      rw [(hderiv s hss).deriv]
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hss.1, hss.2]
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hft : f 0 ≤ f t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at hft
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [f] at hft
  linarith

/-- Upper bound `log((1 + t)/(1 - t)) ≤ 2(t + t³/3 + t⁵/(5(1 - t²)))` for `0 ≤ t < 1`. -/
lemma artanh_log_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  let f : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))) - (Real.log (1 + s) - Real.log (1 - s))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (4 * s ^ 6 / (5 * (1 - s ^ 2) ^ 2)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
    have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
      simpa [one_div] using ha.log hs1
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
      simpa [neg_div, one_div] using hb.log hs2
    have hden : HasDerivAt (fun x : ℝ => 5 * (1 - x ^ 2)) (5 * -(2 * s)) s := by
      have hsqd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
        convert (hasDerivAt_pow 2 s).const_sub (1 : ℝ) using 1; ring
      exact hsqd.const_mul 5
    have hfrac : HasDerivAt (fun x : ℝ => x ^ 5 / (5 * (1 - x ^ 2)))
        ((5 * s ^ 4 * (5 * (1 - s ^ 2)) - s ^ 5 * (5 * -(2 * s))) / (5 * (1 - s ^ 2)) ^ 2) s := by
      convert (hasDerivAt_pow 5 s).div hden (mul_ne_zero (by norm_num) hsq) using 1
    have hp1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' s
    have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
    have hpoly := ((hp1.add hp3).add hfrac).const_mul 2
    convert hpoly.sub (h1.sub h2) using 1
    have hsq_eq : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    field_simp [hs1, hs2, hsq]
    rw [hsq_eq]; ring
  have hcont : ContinuousOn f (Set.Icc 0 t) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hss := Set.Ioo_subset_Icc_self hs
      rw [(hderiv s hss).deriv]
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hft : f 0 ≤ f t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at hft
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [f] at hft
  linarith

lemma log_ge_artanh {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log x := by
  dsimp only
  have ht0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have ht1 : (x - 1) / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [show x + 1 ≠ 0 by linarith]; ring
  simpa [hratio] using artanh_log_lower ht0 ht1

lemma log_le_artanh {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    Real.log x ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  dsimp only
  have ht0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have ht1 : (x - 1) / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [show x + 1 ≠ 0 by linarith]; ring
  simpa [hratio] using artanh_log_upper ht0 ht1

/-- Tight rational bounds on `Real.log 2` via `2 = (4/3)^2 * (9/8)` and `artanh`. -/
lemma log_two_bounds :
    (6931464 / 10000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (6931475 / 10000000 : ℝ) := by
  have h43_lo := log_ge_artanh (x := (4 / 3 : ℝ)) (by norm_num)
  have h43_hi := log_le_artanh (x := (4 / 3 : ℝ)) (by norm_num)
  have h98_lo := log_ge_artanh (x := (9 / 8 : ℝ)) (by norm_num)
  have h98_hi := log_le_artanh (x := (9 / 8 : ℝ)) (by norm_num)
  norm_num at h43_lo h43_hi h98_lo h98_hi
  have h2 : Real.log 2 = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    have hmul : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith

/-! ### 2. Binary Entropy Calculus and Secant Lemma -/

/-- Secant inequality from antitone derivative via the mean value theorem:
    if `f` is continuous on `[a, b]`, differentiable on `(a, b)`, and `deriv f` is antitone on
    `(a, b)`, then `(b - x) * f a + (x - a) * f b ≤ (b - a) * f x` for all `x ∈ [a, b]`. -/
lemma secant_le_of_deriv_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hanti : AntitoneOn (deriv f) (Set.Ioo a b))
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    (b - x) * f a + (x - a) * f b ≤ (b - a) * f x := by
  rcases eq_or_lt_of_le hxa with rfl | hax
  · nlinarith
  rcases eq_or_lt_of_le hxb with rfl | hxb'
  · nlinarith
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope f hax
    (hcont.mono (Set.Icc_subset_Icc_right hxb))
    (fun y hy => (hdiff y ⟨hy.1, lt_trans hy.2 hxb'⟩).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope f hxb'
    (hcont.mono (Set.Icc_subset_Icc_left hxa))
    (fun y hy => (hdiff y ⟨lt_trans hax hy.1, hy.2⟩).differentiableWithinAt)
  have hle : deriv f c₂ ≤ deriv f c₁ :=
    hanti ⟨hc₁.1, lt_trans hc₁.2 hxb'⟩ ⟨lt_trans hax hc₂.1, hc₂.2⟩ (le_of_lt (lt_trans hc₁.2 hc₂.1))
  rw [hslope₁, hslope₂] at hle
  have h1 : 0 < x - a := sub_pos.mpr hax
  have h2 : 0 < b - x := sub_pos.mpr hxb'
  have hmul := mul_le_mul_of_nonneg_left hle (mul_pos h1 h2).le
  have hl : (x - a) * (b - x) * ((f b - f x) / (b - x)) = (x - a) * (f b - f x) := by
    field_simp [h2.ne']
  have hr : (x - a) * (b - x) * ((f x - f a) / (x - a)) = (b - x) * (f x - f a) := by
    field_simp [h1.ne']
  rw [hl, hr] at hmul
  linarith

/-- Symmetry of binary entropy: `h(1 - p) = h(p)`. -/
lemma binaryEntropy_one_sub (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy; ring_nf

/-- Derivative of `binaryEntropy` on `(0, 1)`. -/
lemma hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - p) / p) / Real.log 2) p := by
  have h1p : 0 < 1 - p := by linarith
  have heq : binaryEntropy =ᶠ[nhds p]
      (fun x => (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds p := Ioo_mem_nhds hp0 hp1
    filter_upwards [hmem] with x hx
    have hx0 : ¬ (x ≤ 0) := not_le.mpr hx.1
    have hx1 : ¬ (1 - x ≤ 0) := not_le.mpr (by linarith [hx.2])
    unfold binaryEntropy negPLogP log2
    simp only [hx0, hx1, ↓reduceIte]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-(Real.log p + 1)) p := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) p := (hasDerivAt_id' p).neg
    have h := hneg.mul (Real.hasDerivAt_log hp0.ne')
    convert h using 1; field_simp [hp0.ne']; ring
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - p)) p := by
      simpa [neg_div, one_div] using hsub.log h1p.ne'
    have h := hsub.mul hlog
    convert h using 1; field_simp [h1p.ne']; ring
  have hnum := (hd1.sub hd2).div_const (Real.log 2)
  convert hnum using 1
  rw [Real.log_div h1p.ne' hp0.ne']; ring

/-- `binaryEntropy` is continuous on `[0, 1]`. -/
lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  have heq : Set.EqOn binaryEntropy
      (fun p => (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2) (Set.Icc 0 1) := by
    intro p hp
    unfold binaryEntropy negPLogP log2 Real.negMulLog
    by_cases hp0 : p ≤ 0
    · have h0 : p = 0 := le_antisymm hp0 hp.1; simp [h0]
    · by_cases hp1 : 1 - p ≤ 0
      · have h1 : p = 1 := by linarith [hp.2]
        simp [h1]
      · simp only [hp0, hp1, ↓reduceIte]; ring
  refine ContinuousOn.congr ?_ heq
  exact ((Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _).continuousOn

/-- Concavity of `binaryEntropy` on `[0, 1]`. -/
lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have hc2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.negMulLog (1 - p)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1y : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hlin : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
      calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
        _ = 1 - (a * x + b * y) := by rw [hab]
    simpa [smul_eq_mul, hlin] using hc1.2 h1x h1y ha hb hab
  have heq : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      binaryEntropy p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
    intro p hp
    unfold binaryEntropy negPLogP log2 Real.negMulLog
    by_cases hp0 : p ≤ 0
    · have h0 : p = 0 := le_antisymm hp0 hp.1; simp [h0]
    · by_cases hp1 : 1 - p ≤ 0
      · have h1 : p = 1 := by linarith [hp.2]
        simp [h1]
      · simp only [hp0, hp1, ↓reduceIte]; ring
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a * x + b * y) hxy]
  have h1 := hc1.2 hx hy ha hb hab
  have h2 := hc2.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have hadd : a * (Real.negMulLog x + Real.negMulLog (1 - x)) +
      b * (Real.negMulLog y + Real.negMulLog (1 - y)) ≤
      Real.negMulLog (a * x + b * y) + Real.negMulLog (1 - (a * x + b * y)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hadd hlog2.le
  linarith [show a * ((Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2) +
      b * ((Real.negMulLog y + Real.negMulLog (1 - y)) / Real.log 2) =
      (a * (Real.negMulLog x + Real.negMulLog (1 - x)) +
       b * (Real.negMulLog y + Real.negMulLog (1 - y))) / Real.log 2 by ring]

/-! ### 3. Channel `K` Analytic Bounds -/

/-- Exact linear-in-`p(1 - p)` upper bound on binary entropy (tangent to `g(v)` at `p = 1/4`):
    `h(p) ≤ 2 - (9/8) log₂ 3 + (2 log₂ 3) p(1 - p)` for all `p ∈ [0, 1]`. -/
theorem binaryEntropy_le_linear_var {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 2 - (9 / 8 : ℝ) * log2 3 + (2 * log2 3) * (p * (1 - p)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let u : ℝ → ℝ := fun t => 2 * t * Real.log 3 - (Real.log (1 + t) - Real.log (1 - t))
  have hu_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt u (2 * Real.log 3 - 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    have hd0 : HasDerivAt (fun x : ℝ => 2 * x * Real.log 3) (2 * Real.log 3) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (Real.log 3)
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      simpa [one_div] using ha.log ht1
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa [neg_div, one_div] using hb.log ht2
    convert hd0.sub (hd1.sub hd2) using 1
    rw [hsq]; field_simp [ht1, ht2]; ring
  have hu0 : u 0 = 0 := by simp [u]
  have hu_half : u (1 / 2) = 0 := by
    dsimp only [u]
    have h3 : Real.log (1 + (1 / 2 : ℝ)) - Real.log (1 - (1 / 2 : ℝ)) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hu_anti : ∀ b : ℝ, b < 1 → AntitoneOn (deriv u) (Set.Ioo 0 b) := by
    intro b hb x hx y hy hxy
    have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, lt_trans hx.2 hb⟩
    have hy' : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.le, lt_trans hy.2 hb⟩
    rw [(hu_deriv x hx').deriv, (hu_deriv y hy').deriv]
    have hysq : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
    have hle : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hy'.1]
    have hdiv : 2 / (1 - x ^ 2) ≤ 2 / (1 - y ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hysq hle
    linarith
  have hu_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ u t := by
    intro t ht
    have hsec := secant_le_of_deriv_antitone (f := u) (a := 0) (b := 1 / 2) (by norm_num)
      (fun s hs => (hu_deriv s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hu_deriv s ⟨hs.1.le, by linarith [hs.2]⟩).differentiableAt)
      (hu_anti (1 / 2) (by norm_num)) ht.1 ht.2
    rw [hu0, hu_half] at hsec
    linarith
  have hu_nonpos : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, u t ≤ 0 := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hsec := secant_le_of_deriv_antitone (f := u) (a := 0) (b := t) htpos
      (fun s hs => (hu_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hu_deriv s ⟨hs.1.le, lt_trans hs.2 ht.2⟩).differentiableAt)
      (hu_anti t ht.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1
    rw [hu0, hu_half] at hsec
    linarith
  have hmain : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2),
      binaryEntropy q ≤ 2 - (9 / 8 : ℝ) * log2 3 + (2 * log2 3) * (q * (1 - q)) := by
    intro q hq
    let F : ℝ → ℝ := fun x =>
      2 - (9 / 8 : ℝ) * log2 3 + (2 * log2 3) * (x * (1 - x)) - binaryEntropy x
    have hF_quarter : F (1 / 4) = 0 := by
      dsimp only [F]
      have hb : binaryEntropy (1 / 4) = 2 - (3 / 4 : ℝ) * log2 3 := by
        unfold binaryEntropy negPLogP log2
        norm_num
        rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow,
          show (3 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_pow]
        norm_num
        field_simp [hlog2_pos.ne']
        ring
      rw [hb]; ring
    have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt F (u (1 - 2 * x) / Real.log 2) x := by
      intro x hx
      have hx1 : x < 1 := by linarith [hx.2]
      have hd_poly : HasDerivAt
          (fun y : ℝ => 2 - (9 / 8 : ℝ) * log2 3 + (2 * log2 3) * (y * (1 - y)))
          ((2 * log2 3) * (1 - 2 * x)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
          have := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
          convert this using 1; ring
        exact (h1.const_mul (2 * log2 3)).const_add (2 - (9 / 8 : ℝ) * log2 3)
      have hd_h := hasDerivAt_binaryEntropy hx.1 hx1
      convert hd_poly.sub hd_h using 1
      dsimp only [u, log2]
      have hlog : Real.log ((1 - x) / x) = Real.log (1 + (1 - 2 * x)) - Real.log (1 - (1 - 2 * x)) := by
        rw [← Real.log_div (by linarith [hx.2]) (by linarith [hx.1])]
        congr 1; field_simp [hx.1.ne']; ring
      rw [hlog]; ring
    have hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)) := by
      refine ContinuousOn.sub ?_ (continuousOn_binaryEntropy.mono
        (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      exact (continuous_const.add (continuous_const.mul
        (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn
    have hF_nonneg : 0 ≤ F q := by
      rcases le_total q (1 / 4) with hqle | hqge
      · have hanti : AntitoneOn F (Set.Icc 0 (1 / 4)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 4))
            (hF_cont.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)) ?_ ?_
          · intro x hx
            rw [interior_Icc] at hx
            exact (hF_deriv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hF_deriv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (hu_nonpos (1 - 2 * x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hlog2_pos.le
        have h := hanti ⟨hq.1, hqle⟩ ⟨by norm_num, le_rfl⟩ hqle
        linarith [hF_quarter]
      · have hmono : MonotoneOn F (Set.Icc (1 / 4) (1 / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 4) (1 / 2))
            (hF_cont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)) ?_ ?_
          · intro x hx
            rw [interior_Icc] at hx
            exact (hF_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hF_deriv x ⟨by linarith [hx.1], hx.2⟩).deriv]
            exact div_nonneg
              (hu_nonneg (1 - 2 * x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hlog2_pos.le
        have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hqge, hq.2⟩ hqge
        linarith [hF_quarter]
    dsimp only [F] at hF_nonneg
    linarith
  rcases le_total p (1 / 2) with hple | hpge
  · exact hmain p ⟨hp0, hple⟩
  · have h := hmain (1 - p) ⟨by linarith, by linarith⟩
    rw [binaryEntropy_one_sub] at h
    have hmul : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
    rwa [hmul] at h

/-- `f₁(α) = h(α) + 1 - α` is antitone on `[1/3, 1]`. -/
lemma binaryEntropy_add_one_sub_antitone :
    AntitoneOn (fun α : ℝ => binaryEntropy α + 1 - α) (Set.Icc (1 / 3) 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : Set.Icc (1 / 3 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hcont : ContinuousOn (fun α : ℝ => binaryEntropy α + 1 - α) (Set.Icc (1 / 3) 1) :=
    ((continuousOn_binaryEntropy.mono hsub).add continuousOn_const).sub continuousOn_id
  refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 3) 1) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun α : ℝ => binaryEntropy α + 1 - α)
        (Real.log ((1 - x) / x) / Real.log 2 - 1) x :=
      ((hasDerivAt_binaryEntropy (by linarith [hx.1]) hx.2).add_const (1 : ℝ)).sub (hasDerivAt_id' x)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun α : ℝ => binaryEntropy α + 1 - α)
        (Real.log ((1 - x) / x) / Real.log 2 - 1) x :=
      ((hasDerivAt_binaryEntropy (by linarith [hx.1]) hx.2).add_const (1 : ℝ)).sub (hasDerivAt_id' x)
    rw [hd.deriv]
    have hle : (1 - x) / x ≤ 2 := (div_le_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.1])
    have hlog : Real.log ((1 - x) / x) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by linarith [hx.2]) (by linarith [hx.1])) hle
    have hdiv : Real.log ((1 - x) / x) / Real.log 2 ≤ 1 := (div_le_one hlog2_pos).mpr hlog
    linarith

/-- Grouping bound on `Fin 3`: `H(P) ≤ h(P(1)) + 1 - P(1)`. -/
lemma shannonEntropy_fin3_le (P : ProbDist (Fin 3)) :
    shannonEntropy P ≤ binaryEntropy (P.pmf 1) + 1 - P.pmf 1 := by
  have hsum : P.pmf 0 + P.pmf 1 + P.pmf 2 = 1 := by
    have hs := P.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  have hp0 := P.nonneg 0
  have hp1 := P.nonneg 1
  have hp2 := P.nonneg 2
  have hH : shannonEntropy P = negPLogP (P.pmf 0) + negPLogP (P.pmf 1) + negPLogP (P.pmf 2) := by
    unfold shannonEntropy; rw [Fin.sum_univ_three]
  rw [hH]
  unfold binaryEntropy
  by_cases hs0 : 1 - P.pmf 1 ≤ 0
  · have h1 : P.pmf 1 = 1 := by linarith
    have h0 : P.pmf 0 = 0 := by linarith
    have h2 : P.pmf 2 = 0 := by linarith
    simp [h0, h1, h2, negPLogP]
  · have hspos : 0 < 1 - P.pmf 1 := lt_of_not_ge hs0
    set s := 1 - P.pmf 1
    set r := P.pmf 0 / s
    have hr0 : 0 ≤ r := div_nonneg hp0 hspos.le
    have hr1 : r ≤ 1 := (div_le_one hspos).mpr (by linarith)
    have hscale : ∀ x : ℝ, 0 ≤ x →
        negPLogP x = (x / s) * negPLogP s + s * negPLogP (x / s) := by
      intro x hx0
      by_cases hx : x ≤ 0
      · have hx' : x = 0 := le_antisymm hx hx0; simp [hx', negPLogP]
      · have hxpos : 0 < x := lt_of_not_ge hx
        have hqpos : 0 < x / s := div_pos hxpos hspos
        simp only [negPLogP, not_le.mpr hxpos, not_le.mpr hspos, not_le.mpr hqpos, ↓reduceIte]
        rw [log2_div_pos hxpos hspos]; field_simp [hspos.ne']; ring
    have h0 := hscale (P.pmf 0) hp0
    have h2 := hscale (P.pmf 2) hp2
    have hcomp : P.pmf 2 / s = 1 - r := by dsimp only [r]; field_simp [hspos.ne']; linarith
    rw [hcomp] at h2
    have hbin : negPLogP r + negPLogP (1 - r) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one hr0 hr1
    have hadd : negPLogP (P.pmf 0) + negPLogP (P.pmf 2) =
        negPLogP s + s * (negPLogP r + negPLogP (1 - r)) := by
      rw [h0, h2]
      have : P.pmf 0 / s + (1 - r) = 1 := by dsimp only [r]; ring
      linear_combination this * negPLogP s
    nlinarith

/-- Numeric strict inequality: `h(9/25) + 16/25 < log₂ 3`. -/
lemma f1_nine_twentyfifths_lt_log2_three :
    binaryEntropy (9 / 25 : ℝ) + 16 / 25 < log2 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold binaryEntropy negPLogP log2
  norm_num
  have h9 : Real.log (9 / 25 : ℝ) = 2 * Real.log 3 - 2 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]; norm_num
  have h16 : Real.log (16 / 25 : ℝ) = 4 * Real.log 2 - 2 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]; norm_num
  rw [h9, h16]
  have hpow : (5 : ℝ) ^ 50 < 2 ^ 48 * 3 ^ 43 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hgoal : (-(9 / 25 : ℝ) * (2 * Real.log 3 - 2 * Real.log 5) +
      -(16 / 25 : ℝ) * (4 * Real.log 2 - 2 * Real.log 5)) + 16 / 25 * Real.log 2 < Real.log 3 := by
    linarith
  have hdiv := div_lt_div_of_pos_right hgoal hlog2_pos
  have heq : (-(9 / 25 : ℝ) * ((2 * Real.log 3 - 2 * Real.log 5) / Real.log 2) +
      -(16 / 25 : ℝ) * ((4 * Real.log 2 - 2 * Real.log 5) / Real.log 2)) + 16 / 25 =
      ((-(9 / 25 : ℝ) * (2 * Real.log 3 - 2 * Real.log 5) +
        -(16 / 25 : ℝ) * (4 * Real.log 2 - 2 * Real.log 5)) + 16 / 25 * Real.log 2) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  linarith

/-- Numeric strict inequality: `4 - (153/100) log₂ 3 < log₂ 3` (via `2^19 < 3^12`). -/
lemma linear_nine_twentyfifths_lt_log2_three :
    4 - (153 / 100 : ℝ) * log2 3 < log2 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold log2
  have h19 : (2 : ℝ) ^ 19 < 3 ^ 12 := by norm_num
  have hlog19 := Real.log_lt_log (by positivity) h19
  rw [Real.log_pow, Real.log_pow] at hlog19
  norm_num at hlog19
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h400 : 400 * Real.log 2 < 253 * Real.log 3 := by linarith
  have hdiv := div_lt_div_of_pos_right h400 hlog2_pos
  have hlhs : 400 * Real.log 2 / Real.log 2 = 400 := by field_simp [hlog2_pos.ne']
  rw [hlhs] at hdiv
  linarith [show (253 * Real.log 3) / Real.log 2 = 253 * (Real.log 3 / Real.log 2) by ring]

/-- Numeric strict inequalities for the explicit rational witness `p = 19/80` on channel `K`. -/
lemma two_mul_binaryEntropy_19_80_gt :
    (15817 / 10000 : ℝ) < 2 * binaryEntropy (19 / 80 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hln2_lo, hln2_hi⟩ := log_two_bounds
  have h54_lo := log_ge_artanh (x := (5 / 4 : ℝ)) (by norm_num)
  have h1916_hi := log_le_artanh (x := (19 / 16 : ℝ)) (by norm_num)
  have h6461_lo := log_ge_artanh (x := (64 / 61 : ℝ)) (by norm_num)
  norm_num at h54_lo h1916_hi h6461_lo
  have hlog19_80 : Real.log (19 / 80 : ℝ) =
      Real.log (19 / 16 : ℝ) - Real.log (5 / 4 : ℝ) - 2 * Real.log 2 := by
    have h1 : (19 / 80 : ℝ) = (19 / 16 : ℝ) / ((5 / 4 : ℝ) * 2 ^ 2) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num; ring
  have hlog61_80 : Real.log (61 / 80 : ℝ) =
      -Real.log (64 / 61 : ℝ) - Real.log (5 / 4 : ℝ) := by
    have h1 : (61 / 80 : ℝ) = ((64 / 61 : ℝ) * (5 / 4 : ℝ))⁻¹ := by norm_num
    rw [h1, Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]; ring
  unfold binaryEntropy negPLogP log2
  norm_num
  rw [hlog19_80, hlog61_80]
  have hnum : (15817 / 10000 : ℝ) * Real.log 2 <
      2 * (-(19 / 80 : ℝ) * (Real.log (19 / 16 : ℝ) - Real.log (5 / 4 : ℝ) - 2 * Real.log 2) +
           -(61 / 80 : ℝ) * (-Real.log (64 / 61 : ℝ) - Real.log (5 / 4 : ℝ))) := by linarith
  have hdiv := div_lt_div_of_pos_right hnum hlog2_pos
  have hlhs : (15817 / 10000 : ℝ) * Real.log 2 / Real.log 2 = 15817 / 10000 := by
    field_simp [hlog2_pos.ne']
  rw [hlhs] at hdiv
  linarith [show 2 * (-(19 / 80 : ℝ) * ((Real.log (19 / 16 : ℝ) - Real.log (5 / 4 : ℝ) - 2 * Real.log 2) / Real.log 2) +
      -(61 / 80 : ℝ) * ((-Real.log (64 / 61 : ℝ) - Real.log (5 / 4 : ℝ)) / Real.log 2)) =
      2 * (-(19 / 80 : ℝ) * (Real.log (19 / 16 : ℝ) - Real.log (5 / 4 : ℝ) - 2 * Real.log 2) +
           -(61 / 80 : ℝ) * (-Real.log (64 / 61 : ℝ) - Real.log (5 / 4 : ℝ))) / Real.log 2 by ring]

lemma c1_19_80_gt :
    (15817 / 10000 : ℝ) < binaryEntropy (1159 / 3200 : ℝ) + 2041 / 3200 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hln2_lo, hln2_hi⟩ := log_two_bounds
  have h54_lo := log_ge_artanh (x := (5 / 4 : ℝ)) (by norm_num)
  have h1159_hi := log_le_artanh (x := (1159 / 1024 : ℝ)) (by norm_num)
  have h2041_lo := log_ge_artanh (x := (2048 / 2041 : ℝ)) (by norm_num)
  norm_num at h54_lo h1159_hi h2041_lo
  have hlog1159 : Real.log (1159 / 3200 : ℝ) =
      Real.log (1159 / 1024 : ℝ) - 2 * Real.log (5 / 4 : ℝ) - Real.log 2 := by
    have h1 : (1159 / 3200 : ℝ) = (1159 / 1024 : ℝ) / ((5 / 4 : ℝ) ^ 2 * 2) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num; ring
  have hlog2041 : Real.log (2041 / 3200 : ℝ) =
      -Real.log (2048 / 2041 : ℝ) - 2 * Real.log (5 / 4 : ℝ) := by
    have h1 : (2041 / 3200 : ℝ) = ((2048 / 2041 : ℝ) * (5 / 4 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [h1, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num; ring
  unfold binaryEntropy negPLogP log2
  norm_num
  rw [hlog1159, hlog2041]
  have hnum : (15817 / 10000 : ℝ) * Real.log 2 <
      (-(1159 / 3200 : ℝ) * (Real.log (1159 / 1024 : ℝ) - 2 * Real.log (5 / 4 : ℝ) - Real.log 2) +
       -(2041 / 3200 : ℝ) * (-Real.log (2048 / 2041 : ℝ) - 2 * Real.log (5 / 4 : ℝ))) +
      (2041 / 3200 : ℝ) * Real.log 2 := by linarith
  have hdiv := div_lt_div_of_pos_right hnum hlog2_pos
  have hlhs : (15817 / 10000 : ℝ) * Real.log 2 / Real.log 2 = 15817 / 10000 := by
    field_simp [hlog2_pos.ne']
  rw [hlhs] at hdiv
  have hrhs : (-(1159 / 3200 : ℝ) * ((Real.log (1159 / 1024 : ℝ) - 2 * Real.log (5 / 4 : ℝ) - Real.log 2) / Real.log 2) +
      -(2041 / 3200 : ℝ) * ((-Real.log (2048 / 2041 : ℝ) - 2 * Real.log (5 / 4 : ℝ)) / Real.log 2)) + 2041 / 3200 =
      ((-(1159 / 3200 : ℝ) * (Real.log (1159 / 1024 : ℝ) - 2 * Real.log (5 / 4 : ℝ) - Real.log 2) +
        -(2041 / 3200 : ℝ) * (-Real.log (2048 / 2041 : ℝ) - 2 * Real.log (5 / 4 : ℝ))) +
       (2041 / 3200 : ℝ) * Real.log 2) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  linarith

/-! ### 4. Universal Independent-Bernoulli Sum-Entropy Inequality -/

/-- **Lemma A**: `h(r) ≤ 2 √(r (1 - r))` for all `r ∈ [0, 1]`. -/
theorem binaryEntropy_le_two_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    binaryEntropy r ≤ 2 * Real.sqrt (r * (1 - r)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_bounds.2 (by norm_num)
  have hmain : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2), binaryEntropy q ≤ 2 * Real.sqrt (q * (1 - q)) := by
    intro q hq
    let f : ℝ → ℝ := fun x => 2 * Real.sqrt (x * (1 - x)) - binaryEntropy x
    let df : ℝ → ℝ := fun x => (1 - 2 * x) / Real.sqrt (x * (1 - x)) - Real.log ((1 - x) / x) / Real.log 2
    have hq_sq : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < x * (1 - x) := fun x hx =>
      mul_pos hx.1 (by linarith [hx.2])
    have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (df x) x := by
      intro x hx
      have hpos := hq_sq x hx
      have hpoly : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
        have := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
        convert this using 1; ring
      have hsqrt : HasDerivAt (fun y : ℝ => 2 * Real.sqrt (y * (1 - y)))
          ((1 - 2 * x) / Real.sqrt (x * (1 - x))) x := by
        have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (y * (1 - y)))
            (1 / (2 * Real.sqrt (x * (1 - x))) * (1 - 2 * x)) x :=
          (Real.hasDerivAt_sqrt hpos.ne').comp x hpoly
        have h2 := h1.const_mul 2
        convert h2 using 1
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
      exact hsqrt.sub (hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2]))
    have hdf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt df ((1 / Real.log 2 - 1 / (2 * Real.sqrt (x * (1 - x)))) / (x * (1 - x))) x := by
      intro x hx
      have hpos := hq_sq x hx
      have hsqpos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr hpos
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hpoly : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
        have := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
        convert this using 1; ring
      have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y * (1 - y)))
          ((1 - 2 * x) / (2 * Real.sqrt (x * (1 - x)))) x := by
        have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (y * (1 - y)))
            (1 / (2 * Real.sqrt (x * (1 - x))) * (1 - 2 * x)) x :=
          (Real.hasDerivAt_sqrt hpos.ne').comp x hpoly
        convert h1 using 1; ring
      have hnum : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
        have := ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
        convert this using 1; ring
      have ht1 := hnum.div hsqrt hsqpos.ne'
      have hdiv : HasDerivAt (fun y : ℝ => (1 - y) / y) (-(1 / x ^ 2)) x := by
        have := ((hasDerivAt_id' x).const_sub (1 : ℝ)).div (hasDerivAt_id' x) hx.1.ne'
        convert this using 1; field_simp [hx.1.ne']; ring
      have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / y) / Real.log 2)
          ((-1 / (x * (1 - x))) / Real.log 2) x := by
        have h1 := (hdiv.log (div_pos hx1 hx.1).ne').div_const (Real.log 2)
        convert h1 using 1
        field_simp [hx.1.ne', hx1.ne', hlog2_pos.ne']
      convert ht1.sub hlog using 1
      have hsq2 : Real.sqrt (x * (1 - x)) ^ 2 = x * (1 - x) := Real.sq_sqrt hpos.le
      rw [hsq2]
      field_simp [hx.1.ne', hx1.ne', hsqpos.ne', hlog2_pos.ne']
      nlinarith [hsq2]
    let r₁ : ℝ := (1 - Real.sqrt (1 - (Real.log 2) ^ 2)) / 2
    have hsub_pos : 0 < 1 - (Real.log 2) ^ 2 := by nlinarith
    have hsqrt_lt1 : Real.sqrt (1 - (Real.log 2) ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    have hr1_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hr1_lt : r₁ < 1 / 2 := by
      dsimp only [r₁]; linarith [Real.sqrt_pos.mpr hsub_pos]
    have hr1_prod : r₁ * (1 - r₁) = (Real.log 2) ^ 2 / 4 := by
      dsimp only [r₁]
      have hsq : Real.sqrt (1 - (Real.log 2) ^ 2) ^ 2 = 1 - (Real.log 2) ^ 2 :=
        Real.sq_sqrt hsub_pos.le
      nlinarith
    have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
      refine ContinuousOn.sub ?_ (continuousOn_binaryEntropy.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      exact (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn
    have hdf_cont_hi : ContinuousOn df (Set.Icc r₁ (1 / 2)) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
          (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn ?_
        intro x hx
        exact (Real.sqrt_pos.mpr (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))).ne'
      · refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => hlog2_pos.ne')
        refine ContinuousOn.log ?_ ?_
        · exact (continuous_const.sub continuous_id).continuousOn.div continuousOn_id
            (fun x hx => by linarith [hx.1])
        · intro x hx
          exact (div_pos (by linarith [hx.2]) (by linarith [hx.1])).ne'
    have hdf_mono_hi : MonotoneOn df (Set.Icc r₁ (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r₁ (1 / 2)) hdf_cont_hi ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdf_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2⟩
        rw [(hdf_deriv x hx').deriv]
        have hpos := hq_sq x hx'
        refine div_nonneg ?_ hpos.le
        have hprod_ge : r₁ * (1 - r₁) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
        have hsq_ge : Real.log 2 / 2 ≤ Real.sqrt (x * (1 - x)) := by
          rw [← Real.sqrt_sq (show 0 ≤ Real.log 2 / 2 by positivity)]
          exact Real.sqrt_le_sqrt (by linarith [hr1_prod])
        have h2sq : Real.log 2 ≤ 2 * Real.sqrt (x * (1 - x)) := by linarith
        have hinv : 1 / (2 * Real.sqrt (x * (1 - x))) ≤ 1 / Real.log 2 :=
          one_div_le_one_div_of_le hlog2_pos h2sq
        linarith
    have hdf_half : df (1 / 2) = 0 := by dsimp only [df]; norm_num
    have hf_anti_hi : AntitoneOn f (Set.Icc r₁ (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r₁ (1 / 2))
        (hf_cont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hf_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hf_deriv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        have h := hdf_mono_hi ⟨hx.1.le, hx.2.le⟩ ⟨hr1_lt.le, le_rfl⟩ hx.2.le
        linarith [hdf_half]
    have hf_half : f (1 / 2) = 0 := by
      dsimp only [f, binaryEntropy, negPLogP, log2]
      norm_num
      have hsq : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hsq, hlog]
      field_simp [hlog2_pos.ne']; ring
    have hf_r1_nonneg : 0 ≤ f r₁ := by
      have h := hf_anti_hi ⟨le_rfl, hr1_lt.le⟩ ⟨hr1_lt.le, le_rfl⟩ hr1_lt.le
      linarith [hf_half]
    have hf_nonneg : 0 ≤ f q := by
      rcases le_total q r₁ with hqle | hqge
      · have hdf_anti_lo : AntitoneOn df (Set.Ioo 0 r₁) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 r₁)
            (fun x hx => (hdf_deriv x ⟨hx.1, lt_trans hx.2 hr1_lt⟩).continuousAt.continuousWithinAt) ?_ ?_
          · intro x hx
            rw [interior_Ioo] at hx
            exact (hdf_deriv x ⟨hx.1, lt_trans hx.2 hr1_lt⟩).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Ioo] at hx
            have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, lt_trans hx.2 hr1_lt⟩
            rw [(hdf_deriv x hx').deriv]
            have hpos := hq_sq x hx'
            refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
            have hprod_le : x * (1 - x) ≤ r₁ * (1 - r₁) := by nlinarith [hx.1, hx.2, hr1_lt]
            have hsq_le : Real.sqrt (x * (1 - x)) ≤ Real.log 2 / 2 := by
              rw [← Real.sqrt_sq (show 0 ≤ Real.log 2 / 2 by positivity)]
              exact Real.sqrt_le_sqrt (by linarith [hr1_prod])
            have h2sq : 2 * Real.sqrt (x * (1 - x)) ≤ Real.log 2 := by linarith
            have hinv : 1 / Real.log 2 ≤ 1 / (2 * Real.sqrt (x * (1 - x))) :=
              one_div_le_one_div_of_le (by positivity) h2sq
            linarith
        have hsec := secant_le_of_deriv_antitone (f := f) (a := 0) (b := r₁) hr1_pos
          (hf_cont.mono fun x hx => ⟨hx.1, le_trans hx.2 hr1_lt.le⟩)
          (fun x hx => (hf_deriv x ⟨hx.1, lt_trans hx.2 hr1_lt⟩).differentiableAt)
          (fun x hx y hy hxy => by
            rw [(hf_deriv x ⟨hx.1, lt_trans hx.2 hr1_lt⟩).deriv,
              (hf_deriv y ⟨hy.1, lt_trans hy.2 hr1_lt⟩).deriv]
            exact hdf_anti_lo hx hy hxy)
          hq.1 hqle
        have hf0 : f 0 = 0 := by simp [f, binaryEntropy, negPLogP, log2]
        rw [hf0] at hsec
        nlinarith [mul_nonneg hq.1 hf_r1_nonneg]
      · have h := hf_anti_hi ⟨hqge, hq.2⟩ ⟨hr1_lt.le, le_rfl⟩ hq.2
        linarith [hf_half]
    dsimp only [f] at hf_nonneg
    linarith
  rcases le_total r (1 / 2) with hrle | hrge
  · exact hmain r ⟨hr0, hrle⟩
  · have h := hmain (1 - r) ⟨by linarith, by linarith⟩
    rw [binaryEntropy_one_sub] at h
    have hmul : (1 - r) * (1 - (1 - r)) = r * (1 - r) := by ring
    rwa [hmul] at h

/-- **Lemma B**: `4 p (1 - p) ≤ h(p)` for all `p ∈ [0, 1]`. -/
theorem four_mul_le_binaryEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    4 * p * (1 - p) ≤ binaryEntropy p := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hmain : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2), 4 * q * (1 - q) ≤ binaryEntropy q := by
    intro q hq
    let d : ℝ → ℝ := fun x => binaryEntropy x - 4 * x * (1 - x)
    let dd : ℝ → ℝ := fun x => Real.log ((1 - x) / x) / Real.log 2 - 4 * (1 - 2 * x)
    have hd_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt d (dd x) x := by
      intro x hx
      have hpoly : HasDerivAt (fun y : ℝ => 4 * y * (1 - y)) (4 * (1 - 2 * x)) x := by
        have := ((hasDerivAt_id' x).const_mul (4 : ℝ)).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
        convert this using 1; ring
      exact (hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).sub hpoly
    have hdd_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt dd (8 - 1 / (Real.log 2 * (x * (1 - x)))) x := by
      intro x hx
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hdiv : HasDerivAt (fun y : ℝ => (1 - y) / y) (-(1 / x ^ 2)) x := by
        have := ((hasDerivAt_id' x).const_sub (1 : ℝ)).div (hasDerivAt_id' x) hx.1.ne'
        convert this using 1; field_simp [hx.1.ne']; ring
      have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / y) / Real.log 2)
          ((-1 / (x * (1 - x))) / Real.log 2) x := by
        have h1 := (hdiv.log (div_pos hx1 hx.1).ne').div_const (Real.log 2)
        convert h1 using 1
        field_simp [hx.1.ne', hx1.ne', hlog2_pos.ne']
      have hlin : HasDerivAt (fun y : ℝ => 4 * (1 - 2 * y)) (-8) x := by
        have := (((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub (1 : ℝ)).const_mul (4 : ℝ)
        convert this using 1; ring
      convert hlog.sub hlin using 1
      field_simp [hx.1.ne', hx1.ne', hlog2_pos.ne']; ring
    let p₀ : ℝ := (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2
    have hsub_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hsqrt_lt1 : Real.sqrt (1 - 1 / (2 * Real.log 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith [show (0 : ℝ) < 1 / (2 * Real.log 2) by positivity]
    have hp0_pos : 0 < p₀ := by dsimp only [p₀]; linarith
    have hp0_lt : p₀ < 1 / 2 := by dsimp only [p₀]; linarith [Real.sqrt_pos.mpr hsub_pos]
    have hp0_prod : p₀ * (1 - p₀) = 1 / (8 * Real.log 2) := by
      dsimp only [p₀]
      have hsq : Real.sqrt (1 - 1 / (2 * Real.log 2)) ^ 2 = 1 - 1 / (2 * Real.log 2) :=
        Real.sq_sqrt hsub_pos.le
      have : (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2 *
          (1 - (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2) =
          (1 - Real.sqrt (1 - 1 / (2 * Real.log 2)) ^ 2) / 4 := by ring
      rw [this, hsq]; field_simp [hlog2_pos.ne']; ring
    have hd_cont : ContinuousOn d (Set.Icc 0 (1 / 2)) :=
      (continuousOn_binaryEntropy.mono fun x (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) =>
        ⟨hx.1, by linarith [hx.2]⟩).sub
        ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
    have hdd_cont_hi : ContinuousOn dd (Set.Icc p₀ (1 / 2)) := by
      refine ContinuousOn.sub ?_ (continuous_const.mul (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousOn
      refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => hlog2_pos.ne')
      refine ContinuousOn.log ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousOn.div continuousOn_id
          (fun x (hx : x ∈ Set.Icc p₀ (1 / 2)) => by linarith [hx.1])
      · intro x (hx : x ∈ Set.Icc p₀ (1 / 2))
        exact (div_pos (by linarith [hx.2]) (by linarith [hx.1])).ne'
    have hdd_mono_hi : MonotoneOn dd (Set.Icc p₀ (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p₀ (1 / 2)) hdd_cont_hi ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdd_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2⟩
        rw [(hdd_deriv x hx').deriv]
        have hprod_ge : p₀ * (1 - p₀) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
        have hden : 1 / 8 ≤ Real.log 2 * (x * (1 - x)) := by
          have := mul_le_mul_of_nonneg_left hprod_ge hlog2_pos.le
          rw [hp0_prod] at this
          have h8 : Real.log 2 * (1 / (8 * Real.log 2)) = 1 / 8 := by field_simp [hlog2_pos.ne']
          linarith
        have hinv : 1 / (Real.log 2 * (x * (1 - x))) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
    have hdd_half : dd (1 / 2) = 0 := by dsimp only [dd]; norm_num
    have hd_anti_hi : AntitoneOn d (Set.Icc p₀ (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p₀ (1 / 2))
        (hd_cont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd_deriv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd_deriv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        have h := hdd_mono_hi ⟨hx.1.le, hx.2.le⟩ ⟨hp0_lt.le, le_rfl⟩ hx.2.le
        linarith [hdd_half]
    have hd_half : d (1 / 2) = 0 := by
      dsimp only [d, binaryEntropy, negPLogP, log2]
      norm_num
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hlog]; field_simp [hlog2_pos.ne']; ring
    have hd_p0_nonneg : 0 ≤ d p₀ := by
      have h := hd_anti_hi ⟨le_rfl, hp0_lt.le⟩ ⟨hp0_lt.le, le_rfl⟩ hp0_lt.le
      linarith [hd_half]
    have hd_nonneg : 0 ≤ d q := by
      rcases le_total q p₀ with hqle | hqge
      · have hdd_anti_lo : AntitoneOn dd (Set.Ioo 0 p₀) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 p₀)
            (fun x hx => (hdd_deriv x ⟨hx.1, lt_trans hx.2 hp0_lt⟩).continuousAt.continuousWithinAt) ?_ ?_
          · intro x hx
            rw [interior_Ioo] at hx
            exact (hdd_deriv x ⟨hx.1, lt_trans hx.2 hp0_lt⟩).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Ioo] at hx
            have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, lt_trans hx.2 hp0_lt⟩
            rw [(hdd_deriv x hx').deriv]
            have hprod_le : x * (1 - x) ≤ p₀ * (1 - p₀) := by nlinarith [hx.1, hx.2, hp0_lt]
            have hden : Real.log 2 * (x * (1 - x)) ≤ 1 / 8 := by
              have := mul_le_mul_of_nonneg_left hprod_le hlog2_pos.le
              rw [hp0_prod] at this
              have h8 : Real.log 2 * (1 / (8 * Real.log 2)) = 1 / 8 := by field_simp [hlog2_pos.ne']
              linarith
            have hinv : 8 ≤ 1 / (Real.log 2 * (x * (1 - x))) := by
              rw [le_div_iff₀ (mul_pos hlog2_pos (mul_pos hx.1 (by linarith [hx.2, hp0_lt])))]
              linarith
            linarith
        have hsec := secant_le_of_deriv_antitone (f := d) (a := 0) (b := p₀) hp0_pos
          (hd_cont.mono fun x hx => ⟨hx.1, le_trans hx.2 hp0_lt.le⟩)
          (fun x hx => (hd_deriv x ⟨hx.1, lt_trans hx.2 hp0_lt⟩).differentiableAt)
          (fun x hx y hy hxy => by
            rw [(hd_deriv x ⟨hx.1, lt_trans hx.2 hp0_lt⟩).deriv,
              (hd_deriv y ⟨hy.1, lt_trans hy.2 hp0_lt⟩).deriv]
            exact hdd_anti_lo hx hy hxy)
          hq.1 hqle
        have hd0 : d 0 = 0 := by simp [d, binaryEntropy, negPLogP, log2]
        rw [hd0] at hsec
        nlinarith [mul_nonneg hq.1 hd_p0_nonneg]
      · have h := hd_anti_hi ⟨hqge, hq.2⟩ ⟨hp0_lt.le, le_rfl⟩ hq.2
        linarith [hd_half]
    dsimp only [d] at hd_nonneg
    linarith
  rcases le_total p (1 / 2) with hple | hpge
  · exact hmain p ⟨hp0, hple⟩
  · have h := hmain (1 - p) ⟨by linarith, by linarith⟩
    rw [binaryEntropy_one_sub] at h
    have hmul : 4 * (1 - p) * (1 - (1 - p)) = 4 * p * (1 - p) := by ring
    rwa [hmul] at h

/-- **Universal Independent-Bernoulli Sum-Entropy Inequality**:
    for independent `B ~ Bern(p)` and `R ~ Bern(q)`,
    `H(B + R) ≤ 1 + (1/4) h(p) + (1/4) h(q)`. -/
theorem indep_bernoulli_sum_entropy_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negPLogP ((1 - p) * (1 - q)) + negPLogP (p * (1 - q) + (1 - p) * q) + negPLogP (p * q) ≤
      1 + (1 / 4 : ℝ) * binaryEntropy p + (1 / 4 : ℝ) * binaryEntropy q := by
  set u := (1 - p) * (1 - q)
  set v := p * q
  set α := p * (1 - q) + (1 - p) * q
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) (by linarith)
  have hv0 : 0 ≤ v := mul_nonneg hp0 hq0
  have hα0 : 0 ≤ α := add_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg (by linarith) hq0)
  have hsum : u + α + v = 1 := by dsimp only [u, α, v]; ring
  have hα1 : α ≤ 1 := by linarith
  have hbin_α : binaryEntropy α ≤ 1 := InfoTheory.Known.binaryEntropy_le_one hα0 hα1
  have hgroup : negPLogP u + negPLogP α + negPLogP v ≤ 1 + 2 * Real.sqrt (u * v) := by
    by_cases hs0 : u + v ≤ 0
    · have hu' : u = 0 := by linarith
      have hv' : v = 0 := by linarith
      have hα' : α = 1 := by linarith
      simp only [hu', hv', hα', negPLogP, le_refl, ↓reduceIte, not_le.mpr one_pos,
        show log2 1 = 0 by simp [log2], mul_zero, add_zero, Real.sqrt_zero]
      norm_num
    · have hspos : 0 < u + v := lt_of_not_ge hs0
      set s := u + v
      set r := v / s
      have hr0 : 0 ≤ r := div_nonneg hv0 hspos.le
      have hr1 : r ≤ 1 := (div_le_one hspos).mpr (by linarith)
      have hscale : ∀ x : ℝ, 0 ≤ x → negPLogP x = (x / s) * negPLogP s + s * negPLogP (x / s) := by
        intro x hx0
        by_cases hx : x ≤ 0
        · have hx' : x = 0 := le_antisymm hx hx0; simp [hx', negPLogP]
        · have hxpos : 0 < x := lt_of_not_ge hx
          have hqpos : 0 < x / s := div_pos hxpos hspos
          simp only [negPLogP, not_le.mpr hxpos, not_le.mpr hspos, not_le.mpr hqpos, ↓reduceIte]
          rw [log2_div_pos hxpos hspos]; field_simp [hspos.ne']; ring
      have hcomp : u / s = 1 - r := by
        have hne : u + v ≠ 0 := hspos.ne'
        dsimp only [r, s]; field_simp [hne]; ring
      have hadd : negPLogP u + negPLogP α + negPLogP v = binaryEntropy α + s * binaryEntropy r := by
        rw [hscale u hu0, hscale v hv0, hcomp]
        unfold binaryEntropy
        have hs_eq : s = 1 - α := by dsimp only [s]; linarith
        rw [← hs_eq]
        have h1 : (1 - r) + r = 1 := by ring
        linear_combination h1 * negPLogP s
      have hlemA := binaryEntropy_le_two_sqrt hr0 hr1
      have hsqrt_eq : s * (2 * Real.sqrt (r * (1 - r))) = 2 * Real.sqrt (u * v) := by
        have h1 : r * (1 - r) = (u * v) / s ^ 2 := by
          rw [← hcomp]; dsimp only [r]; field_simp [hspos.ne']
        rw [h1, Real.sqrt_div (mul_nonneg hu0 hv0), Real.sqrt_sq hspos.le]
        field_simp [hspos.ne']
      have hs_mul : s * binaryEntropy r ≤ 2 * Real.sqrt (u * v) := by
        calc s * binaryEntropy r ≤ s * (2 * Real.sqrt (r * (1 - r))) :=
              mul_le_mul_of_nonneg_left hlemA hspos.le
          _ = 2 * Real.sqrt (u * v) := hsqrt_eq
      linarith
  have hamgm : 2 * Real.sqrt (u * v) ≤ p * (1 - p) + q * (1 - q) := by
    have huv : u * v = (p * (1 - p)) * (q * (1 - q)) := by dsimp only [u, v]; ring
    rw [huv, Real.sqrt_mul (mul_nonneg hp0 (by linarith))]
    have hsq := sq_nonneg (Real.sqrt (p * (1 - p)) - Real.sqrt (q * (1 - q)))
    have h1 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp0 (by linarith))
    have h2 : Real.sqrt (q * (1 - q)) ^ 2 = q * (1 - q) := Real.sq_sqrt (mul_nonneg hq0 (by linarith))
    nlinarith
  have hBp := four_mul_le_binaryEntropy hp0 hp1
  have hBq := four_mul_le_binaryEntropy hq0 hq1
  linarith

end InfoTheory.Solutions.RelayChannelSupport.ChongMotani
