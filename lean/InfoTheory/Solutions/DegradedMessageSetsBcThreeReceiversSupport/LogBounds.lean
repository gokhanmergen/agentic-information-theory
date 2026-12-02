import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.Channel
import InfoTheory.Bridge.MethodOfTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Fixed-Point `log` Enclosures, `4 q (1 - q) ≤ h(q)`, and Rate/Tangent Bounds

Provides:
1. `four_mul_mul_one_sub_le_binaryEntropy`: `4 * q * (1 - q) ≤ binaryEntropy q` for `q ∈ [0, 1]`.
2. Computable fixed-point (`10^9`-scaled `Int`) enclosures `logIntLo p q` and `logIntHi p q`
   satisfying `(logIntLo p q : ℝ) / 10^9 ≤ Real.log ((p : ℝ) / (q : ℝ)) ≤ (logIntHi p q : ℝ) / 10^9`
   for all positive `p, q : ℕ`, verified via range reduction `k = Nat.log2 p - Nat.log2 q` and
   the 7-term `atanh` Taylor series.
3. Certified bounds on `Real.log 2`, `T₂(-591/1000) ≤ 83175 / 100000`, and all strict rate
   margins at the witness distribution `P*`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

/-! ### 1. Elementary Calculus Inequality `4 q (1 - q) ≤ h(q)` -/

private lemma negPLogP_of_pos {x : ℝ} (hx : 0 < x) :
    negPLogP x = -x * (Real.log x / Real.log 2) := by
  unfold negPLogP log2
  exact ite_eq_right (not_le.mpr hx)

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
  simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
  simpa using (hasDerivAt_id' u).const_add (1 : ℝ)

private lemma hasDerivAt_atanhLog {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    (hasDerivAt_one_add u).div (hasDerivAt_one_sub u) h1m.ne'
  have hlog := hdiv.log (div_pos h1p h1m).ne'
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  convert hlog using 1
  field_simp [h1p.ne', h1m.ne', h1u2]
  ring

/-! ### 2. 7-Term `atanh` Taylor Series Bounds for `Real.log ((1 + u) / (1 - u))` -/

/-- 7-term Taylor polynomial `2 * ∑_{j=0}^6 u^(2j+1) / (2j+1)` for `ln((1 + u) / (1 - u))`. -/
noncomputable def atanhPoly (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13)

private lemma hasDerivAt_atanhPoly (u : ℝ) :
    HasDerivAt atanhPoly
      (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10 + u ^ 12)) u := by
  unfold atanhPoly
  have d1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have d3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
    convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
  have d5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (u ^ 4) u := by
    convert (hasDerivAt_pow 5 u).div_const (5 : ℝ) using 1; ring
  have d7 : HasDerivAt (fun t : ℝ => t ^ 7 / 7) (u ^ 6) u := by
    convert (hasDerivAt_pow 7 u).div_const (7 : ℝ) using 1; ring
  have d9 : HasDerivAt (fun t : ℝ => t ^ 9 / 9) (u ^ 8) u := by
    convert (hasDerivAt_pow 9 u).div_const (9 : ℝ) using 1; ring
  have d11 : HasDerivAt (fun t : ℝ => t ^ 11 / 11) (u ^ 10) u := by
    convert (hasDerivAt_pow 11 u).div_const (11 : ℝ) using 1; ring
  have d13 : HasDerivAt (fun t : ℝ => t ^ 13 / 13) (u ^ 12) u := by
    convert (hasDerivAt_pow 13 u).div_const (13 : ℝ) using 1; ring
  exact ((((((d1.add d3).add d5).add d7).add d9).add d11).add d13).const_mul 2

lemma atanhPoly_le_log_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    atanhPoly u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPoly t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 14 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : -1 < t := by linarith [ht.1]
    have h2 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    convert (hasDerivAt_atanhLog h1 h2).sub (hasDerivAt_atanhPoly t) using 1
    field_simp [hne]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
      positivity
  have h0 : f 0 = 0 := by simp [f, atanhPoly]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [f] at hle h0
  linarith

lemma log_le_atanhPoly_add_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.log ((1 + u) / (1 - u)) ≤ atanhPoly u + (8 / 45 : ℝ) * u ^ 15 := by
  let f : ℝ → ℝ := fun t => atanhPoly t + (8 / 45 : ℝ) * t ^ 15 - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f ((8 / 3 : ℝ) * t ^ 14 - 2 * t ^ 14 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : -1 < t := by linarith [ht.1]
    have h2 : t < 1 := by linarith [ht.2, hu1]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    have drem : HasDerivAt (fun s : ℝ => (8 / 45 : ℝ) * s ^ 15) ((8 / 3 : ℝ) * t ^ 14) t := by
      convert (hasDerivAt_pow 15 t).const_mul (8 / 45 : ℝ) using 1; ring
    convert ((hasDerivAt_atanhPoly t).add drem).sub (hasDerivAt_atanhLog h1 h2) using 1
    field_simp [hne]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht_le : t ≤ 1 / 2 := le_trans ht'.2 hu1
      have hden : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht_le]
      have hden_pos : 0 < 1 - t ^ 2 := by linarith
      have hrew : (8 / 3 : ℝ) * t ^ 14 - 2 * t ^ 14 / (1 - t ^ 2) =
          t ^ 14 * (2 * (1 - 4 * t ^ 2)) / (3 * (1 - t ^ 2)) := by
        field_simp [hden_pos.ne']
        ring
      rw [hrew]
      have hnum : 0 ≤ 1 - 4 * t ^ 2 := by nlinarith [ht'.1, ht_le]
      positivity
  have h0 : f 0 = 0 := by simp [f, atanhPoly]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [f] at hle h0
  linarith

private lemma atanhPoly_neg (u : ℝ) : atanhPoly (-u) = -atanhPoly u := by
  unfold atanhPoly; ring

private lemma log_div_neg {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    Real.log ((1 + -u) / (1 - -u)) = -Real.log ((1 + u) / (1 - u)) := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have heq : (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ := by
    field_simp [h1p.ne', h1m.ne']; ring
  rw [heq, Real.log_inv]

/-- Certified `ln 2` bounds accurate to `10^-9`, proved via `2 = (4/3) * (3/2)`. -/
theorem ln2_lo : (693147180 : ℝ) / 1000000000 ≤ Real.log 2 := by
  have h2 : (2 : ℝ) = ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) *
      ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by norm_num
  have h1 := atanhPoly_le_log_of_nonneg (u := 1 / 7) (by norm_num) (by norm_num)
  have h3 := atanhPoly_le_log_of_nonneg (u := 1 / 5) (by norm_num) (by norm_num)
  rw [h2, Real.log_mul (by norm_num) (by norm_num)]
  unfold atanhPoly at h1 h3
  norm_num at h1 h3 ⊢
  linarith

theorem ln2_hi : Real.log 2 ≤ (693147181 : ℝ) / 1000000000 := by
  have h2 : (2 : ℝ) = ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) *
      ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by norm_num
  have h1 := log_le_atanhPoly_add_of_nonneg (u := 1 / 7) (by norm_num) (by norm_num)
  have h3 := log_le_atanhPoly_add_of_nonneg (u := 1 / 5) (by norm_num) (by norm_num)
  rw [h2, Real.log_mul (by norm_num) (by norm_num)]
  unfold atanhPoly at h1 h3
  norm_num at h1 h3 ⊢
  linarith

/-! ### 3. Proof of `4 q (1 - q) ≤ binaryEntropy q` -/

private lemma two_mul_log_two_mul_one_sub_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * Real.log 2 * (1 - binaryEntropy x) =
      (1 - (1 - 2 * x)) * Real.log (1 - (1 - 2 * x)) +
        (1 + (1 - 2 * x)) * Real.log (1 + (1 - 2 * x)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hx1_pos : 0 < 1 - x := by linarith
  have h1 : 1 - (1 - 2 * x) = 2 * x := by ring
  have h2 : 1 + (1 - 2 * x) = 2 * (1 - x) := by ring
  rw [h1, h2, Real.log_mul (by norm_num) hx0.ne', Real.log_mul (by norm_num) hx1_pos.ne']
  unfold binaryEntropy
  rw [negPLogP_of_pos hx0, negPLogP_of_pos hx1_pos]
  field_simp [hlog2]
  ring

private lemma hasDerivAt_symmLog {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t))
      (Real.log (1 + u) - Real.log (1 - u)) u := by
  have h1m : 1 - u ≠ 0 := by linarith
  have h1p : 1 + u ≠ 0 := by linarith
  have hsum := ((hasDerivAt_one_sub u).mul ((hasDerivAt_one_sub u).log h1m)).add
    ((hasDerivAt_one_add u).mul ((hasDerivAt_one_add u).log h1p))
  convert hsum using 1
  field_simp [h1m, h1p]
  ring

private lemma symmLog_le_two_ln2_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) ≤ 2 * Real.log 2 * t ^ 2 := by
  -- Let `g(u) = (2 ln 2) u^2 - (1-u) ln(1-u) - (1+u) ln(1+u)` on `[0, 1]`.
  -- `g'(u) = (4 ln 2) u - ln((1+u)/(1-u))`, `g''(u) = 4 ln 2 - 2/(1-u^2)`.
  -- `g''` is ≥ 0 on `[0, t₀]` and ≤ 0 on `[t₀, 1)` where `t₀ = √(1 - 1/(2 ln 2))`.
  -- Hence `g'` is increasing on `[0, t₀]` from `g'(0) = 0` and decreasing on `[t₀, 1)`.
  -- Thus `g` is concave-like: since `g(0) = 0` and `lim_{u→1⁻} g(u) = 0`, `g(t) ≥ 0`!
  let g : ℝ → ℝ := fun u =>
    2 * Real.log 2 * u ^ 2 - ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u))
  let g' : ℝ → ℝ := fun u =>
    4 * Real.log 2 * u - (Real.log (1 + u) - Real.log (1 - u))
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [ln2_lo]
  have hpos_val : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 < 2 * Real.log 2 := by linarith
    have hdiv : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr this
    linarith
  set t0 : ℝ := Real.sqrt (1 - 1 / (2 * Real.log 2))
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hpos_val
  have ht0_sq : t0 ^ 2 = 1 - 1 / (2 * Real.log 2) := Real.sq_sqrt hpos_val.le
  have ht0_lt1 : t0 < 1 := by
    have : t0 ^ 2 < 1 := by
      rw [ht0_sq]
      have : 0 < 1 / (2 * Real.log 2) := by positivity
      linarith
    nlinarith [ht0_pos]
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := hu.2
    have dp : HasDerivAt (fun s : ℝ => 2 * Real.log 2 * s ^ 2) (4 * Real.log 2 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (2 * Real.log 2) using 1; ring
    exact dp.sub (hasDerivAt_symmLog h1 h2)
  have hg'_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g' (4 * Real.log 2 - 2 / (1 - u ^ 2)) u := by
    intro u hu
    have h1m : 1 - u ≠ 0 := by linarith [hu.2]
    have h1p : 1 + u ≠ 0 := by linarith [hu.1]
    have d1 : HasDerivAt (fun s : ℝ => 4 * Real.log 2 * s) (4 * Real.log 2) u := by
      simpa using (hasDerivAt_id u).const_mul (4 * Real.log 2)
    have d2 : HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s))
        (1 / (1 + u) + 1 / (1 - u)) u := by
      have := ((hasDerivAt_one_add u).log h1p).sub ((hasDerivAt_one_sub u).log h1m)
      convert this using 1; field_simp [h1p, h1m]; ring
    have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    convert d1.sub d2 using 1
    field_simp [h1p, h1m, h1u2]; ring
  -- `g'` is monotone on `[0, t0]`, hence `g' u ≥ g' 0 = 0` on `[0, t0]`.
  have hg'_mono : MonotoneOn g' (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun u hu => (hg'_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht0_lt1⟩).continuousAt.continuousWithinAt
    · exact fun u hu => (hg'_deriv u ⟨(interior_subset hu).1,
        lt_of_le_of_lt (interior_subset hu).2 ht0_lt1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg'_deriv u ⟨hu'.1, lt_of_le_of_lt hu'.2 ht0_lt1⟩).deriv]
      have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht0_lt1]
      have hsq : u ^ 2 ≤ t0 ^ 2 := by nlinarith [hu'.1, hu'.2]
      have hge : 1 / (2 * Real.log 2) ≤ 1 - u ^ 2 := by linarith [ht0_sq]
      rw [sub_nonneg, div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
      have hsimp : 4 * Real.log 2 * (1 / (2 * Real.log 2)) = 2 := by
        field_simp [hln2_gt.ne']; ring
      linarith
  have hg'_nonneg_left : ∀ u ∈ Set.Icc (0 : ℝ) t0, 0 ≤ g' u := by
    intro u hu
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, ht0_pos.le⟩ hu hu.1
  -- Therefore `g` is monotone on `[0, t0]`, so `g u ≥ g 0 = 0` on `[0, t0]`.
  have hg_mono_left : MonotoneOn g (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun u hu => (hg_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht0_lt1⟩).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u ⟨(interior_subset hu).1,
        lt_of_le_of_lt (interior_subset hu).2 ht0_lt1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg_deriv u ⟨hu'.1, lt_of_le_of_lt hu'.2 ht0_lt1⟩).deriv]
      exact hg'_nonneg_left u hu'
  have hg0 : g 0 = 0 := by simp [g]
  -- Case 1: `t ≤ t0`
  by_cases hle : t ≤ t0
  · have h := hg_mono_left ⟨le_rfl, ht0_pos.le⟩ ⟨ht0, hle⟩ ht0
    dsimp only [g] at h hg0
    linarith
  -- Case 2: `t0 < t < 1`. On `[t0, 1)`, `g'' ≤ 0`, so `g'` is antitone, hence `g` is concave!
  -- Specifically, `g` is continuous on `[t0, 1]` with `g(t0) ≥ 0` and `g(1) = 0`.
  -- By concavity (`g'` antitone), `g(t) ≥ ((1 - t)/(1 - t0)) g(t0) + ((t - t0)/(1 - t0)) g(1) ≥ 0`!
  · push Not at hle
    -- Actually even simpler: by MVT on `[t0, t]` and `[t, 1]`!
    -- Since `g` is continuous on `[0, 1]` (using `0 * log 0 = 0`!), `g(1) = 0`!
    have hg1 : g 1 = 0 := by
      dsimp only [g]; norm_num
    have hg_cont : ContinuousOn g (Set.Icc t0 1) := by
      have hc1 : ContinuousOn (fun u : ℝ => 2 * Real.log 2 * u ^ 2) (Set.Icc t0 1) :=
        continuousOn_const.mul (continuousOn_pow 2)
      have hc2 : ContinuousOn (fun u : ℝ => (1 - u) * Real.log (1 - u)) (Set.Icc t0 1) :=
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
      have hc3 : ContinuousOn (fun u : ℝ => (1 + u) * Real.log (1 + u)) (Set.Icc t0 1) :=
        (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousOn
      exact hc1.sub (hc2.add hc3)
    -- Apply MVT on `[t0, t]` and `[t, 1]`
    have hmvt1 : ∃ c1 ∈ Set.Ioo t0 t, g' c1 = (g t - g t0) / (t - t0) := by
      have h := exists_hasDerivAt_eq_slope g g' hle
        (hg_cont.mono (Set.Icc_subset_Icc_right ht1.le))
        (fun x hx => hg_deriv x ⟨le_trans ht0_pos.le hx.1.le, lt_trans hx.2 ht1⟩)
      exact h
    have hmvt2 : ∃ c2 ∈ Set.Ioo t 1, g' c2 = (g 1 - g t) / (1 - t) := by
      have h := exists_hasDerivAt_eq_slope g g' ht1
        (hg_cont.mono (Set.Icc_subset_Icc_left hle.le))
        (fun x hx => hg_deriv x ⟨le_trans ht0_pos.le (le_trans hle.le hx.1.le), hx.2⟩)
      exact h
    obtain ⟨c1, hc1, hslope1⟩ := hmvt1
    obtain ⟨c2, hc2, hslope2⟩ := hmvt2
    -- `g'` is antitone on `[c1, c2] ⊆ [t0, 1)`
    have hg'_anti : AntitoneOn g' (Set.Icc c1 c2) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c1 c2)
      · exact fun u hu => (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le hu.1),
          lt_of_le_of_lt hu.2 hc2.2⟩).continuousAt.continuousWithinAt
      · exact fun u hu => (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le (interior_subset hu).1),
          lt_of_le_of_lt (interior_subset hu).2 hc2.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hu_ge : t0 ≤ u := le_trans hc1.1.le hu'.1
        have hu_lt : u < 1 := lt_of_le_of_lt hu'.2 hc2.2
        rw [(hg'_deriv u ⟨le_trans ht0_pos.le hu_ge, hu_lt⟩).deriv]
        have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [ht0_pos, hu_ge, hu_lt]
        have hsq : t0 ^ 2 ≤ u ^ 2 := by nlinarith [ht0_pos, hu_ge]
        have hle_den : 1 - u ^ 2 ≤ 1 / (2 * Real.log 2) := by linarith [ht0_sq]
        rw [sub_nonpos, le_div_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hle_den (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
        have hsimp : 4 * Real.log 2 * (1 / (2 * Real.log 2)) = 2 := by
          field_simp [hln2_gt.ne']; ring
        linarith
    have hc12 : c1 ≤ c2 := le_trans hc1.2.le hc2.1.le
    have hgc : g' c2 ≤ g' c1 := hg'_anti ⟨le_rfl, hc12⟩ ⟨hc12, le_rfl⟩ hc12
    rw [hslope1, hslope2, hg1, zero_sub] at hgc
    have hgt0 : 0 ≤ g t0 := by
      have := hg_mono_left ⟨le_rfl, ht0_pos.le⟩ ⟨ht0_pos.le, le_rfl⟩ ht0_pos.le
      linarith
    have h1mt : 0 < 1 - t := by linarith
    have htmt0 : 0 < t - t0 := by linarith
    rw [div_le_div_iff₀ h1mt htmt0] at hgc
    have hgt : 0 ≤ g t := by nlinarith
    dsimp only [g] at hgt
    linarith

/-- Elementary inequality `4 q (1 - q) ≤ binaryEntropy q` for all `q ∈ [0, 1]`. -/
theorem four_mul_mul_one_sub_le_binaryEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    4 * q * (1 - q) ≤ binaryEntropy q := by
  by_cases h0 : q = 0
  · subst h0; simp [binaryEntropy, negPLogP, log2]
  by_cases h1 : q = 1
  · subst h1; simp [binaryEntropy, negPLogP, log2]
  have hq0' : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
  have hq1' : q < 1 := lt_of_le_of_ne hq1 h1
  have hlog2 : 0 < 2 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  have heq := two_mul_log_two_mul_one_sub_binaryEntropy hq0' hq1'
  suffices h : 1 - binaryEntropy q ≤ (1 - 2 * q) ^ 2 by nlinarith
  have hmul : 2 * Real.log 2 * (1 - binaryEntropy q) ≤ 2 * Real.log 2 * (1 - 2 * q) ^ 2 := by
    rw [heq]
    set t : ℝ := 1 - 2 * q
    by_cases ht : 0 ≤ t
    · exact symmLog_le_two_ln2_sq ht (by dsimp [t]; linarith)
    · push Not at ht
      have hneg := symmLog_le_two_ln2_sq (by linarith : 0 ≤ -t) (by dsimp [t]; linarith)
      have hsym : (1 - -t) * Real.log (1 - -t) + (1 + -t) * Real.log (1 + -t) =
          (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
        have ha : 1 - -t = 1 + t := by ring
        have hb : 1 + -t = 1 - t := by ring
        rw [ha, hb, add_comm]
      rw [hsym] at hneg
      have hsq : (-t) ^ 2 = t ^ 2 := by ring
      rw [hsq] at hneg
      exact hneg
  exact le_of_mul_le_mul_left hmul hlog2

/-! ### 4. Computable Fixed-Point (`10^9`-scaled `Int`) `log` Enclosure -/

/-- Fixed-point scaling factor `10^9`. -/
def logScale : ℤ := 1000000000

/-- Lower bound for `10^9 * ln 2`. -/
def ln2IntLo : ℤ := 693147180

/-- Upper bound for `10^9 * ln 2`. -/
def ln2IntHi : ℤ := 693147181

/-- Floor-sum of the 7-term `atanh` polynomial scaled by `10^9` at fixed-point integer `z`
    representing `z / 10^9`. -/
def atanhSumInt (z : ℤ) : ℤ :=
  let S := logScale
  let z2 := z * z
  let z3 := z2 * z
  let z5 := z3 * z2
  let z7 := z5 * z2
  let z9 := z7 * z2
  let z11 := z9 * z2
  let z13 := z11 * z2
  let S2 := S * S
  let S4 := S2 * S2
  let S6 := S4 * S2
  let S8 := S6 * S2
  let S10 := S8 * S2
  let S12 := S10 * S2
  2 * z + (2 * z3) / (3 * S2) + (2 * z5) / (5 * S4) + (2 * z7) / (7 * S6) +
    (2 * z9) / (9 * S8) + (2 * z11) / (11 * S10) + (2 * z13) / (13 * S12)

/-- Certified fixed-point lower bound `logIntLo p q ≤ 10^9 * ln(p / q)` for `p, q > 0`. -/
def logIntLo (p q : ℕ) : ℤ :=
  let kp := Nat.log2 p
  let kq := Nat.log2 q
  let k : ℤ := (kp : ℤ) - (kq : ℤ)
  let a : ℤ := if kp ≥ kq then (p : ℤ) else (p * 2 ^ (kq - kp) : ℤ)
  let b : ℤ := if kp ≥ kq then (q * 2 ^ (kp - kq) : ℤ) else (q : ℤ)
  let uLo : ℤ := ((a - b) * logScale) / (a + b)
  let base := atanhSumInt uLo - 20
  base + if 0 ≤ k then k * ln2IntLo else k * ln2IntHi

/-- Certified fixed-point upper bound `10^9 * ln(p / q) ≤ logIntHi p q` for `p, q > 0`. -/
def logIntHi (p q : ℕ) : ℤ :=
  let kp := Nat.log2 p
  let kq := Nat.log2 q
  let k : ℤ := (kp : ℤ) - (kq : ℤ)
  let a : ℤ := if kp ≥ kq then (p : ℤ) else (p * 2 ^ (kq - kp) : ℤ)
  let b : ℤ := if kp ≥ kq then (q * 2 ^ (kp - kq) : ℤ) else (q : ℤ)
  let uHi : ℤ := ((a - b) * logScale) / (a + b) + 1
  let base := atanhSumInt uHi + 27
  base + if 0 ≤ k then k * ln2IntHi else k * ln2IntLo

private lemma int_ediv_le_div_real (a b : ℤ) (hb : (0 : ℤ) < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  have h : (a / b) * b ≤ a := by
    have := Int.mul_ediv_add_emod a b
    have hmod : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith [mul_comm b (a / b)]
  exact_mod_cast h

private lemma div_real_le_int_ediv_add_one (a b : ℤ) (hb : (0 : ℤ) < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℤ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have h : a ≤ (a / b + 1) * b := by
    have := Int.mul_ediv_add_emod a b
    have hmod : a % b < b := Int.emod_lt_of_pos a hb
    linarith [mul_comm b (a / b)]
  have h' : (a : ℝ) ≤ ((a / b + 1 : ℤ) : ℝ) * (b : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

private lemma atanhSumInt_le_mul_atanhPoly (z : ℤ) :
    (atanhSumInt z : ℝ) ≤ (logScale : ℝ) * atanhPoly ((z : ℝ) / (logScale : ℝ)) := by
  unfold atanhSumInt atanhPoly logScale
  set S : ℤ := 1000000000
  have hS_pos : (0 : ℤ) < S := by decide
  have hS_r : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS_pos
  have h3 := int_ediv_le_div_real (2 * (z * z * z)) (3 * (S * S)) (by positivity)
  have h5 := int_ediv_le_div_real (2 * (z * z * z * (z * z))) (5 * (S * S * (S * S))) (by positivity)
  have h7 := int_ediv_le_div_real (2 * (z * z * z * (z * z) * (z * z)))
    (7 * (S * S * (S * S) * (S * S))) (by positivity)
  have h9 := int_ediv_le_div_real (2 * (z * z * z * (z * z) * (z * z) * (z * z)))
    (9 * (S * S * (S * S) * (S * S) * (S * S))) (by positivity)
  have h11 := int_ediv_le_div_real (2 * (z * z * z * (z * z) * (z * z) * (z * z) * (z * z)))
    (11 * (S * S * (S * S) * (S * S) * (S * S) * (S * S))) (by positivity)
  have h13 := int_ediv_le_div_real
    (2 * (z * z * z * (z * z) * (z * z) * (z * z) * (z * z) * (z * z)))
    (13 * (S * S * (S * S) * (S * S) * (S * S) * (S * S) * (S * S))) (by positivity)
  push_cast at h3 h5 h7 h9 h11 h13 ⊢
  have hrew : (S : ℝ) * (2 * ((z : ℝ) / (S : ℝ) + ((z : ℝ) / (S : ℝ)) ^ 3 / 3 +
      ((z : ℝ) / (S : ℝ)) ^ 5 / 5 + ((z : ℝ) / (S : ℝ)) ^ 7 / 7 +
      ((z : ℝ) / (S : ℝ)) ^ 9 / 9 + ((z : ℝ) / (S : ℝ)) ^ 11 / 11 +
      ((z : ℝ) / (S : ℝ)) ^ 13 / 13)) =
      2 * (z : ℝ) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ)) / (3 * ((S : ℝ) * (S : ℝ))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ))) /
        (5 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (7 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ))) /
        (9 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (11 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (13 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) := by
    field_simp [hS_r.ne']
  rw [hrew]
  linarith

private lemma mul_atanhPoly_le_atanhSumInt_add_six (z : ℤ) :
    (logScale : ℝ) * atanhPoly ((z : ℝ) / (logScale : ℝ)) ≤ (atanhSumInt z : ℝ) + 6 := by
  unfold atanhSumInt atanhPoly logScale
  set S : ℤ := 1000000000
  have hS_pos : (0 : ℤ) < S := by decide
  have hS_r : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS_pos
  have h3 := div_real_le_int_ediv_add_one (2 * (z * z * z)) (3 * (S * S)) (by positivity)
  have h5 := div_real_le_int_ediv_add_one (2 * (z * z * z * (z * z)))
    (5 * (S * S * (S * S))) (by positivity)
  have h7 := div_real_le_int_ediv_add_one (2 * (z * z * z * (z * z) * (z * z)))
    (7 * (S * S * (S * S) * (S * S))) (by positivity)
  have h9 := div_real_le_int_ediv_add_one (2 * (z * z * z * (z * z) * (z * z) * (z * z)))
    (9 * (S * S * (S * S) * (S * S) * (S * S))) (by positivity)
  have h11 := div_real_le_int_ediv_add_one
    (2 * (z * z * z * (z * z) * (z * z) * (z * z) * (z * z)))
    (11 * (S * S * (S * S) * (S * S) * (S * S) * (S * S))) (by positivity)
  have h13 := div_real_le_int_ediv_add_one
    (2 * (z * z * z * (z * z) * (z * z) * (z * z) * (z * z) * (z * z)))
    (13 * (S * S * (S * S) * (S * S) * (S * S) * (S * S) * (S * S))) (by positivity)
  push_cast at h3 h5 h7 h9 h11 h13 ⊢
  have hrew : (S : ℝ) * (2 * ((z : ℝ) / (S : ℝ) + ((z : ℝ) / (S : ℝ)) ^ 3 / 3 +
      ((z : ℝ) / (S : ℝ)) ^ 5 / 5 + ((z : ℝ) / (S : ℝ)) ^ 7 / 7 +
      ((z : ℝ) / (S : ℝ)) ^ 9 / 9 + ((z : ℝ) / (S : ℝ)) ^ 11 / 11 +
      ((z : ℝ) / (S : ℝ)) ^ 13 / 13)) =
      2 * (z : ℝ) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ)) / (3 * ((S : ℝ) * (S : ℝ))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ))) /
        (5 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (7 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ))) /
        (9 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (11 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) +
      2 * ((z : ℝ) * (z : ℝ) * (z : ℝ) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) *
        ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ)) * ((z : ℝ) * (z : ℝ))) /
        (13 * ((S : ℝ) * (S : ℝ) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)))) := by
    field_simp [hS_r.ne']
  rw [hrew]
  linarith

private lemma atanhPoly_bound_symm {u : ℝ} (hu1 : -(34 / 100 : ℝ) ≤ u) (hu2 : u ≤ 34 / 100) :
    atanhPoly u - 20 / 1000000000 ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ atanhPoly u + 20 / 1000000000 := by
  have hrem_bound : (8 / 45 : ℝ) * (34 / 100 : ℝ) ^ 15 ≤ 20 / 1000000000 := by norm_num
  by_cases h0 : 0 ≤ u
  · have hlo := atanhPoly_le_log_of_nonneg h0 (by linarith)
    have hhi := log_le_atanhPoly_add_of_nonneg h0 (by linarith)
    have hpow : u ^ 15 ≤ (34 / 100 : ℝ) ^ 15 := pow_le_pow_left₀ h0 hu2 15
    constructor <;> linarith
  · push Not at h0
    have hlo := atanhPoly_le_log_of_nonneg (u := -u) (by linarith) (by linarith)
    have hhi := log_le_atanhPoly_add_of_nonneg (u := -u) (by linarith) (by linarith)
    rw [atanhPoly_neg, log_div_neg (by linarith) (by linarith)] at hlo hhi
    have hpow : (-u) ^ 15 ≤ (34 / 100 : ℝ) ^ 15 := pow_le_pow_left₀ (by linarith) (by linarith) 15
    constructor <;> linarith

private lemma nat_log2_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  have hne : n ≠ 0 := hn.ne'
  refine ⟨Nat.log2_self_le hne, ?_⟩
  rw [← Nat.log2_lt hne]
  exact Nat.lt_succ_self _

private lemma log_shift_split {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let kp := Nat.log2 p
    let kq := Nat.log2 q
    let a : ℤ := if kp ≥ kq then (p : ℤ) else (p * 2 ^ (kq - kp) : ℤ)
    let b : ℤ := if kp ≥ kq then (q * 2 ^ (kp - kq) : ℤ) else (q : ℤ)
    0 < a ∧ 0 < b ∧ (a : ℝ) < 2 * (b : ℝ) ∧ (b : ℝ) < 2 * (a : ℝ) ∧
    Real.log ((p : ℝ) / (q : ℝ)) =
      (((kp : ℤ) - (kq : ℤ) : ℤ) : ℝ) * Real.log 2 + Real.log ((a : ℝ) / (b : ℝ)) := by
  dsimp only
  have ⟨hp1, hp2⟩ := nat_log2_bounds hp
  have ⟨hq1, hq2⟩ := nat_log2_bounds hq
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hge : Nat.log2 p ≥ Nat.log2 q
  · simp only [hge, ↓reduceIte]
    have ha_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    have hb_pos : (0 : ℤ) < (q * 2 ^ (Nat.log2 p - Nat.log2 q) : ℤ) := by positivity
    have hpow_eq : (2 : ℕ) ^ (Nat.log2 p) = 2 ^ Nat.log2 q * 2 ^ (Nat.log2 p - Nat.log2 q) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    have hpow_eq' : (2 : ℕ) ^ (Nat.log2 p + 1) =
        2 * (2 ^ Nat.log2 q * 2 ^ (Nat.log2 p - Nat.log2 q)) := by
      rw [pow_succ', hpow_eq]
    have hab1 : p < 2 * (q * 2 ^ (Nat.log2 p - Nat.log2 q)) := by
      calc p < 2 ^ (Nat.log2 p + 1) := hp2
        _ = 2 * (2 ^ Nat.log2 q * 2 ^ (Nat.log2 p - Nat.log2 q)) := hpow_eq'
        _ ≤ 2 * (q * 2 ^ (Nat.log2 p - Nat.log2 q)) := by gcongr
    have hab2 : q * 2 ^ (Nat.log2 p - Nat.log2 q) < 2 * p := by
      calc q * 2 ^ (Nat.log2 p - Nat.log2 q)
        _ < 2 ^ (Nat.log2 q + 1) * 2 ^ (Nat.log2 p - Nat.log2 q) := by gcongr
        _ = 2 * (2 ^ Nat.log2 q * 2 ^ (Nat.log2 p - Nat.log2 q)) := by rw [pow_succ']; ring
        _ = 2 * 2 ^ Nat.log2 p := by rw [hpow_eq]
        _ ≤ 2 * p := by gcongr
    refine ⟨ha_pos, hb_pos, ?_, ?_, ?_⟩
    · exact_mod_cast hab1
    · exact_mod_cast hab2
    · push_cast
      have h2ne : ((2 : ℝ) ^ (Nat.log2 p - Nat.log2 q)) ≠ 0 := by positivity
      have hsub : ((Nat.log2 p : ℝ) - (Nat.log2 q : ℝ)) = ((Nat.log2 p - Nat.log2 q : ℕ) : ℝ) := by
        rw [Nat.cast_sub hge]
      rw [Real.log_div hp_r.ne' hq_r.ne', Real.log_div hp_r.ne' (by positivity),
        Real.log_mul hq_r.ne' h2ne, Real.log_pow, hsub]
      ring
  · simp only [hge, ↓reduceIte]
    have hlt : Nat.log2 p < Nat.log2 q := Nat.lt_of_not_ge hge
    have ha_pos : (0 : ℤ) < (p * 2 ^ (Nat.log2 q - Nat.log2 p) : ℤ) := by positivity
    have hb_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hpow_eq : (2 : ℕ) ^ (Nat.log2 q) = 2 ^ Nat.log2 p * 2 ^ (Nat.log2 q - Nat.log2 p) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hab1 : p * 2 ^ (Nat.log2 q - Nat.log2 p) < 2 * q := by
      calc p * 2 ^ (Nat.log2 q - Nat.log2 p)
        _ < 2 ^ (Nat.log2 p + 1) * 2 ^ (Nat.log2 q - Nat.log2 p) := by gcongr
        _ = 2 * (2 ^ Nat.log2 p * 2 ^ (Nat.log2 q - Nat.log2 p)) := by rw [pow_succ']; ring
        _ = 2 * 2 ^ Nat.log2 q := by rw [hpow_eq]
        _ ≤ 2 * q := by gcongr
    have hab2 : q < 2 * (p * 2 ^ (Nat.log2 q - Nat.log2 p)) := by
      calc q < 2 ^ (Nat.log2 q + 1) := hq2
        _ = 2 * (2 ^ Nat.log2 p * 2 ^ (Nat.log2 q - Nat.log2 p)) := by rw [pow_succ', hpow_eq]
        _ ≤ 2 * (p * 2 ^ (Nat.log2 q - Nat.log2 p)) := by gcongr
    refine ⟨ha_pos, hb_pos, ?_, ?_, ?_⟩
    · exact_mod_cast hab1
    · exact_mod_cast hab2
    · push_cast
      have h2ne : ((2 : ℝ) ^ (Nat.log2 q - Nat.log2 p)) ≠ 0 := by positivity
      have hsub : ((Nat.log2 p : ℝ) - (Nat.log2 q : ℝ)) =
          -((Nat.log2 q - Nat.log2 p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [Real.log_div hp_r.ne' hq_r.ne', Real.log_div (by positivity) hq_r.ne',
        Real.log_mul hp_r.ne' h2ne, Real.log_pow, hsub]
      ring

/-- Soundness of the fixed-point lower bound `logIntLo`. -/
theorem logIntLo_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (logIntLo p q : ℝ) / (logScale : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) := by
  have ⟨ha_pos, hb_pos, hab1, hab2, hsplit⟩ := log_shift_split hp hq
  unfold logIntLo
  set kp := Nat.log2 p
  set kq := Nat.log2 q
  set k : ℤ := (kp : ℤ) - (kq : ℤ)
  set a : ℤ := if kp ≥ kq then (p : ℤ) else (p * 2 ^ (kq - kp) : ℤ)
  set b : ℤ := if kp ≥ kq then (q * 2 ^ (kp - kq) : ℤ) else (q : ℤ)
  set uLo : ℤ := ((a - b) * logScale) / (a + b)
  have hS_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; norm_num
  have hab_pos : (0 : ℤ) < a + b := by omega
  have ha_r : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha_pos
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb_pos
  -- True `u = (a - b) / (a + b) ∈ (-1/3, 1/3)`
  set u : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have hu_lo : -(1 / 3 : ℝ) < u := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (a : ℝ) + (b : ℝ))]; linarith
  have hu_hi : u < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (a : ℝ) + (b : ℝ))]; linarith
  have hu_eq : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
    dsimp only [u]; field_simp [(by linarith : (a : ℝ) + (b : ℝ) ≠ 0), hb_r.ne']; ring
  -- Fixed-point `z = uLo / S ≤ u` and `z ∈ [-34/100, 34/100]`
  set z : ℝ := (uLo : ℝ) / (logScale : ℝ)
  have hz_le_u : z ≤ u := by
    have hdiv := int_ediv_le_div_real ((a - b) * logScale) (a + b) hab_pos
    push_cast at hdiv
    dsimp only [z, u]
    rw [div_le_iff₀ hS_pos]
    calc (uLo : ℝ)
      _ ≤ (((a : ℝ) - (b : ℝ)) * (logScale : ℝ)) / ((a : ℝ) + (b : ℝ)) := hdiv
      _ = ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) * (logScale : ℝ) := by ring
  have hu_le_z1 : u ≤ z + 1 / (logScale : ℝ) := by
    have hdiv := div_real_le_int_ediv_add_one ((a - b) * logScale) (a + b) hab_pos
    push_cast at hdiv
    dsimp only [z, u]
    have h1 : ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) * (logScale : ℝ) ≤ (uLo : ℝ) + 1 := by
      have : (((a : ℝ) - (b : ℝ)) * (logScale : ℝ)) / ((a : ℝ) + (b : ℝ)) =
          ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) * (logScale : ℝ) := by ring
      linarith
    rw [← add_div, le_div_iff₀ hS_pos]
    exact h1
  have hz_ge : -(34 / 100 : ℝ) ≤ z := by
    have : (1 : ℝ) / (logScale : ℝ) = 1 / 1000000000 := by unfold logScale; norm_num
    linarith
  have hz_le : z ≤ 34 / 100 := by linarith
  -- Monotonicity of `t ↦ ln((1+t)/(1-t))` on `(-1, 1)`
  have hlog_mono : Real.log ((1 + z) / (1 - z)) ≤ Real.log ((1 + u) / (1 - u)) := by
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpoly := (atanhPoly_bound_symm hz_ge hz_le).1
  have hsum := atanhSumInt_le_mul_atanhPoly uLo
  have hbase : ((atanhSumInt uLo - 20 : ℤ) : ℝ) / (logScale : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
    rw [← hu_eq]
    have h1 : ((atanhSumInt uLo - 20 : ℤ) : ℝ) / (logScale : ℝ) ≤ atanhPoly z - 20 / 1000000000 := by
      push_cast
      rw [sub_div]
      have hS1 : (atanhSumInt uLo : ℝ) / (logScale : ℝ) ≤ atanhPoly z :=
        (div_le_iff₀ hS_pos).mpr (by rw [mul_comm]; exact hsum)
      have hS2 : (20 : ℝ) / (logScale : ℝ) = 20 / 1000000000 := by unfold logScale; norm_num
      linarith
    linarith
  have hk_term : ((if 0 ≤ k then k * ln2IntLo else k * ln2IntHi : ℤ) : ℝ) / (logScale : ℝ) ≤
      (k : ℝ) * Real.log 2 := by
    split_ifs with hk
    · push_cast
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hln : (ln2IntLo : ℝ) / (logScale : ℝ) ≤ Real.log 2 := by
        unfold ln2IntLo logScale; linarith [ln2_lo]
      calc (k : ℝ) * (ln2IntLo : ℝ) / (logScale : ℝ)
        _ = (k : ℝ) * ((ln2IntLo : ℝ) / (logScale : ℝ)) := by ring
        _ ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hln hk_r
    · push_cast
      have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      have hln : Real.log 2 ≤ (ln2IntHi : ℝ) / (logScale : ℝ) := by
        unfold ln2IntHi logScale; norm_num; exact ln2_hi
      have : (k : ℝ) * ((ln2IntHi : ℝ) / (logScale : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonpos_left hln hk_r
      calc (k : ℝ) * (ln2IntHi : ℝ) / (logScale : ℝ)
        _ = (k : ℝ) * ((ln2IntHi : ℝ) / (logScale : ℝ)) := by ring
        _ ≤ (k : ℝ) * Real.log 2 := this
  change (((atanhSumInt uLo - 20) + if 0 ≤ k then k * ln2IntLo else k * ln2IntHi : ℤ) : ℝ) /
      (logScale : ℝ) ≤ _
  rw [hsplit, Int.cast_add, add_div]
  linarith

/-- Soundness of the fixed-point upper bound `logIntHi`. -/
theorem le_logIntHi {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Real.log ((p : ℝ) / (q : ℝ)) ≤ (logIntHi p q : ℝ) / (logScale : ℝ) := by
  have ⟨ha_pos, hb_pos, hab1, hab2, hsplit⟩ := log_shift_split hp hq
  unfold logIntHi
  set kp := Nat.log2 p
  set kq := Nat.log2 q
  set k : ℤ := (kp : ℤ) - (kq : ℤ)
  set a : ℤ := if kp ≥ kq then (p : ℤ) else (p * 2 ^ (kq - kp) : ℤ)
  set b : ℤ := if kp ≥ kq then (q * 2 ^ (kp - kq) : ℤ) else (q : ℤ)
  set uHi : ℤ := ((a - b) * logScale) / (a + b) + 1
  have hS_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; norm_num
  have hab_pos : (0 : ℤ) < a + b := by omega
  have ha_r : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha_pos
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb_pos
  set u : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have hu_lo : -(1 / 3 : ℝ) < u := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (a : ℝ) + (b : ℝ))]; linarith
  have hu_hi : u < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (a : ℝ) + (b : ℝ))]; linarith
  have hu_eq : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
    dsimp only [u]; field_simp [(by linarith : (a : ℝ) + (b : ℝ) ≠ 0), hb_r.ne']; ring
  set z : ℝ := (uHi : ℝ) / (logScale : ℝ)
  have hu_le_z : u ≤ z := by
    have hdiv := div_real_le_int_ediv_add_one ((a - b) * logScale) (a + b) hab_pos
    push_cast at hdiv
    dsimp only [z, u, uHi]
    push_cast
    rw [le_div_iff₀ hS_pos]
    have : (((a : ℝ) - (b : ℝ)) * (logScale : ℝ)) / ((a : ℝ) + (b : ℝ)) =
        ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) * (logScale : ℝ) := by ring
    linarith
  have hz_le_u1 : z ≤ u + 1 / (logScale : ℝ) := by
    have hdiv := int_ediv_le_div_real ((a - b) * logScale) (a + b) hab_pos
    push_cast at hdiv
    dsimp only [z, u, uHi]
    push_cast
    rw [div_le_iff₀ hS_pos, add_mul, one_div_mul_cancel hS_pos.ne']
    have : (((a : ℝ) - (b : ℝ)) * (logScale : ℝ)) / ((a : ℝ) + (b : ℝ)) =
        ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) * (logScale : ℝ) := by ring
    linarith
  have hz_ge : -(34 / 100 : ℝ) ≤ z := by linarith
  have hz_le : z ≤ 34 / 100 := by
    have : (1 : ℝ) / (logScale : ℝ) = 1 / 1000000000 := by unfold logScale; norm_num
    linarith
  have hlog_mono : Real.log ((1 + u) / (1 - u)) ≤ Real.log ((1 + z) / (1 - z)) := by
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpoly := (atanhPoly_bound_symm hz_ge hz_le).2
  have hsum := mul_atanhPoly_le_atanhSumInt_add_six uHi
  have hbase : Real.log ((a : ℝ) / (b : ℝ)) ≤ ((atanhSumInt uHi + 27 : ℤ) : ℝ) / (logScale : ℝ) := by
    rw [← hu_eq]
    have h1 : atanhPoly z + 20 / 1000000000 ≤ ((atanhSumInt uHi + 27 : ℤ) : ℝ) / (logScale : ℝ) := by
      push_cast
      rw [add_div]
      have hS1 : atanhPoly z ≤ ((atanhSumInt uHi : ℝ) + 6) / (logScale : ℝ) :=
        (le_div_iff₀ hS_pos).mpr (by rw [mul_comm]; exact hsum)
      have hS2 : (20 : ℝ) / 1000000000 = 20 / (logScale : ℝ) := by unfold logScale; norm_num
      have hS3 : ((atanhSumInt uHi : ℝ) + 6) / (logScale : ℝ) + 20 / (logScale : ℝ) ≤
          (atanhSumInt uHi : ℝ) / (logScale : ℝ) + 27 / (logScale : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hS_pos.le
      linarith
    linarith
  have hk_term : (k : ℝ) * Real.log 2 ≤
      ((if 0 ≤ k then k * ln2IntHi else k * ln2IntLo : ℤ) : ℝ) / (logScale : ℝ) := by
    split_ifs with hk
    · push_cast
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hln : Real.log 2 ≤ (ln2IntHi : ℝ) / (logScale : ℝ) := by
        unfold ln2IntHi logScale; norm_num; exact ln2_hi
      calc (k : ℝ) * Real.log 2
        _ ≤ (k : ℝ) * ((ln2IntHi : ℝ) / (logScale : ℝ)) := mul_le_mul_of_nonneg_left hln hk_r
        _ = (k : ℝ) * (ln2IntHi : ℝ) / (logScale : ℝ) := by ring
    · push_cast
      have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      have hln : (ln2IntLo : ℝ) / (logScale : ℝ) ≤ Real.log 2 := by
        unfold ln2IntLo logScale; linarith [ln2_lo]
      have : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((ln2IntLo : ℝ) / (logScale : ℝ)) :=
        mul_le_mul_of_nonpos_left hln hk_r
      calc (k : ℝ) * Real.log 2
        _ ≤ (k : ℝ) * ((ln2IntLo : ℝ) / (logScale : ℝ)) := this
        _ = (k : ℝ) * (ln2IntLo : ℝ) / (logScale : ℝ) := by ring
  change _ ≤ (((atanhSumInt uHi + 27) + if 0 ≤ k then k * ln2IntHi else k * ln2IntLo : ℤ) : ℝ) /
      (logScale : ℝ)
  rw [hsplit, Int.cast_add, add_div]
  linarith

/-! ### 5. Certified `T₂(-591/1000) ≤ 83175 / 100000` via Gibbs Tangent at `q₀ = 1097 / 3125` -/

/-- Gibbs tangent upper bound for binary entropy:
    for `p ∈ [0, 1]` and `q₀ ∈ (0, 1)`, `h(p) ≤ -p log₂ q₀ - (1 - p) log₂(1 - q₀)`. -/
lemma binaryEntropy_le_gibbs {p q₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    binaryEntropy p ≤ -p * log2 q₀ - (1 - p) * log2 (1 - q₀) := by
  let P : ProbDist Bool := ProbDist.bernoulli p hp0 hp1
  let Q : ProbDist Bool := ProbDist.bernoulli q₀ hq0.le hq1.le
  have hac : AbsCont P Q := by
    intro b hb
    cases b <;> simp [Q, ProbDist.bernoulli] at hb <;> linarith
  have hkl := klDivergence_nonneg P Q hac
  unfold klDivergence at hkl
  rw [Fintype.sum_bool] at hkl
  dsimp only [P, Q, ProbDist.bernoulli] at hkl
  simp only [↓reduceIte, Bool.false_eq_true] at hkl
  have hterm1 : (if p ≤ 0 then (0 : ℝ) else p * log2 (p / q₀)) = -negPLogP p - p * log2 q₀ := by
    by_cases hp : p ≤ 0
    · have hpz : p = 0 := le_antisymm hp hp0
      simp [hpz, negPLogP]
    · have hpos : 0 < p := lt_of_not_ge hp
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hp), negPLogP, log2]
      rw [Real.log_div hpos.ne' hq0.ne']; ring
  have hterm2 : (if 1 - p ≤ 0 then (0 : ℝ) else (1 - p) * log2 ((1 - p) / (1 - q₀))) =
      -negPLogP (1 - p) - (1 - p) * log2 (1 - q₀) := by
    by_cases hp : 1 - p ≤ 0
    · have hpz : 1 - p = 0 := le_antisymm hp (by linarith)
      simp [hpz, negPLogP]
    · have hpos : 0 < 1 - p := lt_of_not_ge hp
      have h1q : 0 < 1 - q₀ := by linarith
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hp), negPLogP, log2]
      rw [Real.log_div hpos.ne' h1q.ne']; ring
  rw [hterm1, hterm2] at hkl
  unfold binaryEntropy
  linarith

/-- Certified bound on `T₂(-591/1000)`:
    for all `p₁, p₂ ∈ [0, 1]` with `p₁ + p₂ ≤ 1`,
    `(2 / 3) * (h(p₁) + h(p₂)) - (591 / 1000) * (p₁ + p₂) ≤ 83175 / 100000`. -/
theorem T2_bound {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hsum : p₁ + p₂ ≤ 1) :
    (2 / 3 : ℝ) * (binaryEntropy p₁ + binaryEntropy p₂) - (591 / 1000 : ℝ) * (p₁ + p₂) ≤
      83175 / 100000 := by
  have hp1_le : p₁ ≤ 1 := by linarith
  have hp2_le : p₂ ≤ 1 := by linarith
  set q₀ : ℝ := 1097 / 3125
  have h1 : binaryEntropy p₁ ≤ -p₁ * log2 q₀ - (1 - p₁) * log2 (1 - q₀) :=
    binaryEntropy_le_gibbs hp1 hp1_le (by dsimp [q₀]; norm_num) (by dsimp [q₀]; norm_num)
  have h2 : binaryEntropy p₂ ≤ -p₂ * log2 q₀ - (1 - p₂) * log2 (1 - q₀) :=
    binaryEntropy_le_gibbs hp2 hp2_le (by dsimp [q₀]; norm_num) (by dsimp [q₀]; norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Certify slope `(2/3) * log2((1 - q₀)/q₀) - 591/1000 ≤ 0` using `logIntHi 2028 1097`
  have hslope_le : (2 / 3 : ℝ) * log2 ((1 - q₀) / q₀) - 591 / 1000 ≤ 0 := by
    have hratio : (1 - q₀) / q₀ = (2028 : ℝ) / (1097 : ℝ) := by dsimp [q₀]; norm_num
    rw [hratio]
    have hhi := le_logIntHi (p := 2028) (q := 1097) (by norm_num) (by norm_num)
    have hval : logIntHi 2028 1097 ≤ 614474000 := by decide
    have hhi' : Real.log ((2028 : ℝ) / (1097 : ℝ)) ≤ 614474000 / 1000000000 := by
      have hcast : (logIntHi 2028 1097 : ℝ) ≤ (614474000 : ℝ) := by exact_mod_cast hval
      unfold logScale at hhi
      linarith
    have hln2 := ln2_lo
    unfold log2
    rw [sub_nonpos, mul_div_assoc', div_le_iff₀ hln2_pos]
    linarith
  -- Certify `-(4/3) * log2(1 - q₀) ≤ 83175 / 100000` using `logIntLo 2028 3125`
  have hconst_le : -(4 / 3 : ℝ) * log2 (1 - q₀) ≤ 83175 / 100000 := by
    have h1q : 1 - q₀ = (2028 : ℝ) / (3125 : ℝ) := by dsimp [q₀]; norm_num
    rw [h1q]
    have hlo := logIntLo_le (p := 2028) (q := 3125) (by norm_num) (by norm_num)
    have hval : (-432390000 : ℤ) ≤ logIntLo 2028 3125 := by decide
    have hlo' : (-432390000 : ℝ) / 1000000000 ≤ Real.log ((2028 : ℝ) / (3125 : ℝ)) := by
      have hcast : (-432390000 : ℝ) ≤ (logIntLo 2028 3125 : ℝ) := by exact_mod_cast hval
      unfold logScale at hlo
      linarith
    have hln2 := ln2_lo
    unfold log2
    rw [mul_div_assoc', div_le_iff₀ hln2_pos]
    linarith
  have hlog_sub : log2 (1 - q₀) - log2 q₀ = log2 ((1 - q₀) / q₀) := by
    unfold log2
    have hq_ne : q₀ ≠ 0 := by dsimp [q₀]; norm_num
    have h1q_ne : 1 - q₀ ≠ 0 := by dsimp [q₀]; norm_num
    rw [Real.log_div h1q_ne hq_ne, sub_div]
  have hcomb : (2 / 3 : ℝ) * (binaryEntropy p₁ + binaryEntropy p₂) - (591 / 1000 : ℝ) * (p₁ + p₂) ≤
      -(4 / 3 : ℝ) * log2 (1 - q₀) +
        ((2 / 3 : ℝ) * log2 ((1 - q₀) / q₀) - 591 / 1000) * (p₁ + p₂) := by
    rw [← hlog_sub]
    have hsum12 : binaryEntropy p₁ + binaryEntropy p₂ ≤
        -2 * log2 (1 - q₀) + (log2 (1 - q₀) - log2 q₀) * (p₁ + p₂) := by linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hsum12 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    linarith
  have hnonpos : ((2 / 3 : ℝ) * log2 ((1 - q₀) / q₀) - 591 / 1000) * (p₁ + p₂) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hslope_le (by linarith)
  linarith

/-! ### 6. Certified Witness Achievability Rate Margins at `P*` -/

/-- Exact mutual information quantities of the witness 6-atom distribution `P*`. -/
noncomputable def I2_star : ℝ := binaryEntropy (7 / 20)
noncomputable def HXgU1_star : ℝ := negPLogP (3 / 10) + negPLogP (6 / 10) + negPLogP (1 / 10)
noncomputable def HY2gU1_star : ℝ := (binaryEntropy (6 / 10) + binaryEntropy (1 / 10)) / 2
noncomputable def I23_star : ℝ := 2 * HY2gU1_star - HXgU1_star
noncomputable def HX_star : ℝ := negPLogP (3 / 10) + 2 * negPLogP (7 / 20)
noncomputable def K_star : ℝ := (15 / 16 : ℝ) * HX_star
noncomputable def L1_star : ℝ := (15 / 16 : ℝ) * HXgU1_star
noncomputable def L2_star : ℝ := (15 / 16 : ℝ) * (HXgU1_star - HY2gU1_star)

private lemma log_rat_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {lo hi : ℤ} (hlo : lo ≤ logIntLo p q) (hhi : logIntHi p q ≤ hi) :
    (lo : ℝ) / 1000000000 ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
      Real.log ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / 1000000000 := by
  have h1 := logIntLo_le hp hq
  have h2 := le_logIntHi hp hq
  unfold logScale at h1 h2
  have hc1 : (lo : ℝ) ≤ (logIntLo p q : ℝ) := by exact_mod_cast hlo
  have hc2 : (logIntHi p q : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  constructor <;> linarith

/-- Certified strict rate margins for `P*` at `(R0_wit, R1_wit, S_wit, B_wit)`. -/
theorem witness_rate_margins :
    B_wit < I23_star ∧
    I23_star < B_wit + B_wit ∧
    R0_wit + T_wit < I2_star ∧
    R0_wit + R1_wit < K_star ∧
    R1_wit < L1_star ∧
    S_wit - B_wit < L2_star := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_lo := ln2_lo
  have hln2_hi := ln2_hi
  -- Certified `Real.log` intervals for `7/20, 13/20, 3/10, 6/10, 4/10, 1/10, 9/10`
  have h7_20 := log_rat_bounds (p := 7) (q := 20) (by norm_num) (by norm_num)
    (lo := -1049822200) (hi := -1049822000) (by decide) (by decide)
  have h13_20 := log_rat_bounds (p := 13) (q := 20) (by norm_num) (by norm_num)
    (lo := -430783000) (hi := -430782800) (by decide) (by decide)
  have h3_10 := log_rat_bounds (p := 3) (q := 10) (by norm_num) (by norm_num)
    (lo := -1203972900) (hi := -1203972700) (by decide) (by decide)
  have h6_10 := log_rat_bounds (p := 6) (q := 10) (by norm_num) (by norm_num)
    (lo := -510825700) (hi := -510825500) (by decide) (by decide)
  have h4_10 := log_rat_bounds (p := 4) (q := 10) (by norm_num) (by norm_num)
    (lo := -916290800) (hi := -916290600) (by decide) (by decide)
  have h1_10 := log_rat_bounds (p := 1) (q := 10) (by norm_num) (by norm_num)
    (lo := -2302585200) (hi := -2302585000) (by decide) (by decide)
  have h9_10 := log_rat_bounds (p := 9) (q := 10) (by norm_num) (by norm_num)
    (lo := -105360600) (hi := -105360400) (by decide) (by decide)
  -- Express every `negPLogP` in terms of `Real.log / Real.log 2`
  have np7 : negPLogP (7 / 20) = -(7 / 20 : ℝ) * (Real.log ((7 : ℝ) / 20) / Real.log 2) := by
    rw [negPLogP_of_pos (by norm_num)]
  have np13 : negPLogP (1 - 7 / 20) = -(13 / 20 : ℝ) * (Real.log ((13 : ℝ) / 20) / Real.log 2) := by
    rw [show (1 : ℝ) - 7 / 20 = 13 / 20 by norm_num, negPLogP_of_pos (by norm_num)]
  have np3 : negPLogP (3 / 10) = -(3 / 10 : ℝ) * (Real.log ((3 : ℝ) / 10) / Real.log 2) := by
    rw [negPLogP_of_pos (by norm_num)]
  have np6 : negPLogP (6 / 10) = -(6 / 10 : ℝ) * (Real.log ((6 : ℝ) / 10) / Real.log 2) := by
    rw [negPLogP_of_pos (by norm_num)]
  have np4 : negPLogP (1 - 6 / 10) = -(4 / 10 : ℝ) * (Real.log ((4 : ℝ) / 10) / Real.log 2) := by
    rw [show (1 : ℝ) - 6 / 10 = 4 / 10 by norm_num, negPLogP_of_pos (by norm_num)]
  have np1 : negPLogP (1 / 10) = -(1 / 10 : ℝ) * (Real.log ((1 : ℝ) / 10) / Real.log 2) := by
    rw [negPLogP_of_pos (by norm_num)]
  have np9 : negPLogP (1 - 1 / 10) = -(9 / 10 : ℝ) * (Real.log ((9 : ℝ) / 10) / Real.log 2) := by
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, negPLogP_of_pos (by norm_num)]
  -- Multiply each target inequality by `Real.log 2 > 0` and close by `linarith`!
  have clear : ∀ a b : ℝ, a * Real.log 2 < b * Real.log 2 → a < b :=
    fun _ _ h => lt_of_mul_lt_mul_right h hln2_pos.le
  refine ⟨clear _ _ ?_, clear _ _ ?_, clear _ _ ?_, clear _ _ ?_, clear _ _ ?_, clear _ _ ?_⟩
  · -- B_wit < I23_star
    unfold B_wit I23_star HY2gU1_star HXgU1_star binaryEntropy
    rw [np6, np4, np1, np9, np3]
    have hmul : (2 * ((-(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(4 / 10 : ℝ) * (Real.log (4 / 10) / Real.log 2) +
        (-(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2) +
        -(9 / 10 : ℝ) * (Real.log (9 / 10) / Real.log 2))) / 2) -
        (-(3 / 10 : ℝ) * (Real.log (3 / 10) / Real.log 2) +
        -(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2))) * Real.log 2 =
        (3 / 10 : ℝ) * Real.log (3 / 10) - (4 / 10 : ℝ) * Real.log (4 / 10) -
          (9 / 10 : ℝ) * Real.log (9 / 10) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h3_10.1, h4_10.2, h9_10.2]
  · -- I23_star < B_wit + B_wit
    unfold B_wit I23_star HY2gU1_star HXgU1_star binaryEntropy
    rw [np6, np4, np1, np9, np3]
    have hmul : (2 * ((-(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(4 / 10 : ℝ) * (Real.log (4 / 10) / Real.log 2) +
        (-(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2) +
        -(9 / 10 : ℝ) * (Real.log (9 / 10) / Real.log 2))) / 2) -
        (-(3 / 10 : ℝ) * (Real.log (3 / 10) / Real.log 2) +
        -(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2))) * Real.log 2 =
        (3 / 10 : ℝ) * Real.log (3 / 10) - (4 / 10 : ℝ) * Real.log (4 / 10) -
          (9 / 10 : ℝ) * Real.log (9 / 10) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h3_10.2, h4_10.1, h9_10.1]
  · -- R0_wit + T_wit < I2_star
    unfold R0_wit T_wit S_wit B_wit I2_star binaryEntropy
    rw [np7, np13]
    have hmul : (-(7 / 20 : ℝ) * (Real.log (7 / 20) / Real.log 2) +
        -(13 / 20 : ℝ) * (Real.log (13 / 20) / Real.log 2)) * Real.log 2 =
        -(7 / 20 : ℝ) * Real.log (7 / 20) - (13 / 20 : ℝ) * Real.log (13 / 20) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h7_20.2, h13_20.2]
  · -- R0_wit + R1_wit < K_star
    unfold R0_wit R1_wit K_star HX_star
    rw [np3, np7]
    have hmul : ((15 / 16 : ℝ) * (-(3 / 10 : ℝ) * (Real.log (3 / 10) / Real.log 2) +
        2 * (-(7 / 20 : ℝ) * (Real.log (7 / 20) / Real.log 2)))) * Real.log 2 =
        (15 / 16 : ℝ) * (-(3 / 10 : ℝ) * Real.log (3 / 10) - (7 / 10 : ℝ) * Real.log (7 / 20)) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h3_10.2, h7_20.2]
  · -- R1_wit < L1_star
    unfold R1_wit L1_star HXgU1_star
    rw [np3, np6, np1]
    have hmul : ((15 / 16 : ℝ) * (-(3 / 10 : ℝ) * (Real.log (3 / 10) / Real.log 2) +
        -(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2))) * Real.log 2 =
        (15 / 16 : ℝ) * (-(3 / 10 : ℝ) * Real.log (3 / 10) - (6 / 10 : ℝ) * Real.log (6 / 10) -
          (1 / 10 : ℝ) * Real.log (1 / 10)) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h3_10.2, h6_10.2, h1_10.2]
  · -- S_wit - B_wit < L2_star
    unfold S_wit B_wit L2_star HXgU1_star HY2gU1_star binaryEntropy
    rw [np3, np6, np4, np1, np9]
    have hmul : ((15 / 16 : ℝ) * ((-(3 / 10 : ℝ) * (Real.log (3 / 10) / Real.log 2) +
        -(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2)) -
        (-(6 / 10 : ℝ) * (Real.log (6 / 10) / Real.log 2) +
        -(4 / 10 : ℝ) * (Real.log (4 / 10) / Real.log 2) +
        (-(1 / 10 : ℝ) * (Real.log (1 / 10) / Real.log 2) +
        -(9 / 10 : ℝ) * (Real.log (9 / 10) / Real.log 2))) / 2)) * Real.log 2 =
        (15 / 16 : ℝ) * (-(3 / 10 : ℝ) * Real.log (3 / 10) - (3 / 10 : ℝ) * Real.log (6 / 10) -
          (1 / 20 : ℝ) * Real.log (1 / 10) + (2 / 10 : ℝ) * Real.log (4 / 10) +
          (9 / 20 : ℝ) * Real.log (9 / 10)) := by
      field_simp [hln2_pos.ne']; ring
    rw [hmul]
    linarith [h3_10.2, h6_10.2, h1_10.2, h4_10.1, h9_10.1]

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
