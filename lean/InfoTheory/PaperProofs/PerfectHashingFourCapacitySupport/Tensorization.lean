import InfoTheory.Known.Entropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Theorem 2 (multi-letter tensorization and optimality of `W_{1/b}`)

For an integer `b ≥ 4` let `μ*_b = (b-2)/((b-1) log₂(b-1))`.

* `single_letter` — for every `r ∈ Δ_b`, `∑_a ψ_b(r_a) ≤ 1/b + κ_b ln b` where
  `ψ_b(t) = t² + κ_b (-t ln t)` and `κ_b = μ*_b ln 2`; this is `F_b(r) ≤ 0`.
* `tensorization_ineq` — eq. (tensor_ineq): for every law `q` on `[b]^k` with coordinate
  marginals `q_i`, `∑_i (‖q_i‖² - 1/b) ≤ μ*_b (k log₂ b - H(q))`.
* `channel_opt` / `channel_opt_ratio` — eq. (channel_opt): for every finite output alphabet `U`
  and every joint law of `(X, U)` with `X` uniform on `[b]^k`,
  `∑_i (E_U ‖P_{X_i|U}‖² - 1/b) ≤ μ*_b I(X; U)`.
* `channel_opt_equality` — equality for the memoryless channel `W_{1/b}^{⊗ k}`.

The proof of `F_b ≤ 0` follows the paper: `ψ_b` is concave on `[0, t₀]` and convex on `[t₀, 1]`
(`t₀ = κ_b/2 ≥ 1/b`); merging all coordinates above `t₀` into one (convexity) and averaging the
rest (Jensen) reduces to the one-dimensional function `h_b(x) = F_b(x, (1-x)/(b-1), …)`, which is
`≤ 0` on `[1/b, 1]` by the sign pattern of `h_b''`.
-/

open scoped BigOperators
open Real Set

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

namespace Tensorization

/-! ### Calculus helpers -/

lemma continuousOn_of_hasDerivAt' {f f' : ℝ → ℝ} {S : Set ℝ}
    (hd : ∀ x ∈ S, HasDerivAt f (f' x) x) : ContinuousOn f S :=
  fun x hx => (hd x hx).continuousAt.continuousWithinAt

lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {p q : ℝ} (hc : ContinuousOn f (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, f' x ≤ 0) :
    AntitoneOn f (Icc p q) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc p q) hc ?_ ?_
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact hn x hx

lemma monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {p q : ℝ} (hc : ContinuousOn f (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, 0 ≤ f' x) :
    MonotoneOn f (Icc p q) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q) hc ?_ ?_
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact hn x hx

lemma convexOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {p q : ℝ} (hc : ContinuousOn f (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hm : MonotoneOn f' (Ioo p q)) :
    ConvexOn ℝ (Icc p q) f := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc p q) hc ?_ ?_
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]; exact hm hx hy hxy

lemma concaveOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {p q : ℝ} (hc : ContinuousOn f (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hm : AntitoneOn f' (Ioo p q)) :
    ConcaveOn ℝ (Icc p q) f := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc p q) hc ?_ ?_
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]; exact hm hx hy hxy

/-! ### Two logarithm bounds from the series of `log (1 + 1/a)` -/

lemma two_mul_div_le_log {u : ℝ} (hu : 1 < u) : 2 * (u - 1) / (u + 1) ≤ log u := by
  have hu1 : 0 < u - 1 := by linarith
  have ha : 0 < 1 / (u - 1) := by positivity
  have hs := hasSum_log_one_add_inv ha
  have h1 : 1 + (1 / (u - 1))⁻¹ = u := by rw [one_div, inv_inv]; ring
  rw [h1] at hs
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have hy : 1 / (2 * (1 / (u - 1)) + 1) = (u - 1) / (u + 1) := by
    field_simp; ring
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, pow_one, hy] at h0
  calc 2 * (u - 1) / (u + 1) = 2 * 1 * ((u - 1) / (u + 1)) := by ring
    _ ≤ log u := h0

lemma log_le_sq_sub_one_div {u : ℝ} (hu : 1 < u) : log u ≤ (u ^ 2 - 1) / (2 * u) := by
  have hu1 : 0 < u - 1 := by linarith
  have ha : 0 < 1 / (u - 1) := by positivity
  have hs := hasSum_log_one_add_inv ha
  have h1 : 1 + (1 / (u - 1))⁻¹ = u := by rw [one_div, inv_inv]; ring
  rw [h1] at hs
  have hy : 1 / (2 * (1 / (u - 1)) + 1) = (u - 1) / (u + 1) := by
    field_simp; ring
  rw [hy] at hs
  set y := (u - 1) / (u + 1) with hydef
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hydef, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg y) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k : ℕ => ?_) hs hg
  · calc log u ≤ 2 * y * (1 - y ^ 2)⁻¹ := hle
      _ = (u ^ 2 - 1) / (2 * u) := by
        rw [hydef]
        have hu0 : u ≠ 0 := by linarith
        have hup : u + 1 ≠ 0 := by linarith
        have h4 : 1 - ((u - 1) / (u + 1)) ^ 2 = 4 * u / (u + 1) ^ 2 := by
          field_simp; ring
        rw [h4]
        field_simp
        ring
  · have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hk1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hp : y ^ (2 * k + 1) = y * (y ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
    rw [hp]
    have : 0 ≤ y * (y ^ 2) ^ k := by positivity
    nlinarith

/-! ### The constants `κ_b`, `t₀`, and the function `ψ_b` -/

/-- `κ_B = (B-2)/((B-1) ln(B-1))`; `μ*_b = κ_b ln 2`. -/
noncomputable def kap (B : ℝ) : ℝ := (B - 2) / ((B - 1) * log (B - 1))

lemma log_Bm1_pos {B : ℝ} (hB : 4 ≤ B) : 0 < log (B - 1) := log_pos (by linarith)

lemma kap_pos {B : ℝ} (hB : 4 ≤ B) : 0 < kap B := by
  have := log_Bm1_pos hB
  unfold kap
  exact div_pos (by linarith) (mul_pos (by linarith) this)

lemma kap_mul_log {B : ℝ} (hB : 4 ≤ B) : kap B * log (B - 1) = (B - 2) / (B - 1) := by
  have := (log_Bm1_pos hB).ne'
  have h1 : B - 1 ≠ 0 := by linarith
  unfold kap
  field_simp

/-- `2/B ≤ κ_B`, i.e. `t₀ = κ_B/2 ≥ 1/B` (equivalently `(B-1)/B² ≤ c_B`). -/
lemma two_div_le_kap {B : ℝ} (hB : 4 ≤ B) : 2 / B ≤ kap B := by
  have hL := log_Bm1_pos hB
  have hlog := log_le_sq_sub_one_div (u := B - 1) (by linarith)
  unfold kap
  rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) hL)]
  have h2 : 2 * (B - 1) * log (B - 1) ≤ 2 * (B - 1) * (((B - 1) ^ 2 - 1) / (2 * (B - 1))) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h3 : 2 * (B - 1) * (((B - 1) ^ 2 - 1) / (2 * (B - 1))) = (B - 2) * B := by
    have : B - 1 ≠ 0 := by linarith
    field_simp; ring
  nlinarith

/-- `κ_B ≤ B/(2(B-1))`, i.e. `c_B ≤ 1/4`. -/
lemma kap_le {B : ℝ} (hB : 4 ≤ B) : kap B ≤ B / (2 * (B - 1)) := by
  have hL := log_Bm1_pos hB
  have hlog := two_mul_div_le_log (u := B - 1) (by linarith)
  have hlog' : 2 * (B - 2) / B ≤ log (B - 1) := by
    have e1 : B - 1 - 1 = B - 2 := by ring
    have e2 : B - 1 + 1 = B := by ring
    rw [e1, e2] at hlog; exact hlog
  unfold kap
  rw [div_le_div_iff₀ (mul_pos (by linarith) hL) (by linarith)]
  have h1 : (2 * (B - 2) / B) * B = 2 * (B - 2) := by field_simp
  have h2 : (2 * (B - 2) / B) * (B * (B - 1)) ≤ log (B - 1) * (B * (B - 1)) :=
    mul_le_mul_of_nonneg_right hlog' (by nlinarith)
  nlinarith

/-- `ψ(t) = t² + κ (-t ln t)`. -/
noncomputable def psiT (κ t : ℝ) : ℝ := t ^ 2 + κ * negMulLog t

lemma continuous_psiT (κ : ℝ) : Continuous (psiT κ) := by
  unfold psiT
  exact (continuous_pow 2).add (continuous_const.mul continuous_negMulLog)

/-- `ψ'(t) = 2t + κ(-ln t - 1)` for `t ≠ 0`. -/
noncomputable def dpsi (κ t : ℝ) : ℝ := 2 * t + κ * (-log t - 1)

lemma hasDerivAt_psiT (κ : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (psiT κ) (dpsi κ t) t := by
  have h1 := hasDerivAt_pow 2 t
  have h2 := (hasDerivAt_negMulLog ht).const_mul κ
  have h3 := h1.add h2
  unfold psiT dpsi
  convert h3 using 1
  push_cast; ring

lemma hasDerivAt_dpsi (κ : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (dpsi κ) (2 - κ / t) t := by
  have h1 := ((hasDerivAt_id t).const_mul 2)
  have h2 := (((hasDerivAt_log ht).neg).sub_const 1).const_mul κ
  have h3 := h1.add h2
  unfold dpsi
  convert h3 using 1
  · ext s; simp
  · simp; ring

/-- `ψ` is concave on `[0, κ/2]`. -/
lemma psiT_concaveOn {κ : ℝ} (_hκ : 0 < κ) : ConcaveOn ℝ (Icc 0 (κ / 2)) (psiT κ) := by
  refine concaveOn_Icc_of_hasDerivAt (continuous_psiT κ).continuousOn
    (fun x hx => hasDerivAt_psiT κ hx.1.ne') ?_
  intro x hx y hy hxy
  have hd : ∀ z ∈ Icc x y, HasDerivAt (dpsi κ) (2 - κ / z) z :=
    fun z hz => hasDerivAt_dpsi κ (lt_of_lt_of_le hx.1 hz.1).ne'
  have hanti := antitoneOn_Icc_of_hasDerivAt (continuousOn_of_hasDerivAt' hd)
    (fun z hz => hd z (Ioo_subset_Icc_self hz)) (fun z hz => by
      have hz0 : 0 < z := lt_trans hx.1 hz.1
      have hzk : z < κ / 2 := lt_trans hz.2 hy.2
      rw [sub_nonpos, le_div_iff₀ hz0]; linarith)
  exact hanti (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

/-- `ψ` is convex on `[κ/2, 1]`. -/
lemma psiT_convexOn {κ : ℝ} (hκ : 0 < κ) : ConvexOn ℝ (Icc (κ / 2) 1) (psiT κ) := by
  refine convexOn_Icc_of_hasDerivAt (continuous_psiT κ).continuousOn
    (fun x hx => hasDerivAt_psiT κ (lt_trans (by positivity) hx.1).ne') ?_
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1]
  have hd : ∀ z ∈ Icc x y, HasDerivAt (dpsi κ) (2 - κ / z) z :=
    fun z hz => hasDerivAt_dpsi κ (lt_of_lt_of_le hx0 hz.1).ne'
  have hmono := monotoneOn_Icc_of_hasDerivAt (continuousOn_of_hasDerivAt' hd)
    (fun z hz => hd z (Ioo_subset_Icc_self hz)) (fun z hz => by
      have hz0 : 0 < z := lt_trans hx0 hz.1
      have hzk : κ / 2 < z := lt_trans hx.1 hz.1
      rw [sub_nonneg, div_le_iff₀ hz0]; linarith)
  exact hmono (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

/-! ### The one-dimensional function `h_b` -/

/-- `h_B(x) = ψ(x) + (B-1) ψ((1-x)/(B-1)) - (1/B + κ_B ln B)`. -/
noncomputable def hT (B x : ℝ) : ℝ :=
  psiT (kap B) x + (B - 1) * psiT (kap B) ((1 - x) / (B - 1)) - (1 / B + kap B * log B)

/-- `h_B'(x)`. -/
noncomputable def gT (B x : ℝ) : ℝ :=
  2 * x - 2 * (1 - x) / (B - 1) - kap B * (log x - log (1 - x) + log (B - 1))

/-- `h_B''(x)`. -/
noncomputable def gT' (B x : ℝ) : ℝ := 2 + 2 / (B - 1) - kap B / x - kap B / (1 - x)

lemma continuous_hT (B : ℝ) : Continuous (hT B) := by
  unfold hT
  refine ((continuous_psiT _).add (continuous_const.mul ((continuous_psiT _).comp ?_))).sub
    continuous_const
  exact (continuous_const.sub continuous_id).div_const _

lemma hasDerivAt_hT {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (hT B) (gT B x) x := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hy : (1 - x) / (B - 1) ≠ 0 := div_ne_zero (by linarith) hB1
  have hin : HasDerivAt (fun x => (1 - x) / (B - 1)) (-1 / (B - 1)) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).div_const (B - 1)
  have h1 := hasDerivAt_psiT (kap B) hx0.ne'
  have h2 := ((hasDerivAt_psiT (kap B) hy).comp x hin).const_mul (B - 1)
  have h3 := (h1.add h2).sub_const (1 / B + kap B * log B)
  refine h3.congr_deriv ?_
  unfold gT dpsi
  rw [log_div (by linarith) hB1]
  field_simp
  ring

lemma hasDerivAt_gT {B x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (gT B) (gT' B x) x := by
  have h1x : (1 - x) ≠ 0 := by linarith
  have hl1 := hasDerivAt_log hx0.ne'
  have hl2 := (hasDerivAt_log h1x).comp x ((hasDerivAt_id x).const_sub 1)
  have hlin := ((hasDerivAt_id x).const_mul 2).sub
      ((((hasDerivAt_id x).const_sub 1).const_mul 2).div_const (B - 1))
  have h3 := hlin.sub (((hl1.sub hl2).add_const (log (B - 1))).const_mul (kap B))
  refine h3.congr_deriv ?_
  unfold gT'
  field_simp
  ring

lemma gT'_mul {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 < x) (hx1 : x < 1) :
    gT' B x * (x * (1 - x)) =
      2 * B / (B - 1) * (x * (1 - x) - kap B * (B - 1) / (2 * B)) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hB0 : B ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  unfold gT'
  field_simp
  ring

lemma hT_one_div {B : ℝ} (hB : 4 ≤ B) : hT B (1 / B) = 0 := by
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hy : (1 - 1 / B) / (B - 1) = 1 / B := by field_simp
  unfold hT psiT
  rw [hy]
  simp only [negMulLog, one_div, log_inv]
  field_simp
  ring

lemma hT_one_sub {B : ℝ} (hB : 4 ≤ B) : hT B (1 - 1 / B) = 0 := by
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hy : (1 - (1 - 1 / B)) / (B - 1) = 1 / (B * (B - 1)) := by field_simp; ring
  have hx : 1 - 1 / B = (B - 1) / B := by field_simp
  have hk := kap_mul_log hB
  unfold hT psiT
  rw [hy, hx]
  simp only [negMulLog]
  rw [log_div hB1 hB0, one_div, log_inv, log_mul hB0 hB1]
  have key : (B - 1) / B * ((B - 1) / B) - (B - 1) / B * (log (B - 1) - log B) * kap B +
      (B - 1) * ((B * (B - 1))⁻¹ ^ 2 + kap B * (-(B * (B - 1))⁻¹ * -(log B + log (B - 1)))) -
      (1 / B + kap B * log B) =
      (B - 2) ^ 2 / (B * (B - 1)) - (B - 2) / B * (kap B * log (B - 1)) := by
    field_simp; ring
  rw [hk] at key
  have : (B - 2) ^ 2 / (B * (B - 1)) - (B - 2) / B * ((B - 2) / (B - 1)) = 0 := by
    field_simp; ring
  rw [← this, ← key]
  ring

lemma gT_one_div {B : ℝ} (hB : 4 ≤ B) : gT B (1 / B) = 0 := by
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hx : 1 - 1 / B = (B - 1) / B := by field_simp
  unfold gT
  rw [hx, log_div hB1 hB0, one_div, log_inv]
  field_simp
  ring

lemma gT_one_sub {B : ℝ} (hB : 4 ≤ B) : gT B (1 - 1 / B) = 0 := by
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hx : 1 - 1 / B = (B - 1) / B := by field_simp
  have hx' : 1 - (B - 1) / B = 1 / B := by field_simp; ring
  have hk := kap_mul_log hB
  unfold gT
  rw [hx, hx', log_div hB1 hB0, one_div, log_inv]
  have key : 2 * ((B - 1) / B) - 2 * B⁻¹ / (B - 1) -
      kap B * (log (B - 1) - log B - -log B + log (B - 1)) =
      2 * ((B - 1) / B) - 2 * B⁻¹ / (B - 1) - 2 * (kap B * log (B - 1)) := by ring
  rw [key, hk]
  field_simp
  ring

/-- **The one-dimensional inequality**: `h_B(x) ≤ 0` on `[1/B, 1]` for every real `B ≥ 4`. -/
theorem hT_nonpos {B : ℝ} (hB : 4 ≤ B) {x : ℝ} (hx1 : 1 / B ≤ x) (hx2 : x ≤ 1) : hT B x ≤ 0 := by
  have hB0 : 0 < B := by linarith
  have hBq : 1 / B ≤ 1 / 4 := by rw [div_le_div_iff₀ hB0 (by norm_num)]; linarith
  have hBp : 0 < 1 / B := one_div_pos.2 hB0
  set κ := kap B with hκdef
  have hκ := kap_pos hB
  set cc := κ * (B - 1) / (2 * B) with hccdef
  have hc1 : (B - 1) / B ^ 2 ≤ cc := by
    have h := two_div_le_kap hB
    rw [hccdef, le_div_iff₀ (by linarith)]
    have : (B - 1) / B ^ 2 * (2 * B) = 2 / B * (B - 1) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hc2 : cc ≤ 1 / 4 := by
    have h := kap_le hB
    rw [hccdef, div_le_iff₀ (by linarith)]
    have : B / (2 * (B - 1)) * (B - 1) = 1 / 4 * (2 * B) := by
      have : B - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hc0 : 0 < cc := div_pos (mul_pos hκ (by linarith)) (by linarith)
  set s := Real.sqrt (1 - 4 * cc) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 * cc := Real.sq_sqrt (by linarith)
  have hs1 : s < 1 := by nlinarith
  set r1 := (1 - s) / 2 with hr1def
  set r2 := (1 + s) / 2 with hr2def
  have hfac : ∀ z : ℝ, z * (1 - z) - cc = -((z - r1) * (z - r2)) := by
    intro z; rw [hr1def, hr2def]; linear_combination (-1 / 4 : ℝ) * hs2
  have hr12 : r1 ≤ r2 := by rw [hr1def, hr2def]; linarith
  have hr2half : 1 / 2 ≤ r2 := by rw [hr2def]; linarith
  have h1B : 1 / B ≤ r1 := by
    by_contra hcon
    push Not at hcon
    have hval : (1 / B) * (1 - 1 / B) = (B - 1) / B ^ 2 := by field_simp
    have h1 := hfac (1 / B)
    have h2 : 0 < (1 / B - r1) * (r2 - 1 / B) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hr2B : r2 ≤ 1 - 1 / B := by
    have : r1 + r2 = 1 := by rw [hr1def, hr2def]; ring
    linarith
  have hr1pos : 0 < r1 := lt_of_lt_of_le hBp h1B
  have hr2lt : r2 < 1 := by linarith
  -- sign of `h''`
  have hneg : ∀ z, 0 < z → z < 1 → (z ≤ r1 ∨ r2 ≤ z) → gT' B z ≤ 0 := by
    intro z hz0 hz1 hz
    have hm := gT'_mul hB hz0 hz1
    have hzz : 0 < z * (1 - z) := mul_pos hz0 (by linarith)
    have hle : z * (1 - z) - cc ≤ 0 := by
      rw [hfac z]
      rcases hz with h | h
      · have : 0 ≤ (z - r1) * (z - r2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
      · have : 0 ≤ (z - r1) * (z - r2) := mul_nonneg (by linarith) (by linarith)
        linarith
    have hB1 : 0 < 2 * B / (B - 1) := by apply div_pos <;> linarith
    have : gT' B z * (z * (1 - z)) ≤ 0 := by
      rw [hm, ← hccdef]; exact mul_nonpos_of_nonneg_of_nonpos hB1.le hle
    by_contra hc; push Not at hc
    have := mul_pos hc hzz; linarith
  have hpos : ∀ z, r1 ≤ z → z ≤ r2 → 0 ≤ gT' B z := by
    intro z hz1 hz2
    have hz0 : 0 < z := lt_of_lt_of_le hr1pos hz1
    have hz1' : z < 1 := lt_of_le_of_lt hz2 hr2lt
    have hm := gT'_mul hB hz0 hz1'
    have hzz : 0 < z * (1 - z) := mul_pos hz0 (by linarith)
    have hge : 0 ≤ z * (1 - z) - cc := by
      rw [hfac z]
      have : (z - r1) * (z - r2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hB1 : 0 < 2 * B / (B - 1) := by apply div_pos <;> linarith
    have : 0 ≤ gT' B z * (z * (1 - z)) := by
      rw [hm, ← hccdef]; exact mul_nonneg hB1.le hge
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc hzz; linarith
  have hdg : ∀ z, 0 < z → z < 1 → HasDerivAt (gT B) (gT' B z) z :=
    fun z h0 h1 => hasDerivAt_gT h0 h1
  have hdh : ∀ z, 0 < z → z < 1 → HasDerivAt (hT B) (gT B z) z :=
    fun z h0 h1 => hasDerivAt_hT hB h0 h1
  -- Region (a): `[1/B, r1]`
  have hA : ∀ z ∈ Icc (1 / B) r1, hT B z ≤ 0 := by
    have hcont : ContinuousOn (gT B) (Icc (1 / B) r1) :=
      continuousOn_of_hasDerivAt' fun z hz =>
        hdg z (lt_of_lt_of_le hBp hz.1) (by linarith [hz.2])
    have hg_anti := antitoneOn_Icc_of_hasDerivAt hcont
      (fun z hz => hdg z (lt_trans hBp hz.1) (by linarith [hz.2]))
      (fun z hz => hneg z (lt_trans hBp hz.1) (by linarith [hz.2]) (Or.inl hz.2.le))
    have hg_nonpos : ∀ z ∈ Icc (1 / B) r1, gT B z ≤ 0 := fun z hz =>
      (hg_anti (left_mem_Icc.2 h1B) hz hz.1).trans_eq (gT_one_div hB)
    have hh_anti := antitoneOn_Icc_of_hasDerivAt (continuous_hT B).continuousOn
      (fun z hz => hdh z (lt_trans hBp hz.1) (by linarith [hz.2]))
      (fun z hz => hg_nonpos z (Ioo_subset_Icc_self hz))
    exact fun z hz => (hh_anti (left_mem_Icc.2 h1B) hz hz.1).trans_eq (hT_one_div hB)
  -- Region (b): `[r2, 1 - 1/B]`
  have hBreg : ∀ z ∈ Icc r2 (1 - 1 / B), hT B z ≤ 0 := by
    have hcont : ContinuousOn (gT B) (Icc r2 (1 - 1 / B)) :=
      continuousOn_of_hasDerivAt' fun z hz =>
        hdg z (by linarith [hz.1]) (by linarith [hz.2])
    have hg_anti := antitoneOn_Icc_of_hasDerivAt hcont
      (fun z hz => hdg z (by linarith [hz.1]) (by linarith [hz.2]))
      (fun z hz => hneg z (by linarith [hz.1]) (by linarith [hz.2]) (Or.inr hz.1.le))
    have hg_nonneg : ∀ z ∈ Icc r2 (1 - 1 / B), 0 ≤ gT B z := fun z hz =>
      (gT_one_sub hB).symm.le.trans (hg_anti hz (right_mem_Icc.2 hr2B) hz.2)
    have hh_mono := monotoneOn_Icc_of_hasDerivAt (continuous_hT B).continuousOn
      (fun z hz => hdh z (by linarith [hz.1]) (by linarith [hz.2]))
      (fun z hz => hg_nonneg z (Ioo_subset_Icc_self hz))
    exact fun z hz => (hh_mono hz (right_mem_Icc.2 hr2B) hz.2).trans_eq (hT_one_sub hB)
  -- Region (c): `[1 - 1/B, 1]`
  have hC : ∀ z ∈ Icc (1 - 1 / B) 1, hT B z ≤ 0 := by
    have hg_nonpos : ∀ z ∈ Ioo (1 - 1 / B) 1, gT B z ≤ 0 := by
      intro z hz
      have hcont : ContinuousOn (gT B) (Icc (1 - 1 / B) z) :=
        continuousOn_of_hasDerivAt' fun w hw =>
          hdg w (by linarith [hw.1]) (by linarith [hw.2, hz.2])
      have hg_anti := antitoneOn_Icc_of_hasDerivAt hcont
        (fun w hw => hdg w (by linarith [hw.1]) (by linarith [hw.2, hz.2]))
        (fun w hw => hneg w (by linarith [hw.1]) (by linarith [hw.2, hz.2])
          (Or.inr (by linarith [hw.1])))
      exact (hg_anti (left_mem_Icc.2 hz.1.le) (right_mem_Icc.2 hz.1.le) hz.1.le).trans_eq
        (gT_one_sub hB)
    have hh_anti := antitoneOn_Icc_of_hasDerivAt (continuous_hT B).continuousOn
      (fun z hz => hdh z (by linarith [hz.1]) hz.2) hg_nonpos
    exact fun z hz => (hh_anti (left_mem_Icc.2 (by linarith)) hz hz.1).trans_eq (hT_one_sub hB)
  -- Region (d): `[r1, r2]` by convexity
  have hD : ∀ z ∈ Icc r1 r2, hT B z ≤ 0 := by
    have hcont : ContinuousOn (gT B) (Icc r1 r2) :=
      continuousOn_of_hasDerivAt' fun z hz => hdg z (by linarith [hz.1]) (by linarith [hz.2])
    have hg_mono := monotoneOn_Icc_of_hasDerivAt hcont
      (fun z hz => hdg z (by linarith [hz.1]) (by linarith [hz.2]))
      (fun z hz => hpos z hz.1.le hz.2.le)
    have hconv := convexOn_Icc_of_hasDerivAt (continuous_hT B).continuousOn
      (fun z hz => hdh z (by linarith [hz.1]) (by linarith [hz.2]))
      (hg_mono.mono Ioo_subset_Icc_self)
    intro z hz
    have hseg : z ∈ segment ℝ r1 r2 := by rw [segment_eq_Icc hr12]; exact hz
    have := hconv.le_on_segment (left_mem_Icc.2 hr12) (right_mem_Icc.2 hr12) hseg
    refine this.trans (max_le ?_ ?_)
    · exact hA r1 ⟨h1B, le_refl _⟩
    · exact hBreg r2 ⟨le_refl _, hr2B⟩
  -- combine
  by_cases h1 : x ≤ r1
  · exact hA x ⟨hx1, h1⟩
  · push Not at h1
    by_cases h2 : x ≤ r2
    · exact hD x ⟨h1.le, h2⟩
    · push Not at h2
      by_cases h3 : x ≤ 1 - 1 / B
      · exact hBreg x ⟨h2.le, h3⟩
      · push Not at h3
        exact hC x ⟨h3.le, hx2⟩


/-! ### The single-letter inequality `F_b ≤ 0` on `Δ_b` -/

/-- **Single-letter inequality** (`F_b(r) ≤ 0`): for every `r ∈ Δ_b`,
`∑_a ψ_b(r_a) ≤ 1/b + κ_b ln b`. -/
theorem single_letter {b : ℕ} (hb : 4 ≤ b) (r : Fin b → ℝ) (h0 : ∀ a, 0 ≤ r a)
    (h1 : ∑ a, r a = 1) :
    ∑ a, psiT (kap b) (r a) ≤ 1 / (b : ℝ) + kap b * log b := by
  classical
  set B : ℝ := (b : ℝ) with hBdef
  have hB : (4 : ℝ) ≤ B := by rw [hBdef]; exact_mod_cast hb
  have hB0 : 0 < B := by linarith
  set κ := kap B with hκdef
  have hκ := kap_pos hB
  set t0 := κ / 2 with ht0def
  have ht0B : 1 / B ≤ t0 := by
    have := two_div_le_kap hB
    rw [ht0def, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : 1 / B * 2 = 2 / B := by ring
    linarith
  have ht01 : t0 < 1 := by
    have h := kap_le hB
    have h2 : B / (2 * (B - 1)) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [ht0def]; linarith
  have hr1 : ∀ a, r a ≤ 1 := fun a =>
    h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ a)
  have hcc := psiT_concaveOn hκ
  have hcv := psiT_convexOn hκ
  have hpsiB : B * psiT κ (1 / B) = 1 / B + κ * log B := by
    unfold psiT
    simp only [negMulLog, one_div, log_inv]
    field_simp
  have hbcard : ((Finset.univ : Finset (Fin b)).card : ℝ) = B := by simp [hBdef]
  by_cases hG : ∃ a, t0 < r a
  · obtain ⟨a0, ha0⟩ := hG
    set G := Finset.univ.filter (fun a => t0 < r a) with hGdef
    have ha0G : a0 ∈ G := by simp [hGdef, ha0]
    set g : ℝ := (G.card : ℝ) with hgdef
    have hg1 : (1 : ℝ) ≤ g := by
      rw [hgdef]; exact_mod_cast Finset.card_pos.2 ⟨a0, ha0G⟩
    set s := ∑ a ∈ G, r a with hsdef
    have hs_gt : g * t0 < s := by
      have := Finset.sum_lt_sum_of_nonempty ⟨a0, ha0G⟩
        (fun a ha => (Finset.mem_filter.1 ha).2 : ∀ a ∈ G, t0 < r a)
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hs_le : s ≤ 1 := h1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => h0 a)
    set M := s - (g - 1) * t0 with hMdef
    have hκ0 : 0 ≤ t0 := by rw [ht0def]; linarith
    have hMt0 : t0 < M := by rw [hMdef]; nlinarith
    have hM1 : M ≤ 1 := by
      have : 0 ≤ (g - 1) * t0 := mul_nonneg (by linarith) hκ0
      rw [hMdef]; linarith
    have hraM : ∀ a ∈ G, r a ≤ M := by
      intro a ha
      have hsplit := Finset.add_sum_erase G r ha
      have hrest : (g - 1) * t0 ≤ ∑ x ∈ G.erase a, r x := by
        have hle := Finset.sum_le_sum (s := G.erase a) (f := fun _ => t0) (g := r)
          (fun x hx => le_of_lt (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).2)
        rw [Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩)] at hle
        push_cast at hle
        rw [hgdef]; linarith
      rw [hMdef, hsdef]; linarith
    -- Claim A (convexity on `[t₀, 1]`)
    have hpt : ∀ a ∈ G, (M - t0) * psiT κ (r a) ≤
        (M - r a) * psiT κ t0 + (r a - t0) * psiT κ M := by
      intro a ha
      have hra : t0 ≤ r a := le_of_lt (Finset.mem_filter.1 ha).2
      have hpos : 0 < M - t0 := by linarith
      have hconv := hcv.2 (show t0 ∈ Icc (kap B / 2) 1 from ⟨le_refl _, ht01.le⟩)
        (show M ∈ Icc (kap B / 2) 1 from ⟨hMt0.le, hM1⟩)
        (show (0 : ℝ) ≤ (M - r a) / (M - t0) from div_nonneg (by linarith [hraM a ha]) hpos.le)
        (show (0 : ℝ) ≤ (r a - t0) / (M - t0) from div_nonneg (by linarith) hpos.le)
        (by field_simp; ring)
      have hcomb : ((M - r a) / (M - t0)) • t0 + ((r a - t0) / (M - t0)) • M = r a := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      calc (M - t0) * psiT κ (r a)
          ≤ (M - t0) * ((M - r a) / (M - t0) * psiT κ t0 + (r a - t0) / (M - t0) * psiT κ M) :=
            mul_le_mul_of_nonneg_left hconv hpos.le
        _ = (M - r a) * psiT κ t0 + (r a - t0) * psiT κ M := by field_simp
    have hA : (M - t0) * ∑ a ∈ G, psiT κ (r a) ≤
        (M - t0) * (psiT κ M + (g - 1) * psiT κ t0) := by
      have hsum := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hsum
      refine hsum.trans (le_of_eq ?_)
      have e1 : ∑ a ∈ G, (M - r a) = g * M - s := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have e2 : ∑ a ∈ G, (r a - t0) = s - g * t0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, e1, e2, hMdef]
      ring
    have hA' : ∑ a ∈ G, psiT κ (r a) ≤ psiT κ M + (g - 1) * psiT κ t0 :=
      le_of_mul_le_mul_left hA (by linarith)
    -- Claim B (Jensen on `[0, t₀]`)
    set y : Fin b → ℝ := fun a => if t0 < r a then t0 else r a with hydef
    have hy_mem : ∀ a, y a ∈ Icc 0 t0 := by
      intro a
      simp only [hydef]
      split_ifs with h
      · exact ⟨hκ0, le_refl _⟩
      · push Not at h; exact ⟨h0 a, h⟩
    have hsplit_r : ∑ a, r a = s + ∑ a ∈ Finset.univ.filter (fun a => ¬ t0 < r a), r a := by
      rw [hsdef, hGdef, Finset.sum_filter_add_sum_filter_not]
    have hsplit_psi : ∑ a, psiT κ (r a) = ∑ a ∈ G, psiT κ (r a) +
        ∑ a ∈ Finset.univ.filter (fun a => ¬ t0 < r a), psiT κ (r a) := by
      rw [hGdef, Finset.sum_filter_add_sum_filter_not]
    have hsum_y : ∑ a, y a = g * t0 + (1 - s) := by
      simp only [hydef]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← hGdef, ← hgdef]
      linarith
    have hsum_psi_y : ∑ a, psiT κ (y a) = g * psiT κ t0 +
        ∑ a ∈ Finset.univ.filter (fun a => ¬ t0 < r a), psiT κ (r a) := by
      simp only [hydef, apply_ite (psiT κ)]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← hGdef, ← hgdef]
    have hya0 : y a0 = t0 := by simp [hydef, ha0]
    set T := Finset.univ.erase a0 with hTdef
    have hTcard : (T.card : ℝ) = B - 1 := by
      rw [hTdef, Finset.card_erase_of_mem (Finset.mem_univ a0), Nat.cast_sub
        (Finset.card_pos.2 ⟨a0, Finset.mem_univ a0⟩), hbcard]
      simp
    have hT_y : ∑ a ∈ T, y a = 1 - M := by
      rw [hTdef, Finset.sum_erase_eq_sub (Finset.mem_univ a0), hsum_y, hya0, hMdef]; ring
    have hT_psi : ∑ a ∈ T, psiT κ (y a) = (g - 1) * psiT κ t0 +
        ∑ a ∈ Finset.univ.filter (fun a => ¬ t0 < r a), psiT κ (r a) := by
      rw [hTdef, Finset.sum_erase_eq_sub (Finset.mem_univ a0), hsum_psi_y, hya0]; ring
    have hB1 : 0 < B - 1 := by linarith
    have hJ := hcc.le_map_sum (t := T) (w := fun _ => 1 / (B - 1)) (p := y)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, hTcard]; field_simp)
      (fun a _ => hy_mem a)
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum, hT_y, hT_psi] at hJ
    have hJ' : (g - 1) * psiT κ t0 +
        ∑ a ∈ Finset.univ.filter (fun a => ¬ t0 < r a), psiT κ (r a) ≤
        (B - 1) * psiT κ ((1 - M) / (B - 1)) := by
      have h := mul_le_mul_of_nonneg_left hJ hB1.le
      rw [← mul_assoc, mul_one_div_cancel hB1.ne', one_mul, one_div_mul_eq_div] at h
      exact h
    have hMB : 1 / B ≤ M := le_trans ht0B hMt0.le
    have hh := hT_nonpos hB hMB hM1
    unfold hT at hh
    rw [← hκdef] at hh
    rw [hsplit_psi]
    linarith
  · push Not at hG
    have hJ := hcc.le_map_sum (t := Finset.univ) (w := fun _ => 1 / B) (p := r)
      (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, hbcard]; field_simp)
      (fun a _ => ⟨h0 a, hG a⟩)
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one] at hJ
    have h := mul_le_mul_of_nonneg_left hJ hB0.le
    rw [← mul_assoc, mul_one_div_cancel hB0.ne', one_mul] at h
    rw [← hpsiB]
    exact h

/-! ### Coordinate marginals and subadditivity of entropy -/

/-- The coordinate marginal `q_i(a) = ∑_{x : x_i = a} q(x)`. -/
noncomputable def coordMarg {k b : ℕ} (q : (Fin k → Fin b) → ℝ) (i : Fin k) (a : Fin b) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), q x

lemma coordMarg_nonneg {k b : ℕ} {q : (Fin k → Fin b) → ℝ} (h0 : ∀ x, 0 ≤ q x)
    (i : Fin k) (a : Fin b) : 0 ≤ coordMarg q i a :=
  Finset.sum_nonneg fun x _ => h0 x

lemma sum_coordMarg_mul {k b : ℕ} (q : (Fin k → Fin b) → ℝ) (i : Fin k) (F : Fin b → ℝ) :
    ∑ a, coordMarg q i a * F a = ∑ x, q x * F (x i) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin k → Fin b => x i)
    (fun x => q x * F (x i))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coordMarg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

lemma sum_coordMarg {k b : ℕ} (q : (Fin k → Fin b) → ℝ) (i : Fin k) :
    ∑ a, coordMarg q i a = ∑ x, q x := by
  have := sum_coordMarg_mul q i (fun _ => 1)
  simpa using this

lemma le_coordMarg {k b : ℕ} {q : (Fin k → Fin b) → ℝ} (h0 : ∀ x, 0 ≤ q x)
    (x : Fin k → Fin b) (i : Fin k) : q x ≤ coordMarg q i (x i) :=
  Finset.single_le_sum (f := q) (fun y _ => h0 y) (by simp)

/-- **Subadditivity of entropy** (nats): `H(q) ≤ ∑_i H(q_i)`. -/
theorem entropy_subadditive {k b : ℕ} (q : (Fin k → Fin b) → ℝ) (h0 : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) :
    ∑ x, negMulLog (q x) ≤ ∑ i, ∑ a, negMulLog (coordMarg q i a) := by
  classical
  set Q : (Fin k → Fin b) → ℝ := fun x => ∏ i, coordMarg q i (x i) with hQdef
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => Finset.prod_nonneg fun i _ => coordMarg_nonneg h0 i (x i)
  have hQsum : ∑ x, Q x = 1 := by
    rw [hQdef]
    rw [← Fintype.prod_sum (fun i a => coordMarg q i a)]
    exact Finset.prod_eq_one fun i _ => by rw [sum_coordMarg, h1]
  have hac : ∀ x ∈ Finset.univ, 0 < q x → 0 < Q x := fun x _ hx =>
    Finset.prod_pos fun i _ => lt_of_lt_of_le hx (le_coordMarg h0 x i)
  have hg := InfoTheory.Known.gibbs_sum Finset.univ q Q (fun x _ => hQ0 x) hac
    (by rw [hQsum, h1])
  have hterm : ∀ x, (if q x ≤ 0 then 0 else q x * log (q x / Q x)) =
      -negMulLog (q x) - q x * ∑ i, log (coordMarg q i (x i)) := by
    intro x
    split_ifs with h
    · have : q x = 0 := le_antisymm h (h0 x)
      simp [this]
    · push Not at h
      have hQx := hac x (Finset.mem_univ x) h
      rw [log_div h.ne' hQx.ne', hQdef, log_prod (fun i _ =>
        (lt_of_lt_of_le h (le_coordMarg h0 x i)).ne'), negMulLog]
      ring
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib] at hg
  have hcross : ∑ x, q x * ∑ i, log (coordMarg q i (x i)) =
      -∑ i, ∑ a, negMulLog (coordMarg q i a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_coordMarg_mul q i (fun a => log (coordMarg q i a)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [negMulLog]; ring
  rw [hcross, Finset.sum_neg_distrib] at hg
  linarith

/-- **Tensorization inequality (nats).** -/
theorem tensor_nats {k b : ℕ} (hb : 4 ≤ b) (q : (Fin k → Fin b) → ℝ) (h0 : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) :
    ∑ i : Fin k, (∑ a : Fin b, (coordMarg q i a) ^ 2 - 1 / (b : ℝ)) ≤
      kap b * (k * log b - ∑ x, negMulLog (q x)) := by
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hκ := kap_pos hB
  have hsub := entropy_subadditive q h0 h1
  have hi : ∀ i : Fin k, ∑ a : Fin b, (coordMarg q i a) ^ 2 - 1 / (b : ℝ) ≤
      kap b * log b - kap b * ∑ a, negMulLog (coordMarg q i a) := by
    intro i
    have h := single_letter hb (coordMarg q i) (coordMarg_nonneg h0 i)
      (by rw [sum_coordMarg, h1])
    unfold psiT at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith
  calc ∑ i : Fin k, (∑ a : Fin b, (coordMarg q i a) ^ 2 - 1 / (b : ℝ))
      ≤ ∑ i : Fin k, (kap b * log b - kap b * ∑ a, negMulLog (coordMarg q i a)) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = kap b * (k * log b - ∑ i, ∑ a, negMulLog (coordMarg q i a)) := by
        rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum Finset.univ
          (fun i => ∑ a, negMulLog (coordMarg q i a)) (kap b)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ kap b * (k * log b - ∑ x, negMulLog (q x)) := by
        apply mul_le_mul_of_nonneg_left _ hκ.le; linarith

end Tensorization

open Tensorization

/-- `μ*_b = (b-2)/((b-1) log₂(b-1))`. -/
noncomputable def muStar (b : ℕ) : ℝ := ((b : ℝ) - 2) / (((b : ℝ) - 1) * log2 ((b : ℝ) - 1))

lemma muStar_eq (b : ℕ) : muStar b = kap b * log 2 := by
  unfold muStar kap log2
  rw [mul_div_assoc', div_div_eq_mul_div]
  ring

/-- **Theorem 2, eq. (tensor_ineq).** For every `b ≥ 4`, every `k`, and every probability law `q`
on `[b]^k` with coordinate marginals `q_i`,
`∑_i (‖q_i‖² - 1/b) ≤ μ*_b (k log₂ b - H(q))`. -/
theorem tensorization_ineq {k b : ℕ} (hb : 4 ≤ b) (q : ProbDist (Fin k → Fin b)) :
    ∑ i : Fin k, (∑ a : Fin b, (coordMarg q.pmf i a) ^ 2 - 1 / (b : ℝ)) ≤
      muStar b * (k * log2 b - shannonEntropy q) := by
  have h := tensor_nats hb q.pmf q.nonneg q.sum_one
  have hl2 := Real.log_pos one_lt_two
  rw [muStar_eq, InfoTheory.Known.shannonEntropy_eq_sum_negMulLog]
  unfold log2
  convert h using 1
  field_simp


/-! ### The channel form (eq. (channel_opt)) -/

section Channel

variable {U : Type*} [Fintype U]

/-- The collision gain `∑_i (E_U ‖P_{X_i | U}(· | U)‖² - 1/b)` of a joint law `P` of `(X, U)`,
written without conditioning as `∑_i (∑_u ∑_a P(X_i = a, U = u)² / P(U = u) - 1/b)`. -/
noncomputable def collisionGain {k b : ℕ} (P : ProbDist ((Fin k → Fin b) × U)) : ℝ :=
  ∑ i : Fin k, ((∑ u : U, ∑ a : Fin b,
    (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) ^ 2 /
      P.snd.pmf u) - 1 / (b : ℝ))

lemma card_fun_fin (k b : ℕ) :
    ((Finset.univ : Finset (Fin k → Fin b)).card : ℝ) = (b : ℝ) ^ k := by
  simp [Finset.card_univ]

/-- `H(X) = k log₂ b` (in nats: `k ln b`) for a uniform first marginal. -/
lemma sum_negMulLog_uniform {k b : ℕ} (hb : 0 < b) :
    ∑ _x : Fin k → Fin b, negMulLog (1 / (b : ℝ) ^ k) = k * log b := by
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Finset.sum_const, nsmul_eq_mul, card_fun_fin, negMulLog, one_div, log_inv, log_pow]
  field_simp

/-- Per-output-letter form of (tensor_ineq), multiplied by `P_U(u)`. -/
lemma per_output {k b : ℕ} (hb : 4 ≤ b) (P : ProbDist ((Fin k → Fin b) × U)) (u : U) :
    ∑ i : Fin k, ((∑ a : Fin b,
      (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) ^ 2 /
        P.snd.pmf u) - P.snd.pmf u / (b : ℝ)) ≤
      kap b * (P.snd.pmf u * (k * log b) - ∑ x, negMulLog (P.pmf (x, u)) +
        negMulLog (P.snd.pmf u)) := by
  classical
  set pU := P.snd.pmf u with hpU
  have hpU_def : pU = ∑ x, P.pmf (x, u) := rfl
  have hpU0 : 0 ≤ pU := P.snd.nonneg u
  rcases hpU0.lt_or_eq with hpos | hzero
  · set q : (Fin k → Fin b) → ℝ := fun x => P.pmf (x, u) / pU with hqdef
    have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (P.nonneg _) hpU0
    have hq1 : ∑ x, q x = 1 := by
      rw [hqdef, ← Finset.sum_div, ← hpU_def, div_self hpos.ne']
    have ht := tensor_nats hb q hq0 hq1
    have hmarg : ∀ i a, coordMarg q i a =
        (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) / pU := by
      intro i a; rw [coordMarg, hqdef, Finset.sum_div]
    have hent : pU * ∑ x, negMulLog (q x) = ∑ x, negMulLog (P.pmf (x, u)) - negMulLog pU := by
      have h1 : ∀ x, negMulLog (P.pmf (x, u)) = q x * negMulLog pU + pU * negMulLog (q x) := by
        intro x
        have : P.pmf (x, u) = pU * q x := by rw [hqdef]; field_simp
        rw [this, negMulLog_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.sum_mul, hq1,
        ← Finset.mul_sum]
      ring
    have hlhs : pU * ∑ i : Fin k, (∑ a : Fin b, (coordMarg q i a) ^ 2 - 1 / (b : ℝ)) =
        ∑ i : Fin k, ((∑ a : Fin b,
          (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) ^ 2 /
            pU) - pU / (b : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmarg]; field_simp
      · ring
    have := mul_le_mul_of_nonneg_left ht hpU0
    rw [hlhs] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_sub, mul_sub, show pU * (kap b * ∑ x, negMulLog (q x)) =
      kap b * (∑ x, negMulLog (P.pmf (x, u)) - negMulLog pU) by rw [← hent]; ring]
    ring
  · have hz : ∀ x, P.pmf (x, u) = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => P.nonneg (x, u))).1
        (hpU_def ▸ hzero.symm) x (Finset.mem_univ x)
      exact this
    rw [← hzero]
    simp [hz]

/-- **Theorem 2, eq. (channel_opt), additive form.** For every finite output alphabet `U` and every
joint law `P` of `(X, U)` whose `X`-marginal is uniform on `[b]^k` (i.e. uniform input through an
arbitrary channel `W : [b]^k → U`),
`∑_i (E_U ‖P_{X_i|U}(·|U)‖² - 1/b) ≤ μ*_b I(X; U)`. -/
theorem channel_opt {k b : ℕ} (hb : 4 ≤ b) (P : ProbDist ((Fin k → Fin b) × U))
    (hX : ∀ x, P.fst.pmf x = 1 / (b : ℝ) ^ k) :
    collisionGain P ≤ muStar b * mutualInfo P := by
  classical
  have hb0 : 0 < b := by omega
  have hl2 := Real.log_pos one_lt_two
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset U)) => per_output hb P u
  have hlhs : (∑ u : U, ∑ i : Fin k, ((∑ a : Fin b,
      (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) ^ 2 /
        P.snd.pmf u) - P.snd.pmf u / (b : ℝ))) = collisionGain P := by
    unfold collisionGain
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, P.snd.sum_one]
  rw [hlhs] at hsum
  refine hsum.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, muStar_eq]
  have hH1 : shannonEntropy P.fst = k * log b / log 2 := by
    rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog]
    simp only [hX]
    rw [sum_negMulLog_uniform hb0]
  have hH2 : shannonEntropy P.snd = (∑ u, negMulLog (P.snd.pmf u)) / log 2 :=
    InfoTheory.Known.shannonEntropy_eq_sum_negMulLog _
  have hH3 : shannonEntropy P = (∑ u, ∑ x, negMulLog (P.pmf (x, u))) / log 2 := by
    rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type, Finset.sum_comm]
  unfold mutualInfo
  rw [hH1, hH2, hH3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    P.snd.sum_one]
  field_simp
  ring

/-- **Theorem 2, eq. (channel_opt), ratio form**: if `I(X; U) > 0` then the collision gain per
bit of mutual information is at most `μ*_b`. -/
theorem channel_opt_ratio {k b : ℕ} (hb : 4 ≤ b) (P : ProbDist ((Fin k → Fin b) × U))
    (hX : ∀ x, P.fst.pmf x = 1 / (b : ℝ) ^ k) (hI : 0 < mutualInfo P) :
    collisionGain P / mutualInfo P ≤ muStar b := by
  rw [div_le_iff₀ hI]
  exact channel_opt hb P hX

end Channel

/-! ### Equality for `W_{1/b}^{⊗ k}` -/

/-- The `b`-ary symmetric channel at `ρ = 1/b`. -/
noncomputable def wSym (b : ℕ) (a v : Fin b) : ℝ :=
  if a = v then ((b : ℝ) - 1) / b else 1 / ((b : ℝ) * ((b : ℝ) - 1))

lemma sum_ite_eq_const {b : ℕ} (a : Fin b) (α β : ℝ) :
    ∑ v : Fin b, (if a = v then α else β) = α + ((b : ℝ) - 1) * β := by
  have : ∀ v : Fin b, (if a = v then α else β) = β + (if a = v then α - β else 0) := by
    intro v; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp; ring

lemma sum_ite_eq_const' {b : ℕ} (a : Fin b) (α β : ℝ) :
    ∑ v : Fin b, (if v = a then α else β) = α + ((b : ℝ) - 1) * β := by
  simp_rw [eq_comm (a := _) (b := a)]
  exact sum_ite_eq_const a α β

lemma wSym_symm (b : ℕ) (a v : Fin b) : wSym b a v = wSym b v a := by
  unfold wSym; simp_rw [eq_comm (a := a)]

lemma wSym_pos {b : ℕ} (hb : 2 ≤ b) (a v : Fin b) : 0 < wSym b a v := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold wSym
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos one_pos (mul_pos (by linarith) (by linarith))

lemma sum_wSym {b : ℕ} (hb : 2 ≤ b) (a : Fin b) : ∑ v, wSym b a v = 1 := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold wSym
  rw [sum_ite_eq_const]
  have : (b : ℝ) - 1 ≠ 0 := by linarith
  have : (b : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `∑_u (∏_j K(x_j, u_j)) g(u_i) = ∑_v K(x_i, v) g(v)` for a stochastic kernel `K`. -/
lemma sum_prod_kernel_mul {k b : ℕ} (K : Fin b → Fin b → ℝ) (hK : ∀ a, ∑ v, K a v = 1)
    (x : Fin k → Fin b) (i : Fin k) (g : Fin b → ℝ) :
    ∑ u : Fin k → Fin b, (∏ j, K (x j) (u j)) * g (u i) = ∑ v, K (x i) v * g v := by
  classical
  set f : Fin k → Fin b → ℝ := fun j s => if j = i then K (x j) s * g s else K (x j) s with hf
  have h1 : ∀ u : Fin k → Fin b, (∏ j, K (x j) (u j)) * g (u i) = ∏ j, f j (u j) := by
    intro u
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => f j (u j)) (Finset.mem_univ i)]
    simp only [hf, ↓reduceIte]
    rw [Finset.prod_congr rfl (fun j hj => by simp [Finset.ne_of_mem_erase hj] :
      ∀ j ∈ Finset.univ.erase i,
        (if j = i then K (x j) (u j) * g (u j) else K (x j) (u j)) = K (x j) (u j))]
    ring
  rw [Finset.sum_congr rfl (fun u _ => h1 u), ← Fintype.prod_sum,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hf, ↓reduceIte]
  rw [Finset.prod_eq_one (fun j hj => by simp [Finset.ne_of_mem_erase hj, hK]), mul_one]

lemma sum_prod_wSym {k b : ℕ} (hb : 2 ≤ b) (x : Fin k → Fin b) :
    ∑ u : Fin k → Fin b, ∏ j, wSym b (x j) (u j) = 1 := by
  rw [← Fintype.prod_sum (fun j v => wSym b (x j) v)]
  exact Finset.prod_eq_one fun j _ => sum_wSym hb (x j)

/-- The joint law of `(X, U)` for `X ~ Unif([b]^k)` and `U ~ W_{1/b}^{⊗ k}(· | X)`. -/
noncomputable def jointSym (k b : ℕ) (hb : 2 ≤ b) :
    ProbDist ((Fin k → Fin b) × (Fin k → Fin b)) where
  pmf := fun p => (∏ j, wSym b (p.1 j) (p.2 j)) / (b : ℝ) ^ k
  nonneg := fun p => div_nonneg (Finset.prod_nonneg fun j _ => (wSym_pos hb _ _).le)
    (by positivity)
  sum_one := by
    have hB : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, sum_prod_wSym hb, Finset.sum_const, card_fun_fin, nsmul_eq_mul]
    field_simp

lemma jointSym_fst {k b : ℕ} (hb : 2 ≤ b) (x : Fin k → Fin b) :
    (jointSym k b hb).fst.pmf x = 1 / (b : ℝ) ^ k := by
  show ∑ u : Fin k → Fin b, (∏ j, wSym b (x j) (u j)) / (b : ℝ) ^ k = _
  rw [← Finset.sum_div, sum_prod_wSym hb]

lemma jointSym_snd {k b : ℕ} (hb : 2 ≤ b) (u : Fin k → Fin b) :
    (jointSym k b hb).snd.pmf u = 1 / (b : ℝ) ^ k := by
  show ∑ x : Fin k → Fin b, (∏ j, wSym b (x j) (u j)) / (b : ℝ) ^ k = _
  rw [← Finset.sum_div]
  simp_rw [wSym_symm b _ (u _)]
  rw [sum_prod_wSym hb]

lemma jointSym_marg {k b : ℕ} (hb : 2 ≤ b) (i : Fin k) (a : Fin b) (u : Fin k → Fin b) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), (jointSym k b hb).pmf (x, u) =
      wSym b a (u i) / (b : ℝ) ^ k := by
  classical
  show ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a),
    (∏ j, wSym b (x j) (u j)) / (b : ℝ) ^ k = _
  rw [← Finset.sum_div, Finset.sum_filter]
  congr 1
  have h := sum_prod_kernel_mul (wSym b) (sum_wSym hb) u i (fun s => if s = a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  simp_rw [wSym_symm b _ (u _)]
  rw [h, Finset.sum_ite_eq']
  simp [wSym_symm]

/-- `E(a) = ∑_v W(v|a) ln W(v|a)` does not depend on `a`. -/
lemma sum_wSym_mul_log {b : ℕ} (a : Fin b) :
    ∑ v, wSym b a v * log (wSym b a v) =
      ((b : ℝ) - 1) / b * log (((b : ℝ) - 1) / b) +
        ((b : ℝ) - 1) * (1 / ((b : ℝ) * ((b : ℝ) - 1)) * log (1 / ((b : ℝ) * ((b : ℝ) - 1)))) := by
  unfold wSym
  simp_rw [apply_ite (fun t => t * log t)]
  exact sum_ite_eq_const a _ _

lemma sum_wSym_sq {b : ℕ} (v : Fin b) :
    ∑ a, (wSym b a v) ^ 2 =
      (((b : ℝ) - 1) / b) ^ 2 + ((b : ℝ) - 1) * (1 / ((b : ℝ) * ((b : ℝ) - 1))) ^ 2 := by
  unfold wSym
  simp_rw [apply_ite (fun t : ℝ => t ^ 2)]
  exact sum_ite_eq_const' v _ _

/-- **Theorem 2, equality case.** For the memoryless symmetric channel `W_{1/b}^{⊗ k}` with uniform
input, `X` is uniform, `I(X; U) = k ((b-2)/b) log₂(b-1)`, and the collision gain equals
`μ*_b I(X; U)`. -/
theorem channel_opt_equality {k b : ℕ} (hb : 4 ≤ b) :
    (∀ x, (jointSym k b (by omega)).fst.pmf x = 1 / (b : ℝ) ^ k) ∧
    mutualInfo (jointSym k b (by omega)) = k * (((b : ℝ) - 2) / b) * log2 ((b : ℝ) - 1) ∧
    collisionGain (jointSym k b (by omega)) = muStar b * mutualInfo (jointSym k b (by omega)) := by
  have hb2 : 2 ≤ b := by omega
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hl2 := Real.log_pos one_lt_two
  have hBk : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  set P := jointSym k b hb2 with hPdef
  -- entropy of the joint law (nats)
  set E0 : ℝ := ((b : ℝ) - 1) / b * log (((b : ℝ) - 1) / b) +
      ((b : ℝ) - 1) * (1 / ((b : ℝ) * ((b : ℝ) - 1)) * log (1 / ((b : ℝ) * ((b : ℝ) - 1))))
    with hE0
  have hrow : ∀ x : Fin k → Fin b, ∑ u : Fin k → Fin b, negMulLog (P.pmf (x, u)) =
      (k * log b - k * E0) / (b : ℝ) ^ k := by
    intro x
    have hlog : ∀ u : Fin k → Fin b, log (P.pmf (x, u)) =
        ∑ j, log (wSym b (x j) (u j)) - k * log b := by
      intro u
      show log ((∏ j, wSym b (x j) (u j)) / (b : ℝ) ^ k) = _
      rw [log_div (Finset.prod_pos fun j _ => wSym_pos hb2 _ _).ne' hBk.ne',
        log_prod (fun j _ => (wSym_pos hb2 _ _).ne'), log_pow]
    have hterm : ∀ u : Fin k → Fin b, negMulLog (P.pmf (x, u)) =
        -(∑ j, (∏ l, wSym b (x l) (u l)) * log (wSym b (x j) (u j))) / (b : ℝ) ^ k +
          k * log b * (∏ l, wSym b (x l) (u l)) / (b : ℝ) ^ k := by
      intro u
      rw [negMulLog, hlog u, ← Finset.mul_sum]
      show -((∏ j, wSym b (x j) (u j)) / (b : ℝ) ^ k) * _ = _
      ring
    rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.mul_sum, sum_prod_wSym hb2, Finset.sum_neg_distrib,
      Finset.sum_comm]
    have hj : ∀ j : Fin k, ∑ u : Fin k → Fin b, (∏ l, wSym b (x l) (u l)) *
        log (wSym b (x j) (u j)) = E0 := by
      intro j
      rw [sum_prod_kernel_mul (wSym b) (sum_wSym hb2) x j (fun v => log (wSym b (x j) v)),
        sum_wSym_mul_log]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hHP : shannonEntropy P = (k * log b - k * E0) / log 2 := by
    rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
    simp only [hrow, Finset.sum_const, card_fun_fin, nsmul_eq_mul]
    field_simp
  have hHX : shannonEntropy P.fst = k * log b / log 2 := by
    rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog]
    simp only [hPdef, jointSym_fst]
    rw [sum_negMulLog_uniform (by omega)]
  have hHU : shannonEntropy P.snd = k * log b / log 2 := by
    rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog]
    simp only [hPdef, jointSym_snd]
    rw [sum_negMulLog_uniform (by omega)]
  have hE0val : log b + E0 = ((b : ℝ) - 2) / b * log ((b : ℝ) - 1) := by
    rw [hE0, log_div hB1 hB0, one_div, log_inv, log_mul hB0 hB1]
    field_simp
    ring
  have hI : mutualInfo P = k * (((b : ℝ) - 2) / b) * log2 ((b : ℝ) - 1) := by
    unfold mutualInfo
    rw [hHX, hHU, hHP, log2]
    have : (k * log b / log 2 + k * log b / log 2 - (k * log b - k * E0) / log 2) =
        k * (log b + E0) / log 2 := by field_simp; ring
    rw [this, hE0val]
    field_simp
  refine ⟨jointSym_fst hb2, hI, ?_⟩
  -- collision gain
  have hcoll : collisionGain P = k * (((b : ℝ) - 2) ^ 2 / (b * ((b : ℝ) - 1))) := by
    unfold collisionGain
    have hi : ∀ i : Fin k, (∑ u : Fin k → Fin b, ∑ a : Fin b,
        (∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin b => x i = a), P.pmf (x, u)) ^ 2 /
          P.snd.pmf u) - 1 / (b : ℝ) = ((b : ℝ) - 2) ^ 2 / (b * ((b : ℝ) - 1)) := by
      intro i
      simp only [hPdef, jointSym_marg, jointSym_snd]
      have hu : ∀ u : Fin k → Fin b, ∑ a : Fin b, (wSym b a (u i) / (b : ℝ) ^ k) ^ 2 /
          (1 / (b : ℝ) ^ k) = ((((b : ℝ) - 1) / b) ^ 2 +
            ((b : ℝ) - 1) * (1 / ((b : ℝ) * ((b : ℝ) - 1))) ^ 2) / (b : ℝ) ^ k := by
        intro u
        rw [← sum_wSym_sq (u i), Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
      rw [Finset.sum_congr rfl fun u _ => hu u, Finset.sum_const, nsmul_eq_mul, card_fun_fin]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hcoll, hI, muStar]
  have hL : log2 ((b : ℝ) - 1) ≠ 0 := by
    unfold log2; exact div_ne_zero (log_Bm1_pos hB).ne' hl2.ne'
  field_simp

/-- **Theorem 2, equality case, ratio form** (`k ≥ 1`): `I(X; U) > 0` and the efficiency of
`W_{1/b}^{⊗ k}` equals `μ*_b`. -/
theorem channel_opt_equality_ratio {k b : ℕ} (hb : 4 ≤ b) (hk : 0 < k) :
    0 < mutualInfo (jointSym k b (by omega)) ∧
    collisionGain (jointSym k b (by omega)) / mutualInfo (jointSym k b (by omega)) =
      muStar b := by
  obtain ⟨_, hI, hC⟩ := channel_opt_equality (k := k) hb
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hIpos : 0 < mutualInfo (jointSym k b (by omega)) := by
    rw [hI]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hL : 0 < log2 ((b : ℝ) - 1) := by
      unfold log2; exact div_pos (log_Bm1_pos hB) (Real.log_pos one_lt_two)
    have : 0 < ((b : ℝ) - 2) / b := div_pos (by linarith) (by linarith)
    positivity
  refine ⟨hIpos, ?_⟩
  rw [hC, mul_div_assoc, div_self hIpos.ne', mul_one]

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
