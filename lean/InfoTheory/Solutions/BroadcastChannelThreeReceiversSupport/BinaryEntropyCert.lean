import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Bridge.MrsGerber
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Binary Entropy Bounds, Concave Dirty-Paper Majorant `psiHat`, and `log` Enclosures

Provides:
1. 3-term atanh rational enclosure engine for `Real.log`, `binaryEntropy`, and `log2 ((1 - q) / q)`.
2. Concavity, tangent, chord, and Lipschitz inequalities for `binaryEntropy` and `t ↦ h(t ★ δ)`.
3. Elementary 2nd-derivative inequality `1 - h(t ★ δ) ≤ (1 - 2 δ)^2 (1 - h(t))` and its derivative
   form `(1 - 2 δ) h'(t ★ δ) ≤ (1 - 2 δ)^2 h'(t)`.
4. Explicit `C¹` concave nondecreasing majorant `psiHat` on `[0, ∞)`, with **100% analytic**
   (zero-box) proofs of:
   - Binary dirty-paper bound: `h(min (1/2) (p + r)) - h(p ★ δ₁) ≤ psiHat r` on `[0, 1/2]^2`.
   - `η₁`-bound: `psiHat t / C₁ + (1 - h(t ★ δ₂)) / C₂ - 1 ≤ η₁` on `[0, 1/2]`.
   - `B1_a_antitone`: `a ↦ 2 + (1 - h(a))/C₁ - (1 - h(a ★ δ₂))/(2 C₂) + η₁` is antitone on `[0, 1/2]`.
5. General 1D affine-chord interval certification lemmas for `fFun` and `min (B1, B2A)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known Set

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

/-! ### 1. 3-Term `atanh` Bounds for `Real.log` -/

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1p
  have hd2 : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
    simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1m
  have hsub := hd1.sub hd2
  have heq : 1 / (1 + t) - (-1) / (1 - t) = 2 / (1 - t ^ 2) := by
    have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hfac]; field_simp [h1p, h1m]; ring
  rw [heq] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
  exact Real.log_div (by linarith [hs.1]) (by linarith [hs.2])

lemma log_one_add_div_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt f (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)) t := by
    intro t ht
    have h1 := hasDerivAt_log_one_add_div_one_sub (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hu1)
    have h2 : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
        (2 * (1 + t ^ 2 + t ^ 4)) t := by
      have hp1 := hasDerivAt_id' t
      have hp3 : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
      have hp5 : HasDerivAt (fun s => s ^ 5 / 5) (t ^ 4) t := by
        convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; ring
      exact ((hp1.add hp3).add hp5).const_mul (2 : ℝ)
    exact h1.sub h2
  have hf_mono : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hf_deriv t ht').deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
      have hrew : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
        field_simp [hden.ne']; ring
      rw [hrew]
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hf_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [f] at hle h0
  linarith

lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
  let c : ℝ := 1 - u ^ 2
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * c)) - Real.log ((1 + t) / (1 - t))
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / c) - 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 := hasDerivAt_log_one_add_div_one_sub (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hu1)
    have h2 : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * c)))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / c)) t := by
      have hp1 := hasDerivAt_id' t
      have hp3 : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
      have hp5 : HasDerivAt (fun s => s ^ 5 / 5) (t ^ 4) t := by
        convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; ring
      have hp7 : HasDerivAt (fun s => s ^ 7 / (7 * c)) (t ^ 6 / c) t := by
        convert (hasDerivAt_pow 7 t).div_const (7 * c) using 1
        field_simp [hc_pos.ne']; ring
      exact (((hp1.add hp3).add hp5).add hp7).const_mul (2 : ℝ)
    exact h2.sub h1
  have hg_mono : MonotoneOn g (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
      have hle_den : c ≤ 1 - t ^ 2 := by dsimp [c]; nlinarith [ht'.1, ht'.2]
      have hrew : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / c) - 2 / (1 - t ^ 2) =
          2 * t ^ 6 * (1 - t ^ 2 - c) / (c * (1 - t ^ 2)) := by
        field_simp [hc_pos.ne', hden.ne']; ring
      rw [hrew]
      have hnum : 0 ≤ 1 - t ^ 2 - c := by linarith
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [g, c] at hle h0
  linarith

/-- Lower and upper bounds on `Real.log r` via `r = 2^k * ((1 + u) / (1 - u))` (`u ∈ [0, 1)`). -/
lemma log_bounds_dyadic_pos {r u lo hi : ℝ} (k : ℤ)
    (hr : r = (2 : ℝ) ^ k * ((1 + u) / (1 - u))) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlo : lo ≤ (k : ℝ) * (if 0 ≤ k then (6931471803 / 10 ^ 10 : ℝ) else 6931471808 / 10 ^ 10) +
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5))
    (hhi : (k : ℝ) * (if 0 ≤ k then (6931471808 / 10 ^ 10 : ℝ) else 6931471803 / 10 ^ 10) +
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) ≤ hi) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hfrac : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have hlog : Real.log r = (k : ℝ) * Real.log 2 + Real.log ((1 + u) / (1 - u)) := by
    rw [hr, Real.log_mul h2k.ne' hfrac.ne', Real.log_zpow]
  have hln2_lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hln2_hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hk_lo : (k : ℝ) * (if 0 ≤ k then (6931471803 / 10 ^ 10 : ℝ) else 6931471808 / 10 ^ 10) ≤
      (k : ℝ) * Real.log 2 := by
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      nlinarith
  have hk_hi : (k : ℝ) * Real.log 2 ≤
      (k : ℝ) * (if 0 ≤ k then (6931471808 / 10 ^ 10 : ℝ) else 6931471803 / 10 ^ 10) := by
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      nlinarith
  have hp_lo := log_one_add_div_one_sub_ge hu0 hu1
  have hp_hi := log_one_add_div_one_sub_le hu0 hu1
  rw [hlog]
  exact ⟨by linarith, by linarith⟩

/-- Lower and upper bounds on `Real.log r` via `r = 2^k * ((1 - u) / (1 + u))` (`u ∈ [0, 1)`). -/
lemma log_bounds_dyadic_neg {r u lo hi : ℝ} (k : ℤ)
    (hr : r = (2 : ℝ) ^ k * ((1 - u) / (1 + u))) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlo : lo ≤ (k : ℝ) * (if 0 ≤ k then (6931471803 / 10 ^ 10 : ℝ) else 6931471808 / 10 ^ 10) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))))
    (hhi : (k : ℝ) * (if 0 ≤ k then (6931471808 / 10 ^ 10 : ℝ) else 6931471803 / 10 ^ 10) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ hi) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hfrac : (0 : ℝ) < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
  have hlog : Real.log r = (k : ℝ) * Real.log 2 - Real.log ((1 + u) / (1 - u)) := by
    rw [hr, Real.log_mul h2k.ne' hfrac.ne', Real.log_zpow]
    have hinv : (1 - u) / (1 + u) = ((1 + u) / (1 - u))⁻¹ := by
      field_simp [show 1 - u ≠ 0 by linarith, show 1 + u ≠ 0 by linarith]
    rw [hinv, Real.log_inv]
    ring
  have hln2_lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hln2_hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hk_lo : (k : ℝ) * (if 0 ≤ k then (6931471803 / 10 ^ 10 : ℝ) else 6931471808 / 10 ^ 10) ≤
      (k : ℝ) * Real.log 2 := by
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      nlinarith
  have hk_hi : (k : ℝ) * Real.log 2 ≤
      (k : ℝ) * (if 0 ≤ k then (6931471808 / 10 ^ 10 : ℝ) else 6931471803 / 10 ^ 10) := by
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      nlinarith
  have hp_lo := log_one_add_div_one_sub_ge hu0 hu1
  have hp_hi := log_one_add_div_one_sub_le hu0 hu1
  rw [hlog]
  exact ⟨by linarith, by linarith⟩

/-- Convert `Real.log` enclosures for `q` and `1 - q` into a `binaryEntropy q` enclosure. -/
lemma binaryEntropy_bounds_of_logs {q l1_lo l1_hi l2_lo l2_hi h_lo h_hi : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hl1 : l1_lo ≤ Real.log q ∧ Real.log q ≤ l1_hi)
    (hl2 : l2_lo ≤ Real.log (1 - q) ∧ Real.log (1 - q) ≤ l2_hi)
    (hlo : h_lo * (6931471808 / 10 ^ 10) ≤ -q * l1_hi - (1 - q) * l2_hi)
    (hhi : -q * l1_lo - (1 - q) * l2_lo ≤ h_hi * (6931471803 / 10 ^ 10))
    (hlo0 : 0 ≤ h_lo) (hhi0 : 0 ≤ h_hi) :
    h_lo ≤ binaryEntropy q ∧ binaryEntropy q ≤ h_hi := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hln2_hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hmul := binaryEntropy_mul_log_two hq0 hq1
  have hnum_lo : -q * l1_hi - (1 - q) * l2_hi ≤ binaryEntropy q * Real.log 2 := by
    rw [hmul]; nlinarith [hl1.2, hl2.2]
  have hnum_hi : binaryEntropy q * Real.log 2 ≤ -q * l1_lo - (1 - q) * l2_lo := by
    rw [hmul]; nlinarith [hl1.1, hl2.1]
  constructor
  · have h1 : h_lo * Real.log 2 ≤ binaryEntropy q * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h1 hlog2_pos
  · have h2 : binaryEntropy q * Real.log 2 ≤ h_hi * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h2 hlog2_pos

/-- Convert a `Real.log ((1 - q) / q)` enclosure into a `log2 ((1 - q) / q)` enclosure. -/
lemma log2_ratio_bounds_of_log {q l_lo l_hi r_lo r_hi : ℝ}
    (hl : l_lo ≤ Real.log ((1 - q) / q) ∧ Real.log ((1 - q) / q) ≤ l_hi)
    (hlo : r_lo * (6931471808 / 10 ^ 10) ≤ l_lo)
    (hhi : l_hi ≤ r_hi * (6931471803 / 10 ^ 10))
    (hlo0 : 0 ≤ r_lo) (hhi0 : 0 ≤ r_hi) :
    r_lo ≤ log2 ((1 - q) / q) ∧ log2 ((1 - q) / q) ≤ r_hi := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hln2_hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  unfold log2
  rw [le_div_iff₀ hlog2_pos, div_le_iff₀ hlog2_pos]
  exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩

/-! ### 2. Concavity, Derivative, Tangent, Chord, and Lipschitz Bounds for `binaryEntropy` -/

lemma binaryEntropy_concaveOn : ConcaveOn ℝ (Icc 0 1) binaryEntropy := by
  have hc := Real.strictConcave_binEntropy.concaveOn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [binaryEntropy_eq_binEntropy hx.1 hx.2, binaryEntropy_eq_binEntropy hy.1 hy.2,
      binaryEntropy_eq_binEntropy hxy.1 hxy.2]
  have h := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  have hdiv := div_le_div_of_nonneg_right h hlog2_pos.le
  linarith [show (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 =
    a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2) by ring]

lemma binaryEntropy_monoOn : MonotoneOn binaryEntropy (Icc 0 (1 / 2)) :=
  binaryEntropy_strictMonoOn.monotoneOn

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma hasDerivAt_binaryEntropy' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (log2 ((1 - x) / x)) x := by
  have hbin : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
    have hd := (Real.differentiableAt_binEntropy hx0.ne' hx1.ne).hasDerivAt
    rwa [Real.deriv_binEntropy] at hd
  have hdiv := hbin.div_const (Real.log 2)
  have heq : (Real.log (1 - x) - Real.log x) / Real.log 2 = log2 ((1 - x) / x) := by
    unfold log2
    rw [Real.log_div (by linarith) hx0.ne']
  rw [heq] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  exact binaryEntropy_eq_binEntropy ht.1.le ht.2.le

lemma hasDerivAt_binaryEntropy_conv {s δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    HasDerivAt (fun u => binaryEntropy (binaryConv u δ))
      ((1 - 2 * δ) * log2 ((1 - binaryConv s δ) / binaryConv s δ)) s := by
  have hc := binaryConv_mem_Icc_half hs0 hs1 hd0.le hd1.le
  have hcs0 : 0 < binaryConv s δ := by unfold binaryConv; nlinarith
  have hcs1 : binaryConv s δ < 1 := by linarith [hc.2]
  have hconv_d : HasDerivAt (fun u => binaryConv u δ) (1 - 2 * δ) s := by
    have heq : (fun u => binaryConv u δ) = (fun u => δ + (1 - 2 * δ) * u) := by
      funext u; unfold binaryConv; ring
    rw [heq]
    simpa using ((hasDerivAt_id' s).const_mul (1 - 2 * δ)).const_add δ
  have hcomp := (hasDerivAt_binaryEntropy' hcs0 hcs1).comp s hconv_d
  rw [mul_comm] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Tangent upper bound for concave `binaryEntropy`:
    `h(y) ≤ h(x) + log2 ((1 - x) / x) * (y - x)` for `x ∈ (0, 1)`, `y ∈ [0, 1]`. -/
lemma binaryEntropy_le_tangent {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binaryEntropy y ≤ binaryEntropy x + log2 ((1 - x) / x) * (y - x) := by
  have hconv : ConvexOn ℝ (Icc 0 1) (fun t => -binaryEntropy t) := binaryEntropy_concaveOn.neg
  have hd : HasDerivAt (fun t => -binaryEntropy t) (-log2 ((1 - x) / x)) x :=
    (hasDerivAt_binaryEntropy' hx0 hx1).neg
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  rcases eq_or_ne y x with rfl | hne
  · linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsec : ∀ t ∈ Ioo y x,
          ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) ≤
          ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x) := fun t ht =>
        hconv.secant_mono hx_mem hy_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩
          hne (ne_of_lt ht.2) ht.1.le
      have hlim : Filter.Tendsto (fun t => ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x))
          (nhdsWithin x (Iio x)) (nhds (-log2 ((1 - x) / x))) := by
        have h2 := hd.hasDerivWithinAt (s := Iio x)
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.diff_singleton_eq_self (by simp)] at h2
        refine h2.congr fun t => ?_
        simp [slope_def_field]
      have hev : ∀ᶠ t in nhdsWithin x (Iio x),
          ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) ≤
          ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        exact hsec t ht
      have hle : ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) ≤ -log2 ((1 - x) / x) :=
        ge_of_tendsto hlim hev
      have hsub_neg : y - x < 0 := sub_neg.mpr hlt
      have hmul := (div_le_iff_of_neg hsub_neg).mp hle
      linarith
    · have hsec : ∀ t ∈ Ioo x y,
          ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x) ≤
          ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) := fun t ht =>
        hconv.secant_mono hx_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy_mem
          (ne_of_gt ht.1) hne ht.2.le
      have hlim : Filter.Tendsto (fun t => ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x))
          (nhdsWithin x (Ioi x)) (nhds (-log2 ((1 - x) / x))) := by
        have h2 := hd.hasDerivWithinAt (s := Ioi x)
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.diff_singleton_eq_self (by simp)] at h2
        refine h2.congr fun t => ?_
        simp [slope_def_field]
      have hev : ∀ᶠ t in nhdsWithin x (Ioi x),
          ((-binaryEntropy t) - (-binaryEntropy x)) / (t - x) ≤
          ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) := by
        filter_upwards [Ioo_mem_nhdsGT hgt] with t ht
        exact hsec t ht
      have hle : -log2 ((1 - x) / x) ≤ ((-binaryEntropy y) - (-binaryEntropy x)) / (y - x) :=
        le_of_tendsto hlim hev
      have hsub_pos : 0 < y - x := sub_pos.mpr hgt
      have hmul := (le_div_iff₀ hsub_pos).mp hle
      linarith

/-- Tangent upper bound for `t ↦ h(t ★ δ)`. -/
lemma binaryEntropy_conv_le_tangent {x y δ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    binaryEntropy (binaryConv y δ) ≤
      binaryEntropy (binaryConv x δ) +
        (1 - 2 * δ) * log2 ((1 - binaryConv x δ) / binaryConv x δ) * (y - x) := by
  have hcx0 : 0 < binaryConv x δ := by unfold binaryConv; nlinarith
  have hcx1 : binaryConv x δ < 1 := by unfold binaryConv; nlinarith
  have hcy0 : 0 ≤ binaryConv y δ := by unfold binaryConv; nlinarith
  have hcy1 : binaryConv y δ ≤ 1 := by unfold binaryConv; nlinarith
  have hdiff : binaryConv y δ - binaryConv x δ = (1 - 2 * δ) * (y - x) := by
    unfold binaryConv; ring
  have htan := binaryEntropy_le_tangent hcx0 hcx1 hcy0 hcy1
  rw [hdiff] at htan
  linarith

/-- Chord lower bound on `[0, 1/2]`: `h(r ★ δ) - h(δ) ≥ 2 * (1 - h(δ)) * r`. -/
lemma binaryEntropy_conv_chord_ge {r δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1 / 2) :
    2 * (1 - binaryEntropy δ) * r ≤ binaryEntropy (binaryConv r δ) - binaryEntropy δ := by
  have hconv : binaryConv r δ = (1 - 2 * r) * δ + (2 * r) * (1 / 2) := by
    unfold binaryConv; ring
  have h := binaryEntropy_concaveOn.2 (⟨hd0, by linarith⟩ : δ ∈ Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    (by linarith : 0 ≤ 1 - 2 * r) (by linarith : 0 ≤ 2 * r) (by ring)
  simp only [smul_eq_mul, ← hconv, binaryEntropy_half] at h
  linarith

/-- `t ↦ h(t ★ δ)` is concave on `[0, 1]`. -/
lemma binaryEntropy_conv_concaveOn {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) :
    ConcaveOn ℝ (Icc 0 1) (fun t => binaryEntropy (binaryConv t δ)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hcx : binaryConv x δ ∈ Icc (0 : ℝ) 1 := by
    unfold binaryConv; exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have hcy : binaryConv y δ ∈ Icc (0 : ℝ) 1 := by
    unfold binaryConv; exact ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
  have hlin : binaryConv (a * x + b * y) δ = a * binaryConv x δ + b * binaryConv y δ := by
    unfold binaryConv
    have : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    rw [this]; ring
  simp only [smul_eq_mul, hlin]
  simpa only [smul_eq_mul] using binaryEntropy_concaveOn.2 hcx hcy ha hb hab

/-- `t ↦ h(t ★ δ)` is monotone nondecreasing on `[0, 1/2]` for `δ ∈ [0, 1/2]`. -/
lemma binaryEntropy_conv_monoOn {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1 / 2) :
    MonotoneOn (fun t => binaryEntropy (binaryConv t δ)) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hcx := binaryConv_mem_Icc_half hx.1 hx.2 hd0 hd1
  have hcy := binaryConv_mem_Icc_half hy.1 hy.2 hd0 hd1
  have hle : binaryConv x δ ≤ binaryConv y δ := by unfold binaryConv; nlinarith
  exact binaryEntropy_monoOn hcx hcy hle

/-- Global Lipschitz bound for `p ↦ h(p ★ δ)` on `[0, 1]`:
    `|h(p ★ δ) - h(q ★ δ)| ≤ (1 - 2 δ) * log2 ((1 - δ) / δ) * |p - q|`. -/
lemma binaryEntropy_conv_lipschitz {p q δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    |binaryEntropy (binaryConv p δ) - binaryEntropy (binaryConv q δ)| ≤
      (1 - 2 * δ) * log2 ((1 - δ) / δ) * |p - q| := by
  set L := (1 - 2 * δ) * log2 ((1 - δ) / δ)
  have hbound : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x ≤ y →
      |binaryEntropy (binaryConv y δ) - binaryEntropy (binaryConv x δ)| ≤ L * (y - x) := by
    intro x y hx0 hx1 hy0 hy1 hxy
    have htan_x := binaryEntropy_conv_le_tangent hx0 hx1 hy0 hy1 hd0 hd1
    have htan_y := binaryEntropy_conv_le_tangent hy0 hy1 hx0 hx1 hd0 hd1
    have hslope_le : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        |(1 - 2 * δ) * log2 ((1 - binaryConv z δ) / binaryConv z δ)| ≤ L := by
      intro z hz0 hz1
      have hcz_lo : δ ≤ binaryConv z δ := by unfold binaryConv; nlinarith
      have hcz_hi : binaryConv z δ ≤ 1 - δ := by unfold binaryConv; nlinarith
      have hcz_pos : 0 < binaryConv z δ := lt_of_lt_of_le hd0 hcz_lo
      have h1cz_pos : 0 < 1 - binaryConv z δ := by linarith
      have hr_le : (1 - binaryConv z δ) / binaryConv z δ ≤ (1 - δ) / δ := by
        rw [div_le_div_iff₀ hcz_pos hd0]; nlinarith
      have hr_ge : δ / (1 - δ) ≤ (1 - binaryConv z δ) / binaryConv z δ := by
        rw [div_le_div_iff₀ (by linarith) hcz_pos]; nlinarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hup : log2 ((1 - binaryConv z δ) / binaryConv z δ) ≤ log2 ((1 - δ) / δ) :=
        div_le_div_of_nonneg_right (Real.log_le_log (div_pos h1cz_pos hcz_pos) hr_le) hlog2_pos.le
      have hlo : -log2 ((1 - δ) / δ) ≤ log2 ((1 - binaryConv z δ) / binaryConv z δ) := by
        have hinv : log2 (δ / (1 - δ)) = -log2 ((1 - δ) / δ) := by
          unfold log2
          rw [show δ / (1 - δ) = ((1 - δ) / δ)⁻¹ by field_simp [hd0.ne', show 1 - δ ≠ 0 by linarith],
            Real.log_inv, neg_div]
        rw [← hinv]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos hd0 (by linarith)) hr_ge) hlog2_pos.le
      rw [abs_le]
      dsimp only [L]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsx := abs_le.mp (hslope_le x hx0 hx1)
    have hsy := abs_le.mp (hslope_le y hy0 hy1)
    rw [abs_le]
    exact ⟨by nlinarith [hsy.1, htan_y], by nlinarith [hsx.2, htan_x]⟩
  rcases le_total p q with hpq | hqp
  · have h := hbound p q hp0 hp1 hq0 hq1 hpq
    rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr hpq), abs_sub_comm]
    exact h
  · have h := hbound q p hq0 hq1 hp0 hp1 hqp
    rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    exact h

/-! ### 3. Elementary Second-Derivative Bound `1 - h(t ★ δ) ≤ (1 - 2 δ)^2 (1 - h(t))` -/

lemma logOdds_scale_le {lam w : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Real.log (1 + lam * w) - Real.log (1 - lam * w) ≤
      lam * (Real.log (1 + w) - Real.log (1 - w)) := by
  let f : ℝ → ℝ := fun t =>
    lam * (Real.log (1 + t) - Real.log (1 - t)) - (Real.log (1 + lam * t) - Real.log (1 - lam * t))
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) w,
      HasDerivAt f (lam * (2 / (1 - t ^ 2)) - lam * (2 / (1 - (lam * t) ^ 2))) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1
    have hlt1 : lam * t < 1 := by
      have : lam * t ≤ 1 * t := mul_le_mul_of_nonneg_right hl1 ht.1
      linarith
    have h1 : HasDerivAt (fun s => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
      have ha : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (by linarith [ht.1])
      have hb : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (by linarith)
      convert ha.sub hb using 1
      have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [hfac]; field_simp [show 1 + t ≠ 0 by linarith [ht.1], show 1 - t ≠ 0 by linarith]; ring
    have h2 : HasDerivAt (fun s => Real.log (1 + lam * s) - Real.log (1 - lam * s))
        (lam * (2 / (1 - (lam * t) ^ 2))) t := by
      have ha : HasDerivAt (fun s => Real.log (1 + lam * s)) (lam / (1 + lam * t)) t := by
        have hlin : HasDerivAt (fun s => 1 + lam * s) lam t := by
          simpa using ((hasDerivAt_id' t).const_mul lam).const_add (1 : ℝ)
        exact hlin.log (by nlinarith [ht.1])
      have hb : HasDerivAt (fun s => Real.log (1 - lam * s)) ((-lam) / (1 - lam * t)) t := by
        have hlin : HasDerivAt (fun s => 1 - lam * s) (-lam) t := by
          simpa using ((hasDerivAt_id' t).const_mul lam).const_sub (1 : ℝ)
        exact hlin.log (by linarith)
      convert ha.sub hb using 1
      have hfac : 1 - (lam * t) ^ 2 = (1 + lam * t) * (1 - lam * t) := by ring
      rw [hfac]; field_simp [show 1 + lam * t ≠ 0 by nlinarith [ht.1], show 1 - lam * t ≠ 0 by linarith]; ring
    exact (h1.const_mul lam).sub h2
  have hf_mono : MonotoneOn f (Icc 0 w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hf_deriv t ht').deriv]
      have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hw1
      have hlt_le : lam * t ≤ t := by
        have := mul_le_mul_of_nonneg_right hl1 ht'.1; linarith
      have hd1 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1]
      have hd2 : 0 < 1 - (lam * t) ^ 2 := by nlinarith [ht'.1, mul_nonneg hl0 ht'.1]
      have hrew : lam * (2 / (1 - t ^ 2)) - lam * (2 / (1 - (lam * t) ^ 2)) =
          2 * lam * t ^ 2 * (1 - lam ^ 2) / ((1 - t ^ 2) * (1 - (lam * t) ^ 2)) := by
        have h1 : 1 - t ^ 2 ≠ 0 := hd1.ne'
        have h2 : 1 - (lam * t) ^ 2 ≠ 0 := hd2.ne'
        rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ h1 h2]
        congr 1; ring
      rw [hrew]
      have h1l : 0 ≤ 1 - lam ^ 2 := by nlinarith
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hf_mono ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
  dsimp only [f] at hle h0
  linarith

lemma deriv_binaryEntropy_conv_le {t δ : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 2) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    (1 - 2 * δ) * log2 ((1 - binaryConv t δ) / binaryConv t δ) ≤
      (1 - 2 * δ) ^ 2 * log2 ((1 - t) / t) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set lam := 1 - 2 * δ
  set w := 1 - 2 * t
  have h1 : 1 - binaryConv t δ = (1 + lam * w) / 2 := by unfold binaryConv; dsimp [lam, w]; ring
  have h2 : binaryConv t δ = (1 - lam * w) / 2 := by unfold binaryConv; dsimp [lam, w]; ring
  have h3 : 1 - t = (1 + w) / 2 := by dsimp [w]; ring
  have h4 : t = (1 - w) / 2 := by dsimp [w]; ring
  have hlog_lhs : Real.log ((1 - binaryConv t δ) / binaryConv t δ) =
      Real.log (1 + lam * w) - Real.log (1 - lam * w) := by
    rw [h1, h2, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div (by dsimp [lam, w]; nlinarith) (by dsimp [lam, w]; nlinarith)]
  have hlog_rhs : Real.log ((1 - t) / t) = Real.log (1 + w) - Real.log (1 - w) := by
    rw [h3, h4, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div (by dsimp [w]; linarith) (by dsimp [w]; linarith)]
  have hkey := logOdds_scale_le (lam := lam) (w := w)
    (by dsimp [lam]; linarith) (by dsimp [lam]; linarith)
    (by dsimp [w]; linarith) (by dsimp [w]; linarith)
  unfold log2
  rw [hlog_lhs, hlog_rhs]
  have hmul := mul_le_mul_of_nonneg_left hkey (by dsimp [lam]; linarith : 0 ≤ lam)
  have hdiv := div_le_div_of_nonneg_right hmul hlog2.le
  linarith [show lam * (Real.log (1 + lam * w) - Real.log (1 - lam * w)) / Real.log 2 =
      lam * ((Real.log (1 + lam * w) - Real.log (1 - lam * w)) / Real.log 2) by ring,
    show lam * (lam * (Real.log (1 + w) - Real.log (1 - w))) / Real.log 2 =
      lam ^ 2 * ((Real.log (1 + w) - Real.log (1 - w)) / Real.log 2) by ring]

lemma one_sub_binaryEntropy_conv_le {t δ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    1 - binaryEntropy (binaryConv t δ) ≤ (1 - 2 * δ) ^ 2 * (1 - binaryEntropy t) := by
  let g : ℝ → ℝ := fun s => (1 - 2 * δ) ^ 2 * (1 - binaryEntropy s) - (1 - binaryEntropy (binaryConv s δ))
  have hg_cont : ContinuousOn g (Icc 0 (1 / 2)) := by
    have h1 : ContinuousOn binaryEntropy (Icc 0 (1 / 2)) :=
      binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num))
    have h2 : ContinuousOn (fun s => binaryEntropy (binaryConv s δ)) (Icc 0 (1 / 2)) := by
      refine binaryEntropy_continuousOn.comp (Continuous.continuousOn (by unfold binaryConv; fun_prop)) ?_
      intro s hs
      have hc := binaryConv_mem_Icc_half hs.1 hs.2 hd0.le hd1.le
      exact ⟨hc.1, by linarith [hc.2]⟩
    exact (continuousOn_const.mul (continuousOn_const.sub h1)).sub (continuousOn_const.sub h2)
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g
        ((1 - 2 * δ) * log2 ((1 - binaryConv s δ) / binaryConv s δ) -
          (1 - 2 * δ) ^ 2 * log2 ((1 - s) / s)) s := by
    intro s hs
    have hbe := hasDerivAt_binaryEntropy' hs.1 (by linarith [hs.2])
    have hcomp := hasDerivAt_binaryEntropy_conv hs.1.le hs.2.le hd0 hd1
    have h1 : HasDerivAt (fun u => (1 - 2 * δ) ^ 2 * (1 - binaryEntropy u))
        (-(1 - 2 * δ) ^ 2 * log2 ((1 - s) / s)) s := by
      convert (hbe.const_sub (1 : ℝ)).const_mul ((1 - 2 * δ) ^ 2) using 1; ring
    have h2 : HasDerivAt (fun u => 1 - binaryEntropy (binaryConv u δ))
        (-(1 - 2 * δ) * log2 ((1 - binaryConv s δ) / binaryConv s δ)) s := by
      convert (hcomp.const_sub (1 : ℝ)) using 1; ring
    convert h1.sub h2 using 1; ring
  have hg_anti : AntitoneOn g (Icc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hg_cont
    · intro s hs; rw [interior_Icc] at hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hg_deriv s hs).deriv]
      linarith [deriv_binaryEntropy_conv_le hs.1 hs.2 hd0 hd1]
  have hhalf : g (1 / 2) = 0 := by
    dsimp only [g]
    rw [binaryConv_comm (1 / 2) δ, binaryConv_half_right, binaryEntropy_half]
    ring
  have hge := hg_anti ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
  dsimp only [g] at hge
  linarith

/-! ### 4. Explicit `C¹` Concave Majorant `psiHat` and 100% Analytic Steps 3a & 3b -/

/-- Exact rational tangency point `t₀ = 1261 / 10000`. -/
noncomputable def t₀ : ℝ := 1261 / 10000

/-- Right-derivative `L₁ = h'(t₀) = log₂((1 - t₀) / t₀)`. -/
noncomputable def L₁ : ℝ := log2 ((1 - t₀) / t₀)

/-- Intercept `c₀ = h(t₀) - h(δ₁) - L₁ * t₀ > 0`. -/
noncomputable def c₀ : ℝ := binaryEntropy t₀ - binaryEntropy δ₁ - L₁ * t₀

/-- Slack constant `η₁ = 1 / 10000`. -/
noncomputable def η₁ : ℝ := 1 / 10000

/-- Lipschitz constant `L₂ = (1 - 2 δ₂) log₂((1 - δ₂) / δ₂)`. -/
noncomputable def L₂ : ℝ := (1 - 2 * δ₂) * log2 ((1 - δ₂) / δ₂)

/-- Lipschitz constant `L₁'' = (1 - 2 δ₁) log₂((1 - δ₁) / δ₁)`. -/
noncomputable def L₁'' : ℝ := (1 - 2 * δ₁) * log2 ((1 - δ₁) / δ₁)

lemma t₀_pos : 0 < t₀ := by unfold t₀; norm_num
lemma t₀_lt_half : t₀ < 1 / 2 := by unfold t₀; norm_num

lemma L₁_pos : 0 < L₁ := by
  unfold L₁ log2
  have hgt : 1 < (1 - t₀) / t₀ := by unfold t₀; norm_num
  exact div_pos (Real.log_pos hgt) (Real.log_pos one_lt_two)

/-- Explicit `C¹`, concave, nondecreasing majorant `ψ̂ : [0, ∞) → ℝ` (with `ε₀ = 0`). -/
noncomputable def psiHat (r : ℝ) : ℝ :=
  if r ≤ t₀ then c₀ + L₁ * r
  else if r ≤ 1 / 2 then binaryEntropy r - binaryEntropy δ₁
  else C₁

/-- Continuous nonincreasing derivative `ψ̂'` on `[0, ∞)`. -/
noncomputable def psiHatDeriv (r : ℝ) : ℝ :=
  if r ≤ t₀ then L₁
  else if r ≤ 1 / 2 then log2 ((1 - r) / r)
  else 0

lemma psiHatDeriv_nonneg {r : ℝ} : 0 ≤ psiHatDeriv r := by
  unfold psiHatDeriv
  split_ifs with h1 h2
  · exact L₁_pos.le
  · have hr0 : 0 < r := lt_of_lt_of_le t₀_pos (le_of_not_ge h1)
    have hge : 1 ≤ (1 - r) / r := (one_le_div hr0).mpr (by linarith)
    exact div_nonneg (Real.log_nonneg hge) (Real.log_pos one_lt_two).le
  · exact le_rfl

lemma psiHatDeriv_le_L₁ {r : ℝ} : psiHatDeriv r ≤ L₁ := by
  unfold psiHatDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · unfold L₁ log2
    have hr_gt : t₀ < r := lt_of_not_ge h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hr0 : 0 < r := lt_trans t₀_pos hr_gt
    have hdiv_le : (1 - r) / r ≤ (1 - t₀) / t₀ := by
      rw [div_le_div_iff₀ hr0 t₀_pos]; nlinarith
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) hr0) hdiv_le) hlog2.le
  · exact L₁_pos.le

lemma psiHatDeriv_antitone : AntitoneOn psiHatDeriv (Ici 0) := by
  intro x _ y _ hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold psiHatDeriv
  by_cases hx1 : x ≤ t₀
  · rw [if_pos hx1]
    exact psiHatDeriv_le_L₁
  · rw [if_neg hx1]
    have hy1 : ¬ y ≤ t₀ := fun h => hx1 (le_trans hxy h)
    rw [if_neg hy1]
    by_cases hx2 : x ≤ 1 / 2
    · rw [if_pos hx2]
      by_cases hy2 : y ≤ 1 / 2
      · rw [if_pos hy2]
        have hx0 : 0 < x := lt_trans t₀_pos (lt_of_not_ge hx1)
        have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
        unfold log2
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (by linarith) hy0) (by rw [div_le_div_iff₀ hy0 hx0]; nlinarith))
          hlog2.le
      · rw [if_neg hy2]
        have hx0 : 0 < x := lt_trans t₀_pos (lt_of_not_ge hx1)
        have hge : 1 ≤ (1 - x) / x := (one_le_div hx0).mpr (by linarith)
        exact div_nonneg (Real.log_nonneg hge) hlog2.le
    · rw [if_neg hx2]
      have hy2 : ¬ y ≤ 1 / 2 := fun h => hx2 (le_trans hxy h)
      rw [if_neg hy2]

lemma psiHat_continuousOn : ContinuousOn psiHat (Ici 0) := by
  have hval_t0 : c₀ + L₁ * t₀ = binaryEntropy t₀ - binaryEntropy δ₁ := by unfold c₀; ring
  have hval_half : binaryEntropy (1 / 2) - binaryEntropy δ₁ = C₁ := by
    unfold C₁; rw [binaryEntropy_half]
  intro x _
  rcases lt_trichotomy x t₀ with hlt | rfl | hgt
  · have hEq : psiHat =ᶠ[nhds x] (fun r => c₀ + L₁ * r) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      have hr' : r ≤ t₀ := le_of_lt (mem_Iio.mp hr)
      simp [psiHat, hr']
    exact ((Continuous.continuousAt (by fun_prop)).congr hEq.symm).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h1 : ContinuousAt (fun r => c₀ + L₁ * r) t₀ := by fun_prop
    have h2 : ContinuousAt (fun r => binaryEntropy r - binaryEntropy δ₁) t₀ :=
      ((hasDerivAt_binaryEntropy' t₀_pos (by linarith [t₀_lt_half])).continuousAt).sub continuousAt_const
    obtain ⟨d1, hd1, h1'⟩ := Metric.continuousAt_iff.mp h1 ε hε
    obtain ⟨d2, hd2, h2'⟩ := Metric.continuousAt_iff.mp h2 ε hε
    refine ⟨min (min d1 d2) (1 / 2 - t₀), lt_min (lt_min hd1 hd2) (by linarith [t₀_lt_half]),
      fun r _ hdist => ?_⟩
    have hd_l : dist r t₀ < d1 := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
    have hd_r : dist r t₀ < d2 := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
    have hr_half : r ≤ 1 / 2 := by
      have : |r - t₀| < 1 / 2 - t₀ := by
        rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    by_cases hrt : r ≤ t₀
    · simp only [psiHat, hrt, le_rfl, ↓reduceIte]
      exact h1' hd_l
    · simp only [psiHat, hrt, hr_half, le_rfl, ↓reduceIte, hval_t0]
      exact h2' hd_r
  · rcases lt_trichotomy x (1 / 2) with hlt2 | rfl | hgt2
    · have hEq : psiHat =ᶠ[nhds x] (fun r => binaryEntropy r - binaryEntropy δ₁) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with r hr
        have hr1 : ¬ r ≤ t₀ := not_le.mpr (mem_Ioo.mp hr).1
        have hr2 : r ≤ 1 / 2 := le_of_lt (mem_Ioo.mp hr).2
        unfold psiHat; rw [if_neg hr1, if_pos hr2]
      have hcont : ContinuousAt (fun r => binaryEntropy r - binaryEntropy δ₁) x :=
        ((hasDerivAt_binaryEntropy' (lt_trans t₀_pos hgt) (by linarith)).continuousAt).sub continuousAt_const
      exact (hcont.congr hEq.symm).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h2 : ContinuousAt (fun r => binaryEntropy r - binaryEntropy δ₁) (1 / 2) :=
        ((hasDerivAt_binaryEntropy' (by norm_num) (by norm_num)).continuousAt).sub continuousAt_const
      obtain ⟨d2, hd2, h2'⟩ := Metric.continuousAt_iff.mp h2 ε hε
      refine ⟨min d2 (1 / 2 - t₀), lt_min hd2 (by linarith [t₀_lt_half]), fun r _ hdist => ?_⟩
      have hr_gt : t₀ < r := by
        have : |r - 1 / 2| < 1 / 2 - t₀ := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp this).1]
      have hnot : ¬ r ≤ t₀ := not_le.mpr hr_gt
      have hnot_half : ¬ (1 / 2 : ℝ) ≤ t₀ := not_le.mpr t₀_lt_half
      by_cases hrh : r ≤ 1 / 2
      · simp only [psiHat, hnot, hrh, hnot_half, le_rfl, ↓reduceIte]
        exact h2' (lt_of_lt_of_le hdist (min_le_left _ _))
      · simp only [psiHat, hnot, hrh, hnot_half, le_rfl, ↓reduceIte, hval_half, dist_self]
        exact hε
    · have hEq : psiHat =ᶠ[nhds x] (fun _ => C₁) := by
        filter_upwards [Ioi_mem_nhds hgt2] with r hr
        have hr' : 1 / 2 < r := mem_Ioi.mp hr
        unfold psiHat
        rw [if_neg (not_le.mpr (lt_trans t₀_lt_half hr')), if_neg (not_le.mpr hr')]
      exact (continuousAt_const.congr hEq.symm).continuousWithinAt

lemma hasDerivAt_psiHat {x : ℝ} (_hx : 0 < x) : HasDerivAt psiHat (psiHatDeriv x) x := by
  have hval_t0 : c₀ + L₁ * t₀ = binaryEntropy t₀ - binaryEntropy δ₁ := by unfold c₀; ring
  have hval_half : binaryEntropy (1 / 2) - binaryEntropy δ₁ = C₁ := by
    unfold C₁; rw [binaryEntropy_half]
  rcases lt_trichotomy x t₀ with hlt | rfl | hgt
  · have hEq : psiHat =ᶠ[nhds x] (fun r => c₀ + L₁ * r) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      unfold psiHat; rw [if_pos (le_of_lt (mem_Iio.mp hr))]
    have hd : HasDerivAt (fun r => c₀ + L₁ * r) L₁ x := by
      simpa using ((hasDerivAt_id' x).const_mul L₁).const_add c₀
    simp only [psiHatDeriv, le_of_lt hlt, ↓reduceIte]
    exact hd.congr_of_eventuallyEq hEq
  · simp only [psiHatDeriv, le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt psiHat L₁ (Iic t₀) t₀ := by
      have hd : HasDerivWithinAt (fun r => c₀ + L₁ * r) L₁ (Iic t₀) t₀ := by
        simpa using (((hasDerivAt_id' t₀).const_mul L₁).const_add c₀).hasDerivWithinAt
      exact hd.congr (fun r hr => by unfold psiHat; rw [if_pos (mem_Iic.mp hr)])
        (by unfold psiHat; rw [if_pos le_rfl])
    have hR : HasDerivWithinAt psiHat L₁ (Ici t₀) t₀ := by
      have hd : HasDerivWithinAt (fun r => binaryEntropy r - binaryEntropy δ₁) L₁ (Ici t₀) t₀ := by
        simpa [L₁] using ((hasDerivAt_binaryEntropy' t₀_pos (by linarith [t₀_lt_half])).sub_const
          (binaryEntropy δ₁)).hasDerivWithinAt
      refine hd.congr_of_eventuallyEq ?_ (by unfold psiHat; rw [if_pos le_rfl, hval_t0])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds t₀_lt_half), self_mem_nhdsWithin] with r hr1 hr2
      have hr1' : r ≤ 1 / 2 := le_of_lt (mem_Iio.mp hr1)
      rcases eq_or_lt_of_le (mem_Ici.mp hr2) with rfl | hgt'
      · unfold psiHat; rw [if_pos le_rfl, hval_t0]
      · unfold psiHat; rw [if_neg (not_le.mpr hgt'), if_pos hr1']
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy x (1 / 2) with hlt2 | rfl | hgt2
    · have hEq : psiHat =ᶠ[nhds x] (fun r => binaryEntropy r - binaryEntropy δ₁) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with r hr
        unfold psiHat; rw [if_neg (not_le.mpr (mem_Ioo.mp hr).1), if_pos (le_of_lt (mem_Ioo.mp hr).2)]
      have hd : HasDerivAt (fun r => binaryEntropy r - binaryEntropy δ₁) (log2 ((1 - x) / x)) x := by
        simpa using (hasDerivAt_binaryEntropy' (lt_trans t₀_pos hgt) (by linarith)).sub_const (binaryEntropy δ₁)
      simp only [psiHatDeriv, not_le.mpr hgt, le_of_lt hlt2, ↓reduceIte]
      exact hd.congr_of_eventuallyEq hEq
    · have hnot_half : ¬ (1 / 2 : ℝ) ≤ t₀ := not_le.mpr t₀_lt_half
      have hlog_half : log2 ((1 - (1 / 2 : ℝ)) / (1 / 2)) = 0 := by unfold log2; norm_num
      have hderiv_half : psiHatDeriv (1 / 2 : ℝ) = 0 := by
        unfold psiHatDeriv; rw [if_neg hnot_half, if_pos le_rfl, hlog_half]
      rw [hderiv_half]
      have hL : HasDerivWithinAt psiHat 0 (Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
        have hbe_half := hasDerivAt_binaryEntropy' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        rw [hlog_half] at hbe_half
        have hd : HasDerivWithinAt (fun r => binaryEntropy r - binaryEntropy δ₁) 0 (Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
          (hbe_half.sub_const (binaryEntropy δ₁)).hasDerivWithinAt
        refine hd.congr_of_eventuallyEq ?_ (by unfold psiHat; rw [if_neg hnot_half, if_pos le_rfl])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds t₀_lt_half), self_mem_nhdsWithin] with r hr1 hr2
        unfold psiHat; rw [if_neg (not_le.mpr (mem_Ioi.mp hr1)), if_pos (mem_Iic.mp hr2)]
      have hR : HasDerivWithinAt psiHat 0 (Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
        have hd : HasDerivWithinAt (fun _ : ℝ => C₁) 0 (Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
          (hasDerivAt_const (1 / 2 : ℝ) C₁).hasDerivWithinAt
        refine hd.congr (fun r hr => ?_) (by unfold psiHat; rw [if_neg hnot_half, if_pos le_rfl, hval_half])
        rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hgt'
        · unfold psiHat; rw [if_neg hnot_half, if_pos le_rfl, hval_half]
        · unfold psiHat; rw [if_neg (not_le.mpr (lt_trans t₀_lt_half hgt')), if_neg (not_le.mpr hgt')]
      have hU := hL.union hR
      rw [Iic_union_Ici] at hU
      exact hasDerivWithinAt_univ.mp hU
    · have hEq : psiHat =ᶠ[nhds x] (fun _ => C₁) := by
        filter_upwards [Ioi_mem_nhds hgt2] with r hr
        have hr' : 1 / 2 < r := mem_Ioi.mp hr
        unfold psiHat; rw [if_neg (not_le.mpr (lt_trans t₀_lt_half hr')), if_neg (not_le.mpr hr')]
      have hderiv_hi : psiHatDeriv x = 0 := by
        unfold psiHatDeriv; rw [if_neg (not_le.mpr (lt_trans t₀_lt_half hgt2)), if_neg (not_le.mpr hgt2)]
      rw [hderiv_hi]
      exact (hasDerivAt_const x C₁).congr_of_eventuallyEq hEq

/-- `psiHat` is concave on `[0, ∞)`. -/
theorem psiHat_concaveOn : ConcaveOn ℝ (Ici 0) psiHat := by
  have hconv : ConvexOn ℝ (Ici 0) (fun r => -psiHat r) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) psiHat_continuousOn.neg
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_psiHat hx).neg.differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [interior_Ici] at hx hy
      rw [(hasDerivAt_psiHat hx).neg.deriv, (hasDerivAt_psiHat hy).neg.deriv]
      exact neg_le_neg (psiHatDeriv_antitone (le_of_lt (mem_Ioi.mp hx)) (le_of_lt (mem_Ioi.mp hy)) hxy)
  have hneg := hconv.neg
  have heq : (-fun r => -psiHat r) = psiHat := funext fun r => neg_neg (psiHat r)
  rwa [heq] at hneg

/-- `psiHat` is monotone nondecreasing on `[0, ∞)`. -/
theorem psiHat_monoOn : MonotoneOn psiHat (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) psiHat_continuousOn
  · intro x hx; rw [interior_Ici] at hx
    exact (hasDerivAt_psiHat hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ici] at hx
    rw [(hasDerivAt_psiHat hx).deriv]
    exact psiHatDeriv_nonneg

/-- Sub-Lipschitz increment bound: `psiHat (x + y) ≤ psiHat x + L₁ * y` for `x, y ≥ 0`. -/
theorem psiHat_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    psiHat (x + y) ≤ psiHat x + L₁ * y := by
  let g : ℝ → ℝ := fun t => psiHat x + L₁ * (t - x) - psiHat t
  have hg_cont : ContinuousOn g (Icc x (x + y)) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (psiHat_continuousOn.mono fun t ht => le_trans hx ht.1)
  have hg_deriv : ∀ t ∈ Ioo x (x + y), HasDerivAt g (L₁ - psiHatDeriv t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt hx ht.1
    have h1 : HasDerivAt (fun s => psiHat x + L₁ * (s - x)) L₁ t := by
      simpa using (((hasDerivAt_id' t).sub_const x).const_mul L₁).const_add (psiHat x)
    exact h1.sub (hasDerivAt_psiHat ht_pos)
  have hg_mono : MonotoneOn g (Icc x (x + y)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x (x + y)) hg_cont
    · intro t ht; rw [interior_Icc] at ht
      exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hg_deriv t ht).deriv]
      linarith [psiHatDeriv_le_L₁ (r := t)]
  have hle := hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp only [g] at hle
  linarith

/-- Degree-5 polynomial inequality `((1 - (p + t₀)) / (p + t₀))^3 ≤ ((1 - (p ★ δ₁)) / (p ★ δ₁))^2`
    on `p ∈ [0, 1/2 - t₀]`, proved by a single rational Bernstein sum-of-squares identity! -/
private lemma dirty_paper_poly_ineq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2 - t₀) :
    (1 - (p + t₀)) ^ 3 * (binaryConv p δ₁) ^ 2 ≤
      (p + t₀) ^ 3 * (1 - binaryConv p δ₁) ^ 2 := by
  set t : ℝ := (5 / 2) * p
  set s : ℝ := 1 - t
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hs0 : 0 ≤ s := by dsimp [s, t]; unfold t₀ at hp1; linarith
  have hident :
      (p + t₀) ^ 3 * (1 - binaryConv p δ₁) ^ 2 - (1 - (p + t₀)) ^ 3 * (binaryConv p δ₁) ^ 2 =
        (6429900078929 / 5000000000000000 : ℝ) * s ^ 5 +
        t * s ^ 2 * (
          (1 / 125 : ℝ) * (s - (5 / 8) * t) ^ 2 +
          (17232362301793 / 25000000000000000 : ℝ) * s ^ 2 +
          (72258968803237 / 62500000000000000 : ℝ) * t * s +
          (4374269821492941 / 62500000000000000 : ℝ) * t ^ 2) +
        (13137386841322077 / 125000000000000000 : ℝ) * t ^ 4 * s +
        (4229341826406929 / 125000000000000000 : ℝ) * t ^ 5 := by
    dsimp only [s, t, t₀, δ₁, binaryConv]
    ring
  have hpos : 0 ≤ (p + t₀) ^ 3 * (1 - binaryConv p δ₁) ^ 2 -
      (1 - (p + t₀)) ^ 3 * (binaryConv p δ₁) ^ 2 := by
    rw [hident]
    positivity
  linarith

/-- **100% Analytic Step 3a (Zero-Box Binary Dirty-Paper Bound):**
    assuming `0 ≤ c₀`, for ALL `(p, r) ∈ [0, 1/2]^2`,
    `h(min (1/2) (p + r)) - h(p ★ δ₁) ≤ psiHat r`. -/
theorem psiHat_dirty_paper (hc0 : 0 ≤ c₀) {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    binaryEntropy (min (1 / 2) (p + r)) - binaryEntropy (binaryConv p δ₁) ≤ psiHat r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hrt : r ≤ t₀
  · simp only [psiHat, hrt, ↓reduceIte]
    set y := binaryConv p δ₁
    have hy0 : 0 < y := by dsimp [y]; unfold binaryConv; nlinarith [δ₁_pos, δ₁_lt_half]
    have hy1 : y ≤ 1 / 2 := (binaryConv_mem_Icc_half hp0 hp1 δ₁_pos.le δ₁_lt_half.le).2
    by_cases hyt : t₀ ≤ y
    · set x := min (1 / 2) (p + r)
      have hx0 : 0 ≤ x := le_min (by norm_num) (by linarith)
      have hx1 : x ≤ 1 / 2 := min_le_left _ _
      by_cases hxy : x ≤ y
      · have hle := binaryEntropy_monoOn ⟨hx0, hx1⟩ ⟨hy0.le, hy1⟩ hxy
        have hL1r : 0 ≤ L₁ * r := mul_nonneg L₁_pos.le hr0
        linarith
      · push Not at hxy
        have htan := binaryEntropy_le_tangent hy0 (by linarith) hx0 (by linarith)
        have hslope_le : log2 ((1 - y) / y) ≤ L₁ := by
          unfold L₁ log2
          have hdiv : (1 - y) / y ≤ (1 - t₀) / t₀ := by
            rw [div_le_div_iff₀ hy0 t₀_pos]; nlinarith
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (div_pos (by linarith) hy0) hdiv) hlog2.le
        have hdiff_le : x - y ≤ r := by
          have hxpr : x ≤ p + r := min_le_right _ _
          have hy_ge : p ≤ y := by dsimp [y]; unfold binaryConv; nlinarith [δ₁_pos]
          linarith
        have hmul : log2 ((1 - y) / y) * (x - y) ≤ L₁ * r := by
          have h1 : log2 ((1 - y) / y) * (x - y) ≤ L₁ * (x - y) :=
            mul_le_mul_of_nonneg_right hslope_le (by linarith)
          have h2 : L₁ * (x - y) ≤ L₁ * r :=
            mul_le_mul_of_nonneg_left hdiff_le L₁_pos.le
          linarith
        linarith
    · push Not at hyt
      set p_max : ℝ := (t₀ - δ₁) / (1 - 2 * δ₁)
      have h12d1 : 0 < 1 - 2 * δ₁ := by unfold δ₁; norm_num
      have hpm_pos : 0 < p_max := by dsimp [p_max]; unfold t₀ δ₁; norm_num
      have hpm_lt_t0 : p_max ≤ t₀ := by dsimp [p_max]; unfold t₀ δ₁; norm_num
      have hp_le_pm : p ≤ p_max := by
        dsimp only [y, binaryConv] at hyt
        dsimp only [p_max]
        rw [le_div_iff₀ h12d1]
        linarith
      have hconv_pm : binaryConv p_max δ₁ = t₀ := by
        dsimp only [p_max]; unfold binaryConv t₀ δ₁; norm_num
      have hphi_ge : binaryEntropy δ₁ + L₁ * p ≤ binaryEntropy y := by
        set lam := p / p_max
        have hlam0 : 0 ≤ lam := div_nonneg hp0 hpm_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one hpm_pos).mpr hp_le_pm
        have hcomb : p = (1 - lam) * 0 + lam * p_max := by
          dsimp only [lam]; field_simp [hpm_pos.ne']; ring
        have hcc := (binaryEntropy_conv_concaveOn δ₁_pos.le (by linarith [δ₁_lt_half])).2
          (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
          (⟨hpm_pos.le, by linarith [hpm_lt_t0, t₀_lt_half]⟩ : p_max ∈ Icc 0 1)
          (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
        simp only [smul_eq_mul, ← hcomb, binaryConv_comm 0 δ₁, binaryConv_zero_right, hconv_pm] at hcc
        have hpm_ineq : L₁ * p_max ≤ binaryEntropy t₀ - binaryEntropy δ₁ := by
          have : L₁ * p_max ≤ L₁ * t₀ := mul_le_mul_of_nonneg_left hpm_lt_t0 L₁_pos.le
          unfold c₀ at hc0; linarith
        have hlam_mul : lam * (L₁ * p_max) = L₁ * p := by
          dsimp only [lam]; field_simp [hpm_pos.ne']
        have h1 : lam * (L₁ * p_max) ≤ lam * (binaryEntropy t₀ - binaryEntropy δ₁) :=
          mul_le_mul_of_nonneg_left hpm_ineq hlam0
        linarith
      have htan := binaryEntropy_le_tangent (x := t₀) (y := min (1 / 2) (p + r))
        t₀_pos (by linarith [t₀_lt_half])
        (le_min (by norm_num) (by linarith)) (le_trans (min_le_left _ _) (by norm_num))
      have hmin_le : min (1 / 2) (p + r) ≤ p + r := min_le_right _ _
      have hmul_le : L₁ * (min (1 / 2) (p + r) - t₀) ≤ L₁ * (p + r - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) L₁_pos.le
      unfold c₀ L₁ at *
      linarith
  · simp only [psiHat, hrt, hr1, ↓reduceIte]
    push Not at hrt
    set p' : ℝ := min p (1 / 2 - r)
    have hp'0 : 0 ≤ p' := le_min hp0 (by linarith)
    have hp'1 : p' ≤ 1 / 2 - r := min_le_right _ _
    have hp'_le_p : p' ≤ p := min_le_left _ _
    have hred : binaryEntropy (min (1 / 2) (p + r)) - binaryEntropy (binaryConv p δ₁) ≤
        binaryEntropy (p' + r) - binaryEntropy (binaryConv p' δ₁) := by
      have hmin_eq : min (1 / 2) (p + r) = p' + r := by
        dsimp only [p']
        by_cases h : p ≤ 1 / 2 - r
        · rw [min_eq_left h, min_eq_right (by linarith)]
        · rw [min_eq_right (le_of_not_ge h), min_eq_left (by linarith)]; ring
      rw [hmin_eq]
      have hmono := binaryEntropy_conv_monoOn δ₁_pos.le δ₁_lt_half.le
        ⟨hp'0, by linarith⟩ ⟨hp0, hp1⟩ hp'_le_p
      linarith
    let g : ℝ → ℝ := fun u => binaryEntropy (u + r) - binaryEntropy (binaryConv u δ₁)
    have hg_cont : ContinuousOn g (Icc 0 (1 / 2 - r)) := by
      have h1 : ContinuousOn (fun u => binaryEntropy (u + r)) (Icc 0 (1 / 2 - r)) :=
        binaryEntropy_continuousOn.comp (continuousOn_id.add continuousOn_const)
          (fun u hu => ⟨by linarith [hu.1, hr0], by linarith [hu.2]⟩)
      have h2 : ContinuousOn (fun u => binaryEntropy (binaryConv u δ₁)) (Icc 0 (1 / 2 - r)) :=
        binaryEntropy_continuousOn.comp (Continuous.continuousOn (by unfold binaryConv; fun_prop))
          (fun u hu => by
            have hc := binaryConv_mem_Icc_half hu.1 (by linarith [hu.2, hr0]) δ₁_pos.le δ₁_lt_half.le
            exact ⟨hc.1, by linarith [hc.2]⟩)
      exact h1.sub h2
    have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) (1 / 2 - r),
        HasDerivAt g
          (log2 ((1 - (u + r)) / (u + r)) -
            (1 - 2 * δ₁) * log2 ((1 - binaryConv u δ₁) / binaryConv u δ₁)) u := by
      intro u hu
      have h1 : HasDerivAt (fun s => binaryEntropy (s + r)) (log2 ((1 - (u + r)) / (u + r))) u := by
        have hadd : HasDerivAt (fun s : ℝ => s + r) 1 u := (hasDerivAt_id' u).add_const r
        have hcomp := (hasDerivAt_binaryEntropy' (x := u + r)
          (by linarith [hu.1, hr0]) (by linarith [hu.2])).comp u hadd
        simpa only [Function.comp_def, mul_one] using hcomp
      have h2 := hasDerivAt_binaryEntropy_conv hu.1.le (by linarith [hu.2, hr0]) δ₁_pos δ₁_lt_half
      exact h1.sub h2
    have hg_anti : AntitoneOn g (Icc 0 (1 / 2 - r)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2 - r)) hg_cont
      · intro u hu; rw [interior_Icc] at hu
        exact (hg_deriv u hu).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hg_deriv u hu).deriv]
        have hu_le : u ≤ 1 / 2 - t₀ := by linarith [hu.2]
        have hx0 : 0 < u + t₀ := by linarith [hu.1, t₀_pos]
        have hx1 : u + t₀ < 1 := by linarith [hu.2, t₀_lt_half]
        have hxr_le : (1 - (u + r)) / (u + r) ≤ (1 - (u + t₀)) / (u + t₀) := by
          rw [div_le_div_iff₀ (by linarith [hu.1, hr0]) hx0]; nlinarith [hu.1]
        have hy0 : 0 < binaryConv u δ₁ := by
          unfold binaryConv; nlinarith [hu.1, hu.2, hr0, δ₁_pos, δ₁_lt_half]
        have hy1 : binaryConv u δ₁ ≤ 1 / 2 :=
          (binaryConv_mem_Icc_half hu.1.le (by linarith [hu.2, hr0]) δ₁_pos.le δ₁_lt_half.le).2
        have hpoly := dirty_paper_poly_ineq hu.1.le hu_le
        have hrat_pow : ((1 - (u + t₀)) / (u + t₀)) ^ 3 ≤ ((1 - binaryConv u δ₁) / binaryConv u δ₁) ^ 2 := by
          rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hx0 3) (pow_pos hy0 2)]
          linarith [hpoly]
        have hlog_pow : 3 * Real.log ((1 - (u + t₀)) / (u + t₀)) ≤
            2 * Real.log ((1 - binaryConv u δ₁) / binaryConv u δ₁) := by
          have h1 := Real.log_le_log (pow_pos (div_pos (by linarith) hx0) 3) hrat_pow
          rw [Real.log_pow, Real.log_pow] at h1
          push_cast at h1; exact h1
        have hlog_ur : Real.log ((1 - (u + r)) / (u + r)) ≤ Real.log ((1 - (u + t₀)) / (u + t₀)) :=
          Real.log_le_log (div_pos (by linarith [hu.2]) (by linarith [hu.1, hr0])) hxr_le
        have hlog_y_nn : 0 ≤ Real.log ((1 - binaryConv u δ₁) / binaryConv u δ₁) :=
          Real.log_nonneg ((one_le_div hy0).mpr (by linarith))
        have h23_le : (2 / 3 : ℝ) ≤ 1 - 2 * δ₁ := by unfold δ₁; norm_num
        have hlog_ineq : Real.log ((1 - (u + r)) / (u + r)) ≤
            (1 - 2 * δ₁) * Real.log ((1 - binaryConv u δ₁) / binaryConv u δ₁) := by
          nlinarith
        unfold log2
        have hdiv := div_le_div_of_nonneg_right hlog_ineq hlog2.le
        linarith [show (1 - 2 * δ₁) * Real.log ((1 - binaryConv u δ₁) / binaryConv u δ₁) / Real.log 2 =
          (1 - 2 * δ₁) * (Real.log ((1 - binaryConv u δ₁) / binaryConv u δ₁) / Real.log 2) by ring]
    have h0 := hg_anti ⟨le_rfl, by linarith⟩ ⟨hp'0, hp'1⟩ hp'0
    dsimp only [g] at h0
    rw [zero_add, binaryConv_comm 0 δ₁, binaryConv_zero_right] at h0
    linarith

/-- **100% Analytic Step 3b (Zero-Interval `η₁`-Bound):**
    assuming `(1 - 2 δ₂)^2 / C₂ ≤ 1 / C₁` and `c₀ / C₁ ≤ η₁`, for ALL `t ∈ [0, 1/2]`,
    `psiHat t / C₁ + (1 - h(t ★ δ₂)) / C₂ - 1 ≤ η₁`. -/
theorem psiHat_eta1_bound (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁) (hc0_le : c₀ / C₁ ≤ η₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    psiHat t / C₁ + (1 - binaryEntropy (binaryConv t δ₂)) / C₂ - 1 ≤ η₁ := by
  have htop : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      (binaryEntropy s - binaryEntropy δ₁) / C₁ + (1 - binaryEntropy (binaryConv s δ₂)) / C₂ - 1 ≤ 0 := by
    intro s hs0 hs1
    have h1 := one_sub_binaryEntropy_conv_le hs0 hs1 δ₂_pos δ₂_lt_half
    have hdiv := div_le_div_of_nonneg_right h1 hC2.le
    have hhs_le : 0 ≤ 1 - binaryEntropy s := by
      linarith [binaryEntropy_le_one hs0 (by linarith)]
    have hmul : (1 - 2 * δ₂) ^ 2 / C₂ * (1 - binaryEntropy s) ≤ (1 / C₁) * (1 - binaryEntropy s) :=
      mul_le_mul_of_nonneg_right hrat hhs_le
    have hC1_id : (binaryEntropy s - binaryEntropy δ₁) / C₁ - 1 = -((1 - binaryEntropy s) / C₁) := by
      have hne : C₁ ≠ 0 := hC1.ne'
      have hdef : binaryEntropy s - binaryEntropy δ₁ - C₁ = -(1 - binaryEntropy s) := by
        unfold C₁; ring
      rw [div_sub_one hne, hdef, neg_div]
    linarith [show (1 - 2 * δ₂) ^ 2 * (1 - binaryEntropy s) / C₂ =
        (1 - 2 * δ₂) ^ 2 / C₂ * (1 - binaryEntropy s) by ring,
      show (1 / C₁) * (1 - binaryEntropy s) = (1 - binaryEntropy s) / C₁ by ring]
  by_cases hrt : t ≤ t₀
  · simp only [psiHat, hrt, ↓reduceIte]
    set lam := t / t₀
    have hlam0 : 0 ≤ lam := div_nonneg ht0 t₀_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one t₀_pos).mpr hrt
    have ht_eq : t = (1 - lam) * 0 + lam * t₀ := by dsimp [lam]; field_simp [t₀_pos.ne']; ring
    have hcc := (binaryEntropy_conv_concaveOn δ₂_pos.le (by linarith [δ₂_lt_half])).2
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨t₀_pos.le, by linarith [t₀_lt_half]⟩ : t₀ ∈ Icc 0 1)
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, ← ht_eq, binaryConv_comm 0 δ₂, binaryConv_zero_right] at hcc
    have h0_val : (c₀ + L₁ * 0) / C₁ + (1 - binaryEntropy δ₂) / C₂ - 1 = c₀ / C₁ := by
      have : (1 - binaryEntropy δ₂) / C₂ = 1 := div_self hC2.ne'
      linarith [show (c₀ + L₁ * 0) / C₁ = c₀ / C₁ by ring]
    have ht0_val : (c₀ + L₁ * t₀) / C₁ + (1 - binaryEntropy (binaryConv t₀ δ₂)) / C₂ - 1 ≤ 0 := by
      have heq : c₀ + L₁ * t₀ = binaryEntropy t₀ - binaryEntropy δ₁ := by unfold c₀; ring
      rw [heq]; exact htop t₀ t₀_pos.le t₀_lt_half.le
    have hlin : (c₀ + L₁ * t) / C₁ = (1 - lam) * (c₀ / C₁) + lam * ((c₀ + L₁ * t₀) / C₁) := by
      have : t = lam * t₀ := by dsimp [lam]; field_simp [t₀_pos.ne']
      rw [this]; ring
    have hdiv_cc : ((1 - lam) * binaryEntropy δ₂ + lam * binaryEntropy (binaryConv t₀ δ₂)) / C₂ ≤
        binaryEntropy (binaryConv t δ₂) / C₂ :=
      div_le_div_of_nonneg_right hcc hC2.le
    have hη_nn : 0 ≤ η₁ := by unfold η₁; norm_num
    have hcomb : (c₀ + L₁ * t) / C₁ + (1 - binaryEntropy (binaryConv t δ₂)) / C₂ - 1 ≤
        (1 - lam) * ((c₀ + L₁ * 0) / C₁ + (1 - binaryEntropy δ₂) / C₂ - 1) +
        lam * ((c₀ + L₁ * t₀) / C₁ + (1 - binaryEntropy (binaryConv t₀ δ₂)) / C₂ - 1) := by
      rw [hlin]
      have h1 : (1 - binaryEntropy (binaryConv t δ₂)) / C₂ - 1 =
          (1 / C₂ - 1) - binaryEntropy (binaryConv t δ₂) / C₂ := by ring
      have h2 : (1 - lam) * ((c₀ + L₁ * 0) / C₁ + (1 - binaryEntropy δ₂) / C₂ - 1) +
          lam * ((c₀ + L₁ * t₀) / C₁ + (1 - binaryEntropy (binaryConv t₀ δ₂)) / C₂ - 1) =
          (1 - lam) * (c₀ / C₁) + lam * ((c₀ + L₁ * t₀) / C₁) + (1 / C₂ - 1) -
          ((1 - lam) * binaryEntropy δ₂ + lam * binaryEntropy (binaryConv t₀ δ₂)) / C₂ := by
        ring
      linarith
    rw [h0_val] at hcomb
    nlinarith
  · simp only [psiHat, hrt, ht1, ↓reduceIte]
    have hη_nn : 0 ≤ η₁ := by unfold η₁; norm_num
    linarith [htop t ht0 ht1]

/-! ### 5. Bounds `B1`, `B2A`, `fFun`, and `B1_a` Antitonicity -/

/-- Auxiliary function `f(t) = (h(t ★ δ₁) - h(δ₁))/C₁ - h(t ★ δ₂)/C₂`. -/
noncomputable def fFun (t : ℝ) : ℝ :=
  (binaryEntropy (binaryConv t δ₁) - binaryEntropy δ₁) / C₁ -
    binaryEntropy (binaryConv t δ₂) / C₂

/-- `a`-part of Bound 1: `B1_a(a) = 2 + (1 - h(a))/C₁ - (1 - h(a ★ δ₂))/(2 C₂) + η₁`. -/
noncomputable def B1_a (a : ℝ) : ℝ :=
  2 + (1 - binaryEntropy a) / C₁ - (1 - binaryEntropy (binaryConv a δ₂)) / (2 * C₂) + η₁

/-- `x₃`-part of Bound 1: `B1_x(x₃) = -(1 - h(x₃ ★ δ₂))/(2 C₂)`. -/
noncomputable def B1_x (x₃ : ℝ) : ℝ :=
  -(1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂)

/-- Bound 1: `B₁(a, x₃) = B1_a(a) + B1_x(x₃)`. -/
noncomputable def B1 (a x₃ : ℝ) : ℝ := B1_a a + B1_x x₃

/-- Two-line envelope `F_env(x₃) = min (-1218/1000) (-1257/1000 + (1/4) h(x₃))`. -/
noncomputable def F_env (x₃ : ℝ) : ℝ :=
  min (-1218 / 1000) (-1257 / 1000 + (1 / 4) * binaryEntropy x₃)

/-- Bound 2A: `B₂A(a, x₃)`. -/
noncomputable def B2A (a x₃ : ℝ) : ℝ :=
  (1 + C₁ / (2 * C₂)) +
  (binaryEntropy (binaryConv a δ₂) - binaryEntropy δ₂) / (2 * C₂) +
  (binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy (binaryConv x₃ δ₁) +
    binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
  F_env x₃

/-- `B1_a` is antitone on `[0, 1/2]`! -/
theorem B1_a_antitone (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁) :
    AntitoneOn B1_a (Icc 0 (1 / 2)) := by
  have hcont : ContinuousOn B1_a (Icc 0 (1 / 2)) := by
    unfold B1_a
    have h1 : ContinuousOn binaryEntropy (Icc 0 (1 / 2)) :=
      binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num))
    have h2 : ContinuousOn (fun s => binaryEntropy (binaryConv s δ₂)) (Icc 0 (1 / 2)) :=
      binaryEntropy_continuousOn.comp (Continuous.continuousOn (by unfold binaryConv; fun_prop))
        (fun s hs => by
          have hc := binaryConv_mem_Icc_half hs.1 hs.2 δ₂_pos.le δ₂_lt_half.le
          exact ⟨hc.1, by linarith [hc.2]⟩)
    exact ((continuousOn_const.add ((continuousOn_const.sub h1).div_const C₁)).sub
      ((continuousOn_const.sub h2).div_const (2 * C₂))).add continuousOn_const
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt B1_a
        (-log2 ((1 - s) / s) / C₁ +
          (1 - 2 * δ₂) * log2 ((1 - binaryConv s δ₂) / binaryConv s δ₂) / (2 * C₂)) s := by
    intro s hs
    have hbe := hasDerivAt_binaryEntropy' hs.1 (by linarith [hs.2])
    have hcomp := hasDerivAt_binaryEntropy_conv hs.1.le hs.2.le δ₂_pos δ₂_lt_half
    have hd1 : HasDerivAt (fun u => (1 - binaryEntropy u) / C₁) (-log2 ((1 - s) / s) / C₁) s :=
      (hbe.const_sub (1 : ℝ)).div_const C₁
    have hd2 : HasDerivAt (fun u => (1 - binaryEntropy (binaryConv u δ₂)) / (2 * C₂))
        (-((1 - 2 * δ₂) * log2 ((1 - binaryConv s δ₂) / binaryConv s δ₂)) / (2 * C₂)) s :=
      (hcomp.const_sub (1 : ℝ)).div_const (2 * C₂)
    have hd := ((hd1.const_add (2 : ℝ)).sub hd2).add_const η₁
    have hval : -log2 ((1 - s) / s) / C₁ -
        -((1 - 2 * δ₂) * log2 ((1 - binaryConv s δ₂) / binaryConv s δ₂)) / (2 * C₂) =
        -log2 ((1 - s) / s) / C₁ +
          (1 - 2 * δ₂) * log2 ((1 - binaryConv s δ₂) / binaryConv s δ₂) / (2 * C₂) := by ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hcont
  · intro s hs; rw [interior_Icc] at hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  · intro s hs; rw [interior_Icc] at hs
    rw [(hderiv s hs).deriv]
    have hle := deriv_binaryEntropy_conv_le hs.1 hs.2 δ₂_pos δ₂_lt_half
    have hlog_pos : 0 ≤ log2 ((1 - s) / s) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg ((one_le_div hs.1).mpr (by linarith [hs.2])))
        (Real.log_pos one_lt_two).le
    have h1 : (1 - 2 * δ₂) * log2 ((1 - binaryConv s δ₂) / binaryConv s δ₂) / (2 * C₂) ≤
        (1 - 2 * δ₂) ^ 2 * log2 ((1 - s) / s) / (2 * C₂) :=
      div_le_div_of_nonneg_right hle (by positivity)
    have h2 : (1 - 2 * δ₂) ^ 2 / (2 * C₂) ≤ 1 / C₁ := by
      have : (1 - 2 * δ₂) ^ 2 / (2 * C₂) ≤ (1 - 2 * δ₂) ^ 2 / C₂ := by
        have hnn : 0 ≤ (1 - 2 * δ₂) ^ 2 := sq_nonneg _
        have : (1 - 2 * δ₂) ^ 2 / (2 * C₂) = ((1 - 2 * δ₂) ^ 2 / C₂) / 2 := by ring
        have hpos : 0 ≤ (1 - 2 * δ₂) ^ 2 / C₂ := div_nonneg hnn hC2.le
        linarith
      linarith
    have h3 : (1 - 2 * δ₂) ^ 2 / (2 * C₂) * log2 ((1 - s) / s) ≤ (1 / C₁) * log2 ((1 - s) / s) :=
      mul_le_mul_of_nonneg_right h2 hlog_pos
    linarith [show (1 - 2 * δ₂) ^ 2 * log2 ((1 - s) / s) / (2 * C₂) =
        (1 - 2 * δ₂) ^ 2 / (2 * C₂) * log2 ((1 - s) / s) by ring,
      show (1 / C₁) * log2 ((1 - s) / s) = log2 ((1 - s) / s) / C₁ by ring,
      show -log2 ((1 - s) / s) / C₁ = -(log2 ((1 - s) / s) / C₁) by ring]

/-! ### 6. Affine-Chord Interval Certification Helpers -/

/-- General affine-chord lemma for `fFun t - bk * h(t) ≤ ak` on `[t₀, t₁] ⊆ [0, 1/2]`. -/
lemma fFun_le_on_interval (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    {t0 t1 ak bk : ℝ} (ht0 : 0 ≤ t0) (ht01 : t0 < t1) (ht1 : t1 ≤ 1 / 2) (hbk : 0 ≤ bk)
    (hv0 : (binaryEntropy (binaryConv ((t0 + t1) / 2) δ₁) +
      (1 - 2 * δ₁) * log2 ((1 - binaryConv ((t0 + t1) / 2) δ₁) / binaryConv ((t0 + t1) / 2) δ₁) *
        (t0 - (t0 + t1) / 2) - binaryEntropy δ₁) / C₁ -
      binaryEntropy (binaryConv t0 δ₂) / C₂ - bk * binaryEntropy t0 ≤ ak)
    (hv1 : (binaryEntropy (binaryConv ((t0 + t1) / 2) δ₁) +
      (1 - 2 * δ₁) * log2 ((1 - binaryConv ((t0 + t1) / 2) δ₁) / binaryConv ((t0 + t1) / 2) δ₁) *
        (t1 - (t0 + t1) / 2) - binaryEntropy δ₁) / C₁ -
      binaryEntropy (binaryConv t1 δ₂) / C₂ - bk * binaryEntropy t1 ≤ ak) :
    ∀ {t : ℝ}, t0 ≤ t → t ≤ t1 → fFun t ≤ ak + bk * binaryEntropy t := by
  intro t ht_lo ht_hi
  set tm := (t0 + t1) / 2
  set s1 := (1 - 2 * δ₁) * log2 ((1 - binaryConv tm δ₁) / binaryConv tm δ₁)
  set lam := (t - t0) / (t1 - t0)
  have hden : 0 < t1 - t0 := sub_pos.mpr ht01
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ht_comb : t = (1 - lam) * t0 + lam * t1 := by dsimp [lam]; field_simp [hden.ne']; ring
  have htan : binaryEntropy (binaryConv t δ₁) ≤ binaryEntropy (binaryConv tm δ₁) + s1 * (t - tm) :=
    binaryEntropy_conv_le_tangent (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
      (by linarith) (by linarith) δ₁_pos δ₁_lt_half
  have hch2 := (binaryEntropy_conv_concaveOn δ₂_pos.le (by linarith [δ₂_lt_half])).2
    (⟨ht0, by linarith⟩ : t0 ∈ Icc 0 1) (⟨by linarith, by linarith⟩ : t1 ∈ Icc 0 1)
    (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, ← ht_comb] at hch2
  have hch0 := binaryEntropy_concaveOn.2
    (⟨ht0, by linarith⟩ : t0 ∈ Icc 0 1) (⟨by linarith, by linarith⟩ : t1 ∈ Icc 0 1)
    (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  simp only [smul_eq_mul, ← ht_comb] at hch0
  have hlin_t : t - tm = (1 - lam) * (t0 - tm) + lam * (t1 - tm) := by
    rw [ht_comb]; ring
  have hdiv1 : (binaryEntropy (binaryConv t δ₁) - binaryEntropy δ₁) / C₁ ≤
      (1 - lam) * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t0 - tm) - binaryEntropy δ₁) / C₁) +
      lam * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t1 - tm) - binaryEntropy δ₁) / C₁) := by
    have h1 := div_le_div_of_nonneg_right (sub_le_sub_right htan (binaryEntropy δ₁)) hC1.le
    rw [hlin_t] at h1
    linarith [show (binaryEntropy (binaryConv tm δ₁) +
        s1 * ((1 - lam) * (t0 - tm) + lam * (t1 - tm)) - binaryEntropy δ₁) / C₁ =
      (1 - lam) * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t0 - tm) - binaryEntropy δ₁) / C₁) +
      lam * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t1 - tm) - binaryEntropy δ₁) / C₁) by ring]
  have hdiv2 : ((1 - lam) * binaryEntropy (binaryConv t0 δ₂) +
      lam * binaryEntropy (binaryConv t1 δ₂)) / C₂ ≤ binaryEntropy (binaryConv t δ₂) / C₂ :=
    div_le_div_of_nonneg_right hch2 hC2.le
  have hbk_ch : bk * ((1 - lam) * binaryEntropy t0 + lam * binaryEntropy t1) ≤ bk * binaryEntropy t :=
    mul_le_mul_of_nonneg_left hch0 hbk
  unfold fFun
  have hcomb : (1 - lam) * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t0 - tm) - binaryEntropy δ₁) / C₁ -
        binaryEntropy (binaryConv t0 δ₂) / C₂ - bk * binaryEntropy t0) +
      lam * ((binaryEntropy (binaryConv tm δ₁) + s1 * (t1 - tm) - binaryEntropy δ₁) / C₁ -
        binaryEntropy (binaryConv t1 δ₂) / C₂ - bk * binaryEntropy t1) ≤ ak := by
    nlinarith
  linarith [show ((1 - lam) * binaryEntropy (binaryConv t0 δ₂) +
      lam * binaryEntropy (binaryConv t1 δ₂)) / C₂ =
    (1 - lam) * (binaryEntropy (binaryConv t0 δ₂) / C₂) +
    lam * (binaryEntropy (binaryConv t1 δ₂) / C₂) by ring]

/-- General 1D strip certification lemma for `min (B1 a x₃) (B2A a x₃) ≤ U` on
    `a ∈ [0, 1/2]`, `x₃ ∈ [x0, x1]`, using `bk = 0` (`F_env x₃ ≤ -1218/1000`). -/
lemma strip_cert_line0 (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁)
    {x0 x1 ac U : ℝ} (hx0 : 0 ≤ x0) (hx01 : x0 < x1) (hx1 : x1 ≤ 1 / 2)
    (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1 / 2)
    (hB1 : B1 ac x1 ≤ U)
    (hB2_0 : (1 + C₁ / (2 * C₂)) +
      (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
      (binaryEntropy (binaryConv ((x0 + x1) / 2) δ₂) +
        (1 - 2 * δ₂) * log2 ((1 - binaryConv ((x0 + x1) / 2) δ₂) / binaryConv ((x0 + x1) / 2) δ₂) *
          (x0 - (x0 + x1) / 2) -
        binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
      (-1218 / 1000) ≤ U)
    (hB2_1 : (1 + C₁ / (2 * C₂)) +
      (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
      (binaryEntropy (binaryConv ((x0 + x1) / 2) δ₂) +
        (1 - 2 * δ₂) * log2 ((1 - binaryConv ((x0 + x1) / 2) δ₂) / binaryConv ((x0 + x1) / 2) δ₂) *
          (x1 - (x0 + x1) / 2) -
        binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
      (-1218 / 1000) ≤ U) :
    ∀ {a x₃ : ℝ}, 0 ≤ a → a ≤ 1 / 2 → x0 ≤ x₃ → x₃ ≤ x1 → min (B1 a x₃) (B2A a x₃) ≤ U := by
  intro a x₃ ha0 ha1 hx_lo hx_hi
  by_cases hac : ac ≤ a
  · refine le_trans (min_le_left _ _) ?_
    have h1 := B1_a_antitone hC1 hC2 hrat ⟨hac0, hac1⟩ ⟨ha0, ha1⟩ hac
    have h2 : B1_x x₃ ≤ B1_x x1 := by
      unfold B1_x
      have hm := binaryEntropy_conv_monoOn δ₂_pos.le δ₂_lt_half.le
        ⟨by linarith, by linarith⟩ ⟨by linarith, hx1⟩ hx_hi
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_left hm 1) (by positivity : (0 : ℝ) ≤ 2 * C₂)
      linarith [show -(1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂) =
          -((1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂)) by ring,
        show -(1 - binaryEntropy (binaryConv x1 δ₂)) / (2 * C₂) =
          -((1 - binaryEntropy (binaryConv x1 δ₂)) / (2 * C₂)) by ring]
    unfold B1 at hB1 ⊢
    linarith
  · push Not at hac
    refine le_trans (min_le_right _ _) ?_
    have ha_mono := binaryEntropy_conv_monoOn δ₂_pos.le δ₂_lt_half.le
      ⟨ha0, ha1⟩ ⟨hac0, hac1⟩ hac.le
    have hF : F_env x₃ ≤ -1218 / 1000 := min_le_left _ _
    set xm := (x0 + x1) / 2
    set s2 := (1 - 2 * δ₂) * log2 ((1 - binaryConv xm δ₂) / binaryConv xm δ₂)
    set lam := (x₃ - x0) / (x1 - x0)
    have hden : 0 < x1 - x0 := sub_pos.mpr hx01
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hx_comb : x₃ = (1 - lam) * x0 + lam * x1 := by dsimp [lam]; field_simp [hden.ne']; ring
    have htan : binaryEntropy (binaryConv x₃ δ₂) ≤ binaryEntropy (binaryConv xm δ₂) + s2 * (x₃ - xm) :=
      binaryEntropy_conv_le_tangent (by dsimp [xm]; linarith) (by dsimp [xm]; linarith)
        (by linarith) (by linarith) δ₂_pos δ₂_lt_half
    have hch1 := (binaryEntropy_conv_concaveOn δ₁_pos.le (by linarith [δ₁_lt_half])).2
      (⟨hx0, by linarith⟩ : x0 ∈ Icc 0 1) (⟨by linarith, by linarith⟩ : x1 ∈ Icc 0 1)
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, ← hx_comb] at hch1
    have hlin_x : x₃ - xm = (1 - lam) * (x0 - xm) + lam * (x1 - xm) := by rw [hx_comb]; ring
    have h2C2 : 0 < 2 * C₂ := by positivity
    have hnum_le : binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy (binaryConv x₃ δ₁) +
          binaryEntropy δ₁ + binaryEntropy δ₂ ≤
        (1 - lam) * (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) +
        lam * (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) := by
      rw [hlin_x] at htan; linarith
    have hdiv_x := div_le_div_of_nonneg_right hnum_le h2C2.le
    have hdiv_a := div_le_div_of_nonneg_right (sub_le_sub_right ha_mono (binaryEntropy δ₂)) h2C2.le
    unfold B2A
    have hcomb : (1 - lam) * ((1 + C₁ / (2 * C₂)) +
          (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
          (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
            binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
          (-1218 / 1000)) +
        lam * ((1 + C₁ / (2 * C₂)) +
          (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
          (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
            binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
          (-1218 / 1000)) ≤ U := by nlinarith
    linarith [show ((1 - lam) * (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) +
        lam * (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂)) / (2 * C₂) =
      (1 - lam) * ((binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂)) +
      lam * ((binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂)) by ring]

/-- General 1D strip certification lemma for `min (B1 a x₃) (B2A a x₃) ≤ U` on
    `a ∈ [0, 1/2]`, `x₃ ∈ [x0, x1]`, using `bk = 1/4` (`F_env x₃ ≤ -1257/1000 + (1/4) h(x₃)`). -/
lemma strip_cert_line1 (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁)
    {x0 x1 ac U : ℝ} (hx0 : 0 ≤ x0) (hx01 : x0 < x1) (hx1 : x1 ≤ 1 / 2)
    (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1 / 2)
    (hB1 : B1 ac x1 ≤ U)
    (hB2_0 : (1 + C₁ / (2 * C₂)) +
      (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
      (binaryEntropy (binaryConv ((x0 + x1) / 2) δ₂) +
        (1 - 2 * δ₂) * log2 ((1 - binaryConv ((x0 + x1) / 2) δ₂) / binaryConv ((x0 + x1) / 2) δ₂) *
          (x0 - (x0 + x1) / 2) -
        binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
      (-1257 / 1000 + (1 / 4) * (binaryEntropy ((x0 + x1) / 2) +
        log2 ((1 - (x0 + x1) / 2) / ((x0 + x1) / 2)) * (x0 - (x0 + x1) / 2))) ≤ U)
    (hB2_1 : (1 + C₁ / (2 * C₂)) +
      (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
      (binaryEntropy (binaryConv ((x0 + x1) / 2) δ₂) +
        (1 - 2 * δ₂) * log2 ((1 - binaryConv ((x0 + x1) / 2) δ₂) / binaryConv ((x0 + x1) / 2) δ₂) *
          (x1 - (x0 + x1) / 2) -
        binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
      (-1257 / 1000 + (1 / 4) * (binaryEntropy ((x0 + x1) / 2) +
        log2 ((1 - (x0 + x1) / 2) / ((x0 + x1) / 2)) * (x1 - (x0 + x1) / 2))) ≤ U) :
    ∀ {a x₃ : ℝ}, 0 ≤ a → a ≤ 1 / 2 → x0 ≤ x₃ → x₃ ≤ x1 → min (B1 a x₃) (B2A a x₃) ≤ U := by
  intro a x₃ ha0 ha1 hx_lo hx_hi
  by_cases hac : ac ≤ a
  · refine le_trans (min_le_left _ _) ?_
    have h1 := B1_a_antitone hC1 hC2 hrat ⟨hac0, hac1⟩ ⟨ha0, ha1⟩ hac
    have h2 : B1_x x₃ ≤ B1_x x1 := by
      unfold B1_x
      have hm := binaryEntropy_conv_monoOn δ₂_pos.le δ₂_lt_half.le
        ⟨by linarith, by linarith⟩ ⟨by linarith, hx1⟩ hx_hi
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_left hm 1) (by positivity : (0 : ℝ) ≤ 2 * C₂)
      linarith [show -(1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂) =
          -((1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂)) by ring,
        show -(1 - binaryEntropy (binaryConv x1 δ₂)) / (2 * C₂) =
          -((1 - binaryEntropy (binaryConv x1 δ₂)) / (2 * C₂)) by ring]
    unfold B1 at hB1 ⊢
    linarith
  · push Not at hac
    refine le_trans (min_le_right _ _) ?_
    have ha_mono := binaryEntropy_conv_monoOn δ₂_pos.le δ₂_lt_half.le
      ⟨ha0, ha1⟩ ⟨hac0, hac1⟩ hac.le
    have hF : F_env x₃ ≤ -1257 / 1000 + (1 / 4) * binaryEntropy x₃ := min_le_right _ _
    set xm := (x0 + x1) / 2
    set s2 := (1 - 2 * δ₂) * log2 ((1 - binaryConv xm δ₂) / binaryConv xm δ₂)
    set sh := log2 ((1 - xm) / xm)
    set lam := (x₃ - x0) / (x1 - x0)
    have hden : 0 < x1 - x0 := sub_pos.mpr hx01
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hx_comb : x₃ = (1 - lam) * x0 + lam * x1 := by dsimp [lam]; field_simp [hden.ne']; ring
    have htan2 : binaryEntropy (binaryConv x₃ δ₂) ≤ binaryEntropy (binaryConv xm δ₂) + s2 * (x₃ - xm) :=
      binaryEntropy_conv_le_tangent (by dsimp [xm]; linarith) (by dsimp [xm]; linarith)
        (by linarith) (by linarith) δ₂_pos δ₂_lt_half
    have htan0 : binaryEntropy x₃ ≤ binaryEntropy xm + sh * (x₃ - xm) :=
      binaryEntropy_le_tangent (by dsimp [xm]; linarith) (by dsimp [xm]; linarith)
        (by linarith) (by linarith)
    have hch1 := (binaryEntropy_conv_concaveOn δ₁_pos.le (by linarith [δ₁_lt_half])).2
      (⟨hx0, by linarith⟩ : x0 ∈ Icc 0 1) (⟨by linarith, by linarith⟩ : x1 ∈ Icc 0 1)
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul, ← hx_comb] at hch1
    have hlin_x : x₃ - xm = (1 - lam) * (x0 - xm) + lam * (x1 - xm) := by rw [hx_comb]; ring
    have h2C2 : 0 < 2 * C₂ := by positivity
    have hnum_le : binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy (binaryConv x₃ δ₁) +
          binaryEntropy δ₁ + binaryEntropy δ₂ ≤
        (1 - lam) * (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) +
        lam * (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) := by
      rw [hlin_x] at htan2; linarith
    have hdiv_x := div_le_div_of_nonneg_right hnum_le h2C2.le
    have hdiv_a := div_le_div_of_nonneg_right (sub_le_sub_right ha_mono (binaryEntropy δ₂)) h2C2.le
    rw [hlin_x] at htan0
    unfold B2A
    have hcomb : (1 - lam) * ((1 + C₁ / (2 * C₂)) +
          (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
          (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
            binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
          (-1257 / 1000 + (1 / 4) * (binaryEntropy xm + sh * (x0 - xm)))) +
        lam * ((1 + C₁ / (2 * C₂)) +
          (binaryEntropy (binaryConv ac δ₂) - binaryEntropy δ₂) / (2 * C₂) +
          (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
            binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
          (-1257 / 1000 + (1 / 4) * (binaryEntropy xm + sh * (x1 - xm)))) ≤ U := by nlinarith
    linarith [show ((1 - lam) * (binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) +
        lam * (binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂)) / (2 * C₂) =
      (1 - lam) * ((binaryEntropy (binaryConv xm δ₂) + s2 * (x0 - xm) -
          binaryEntropy (binaryConv x0 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂)) +
      lam * ((binaryEntropy (binaryConv xm δ₂) + s2 * (x1 - xm) -
          binaryEntropy (binaryConv x1 δ₁) + binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂)) by ring]

end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
