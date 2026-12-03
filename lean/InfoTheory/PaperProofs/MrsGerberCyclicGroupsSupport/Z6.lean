import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1 of the manuscript (`ℤ/6ℤ`), for both `f₆` and Jog–Anantharam's `f̃₆`

* `lemma2_part1`, `lemma2_part2` — Lemma 2 as stated in the paper (general `x* ∈ (1/2, 1)` with
  `g_b'(x*) = 0`, `g_b''(x*) < 0`, conclusion `max_{[1/3,1]} g_b = max(0, g_b(x*))`);
* `theorem1_*` — every display of Theorem 1, for `f₆` (`fGe (Fin 6)`) and `f̃₆` (`fEq (Fin 6)`);
* `printed_*` — every printed rational enclosure of Section III;
* `jogAnantharamConjecture1_false` — Conjecture 1 of Jog–Anantharam (arXiv:1207.6355, p. 3),
  stated verbatim for their equality-constrained `f_G`, is false.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Solutions.MrsGerberGeneral

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

/-! ### Lemma 2 -/

/-- General form of the envelope maximization (paper Lemma 2(2)): if `ln 2 < b < (9/8) ln 2`
and `x* ∈ (1/2, 1)` satisfies `g_b'(x*) = 0` and `g_b''(x*) < 0`, then
`g_b(x) ≤ max 0 (g_b(x*))` for all `x ∈ [1/3, 1]`. -/
lemma gEnv_le_max_zero_peak_general {b xstar : ℝ}
    (hb_lo : Real.log 2 < b) (hb_hi : b < (9 / 8) * Real.log 2)
    (hxs_lo : 1 / 2 < xstar) (hxs_hi : xstar < 1)
    (hxs_crit : gEnv' b xstar = 0)
    (hxs_conc : 9 / 2 - b / (Real.log 2 * xstar * (1 - xstar)) < 0) :
    ∀ x ∈ Set.Icc (1 / 3 : ℝ) 1, gEnv b x ≤ max 0 (gEnv b xstar) := by
  have hb_pos : 0 < b := lt_trans log_two_pos hb_lo
  -- Explicit inflection points x₁ = 1/2 - δ, x₂ = 1/2 + δ where x(1 - x) = 2b / (9 ln 2)
  set c : ℝ := 2 * b / (9 * Real.log 2)
  have hc_lo : (2 : ℝ) / 9 < c := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hc_hi : c < 1 / 4 := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set δ : ℝ := Real.sqrt (1 / 4 - c)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = 1 / 4 - c := Real.sq_sqrt (by linarith)
  have hδ_lt : δ < 1 / 6 := by
    have hsq : δ ^ 2 < (1 / 6 : ℝ) ^ 2 := by rw [hδ_sq]; linarith
    nlinarith [hδ_pos]
  set x₁ : ℝ := 1 / 2 - δ
  set x₂ : ℝ := 1 / 2 + δ
  have hx₁_gt : (1 : ℝ) / 3 < x₁ := by dsimp only [x₁]; linarith
  have hx₁_lt : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
  have hx₂_lt : x₂ < xstar := by
    have hprod : (xstar - x₁) * (x₂ - xstar) = xstar * (1 - xstar) - c := by
      have : (xstar - x₁) * (x₂ - xstar) = δ ^ 2 - (xstar - 1 / 2) ^ 2 := by
        dsimp only [x₁, x₂]; ring
      rw [this, hδ_sq]; ring
    have hpos : 0 < xstar * (1 - xstar) := mul_pos (by linarith) (by linarith)
    have hL := log_two_pos
    have hlt : xstar * (1 - xstar) < c := by
      dsimp only [c]
      rw [sub_neg, lt_div_iff₀ (by positivity)] at hxs_conc
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hneg : (xstar - x₁) * (x₂ - xstar) < 0 := by rw [hprod]; linarith
    have hx1lt : 0 < xstar - x₁ := by dsimp only [x₁]; linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  -- Continuity of g_b on [1/3, 1]
  have hg_cont : ContinuousOn (gEnv b) (Set.Icc (1 / 3 : ℝ) 1) := by
    unfold gEnv psiB
    have h1 : ContinuousOn negPLogP (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have h2 : ContinuousOn (fun t : ℝ => negPLogP ((1 - t) / 2 + 0)) (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.comp
        (((continuous_const.sub continuous_id).div_const 2).add continuous_const).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have h3 : ContinuousOn (fun t : ℝ => negPLogP ((1 - t) / 2 - 0)) (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.comp
        (((continuous_const.sub continuous_id).div_const 2).sub continuous_const).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have hpoly : ContinuousOn (fun t : ℝ => (3 * t - 1) ^ 2 / 4 + 3 * (0 : ℝ) ^ 2)
        (Set.Icc (1 / 3 : ℝ) 1) :=
      ((((continuous_const.mul continuous_id).sub continuous_const).pow 2).div_const 4 |>.add
        continuous_const).continuousOn
    exact (hpoly.add (continuousOn_const.mul ((h1.add h2).add h3))).sub continuousOn_const
  -- Sign of g_b''(t) in terms of (t - x₁)(x₂ - t)
  have hdd_sign : ∀ t : ℝ, 0 < t → t < 1 →
      9 / 2 - b / (Real.log 2 * t * (1 - t)) =
        (9 / 2) * ((t - x₁) * (x₂ - t)) / (t * (1 - t)) := by
    intro t ht0 ht1
    have hprod : (t - x₁) * (x₂ - t) = t * (1 - t) - c := by
      have : (t - x₁) * (x₂ - t) = δ ^ 2 - (t - 1 / 2) ^ 2 := by
        dsimp only [x₁, x₂]; ring
      rw [this, hδ_sq]; ring
    rw [hprod]
    dsimp only [c]
    field_simp [ne_of_gt ht0, ne_of_gt (sub_pos.mpr ht1), log_two_ne_zero]
  -- Interval 1: [1/3, x₁] -> g_b'' ≤ 0 and g_b'(1/3) = 0 -> g_b antitone, so g_b ≤ g_b(1/3) = 0
  have hI1 : ∀ x ∈ Set.Icc (1 / 3 : ℝ) x₁, gEnv b x ≤ 0 := by
    have hanti : AntitoneOn (gEnv b) (Set.Icc (1 / 3 : ℝ) x₁) :=
      antitoneOn_of_deriv2_nonpos_Icc (gEnv b) (gEnv' b) hx₁_gt
        (hg_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
        (fun t ht => hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2]))
        (fun t ht => by
          refine ⟨9 / 2 - b / (Real.log 2 * t * (1 - t)),
            hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2]), ?_⟩
          rw [hdd_sign t (by linarith [ht.1]) (by linarith [ht.2])]
          have hnum : (t - x₁) * (x₂ - t) ≤ 0 := by nlinarith [ht.2, hx₁_lt]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden))
        (gEnv'_third b)
    intro x hx
    rw [← gEnv_third b]
    exact hanti ⟨le_rfl, le_of_lt hx₁_gt⟩ hx hx.1
  -- Interval 3: [x₂, 1) -> g_b'' ≤ 0 -> g_b' antitone on [x₂, 1)
  have hg'_anti_right : AntitoneOn (gEnv' b) (Set.Ico x₂ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico x₂ 1)
      (fun t ht => (hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        exact (hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        rw [(hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).deriv,
          hdd_sign t (by linarith [ht.1]) ht.2]
        have hnum : (t - x₁) * (x₂ - t) ≤ 0 := by nlinarith [ht.1, hx₁_lt]
        have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden))
  -- On [x₂, xstar], g_b' ≥ g_b'(xstar) = 0 -> g_b monotone -> g_b(x) ≤ g_b(xstar)
  have hI3a : ∀ x ∈ Set.Icc x₂ xstar, gEnv b x ≤ gEnv b xstar := by
    have hmono : MonotoneOn (gEnv b) (Set.Icc x₂ xstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₂ xstar)
        (hg_cont.mono (Set.Icc_subset_Icc (by linarith) (le_of_lt hxs_hi)))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2])).deriv, ← hxs_crit]
          exact hg'_anti_right ⟨le_of_lt ht.1, lt_trans ht.2 hxs_hi⟩ ⟨le_of_lt hx₂_lt, hxs_hi⟩
            (le_of_lt ht.2))
    intro x hx
    exact hmono hx ⟨le_of_lt hx₂_lt, le_rfl⟩ hx.2
  -- On [xstar, 1], g_b' ≤ g_b'(xstar) = 0 -> g_b antitone -> g_b(x) ≤ g_b(xstar)
  have hI3b : ∀ x ∈ Set.Icc xstar 1, gEnv b x ≤ gEnv b xstar := by
    have hanti : AntitoneOn (gEnv b) (Set.Icc xstar 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc xstar 1)
        (hg_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hasDerivAt_gEnv (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_gEnv (by linarith [ht.1]) ht.2).deriv, ← hxs_crit]
          exact hg'_anti_right ⟨le_of_lt hx₂_lt, hxs_hi⟩ ⟨le_of_lt (lt_trans hx₂_lt ht.1), ht.2⟩
            (le_of_lt ht.1))
    intro x hx
    exact hanti ⟨le_rfl, le_of_lt hxs_hi⟩ hx hx.1
  -- Interval 2: [x₁, x₂] -> g_b'' ≥ 0 -> g_b' monotone -> g_b(x) ≤ max (g_b x₁) (g_b x₂)
  have hI2 : ∀ x ∈ Set.Icc x₁ x₂, gEnv b x ≤ max 0 (gEnv b xstar) := by
    have hg'_mono_mid : MonotoneOn (gEnv' b) (Set.Ioo x₁ x₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo x₁ x₂)
        (fun t ht => (hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          exact (hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          rw [(hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).deriv,
            hdd_sign t (by linarith [ht.1]) (by linarith [ht.2])]
          have hnum : 0 ≤ (t - x₁) * (x₂ - t) := by nlinarith [ht.1, ht.2]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
          exact div_nonneg (by linarith) (le_of_lt hden))
    intro x hx
    have hle := le_max_endpoints_of_deriv_monotoneOn (gEnv b) (gEnv' b)
      (hg_cont.mono (Set.Icc_subset_Icc (le_of_lt hx₁_gt) (by linarith)))
      (fun t ht => hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2]))
      hg'_mono_mid x hx
    have h1 : gEnv b x₁ ≤ 0 := hI1 x₁ ⟨le_of_lt hx₁_gt, le_rfl⟩
    have h2 : gEnv b x₂ ≤ gEnv b xstar := hI3a x₂ ⟨le_rfl, le_of_lt hx₂_lt⟩
    exact le_trans hle (max_le_max h1 h2)
  -- Assemble all four subintervals covering [1/3, 1]
  intro x hx
  by_cases h1 : x ≤ x₁
  · exact le_trans (hI1 x ⟨hx.1, h1⟩) (le_max_left _ _)
  · by_cases h2 : x ≤ x₂
    · exact hI2 x ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : x ≤ xstar
      · exact le_trans (hI3a x ⟨le_of_not_ge h2, h3⟩) (le_max_right _ _)
      · exact le_trans (hI3b x ⟨le_of_not_ge h3, hx.2⟩) (le_max_right _ _)

/-- **Lemma 2(1)** (unified `y`-monotonicity): for `b > ln 2`, `x ∈ [1/3, 1]` and
`y ∈ [0, y_max(x)]` with `y_max(x) = min((1-x)/2, (3x-1)/2)`,
`Ψ_b(x, y_max(x)) ≤ Ψ_b(x, y) ≤ Ψ_b(x, 0)`. Here `psiB b x y = t(x, y) + b H(x, y)` in the
coordinates `p = (x, (1-x)/2 + y, (1-x)/2 - y)` (see `ordered_triple_of_probDist`). -/
theorem lemma2_part1 {b x y : ℝ} (hb : Real.log 2 < b) (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ min ((1 - x) / 2) ((3 * x - 1) / 2)) :
    psiB b x (min ((1 - x) / 2) ((3 * x - 1) / 2)) ≤ psiB b x y ∧ psiB b x y ≤ psiB b x 0 := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · have hm : min ((1 - (1 : ℝ)) / 2) ((3 * 1 - 1) / 2) = 0 := by norm_num
    rw [hm] at hy1 ⊢
    have hy : y = 0 := le_antisymm hy1 hy0
    subst hy; exact ⟨le_rfl, le_rfl⟩
  · have hanti := psiB_antitone_y hb hx0 hxlt
    have hm1 : min ((1 - x) / 2) ((3 * x - 1) / 2) ≤ (1 - x) / 2 := min_le_left _ _
    have hm0 : 0 ≤ min ((1 - x) / 2) ((3 * x - 1) / 2) := le_min (by linarith) (by linarith)
    exact ⟨hanti ⟨hy0, hy1.trans hm1⟩ ⟨hm0, hm1⟩ hy1,
      hanti ⟨le_rfl, by linarith⟩ ⟨hy0, hy1.trans hm1⟩ hy0⟩

/-- **Lemma 2(2)** as stated in the paper: `g_b(x) = Ψ_b(x, 0) - b log₂ 3` (`gEnv b`). If
`ln 2 < b < (9/8) ln 2` and `x* ∈ (1/2, 1)` has `g_b'(x*) = 0` and `g_b''(x*) < 0`, then
`max_{x ∈ [1/3, 1]} g_b(x) = max(0, g_b(x*))`. Derivatives are Mathlib's `deriv`. -/
theorem lemma2_part2 {b xstar : ℝ} (hb_lo : Real.log 2 < b) (hb_hi : b < 9 / 8 * Real.log 2)
    (hxs_lo : 1 / 2 < xstar) (hxs_hi : xstar < 1)
    (hcrit : deriv (gEnv b) xstar = 0) (hconc : deriv (deriv (gEnv b)) xstar < 0) :
    IsGreatest (gEnv b '' Set.Icc (1 / 3 : ℝ) 1) (max 0 (gEnv b xstar)) := by
  have hx0 : 0 < xstar := by linarith
  have hd1 : deriv (gEnv b) xstar = gEnv' b xstar := (hasDerivAt_gEnv hx0 hxs_hi).deriv
  have hev : deriv (gEnv b) =ᶠ[nhds xstar] gEnv' b := by
    filter_upwards [Ioo_mem_nhds hx0 hxs_hi] with t ht
    exact (hasDerivAt_gEnv ht.1 ht.2).deriv
  have hd2 : deriv (deriv (gEnv b)) xstar = 9 / 2 - b / (Real.log 2 * xstar * (1 - xstar)) := by
    rw [hev.deriv_eq]; exact (hasDerivAt_gEnv' hx0 hxs_hi).deriv
  rw [hd1] at hcrit
  rw [hd2] at hconc
  have hle := gEnv_le_max_zero_peak_general hb_lo hb_hi hxs_lo hxs_hi hcrit hconc
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (gEnv b xstar) with h | h
    · rw [max_eq_right h]; exact ⟨xstar, ⟨by linarith, hxs_hi.le⟩, rfl⟩
    · rw [max_eq_left h]; exact ⟨1 / 3, ⟨le_rfl, by norm_num⟩, gEnv_third b⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hle x hx

/-! ### Lemmas 1, 3, 4, 5 (restated from the `ℤ/6ℤ` disproof) -/

/-- **Lemma 1** (Fourier multiplicativity on `ℤ/3ℤ`): `t(p * q) = t(p) t(q)`. -/
theorem lemma1_mult (p q : ProbDist (Fin 3)) : t3 (conv3 p q) = t3 p * t3 q := t3_conv3 p q

/-- **Lemma 3**: `t(p) ≤ (3/4)(log₂ 3 - H(p))` on `Δ₃`. -/
theorem lemma3_L1 (p : ProbDist (Fin 3)) :
    t3 p ≤ (3 / 4 : ℝ) * (log2 3 - shannonEntropy p) := lemma1 p

/-- **Lemma 4**: `t(p) ≤ 1/25 + (7/10)(log₂ 3 - H(p))` on `Δ₃`. -/
theorem lemma4_L2 (p : ProbDist (Fin 3)) :
    t3 p ≤ 1 / 25 + (7 / 10 : ℝ) * (log2 3 - shannonEntropy p) := lemma2 p

/-- **Lemma 5**: `H(r) ≥ max(log₂ 3 - log₂(1 + 2t(r)), (4/3)(1 - t(r)))` on `Δ₃`. -/
theorem lemma5_L3 (r : ProbDist (Fin 3)) :
    max (log2 3 - log2 (1 + 2 * t3 r)) ((4 / 3 : ℝ) * (1 - t3 r)) ≤ shannonEntropy r :=
  max_le (lemma3a r) (lemma3b r)

/-! ### Printed rational enclosures (Section III) -/

/-- Eq. (ln2-bounds): `842/1215 < ln 2 < 1123/1620 < 7/10`, and `0.693 < ln 2 < 0.7`. -/
theorem printed_ln2_bounds :
    (842 : ℝ) / 1215 < Real.log 2 ∧ Real.log 2 < 1123 / 1620 ∧ (1123 : ℝ) / 1620 < 7 / 10 ∧
      (0.693 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.7 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨by linarith, by linarith, by norm_num, by linarith, by linarith⟩

/-- Eq. (ln32-bound): `ln(3/2) < 1/2 - 1/8 + 1/24 = 5/12`. -/
theorem printed_ln32_bound : Real.log (3 / 2) < 1 / 2 - 1 / 8 + 1 / 24 ∧
    (1 / 2 - 1 / 8 + 1 / 24 : ℝ) = 5 / 12 := by
  refine ⟨?_, by norm_num⟩
  have := log_three_halves_le
  linarith

/-- Eq. (log23-bound): `3^17 = 129140163 < 134217728 = 2^27`, hence `log₂ 3 < 27/17 < 1.5883`. -/
theorem printed_log23_bound :
    (3 : ℕ) ^ 17 = 129140163 ∧ (129140163 : ℕ) < 134217728 ∧ (2 : ℕ) ^ 27 = 134217728 ∧
      log2 3 < 27 / 17 ∧ (27 : ℝ) / 17 < 1.5883 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have hpow : ((3 : ℝ) ^ (17 : ℕ)) < (2 : ℝ) ^ (27 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  unfold log2
  rw [div_lt_iff₀ log_two_pos]
  linarith

/-- The finite-`ε` numerics in the proof of Theorem 1 (`ε = 1/100`):
`τ(1) = 1/25 + (7/10)(1.01) = 0.747 < 1`; Case 1: `2ε + m ≤ 13/25` for `m ≤ 1/2` and
`(9/(8 ln 2))(13/25) = 117/(200 ln 2) < 117/(200 · 0.693) < 0.85 < 1`;
Case 2: `B₂(1/2) = 405797/250000 = 1.623188`, `B₂(1) = 1191991/750000`, both `> 1.5883`;
and `9 ln(3/2) < 9 · 5/12 = 3.75 < 3.841992 = 8 (0.693)² < 8 (ln 2)²`. -/
theorem printed_theorem1_numerics :
    (1 / 25 + 7 / 10 * (1 + 1 / 100) : ℝ) = 0.747 ∧ (0.747 : ℝ) < 1 ∧
    (2 * (1 / 100) + 1 / 2 : ℝ) = 13 / 25 ∧
    9 / (8 * Real.log 2) * (13 / 25) = 117 / (200 * Real.log 2) ∧
    117 / (200 * Real.log 2) < 117 / (200 * 0.693) ∧ (117 / (200 * 0.693) : ℝ) < 0.85 ∧
    (1 / 2 + 4 / 3 * (1 - (1 / 25 + 7 / 10 * (1 / 100 + 1 / 2)) ^ 2) : ℝ) = 405797 / 250000 ∧
    (405797 / 250000 : ℝ) = 1.623188 ∧
    (1 + 4 / 3 * (1 - (1 / 25 + 7 / 10 * (1 / 100 + 1)) ^ 2) : ℝ) = 1191991 / 750000 ∧
    (1.5883 : ℝ) < 405797 / 250000 ∧ (1.5883 : ℝ) < 1191991 / 750000 ∧
    9 * Real.log (3 / 2) < 9 * (5 / 12) ∧ (9 * (5 / 12) : ℝ) = 3.75 ∧ (3.75 : ℝ) < 3.841992 ∧
    (3.841992 : ℝ) = 8 * 0.693 ^ 2 ∧ 8 * (0.693 : ℝ) ^ 2 < 8 * Real.log 2 ^ 2 := by
  have h1 := Real.log_two_gt_d9
  have h32 := log_three_halves_le
  have hL : 0 < Real.log 2 := log_two_pos
  refine ⟨by norm_num, by norm_num, by norm_num, by field_simp; ring, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · apply div_lt_div_of_pos_left (by norm_num) (by norm_num); linarith
  · have : (0.693 : ℝ) ^ 2 < Real.log 2 ^ 2 := by
      apply pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    linarith

/-- The certified margin printed after the proof of Theorem 1:
`(1/(log₂ 3 - 1) - 9/(8 ln 2)) ε² > 8.647 · 10⁻⁶` at `ε = 1/100`. -/
theorem printed_margin :
    (8.647e-6 : ℝ) < (1 / (log2 3 - 1) - 9 / (8 * Real.log 2)) * (1 / 100) ^ 2 := by
  have ha := Real.log_two_gt_d9
  have ha' := Real.log_two_lt_d9
  have hb := Real.log_three_near_10
  rw [abs_le] at hb
  have hlog : log2 3 - 1 = (Real.log 3 - Real.log 2) / Real.log 2 := by
    unfold log2; field_simp
  set a := Real.log 2
  set b := Real.log 3
  have hapos : 0 < a := by linarith
  have hba : 0 < b - a := by linarith
  rw [hlog, one_div_div]
  have h1 : (0.6931471803 : ℝ) / (1.09861228877 - 0.6931471803) ≤ a / (b - a) := by
    rw [div_le_div_iff₀ (by norm_num) hba]; nlinarith
  have h2 : 9 / (8 * a) ≤ 9 / (8 * 0.6931471803) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have h3 : (8.647e-6 : ℝ) < ((0.6931471803 : ℝ) / (1.09861228877 - 0.6931471803) -
      9 / (8 * 0.6931471803)) * (1 / 100) ^ 2 := by norm_num
  nlinarith

/-! ### Theorem 1 -/

/-- Addition modulo `q` on `Fin q` (as in the catalog's `minCyclicSumEntropy`) is the group law. -/
lemma cyclic_add_eq (q : ℕ) [NeZero q] (hq : 0 < q) :
    (fun xy : Fin q × Fin q => (⟨(xy.1.1 + xy.2.1) % q, Nat.mod_lt _ hq⟩ : Fin q)) =
      fun xy => xy.1 + xy.2 := by
  funext xy; apply Fin.ext; simp [Fin.val_add]

/-- The catalog function `minCyclicSumEntropy q` is `f_{ℤ/qℤ}` (`fGe (Fin q)`). -/
theorem minCyclicSumEntropy_eq_fGe (q : ℕ) [NeZero q] (hq : 0 < q) (u v : ℝ) :
    InfoTheory.Problems.MrsGerberGeneral.minCyclicSumEntropy q hq u v = fGe (Fin q) u v := by
  unfold InfoTheory.Problems.MrsGerberGeneral.minCyclicSumEntropy fGe sumDist
  rw [cyclic_add_eq q hq]

lemma add6_eq_add : add6 = fun z : Fin 6 × Fin 6 => z.1 + z.2 := cyclic_add_eq 6 (by norm_num)

/-- Every value in `[0, log₂|G|]` is the entropy of some law on `G`. -/
lemma exists_entropy_eq {G : Type*} [AddCommGroup G] [Fintype G] {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ log2 (Fintype.card G)) : ∃ P : ProbDist G, shannonEntropy P = h := by
  obtain ⟨P, -, hP⟩ := exists_invariant_entropy_eq (⊥ : AddSubgroup G) (h := h)
    (by rw [AddSubgroup.card_bot]; simpa [log2] using h0) h1
  exact ⟨P, hP⟩

lemma card_fin6 : Nat.card (Fin 6) = 6 := by simp

lemma log2_six' : log2 ((Fintype.card (Fin 6) : ℕ) : ℝ) = 1 + log2 3 := by
  rw [Fintype.card_fin]; push_cast; exact log2_six_eq

/-- The parameter `ε = 1/100`, `v = log₂ 3 - ε`, `λ = ε / (log₂ 3 - 1)` of Theorem 1. -/
def thmV : ℝ := log2 3 - 1 / 100
def thmLam : ℝ := (1 / 100 : ℝ) / (log2 3 - 1)

lemma thmLam_mem : 0 < thmLam ∧ thmLam < 1 := by
  have h := log2_three_ge
  unfold thmLam
  refine ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma thm_convex_combo : thmLam * 1 + (1 - thmLam) * log2 3 = thmV := by
  have h := log2_three_ge
  unfold thmLam thmV
  field_simp [show log2 3 - 1 ≠ 0 by linarith]
  ring

/-- Theorem 1, eq. (thm1-u1): `f₆(1, v) ≤ f̃₆(1, v) ≤ v`. -/
theorem theorem1_u1 : fGe (Fin 6) 1 thmV ≤ fEq (Fin 6) 1 thmV ∧ fEq (Fin 6) 1 thmV ≤ thmV := by
  have h3 := log2_three_ge
  have h3' := log2_three_le
  have P := proposition1 (G := Fin 6) (d₁ := 2) (d₂ := 3) (by simp) (by simp)
    (le_refl 2) (by norm_num) (v := thmV) (by push_cast; rw [log2_two]; unfold thmV; linarith)
    (by push_cast; unfold thmV; linarith)
  push_cast at P
  rw [log2_two] at P
  exact P.1

/-- Theorem 1, eq. (thm1-u2): `f₆(log₂ 3, v) ≤ f̃₆(log₂ 3, v) ≤ log₂ 3`. -/
theorem theorem1_u2 : fGe (Fin 6) (log2 3) thmV ≤ fEq (Fin 6) (log2 3) thmV ∧
    fEq (Fin 6) (log2 3) thmV ≤ log2 3 := by
  have h3 := log2_three_ge
  have P := proposition1 (G := Fin 6) (d₁ := 2) (d₂ := 3) (by simp) (by simp)
    (le_refl 2) (by norm_num) (v := thmV) (by push_cast; rw [log2_two]; unfold thmV; linarith)
    (by push_cast; unfold thmV; linarith)
  push_cast at P
  exact P.2

/-- Theorem 1, eq. (thm1-mid):
`f̃₆(v, v) ≥ f₆(v, v) ≥ log₂ 3 - (9 / (8 ln 2)) ε²` with `v = log₂ 3 - ε`, `ε = 1/100`. -/
theorem theorem1_mid :
    log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ≤ fGe (Fin 6) thmV thmV ∧
      fGe (Fin 6) thmV thmV ≤ fEq (Fin 6) thmV thmV := by
  have h3 := log2_three_ge
  have hv0 : 0 ≤ thmV := by unfold thmV; linarith
  have hvG : thmV ≤ log2 (Fintype.card (Fin 6)) := by rw [log2_six']; unfold thmV; linarith
  obtain ⟨R, hR⟩ := exists_entropy_eq (G := Fin 6) hv0 hvG
  refine ⟨le_fGe ⟨R, R, hR.ge, hR.ge⟩ fun P Q hP hQ => ?_, fGe_le_fEq ⟨R, R, hR, hR⟩⟩
  have := global_lower_bound P Q hP hQ
  rwa [add6_eq_add] at this

/-- The key coefficient inequality `9 / (8 ln 2) < 1 / (log₂ 3 - 1)`. -/
theorem theorem1_coeff : 9 / (8 * Real.log 2) < 1 / (log2 3 - 1) := key_coeff_ineq

lemma secant_value : thmLam * thmV + (1 - thmLam) * log2 3 =
    log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 := by
  have h := log2_three_ge
  unfold thmLam thmV
  field_simp [show log2 3 - 1 ≠ 0 by linarith]
  ring

lemma strict_gap : log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 <
    log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 := by
  have hk := key_coeff_ineq
  nlinarith [show (0 : ℝ) < (1 / 100 : ℝ) ^ 2 by norm_num]

/-- Theorem 1, eq. (thm1-viol), for `f₆`:
`λ f₆(1, v) + (1 - λ) f₆(log₂ 3, v) ≤ log₂ 3 - ε²/(log₂ 3 - 1) < log₂ 3 - (9/(8 ln 2)) ε²
  ≤ f₆(λ·1 + (1 - λ) log₂ 3, v)`. -/
theorem theorem1_violation_fGe :
    thmLam * fGe (Fin 6) 1 thmV + (1 - thmLam) * fGe (Fin 6) (log2 3) thmV ≤
        log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 ∧
      log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 <
        log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ∧
      log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ≤
        fGe (Fin 6) (thmLam * 1 + (1 - thmLam) * log2 3) thmV := by
  obtain ⟨hl0, hl1⟩ := thmLam_mem
  obtain ⟨a1, a2⟩ := theorem1_u1
  obtain ⟨b1, b2⟩ := theorem1_u2
  refine ⟨?_, strict_gap, by rw [thm_convex_combo]; exact theorem1_mid.1⟩
  rw [← secant_value]
  have := mul_le_mul_of_nonneg_left (a1.trans a2) hl0.le
  have := mul_le_mul_of_nonneg_left (b1.trans b2) (by linarith : 0 ≤ 1 - thmLam)
  linarith

/-- Theorem 1, eq. (thm1-viol), for Jog–Anantharam's `f̃₆`. -/
theorem theorem1_violation_fEq :
    thmLam * fEq (Fin 6) 1 thmV + (1 - thmLam) * fEq (Fin 6) (log2 3) thmV ≤
        log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 ∧
      log2 3 - 1 / (log2 3 - 1) * (1 / 100 : ℝ) ^ 2 <
        log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ∧
      log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ≤
        fEq (Fin 6) (thmLam * 1 + (1 - thmLam) * log2 3) thmV := by
  obtain ⟨hl0, hl1⟩ := thmLam_mem
  refine ⟨?_, strict_gap, by rw [thm_convex_combo]; exact theorem1_mid.1.trans theorem1_mid.2⟩
  rw [← secant_value]
  have := mul_le_mul_of_nonneg_left theorem1_u1.2 hl0.le
  have := mul_le_mul_of_nonneg_left theorem1_u2.2 (by linarith : 0 ≤ 1 - thmLam)
  linarith

lemma not_convex_of_violation (f : ℝ → ℝ)
    (h : thmLam * f 1 + (1 - thmLam) * f (log2 3) < f (thmLam * 1 + (1 - thmLam) * log2 3)) :
    ¬ ConvexOn ℝ (Set.Icc 0 (log2 6)) f := by
  intro hc
  have h3 := log2_three_ge
  have h6 := log2_six_eq
  obtain ⟨hl0, hl1⟩ := thmLam_mem
  have := hc.2 (x := 1) (y := log2 3) ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩
    hl0.le (by linarith : 0 ≤ 1 - thmLam) (by ring)
  simp only [smul_eq_mul] at this
  linarith

/-- **Theorem 1 (conclusion).** Neither `u ↦ f₆(u, v)` nor `u ↦ f̃₆(u, v)` is convex on
`[0, log₂ 6]`, where `v = log₂ 3 - 1/100`. -/
theorem theorem1_not_convex :
    ¬ ConvexOn ℝ (Set.Icc 0 (log2 6)) (fun u => fGe (Fin 6) u thmV) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 (log2 6)) (fun u => fEq (Fin 6) u thmV) := by
  obtain ⟨a1, a2, a3⟩ := theorem1_violation_fGe
  obtain ⟨b1, b2, b3⟩ := theorem1_violation_fEq
  exact ⟨not_convex_of_violation _ (by linarith), not_convex_of_violation _ (by linarith)⟩

/-! ### Jog–Anantharam's Conjecture 1, verbatim -/

/-- Jog–Anantharam's extremal function (arXiv:1207.6355, eq. (3)): for a finite abelian group
`G` and `x, y ∈ [0, log₂ |G|]`,
`f_G(x, y) = min { H(X + Y) : X, Y independent G-valued random variables, H(X) = x, H(Y) = y }`
(entropies in bits; the minimum is attained by compactness, so it equals this infimum). -/
def jogAnantharamF (G : Type*) [AddCommGroup G] [Fintype G] (x y : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ P Q : ProbDist G, shannonEntropy P = x ∧ shannonEntropy Q = y ∧
    r = shannonEntropy ((P.prod Q).map (fun z : G × G => z.1 + z.2)) }

/-- Jog–Anantharam, Conjecture 1 (Generalized MGL), arXiv:1207.6355, p. 3: "If `G` is a finite
abelian group, then `f_G(x, y)` is convex in `x` for a fixed `y`." -/
def JogAnantharamConjecture1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (y : ℝ), 0 ≤ y → y ≤ log2 (Fintype.card G) →
    ConvexOn ℝ (Set.Icc 0 (log2 (Fintype.card G))) (fun x => jogAnantharamF G x y)

lemma jogAnantharamF_eq_fEq (G : Type*) [AddCommGroup G] [Fintype G] (x y : ℝ) :
    jogAnantharamF G x y = fEq G x y := rfl

/-- On `ℤ/6ℤ` (`Fin 6` with addition mod 6), Jog–Anantharam's `f` is not convex in `x` for
`y = log₂ 3 - 1/100`. -/
theorem jogAnantharamF_Z6_not_convex :
    ¬ ConvexOn ℝ (Set.Icc 0 (log2 (Fintype.card (Fin 6)))) (fun x => jogAnantharamF (Fin 6) x (log2 3 - 1 / 100)) := by
  rw [Fintype.card_fin]; push_cast
  exact theorem1_not_convex.2

/-- **Jog–Anantharam's Conjecture 1 is false.** -/
theorem jogAnantharamConjecture1_false : ¬ JogAnantharamConjecture1 := by
  intro h
  have h3 := log2_three_ge
  have hy1 : log2 3 - 1 / 100 ≤ log2 (Fintype.card (Fin 6)) := by rw [log2_six']; linarith
  exact jogAnantharamF_Z6_not_convex (h (Fin 6) (log2 3 - 1 / 100) (by linarith) hy1)

/-! ### Remark 1 on `ℤ/6ℤ` -/

/-- **Remark 1.** On `ℤ/6ℤ` with `v ∈ (1, log₂ 3)`: `f₆(u, v) = f̃₆(u, v) = v` for `u ∈ [0, 1]`
and `f₆(u, v) = f̃₆(u, v) = u` for `u ∈ [log₂ 3, log₂ 6]`. -/
theorem remark1_Z6 {v : ℝ} (hv1 : 1 < v) (hv2 : v < log2 3) :
    (∀ u, 0 ≤ u → u ≤ 1 → fGe (Fin 6) u v = v ∧ fEq (Fin 6) u v = v) ∧
    (∀ u, log2 3 ≤ u → u ≤ log2 6 → fGe (Fin 6) u v = u ∧ fEq (Fin 6) u v = u) := by
  obtain ⟨K₂, hK₂⟩ := exists_addSubgroup_card_eq (G := Fin 6) (d := 2) (by simp)
  obtain ⟨K₃, hK₃⟩ := exists_addSubgroup_card_eq (G := Fin 6) (d := 3) (by simp)
  have h6 := log2_six'
  have h3 := log2_three_ge
  refine ⟨fun u hu0 hu1 => ?_, fun u hu0 hu1 => ?_⟩
  · exact remark1_left K₂ hu0 (by rw [hK₂]; push_cast; rw [log2_two]; exact hu1)
      (by rw [hK₂]; push_cast; rw [log2_two]; exact hv1.le) (by rw [h6]; linarith)
  · exact remark1_right K₃ (by rw [hK₃]; push_cast; exact hu0) (by rw [h6, ← log2_six_eq]; exact hu1)
      (by linarith) (by rw [hK₃]; push_cast; exact hv2.le)

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
