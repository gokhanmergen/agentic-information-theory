import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rates
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Certificates
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.TrifferentFourierLP

private theorem dimension_bound (F : CodeFamily) {R κ K δ b M B : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hκ : Tendsto F.relativeDimension atTop (𝓝 κ))
    (hK : κ ≤ K) (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hcert : 2 - 3 * δ < ballProfile b ∧ ternaryEntropy b < M ∧
      δ * Real.log 2 < (2 * M - K) * Real.log 3 ∧
      M * (Real.log 3 / Real.log 2) < B) :
    R * (Real.log 3 / Real.log 2) < B := by
  have hM : R < M := by
    by_contra! hn
    have hcut := hcert.2.2.1.trans_le (mul_le_mul_of_nonneg_right
      (show 2 * M - K ≤ 2 * R - κ by linarith) (Real.log_nonneg (by norm_num)))
    have h := rate_le_ball_of_dimension F hR hκ hδ hb hb' hcert.1 hcut
    linarith [hcert.2.1]
  refine (mul_lt_mul_of_pos_right hM ?_).trans hcert.2.2.2
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private theorem density_bound (F : CodeFamily) {R σ S δ b M B : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (hS : σ ≤ S) (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hcert : 2 - 3 * δ < ballProfile b ∧ ternaryEntropy b < M ∧
      δ * Real.log 2 < M * Real.log 3 - S ∧
      M * (Real.log 3 / Real.log 2) < B) :
    R * (Real.log 3 / Real.log 2) < B := by
  have h₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hκ : Tendsto F.relativeDimension atTop (𝓝 (σ / Real.log 3 + R)) := by
    refine ((hσ.div_const (Real.log 3)).add hR).congr fun n => ?_
    unfold CodeFamily.densityDefect
    rw [mul_div_cancel_right₀ _ h₃.ne']
    ring
  by_cases hMR : R < M
  · exact (mul_lt_mul_of_pos_right hMR
      (div_pos h₃ (Real.log_pos (by norm_num)))).trans hcert.2.2.2
  · have hcut : δ * Real.log 2 < (2 * R - (σ / Real.log 3 + R)) * Real.log 3 := by
      have he : (2 * R - (σ / Real.log 3 + R)) * Real.log 3 = R * Real.log 3 - σ := by
        field_simp
        ring
      rw [he]
      exact hcert.2.2.1.trans_le (sub_le_sub (mul_le_mul_of_nonneg_right (le_of_not_gt hMR)
        h₃.le) hS)
    have h := rate_le_ball_of_dimension F hR hκ hδ hb hb' hcert.1 hcut
    linarith [hcert.2.1]

/-- The Elias bound is beaten at limiting affine dimension at most one half. -/
theorem rate_bits_lt_05713 (F : CodeFamily) {R κ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hκ : Tendsto F.relativeDimension atTop (𝓝 κ))
    (h : κ ≤ 1 / 2) : R * (Real.log 3 / Real.log 2) < 5713 / 10000 :=
  dimension_bound F hR hκ h (by norm_num) (by norm_num) (by norm_num) half_certificate

/-- The Elias bound is beaten beyond limiting affine dimension one half. -/
theorem rate_bits_lt_05846 (F : CodeFamily) {R κ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hκ : Tendsto F.relativeDimension atTop (𝓝 κ))
    (h : κ ≤ 13 / 25) : R * (Real.log 3 / Real.log 2) < 2923 / 5000 :=
  dimension_bound F hR hκ h (by norm_num) (by norm_num) (by norm_num) dimension_052_certificate

/-- Exponential affine density at least `exp(-n/6)` gives a strict Elias improvement. -/
theorem rate_bits_lt_058495 (F : CodeFamily) {R σ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (h : σ ≤ 1 / 6) : R * (Real.log 3 / Real.log 2) < 11699 / 20000 :=
  density_bound F hR hσ h (by norm_num) (by norm_num) (by norm_num) density_one_sixth_certificate

/-- Exponential affine density at least `exp(-n/20)` gives the stronger sparse bound. -/
theorem rate_bits_lt_04638 (F : CodeFamily) {R σ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (h : σ ≤ 1 / 20) : R * (Real.log 3 / Real.log 2) < 2319 / 5000 :=
  density_bound F hR hσ h (by norm_num) (by norm_num) (by norm_num) density_one_twentieth_certificate

private lemma density_limit_le (F : CodeFamily) {σ s : ℝ}
    (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (hs : ∀ᶠ n : ℕ in atTop,
      Real.exp (-s * n) ≤ density (F.code n) (F.parent n).toAddSubgroup) : σ ≤ s := by
  apply le_of_tendsto hσ
  filter_upwards [hs, eventually_gt_atTop 0] with n hn hn'
  exact F.densityDefect_le_of_exp_le hn' hn

theorem rate_bits_lt_058495_of_density (F : CodeFamily) {R σ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (hd : ∀ᶠ n : ℕ in atTop, Real.exp (-(1 / 6 : ℝ) * n) ≤
      density (F.code n) (F.parent n).toAddSubgroup) : R * (Real.log 3 / Real.log 2) < 11699 / 20000 :=
  rate_bits_lt_058495 F hR hσ (density_limit_le F hσ hd)

theorem rate_bits_lt_04638_of_density (F : CodeFamily) {R σ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 σ))
    (hd : ∀ᶠ n : ℕ in atTop, Real.exp (-(1 / 20 : ℝ) * n) ≤
      density (F.code n) (F.parent n).toAddSubgroup) : R * (Real.log 3 / Real.log 2) < 2319 / 5000 :=
  rate_bits_lt_04638 F hR hσ (density_limit_le F hσ hd)

/-- Certified bit-rate upper enclosure for the dense fixed point. -/
theorem denseFixedPoint_bits_le : denseFixedPoint * (Real.log 3 / Real.log 2) ≤ 174111 / 500000 := by
  let R : ℝ := 439407 / 2000000
  let b : ℝ := 20907 / 400000
  have hR : 2 * R ∈ Set.Icc 0 (2 / 3) := by constructor <;> norm_num [R]
  obtain ⟨hdom, hprofile⟩ := radius_profile hR
  have hb : b ∈ Set.Icc 0 (2 / 3) := by constructor <;> norm_num [b]
  have hmargin : 2 - 3 * (2 * R) < ballProfile b := by
    convert dense_certificate.1 using 1 <;> norm_num [R, b]
  have hbr : firstLPRadius (2 * R) < b := by
    by_contra! h
    have H := ballProfile_strictMonoOn.monotoneOn hb hdom h
    linarith
  have hM : M3 (2 * R) < R := (ternaryEntropy_strictMonoOn hdom hb hbr).trans dense_certificate.2.1
  have hc : denseFixedPoint < R := by
    by_contra! h
    have hp := denseFixedPoint_spec
    have hdom' : 2 * denseFixedPoint ∈ Set.Icc 0 (2 / 3) :=
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hm := M3_strictAntiOn.antitoneOn hR hdom' (show 2 * R ≤ 2 * denseFixedPoint by linarith)
    linarith [hp.2]
  exact ((mul_lt_mul_of_pos_right hc (div_pos (Real.log_pos (by norm_num))
    (Real.log_pos (by norm_num)))).trans dense_certificate.2.2).le

private lemma rate_mem_Icc (F : CodeFamily) (n : ℕ) : F.rate n ∈ Set.Icc 0 1 := by
  have hc := Finset.card_le_univ (F.code n)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  have hlog₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  constructor
  · unfold CodeFamily.rate
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (F.nonempty n).card_pos))
      (by positivity)) hlog₃.le
  · by_cases hn : n = 0
    · simp [CodeFamily.rate, hn]
    have hl := Real.log_le_log (Nat.cast_pos.mpr (F.nonempty n).card_pos)
      (show ((F.code n).card : ℝ) ≤ (3 : ℝ) ^ n by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    unfold CodeFamily.rate
    rw [div_le_iff₀ hlog₃, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), one_mul,
      mul_comm]
    exact hl

private lemma relativeDimension_mem_Icc (F : CodeFamily) (n : ℕ) :
    F.relativeDimension n ∈ Set.Icc 0 1 := by
  have hc := (F.parent n).finrank_le
  have hd : Module.finrank (ZMod 3) (Word n) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hd] at hc
  refine ⟨by unfold CodeFamily.relativeDimension; positivity, ?_⟩
  unfold CodeFamily.relativeDimension
  by_cases hn : n = 0
  · simp [hn]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hc)

/-- A bad-rate subsequence has a further limit of the rate and normalized
dimension. The ultrafilter formulation keeps the original blocklength index. -/
private lemma eventually_rate_lt_of_limits (F : CodeFamily) (M : ℝ)
    (h : ∀ {l : Filter ℕ} [l.NeBot], l ≤ atTop → ∀ {R κ : ℝ},
      Tendsto F.rate l (𝓝 R) → Tendsto F.relativeDimension l (𝓝 κ) → R < M) :
    ∀ᶠ n : ℕ in atTop, F.rate n < M := by
  by_contra! H
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {n | M ≤ F.rate n}
  haveI : l.NeBot := frequently_iff_neBot.mp H
  let U := Ultrafilter.of l
  have hU : (U : Filter ℕ) ≤ l := Ultrafilter.of_le _
  have ht : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have compact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨R, _, hR⟩ := compact.ultrafilter_le_nhds' (U.map F.rate)
    (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall (rate_mem_Icc F)))
  obtain ⟨κ, _, hκ⟩ := compact.ultrafilter_le_nhds' (U.map F.relativeDimension)
    (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall (relativeDimension_mem_Icc F)))
  have hbad : ∀ᶠ n in (U : Filter ℕ), M ≤ F.rate n :=
    (le_principal_iff.mp (hU.trans inf_le_right) : {n | M ≤ F.rate n} ∈ (U : Filter ℕ))
  exact (not_lt_of_ge (ge_of_tendsto hR hbad)) (h ht hR hκ)

private lemma eventually_rate_lt_of_dimension (F : CodeFamily) {K δ b M : ℝ}
    (hK : ∀ᶠ n in atTop, F.relativeDimension n ≤ K) (hδ : 0 < δ) (hb : 0 < b)
    (hb' : b ≤ 2 / 3) (hs : 2 - 3 * δ < ballProfile b) (hM : ternaryEntropy b < M)
    (hcut : δ * Real.log 2 < (2 * M - K) * Real.log 3) :
    ∀ᶠ n in atTop, F.rate n < M := by
  apply eventually_rate_lt_of_limits
  intro l _ hl R κ hR hκ
  by_contra! h'
  have hk := le_of_tendsto hκ (hK.filter_mono hl)
  have hcut' := hcut.trans_le (mul_le_mul_of_nonneg_right
    (show 2 * M - K ≤ 2 * R - κ by linarith) (Real.log_nonneg (by norm_num)))
  exact (not_lt_of_ge h') ((rate_le_ball_of_dimension_along F hl hR hκ hδ hb hb' hs hcut').trans_lt hM)

private lemma eventually_rate_lt_of_density (F : CodeFamily) {S δ b M : ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, Real.exp (-S * n) ≤ density (F.code n) (F.parent n).toAddSubgroup)
    (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hs : 2 - 3 * δ < ballProfile b) (hM : ternaryEntropy b < M)
    (hcut : δ * Real.log 2 < M * Real.log 3 - S) :
    ∀ᶠ n in atTop, F.rate n < M := by
  apply eventually_rate_lt_of_limits
  intro l _ hl R κ hR hκ
  by_contra! h'
  have hlog₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hσ : Tendsto F.densityDefect l (𝓝 ((κ - R) * Real.log 3)) :=
    (hκ.sub hR).mul_const _
  have hk : (κ - R) * Real.log 3 ≤ S := by
    apply le_of_tendsto hσ
    filter_upwards [hS.filter_mono hl, (eventually_gt_atTop 0).filter_mono hl] with n hS hn
    exact F.densityDefect_le_of_exp_le hn hS
  have hcut' : δ * Real.log 2 < (2 * R - κ) * Real.log 3 :=
    hcut.trans_le (by linarith [mul_le_mul_of_nonneg_right h' hlog₃.le])
  exact (not_lt_of_ge h') ((rate_le_ball_of_dimension_along F hl hR hκ hδ hb hb' hs hcut').trans_lt hM)

/-- Upper limiting rate in bits per coordinate. -/
noncomputable def CodeFamily.upperBitRate (F : CodeFamily) : ℝ :=
  limsup (fun n => F.rate n * (Real.log 3 / Real.log 2)) atTop

private lemma bit_rate_le_of_eventually (F : CodeFamily) {M : ℝ}
    (hM : ∀ᶠ n in atTop, F.rate n < M) : F.upperBitRate ≤ M * (Real.log 3 / Real.log 2) := by
  have hlog : 0 ≤ Real.log 3 / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
    (Eventually.of_forall (fun n => mul_nonneg (rate_mem_Icc F n).1 hlog)).frequently)
    (hM.mono fun _ h => mul_le_mul_of_nonneg_right h.le hlog)

/-- The dense rate bound for arbitrary sequences, expressed as an upper limit. -/
theorem limsup_rate_le_denseFixedPoint (F : CodeFamily)
    (hσ : Tendsto F.densityDefect atTop (𝓝 0)) :
    limsup F.rate atTop ≤ denseFixedPoint := by
  apply (limsup_le_iff
    (IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
      (Eventually.of_forall (fun n => (rate_mem_Icc F n).1)).frequently)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (rate_mem_Icc F n).2)))).mpr
  intro M hM
  apply eventually_rate_lt_of_limits
  intro l _ hl R _ hR _
  exact (rate_le_denseFixedPoint_along F hl hR (hσ.mono_left hl)).trans_lt hM

/-- The dense bit-rate bound for arbitrary sequences. -/
theorem upper_bit_rate_le_0348222 (F : CodeFamily)
    (hσ : Tendsto F.densityDefect atTop (𝓝 0)) : F.upperBitRate ≤ 174111 / 500000 := by
  let c := Real.log 3 / Real.log 2
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlim : F.upperBitRate ≤ denseFixedPoint * c := by
    change limsup (fun n => F.rate n * c) atTop ≤ denseFixedPoint * c
    apply (limsup_le_iff
      (IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
        (Eventually.of_forall (fun n => mul_nonneg (rate_mem_Icc F n).1 hc.le)).frequently)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n =>
        mul_le_of_le_one_left hc.le (rate_mem_Icc F n).2)))).mpr
    intro y hy
    have hcut : denseFixedPoint < y / c := (lt_div_iff₀ hc).mpr hy
    have h : ∀ᶠ n in atTop, F.rate n < y / c := by
      apply eventually_rate_lt_of_limits
      intro l _ hl R _ hR _
      exact (rate_le_denseFixedPoint_along F hl hR (hσ.mono_left hl)).trans_lt hcut
    exact h.mono (fun _ hn => (lt_div_iff₀ hc).mp hn)
  exact hlim.trans denseFixedPoint_bits_le

/-- The upper limiting bit rate at affine dimension at most one half. -/
theorem upper_bit_rate_lt_05713 (F : CodeFamily)
    (h : ∀ᶠ n in atTop, F.relativeDimension n ≤ 1 / 2) : F.upperBitRate < 5713 / 10000 := by
  obtain ⟨hs, hM, hcut, hbits⟩ := half_certificate
  exact (bit_rate_le_of_eventually F (eventually_rate_lt_of_dimension F h (by norm_num)
    (by norm_num) (by norm_num) hs hM hcut)).trans_lt hbits

/-- The upper limiting bit rate at affine dimension at most thirteen twenty-fifths. -/
theorem upper_bit_rate_lt_05846 (F : CodeFamily)
    (h : ∀ᶠ n in atTop, F.relativeDimension n ≤ 13 / 25) : F.upperBitRate < 2923 / 5000 := by
  obtain ⟨hs, hM, hcut, hbits⟩ := dimension_052_certificate
  exact (bit_rate_le_of_eventually F (eventually_rate_lt_of_dimension F h (by norm_num)
    (by norm_num) (by norm_num) hs hM hcut)).trans_lt hbits

/-- The upper limiting bit rate at affine density at least `exp(-n/6)`. -/
theorem upper_bit_rate_lt_058495 (F : CodeFamily)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-(1 / 6 : ℝ) * n) ≤
      density (F.code n) (F.parent n).toAddSubgroup) : F.upperBitRate < 11699 / 20000 := by
  obtain ⟨hs, hM, hcut, hbits⟩ := density_one_sixth_certificate
  exact (bit_rate_le_of_eventually F (eventually_rate_lt_of_density F h (by norm_num)
    (by norm_num) (by norm_num) hs hM hcut)).trans_lt hbits

/-- The upper limiting bit rate at affine density at least `exp(-n/20)`. -/
theorem upper_bit_rate_lt_04638 (F : CodeFamily)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-(1 / 20 : ℝ) * n) ≤
      density (F.code n) (F.parent n).toAddSubgroup) : F.upperBitRate < 2319 / 5000 := by
  obtain ⟨hs, hM, hcut, hbits⟩ := density_one_twentieth_certificate
  exact (bit_rate_le_of_eventually F (eventually_rate_lt_of_density F h (by norm_num)
    (by norm_num) (by norm_num) hs hM hcut)).trans_lt hbits

end InfoTheory.PaperProofs.TrifferentFourierLP
