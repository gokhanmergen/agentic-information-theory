module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseATourCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

def phaseAMargin (C u : ℝ) : ℝ := C*Real.sqrt (u*Real.log u)

def phaseAScale (C u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | k+1 => 2*phaseAMargin C (phaseAScale C u₀ k)

def phaseALogCorrection (C u : ℝ) : ℝ :=
  Real.log u-Real.log (Real.log u)-2*Real.log (4*C)

theorem phaseAMargin_div_tendsto_zero (C : ℝ) :
    Tendsto (fun u => phaseAMargin C u/u) atTop (𝓝 0) := by
  have hLog : Tendsto (fun u : ℝ => Real.log u/u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.comp hLog).const_mul C
  simp only [Real.sqrt_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with u hu
  change C*Real.sqrt (Real.log u/u) = phaseAMargin C u/u
  unfold phaseAMargin
  apply Eq.symm
  rw [mul_div_assoc]
  congr 1
  have hU := zero_lt_one.trans hu
  have he : u*Real.log u = u^2*(Real.log u/u) := by field_simp
  rw [he,Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq hU.le]
  exact mul_div_cancel_left₀ _ hU.ne'

theorem phaseAMargin_tendsto_top (C : ℝ) (hC : 0 < C) :
    Tendsto (phaseAMargin C) atTop atTop := by
  have h : Tendsto (fun u : ℝ => u*Real.log u) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  change Tendsto (fun u : ℝ => C*Real.sqrt (u*Real.log u)) atTop atTop
  simpa only [Function.comp_def] using
    (Real.tendsto_sqrt_atTop.comp h).const_mul_atTop hC

theorem phaseALogCorrection_step (C u : ℝ) (hC : 0 < C) (hu : 1 < u)
    (hHalf : 0 ≤ Real.log (Real.log u)/2+Real.log (2*C)) :
    phaseALogCorrection C (2*phaseAMargin C u) ≤ phaseALogCorrection C u/2 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hLog := Real.log_pos hu
  have he : Real.log (2*phaseAMargin C u) =
      Real.log u/2+Real.log (Real.log u)/2+Real.log (2*C) := by
    rw [phaseAMargin, ← mul_assoc, Real.log_mul (by positivity : 2*C ≠ 0)
      (Real.sqrt_pos_of_pos (mul_pos hu0 hLog)).ne', Real.log_sqrt (mul_pos hu0 hLog).le,
      Real.log_mul hu0.ne' hLog.ne']
    ring
  simp only [phaseALogCorrection,he]
  exact phaseA_log_scale_contract hC hLog (by linarith)

theorem eventually_phaseA_margin (C marginRatio : ℝ) (hC : 0 < C) (hmarginRatio : 0 < marginRatio) :
    ∀ᶠ u : ℝ in atTop, 1 < u ∧ 4 ≤ phaseAMargin C u ∧
      phaseAMargin C u ≤ u/16 ∧ phaseAMargin C u ≤ marginRatio*u/4 ∧
      1 ≤ phaseALogCorrection C u ∧
      phaseALogCorrection C (2*phaseAMargin C u) ≤ phaseALogCorrection C u/2 := by
  have hlog := Real.tendsto_log_atTop
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  filter_upwards [eventually_gt_atTop (1:ℝ), (phaseAMargin_tendsto_top C hC).eventually
      (eventually_ge_atTop (4:ℝ)),
    (phaseAMargin_div_tendsto_zero C).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    (phaseAMargin_div_tendsto_zero C).eventually (gt_mem_nhds (by positivity : (0:ℝ) < marginRatio/4)),
    hlog.eventually (eventually_ge_atTop (2*(1+|2*Real.log (4*C)|))),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (hlog.comp hlog).eventually (eventually_ge_atTop (2*|Real.log (2*C)|))] with
    u hu hg h16 hl hm hs hc
  have hp := zero_lt_one.trans hu
  have hLog := Real.log_pos hu
  change 2*|Real.log (2*C)| ≤ Real.log (Real.log u) at hc
  change Real.log (Real.log u)/Real.log u < 1/2 at hs
  have hStep : 0 ≤ Real.log (Real.log u)/2+Real.log (2*C) :=
    by linarith [neg_abs_le (Real.log (2*C))]
  refine ⟨hu,hg,(by linarith [(div_lt_iff₀ hp).mp h16]),
    (by linarith [(div_lt_iff₀ hp).mp hl]),?_,phaseALogCorrection_step C u hC hu hStep⟩
  unfold phaseALogCorrection
  linarith [(div_lt_iff₀ hLog).mp hs,le_abs_self (2*Real.log (4*C))]

/-- The deterministic controller visits precisely the admitted scale
prefix up to its first threshold crossing. -/
theorem phaseA_scale_cutoff (C u₀ uₛ : ℝ) (hₛ : 1 ≤ uₛ)
    (hShrink : ∀ u ≥ uₛ, 2*phaseAMargin C u ≤ u/2) :
    ∃ K : ℕ, (∀ k < K, uₛ ≤ phaseAScale C u₀ k) ∧ phaseAScale C u₀ K < uₛ := by
  classical
  have hExists : ∃ k, phaseAScale C u₀ k < uₛ := by
    by_contra! h
    have hB : ∀ k, phaseAScale C u₀ k ≤ u₀/(2:ℝ)^k := by
      intro k
      induction k with
      | zero => simp [phaseAScale]
      | succ k ih =>
        rw [phaseAScale,pow_succ,← div_div]
        exact (hShrink _ (h k)).trans (div_le_div_of_nonneg_right ih (by norm_num))
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt u₀ (by norm_num : (1:ℝ) < 2)
    have ht := (by linarith [h k,hB k] : (1:ℝ) ≤ u₀/(2:ℝ)^k)
    exact hk.not_ge (by simpa using (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp ht)
  exact ⟨Nat.find hExists,fun k hk => not_lt.mp (Nat.find_min hExists hk),Nat.find_spec hExists⟩

theorem phaseA_scale_stage_count (C u₀ uₛ : ℝ) (K : ℕ) (hK : 0 < K)
    (hPrior : ∀ k < K, uₛ ≤ phaseAScale C u₀ k)
    (hMin : ∀ u ≥ uₛ, 1 ≤ phaseALogCorrection C u)
    (hHalf : ∀ u ≥ uₛ, phaseALogCorrection C (2*phaseAMargin C u) ≤ phaseALogCorrection C u/2) :
    (K:ℝ) ≤ Real.log (phaseALogCorrection C u₀)/Real.log 2+1 := by
  exact phaseA_stage_count (fun k => phaseALogCorrection C (phaseAScale C u₀ k)) K hK
    (fun k hk => hMin _ (hPrior k hk))
    (fun k hk => hHalf _ (hPrior k (Nat.lt_of_succ_lt hk)))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
