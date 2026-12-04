module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseFloorArithmetic

@[expose] public section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The stopped clock uses its final admitted threshold after stage K.
Clipping the index gives an antitone threshold on all natural indices
without evaluating any logarithmic recursion below its valid range. -/
theorem converse_clipped_thresholds (A x₀ B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (K : ℕ) (hPrior : ∀ k ≤ K, B ≤ converseLogScale A x₀ k) :
    let m (k : ℕ) := Real.exp (converseLogScale A x₀ (min k K))
    Antitone m ∧ ∀ k ≤ K, Real.exp B ≤ m k := by
  dsimp only
  refine ⟨antitone_nat_of_succ_le fun k => ?_,fun k hk => ?_⟩
  · by_cases hk : k < K
    · rw [min_eq_left hk.le,min_eq_left (Nat.succ_le_of_lt hk),Real.exp_le_exp]
      rw [converseLogScale]
      have hx : 1 ≤ converseLogScale A x₀ k := hB.trans (hPrior k hk.le)
      linarith [Real.log_nonneg hx,Real.log_nonneg hA]
    · rw [min_eq_right (by omega : K ≤ k+1),min_eq_right (by omega : K ≤ k)]
  · exact Real.exp_le_exp.mpr (hPrior _ (min_le_right _ _))

/-- Auxiliary inequalities for the confidence regime used in the cyclic
converse. The outside cap is rounded up by at most one sample and the
external displacement budget is one quarter of the deterministic floor. -/
theorem eventually_converse_confidence_budgets
    (c mu δ c₀ C D r m₀ : ℝ)
    (hc : 0 < c) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hD : 0 < D) :
    ∀ᶠ L : ℝ in atTop,
      let y := Real.log L
      let z := Real.log y
      let b := y^32/4
      let Kout := ⌈y^10⌉₊
      1 < L ∧ 1 ≤ z ∧ 1 ≤ Real.log z ∧
      3 ≤ 32*z ∧ 0 < b ∧ b ≤ c*L ∧ m₀ ≤ y^32 ∧
      Real.exp (32*z) = y^32 ∧
      (Kout:ℝ) ≤ 2*y^10 ∧
      Real.exp (-L) ≤ 1/z^2 ∧
      (Kout:ℝ)/b ≤ 8/z^2 ∧
      mu*(D*z) ≤ δ*Kout ∧ mu*(D*z) ≤ c₀*y^32 ∧
      r ≤ z/Real.log 2-C*Real.log z := by
  have hLog := Real.tendsto_log_atTop
  have hLoglog := hLog.comp hLog
  have hLog₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hSub : Tendsto (fun L : ℝ => Real.log L ^ 32/L) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 32 one_ne_zero
  have hSmall : Tendsto (fun L : ℝ => C*(Real.log (Real.log (Real.log L))/Real.log (Real.log L)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLoglog).const_mul C
  filter_upwards [eventually_gt_atTop (1:ℝ),hLog.eventually (eventually_ge_atTop
      (max 1 (max m₀ (max (mu*D/δ) (mu*D/c₀))))),
    hLoglog.eventually (eventually_ge_atTop (max (Real.exp 1) (2*r*Real.log 2))),
    hSub.eventually (gt_mem_nhds (show (0:ℝ) < 4*c by positivity)),
    hSmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/(2*Real.log 2) by positivity)),
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with L hL hY hZ hB' hK' hExp
  dsimp only
  let y := Real.log L
  let z := Real.log y
  let b := y^32/4
  let N : ℕ := ⌈y^10⌉₊
  have hy₁ : 1 ≤ y := (le_max_left ..).trans hY
  have hy : 0 < y := by linarith
  have hL₀ : 0 < L := by linarith
  have hz : 1 ≤ z := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans ((le_max_left ..).trans hZ)
  have hz₀ : 0 < z := by linarith
  have hzLog : 1 ≤ Real.log z := by
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left ..).trans hZ)
  have hzY : z ≤ y := (Real.log_le_sub_one_of_pos hy).trans (sub_le_self _ zero_le_one)
  have hyL : y ≤ L := (Real.log_le_sub_one_of_pos hL₀).trans (sub_le_self _ zero_le_one)
  have hPower (p : ℕ) (hp : 1 ≤ p) : y ≤ y^p := by
    simpa only [pow_one] using pow_le_pow_right₀ hy₁ hp
  have hY₂ : 1 ≤ y^10 := one_le_pow₀ hy₁
  have hN : (N:ℝ) ≤ 2*y^10 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ y^10 by positivity)
    linarith
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have hCapDiv : (N:ℝ)/b ≤ 8/z^2 := by
    apply (div_le_div_iff₀ hb₀ (sq_pos_of_pos hz₀)).mpr
    have hSq : z^2 ≤ y^2 := pow_le_pow_left₀ hz₀.le hzY 2
    have hh : y^12 ≤ y^32 := pow_le_pow_right₀ hy₁ (by norm_num)
    calc
      (N:ℝ)*z^2 ≤ (2*y^10)*y^2 := by
        apply mul_le_mul hN hSq (sq_nonneg _) (by positivity)
      _ = 2*y^12 := by ring
      _ ≤ 8*b := by dsimp [b]; linarith only [mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)]
  have hAlpha : Real.exp (-L) ≤ 1/z^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hz₀)).mpr
    have hSq : z^2 ≤ L^2 := pow_le_pow_left₀ hz₀.le (hzY.trans hyL) 2
    have h := mul_le_mul_of_nonneg_left hSq (Real.exp_pos (-L)).le
    change L^2*Real.exp (-L) < 1 at hExp
    linarith only [h,hExp]
  have hDomOutside : mu*(D*z) ≤ δ*N := by
    have hmuD : mu*D/δ ≤ y := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hY))
    have hδy := (div_le_iff₀ hδ).mp hmuD
    have hySq : y^2 ≤ y^10 := pow_le_pow_right₀ hy₁ (by norm_num)
    calc
      _ ≤ (δ*y)*y := by nlinarith only [mul_le_mul_of_nonneg_right hδy hz₀.le,
        mul_le_mul_of_nonneg_left hzY (show 0 ≤ δ*y by positivity)]
      _ = δ*y^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hySq.trans (Nat.le_ceil _)) hδ.le
  have hDomTerminal : mu*(D*z) ≤ c₀*y^32 := by
    have hmuD : mu*D/c₀ ≤ y := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hY))
    have hcy := (div_le_iff₀ hc₀).mp hmuD
    calc
      _ ≤ (c₀*y)*y := by nlinarith only [mul_le_mul_of_nonneg_right hcy hz₀.le,
        mul_le_mul_of_nonneg_left hzY (show 0 ≤ c₀*y by positivity)]
      _ = c₀*y^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy₁ (by norm_num)) hc₀.le
  have hB : b ≤ c*L := by
    change y^32/L < 4*c at hB'
    dsimp only [b]
    linarith only [(div_lt_iff₀ hL₀).mp hB']
  have hSmallC : C*Real.log z ≤ z/(2*Real.log 2) := by
    change C*(Real.log z/z) < 1/(2*Real.log 2) at hK'
    rw [← mul_div_assoc] at hK'
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using ((div_lt_iff₀ hz₀).mp hK').le
  have hR : r ≤ z/(2*Real.log 2) := by
    apply (le_div_iff₀ (show 0 < 2*Real.log 2 by positivity)).mpr
    have hh : 2*r*Real.log 2 ≤ z := (le_max_right ..).trans hZ
    linarith
  have hLast : r ≤ z/Real.log 2-C*Real.log z := by
    have he : z/Real.log 2 = 2*(z/(2*Real.log 2)) := by ring
    linarith only [hR,hSmallC,he]
  refine ⟨hL,hz,hzLog,by linarith,hb₀,hB,
    ((le_max_left ..).trans ((le_max_right ..).trans hY)).trans (hPower 32 (by norm_num)),
    ?_,hN,hAlpha,hCapDiv,hDomOutside,hDomTerminal,hLast⟩
  rw [show (32:ℝ) = ((32:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hy]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
