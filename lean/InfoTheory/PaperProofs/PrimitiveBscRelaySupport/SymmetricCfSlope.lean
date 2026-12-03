import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SymmetricCfWitness

/-! The exact initial slopes of the single-letter and time-shared CF rates. -/

open Filter Set
open scoped Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private noncomputable def scaledBiasLoss (ξ : ℝ) : ℝ :=
  (1 - biasEntropy ξ) * (2 * Real.log 2)

private lemma scaled_bias_loss_bounds {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1/2) :
    ξ^2 ≤ scaledBiasLoss ξ ∧ scaledBiasLoss ξ ≤ ξ^2 + ξ^4/2 := by
  let q := (1 - ξ) / 2
  have hq0 : 1 / 4 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 3 / 4 := by dsimp [q]; linarith
  have hlog : 0 < 2 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  have hlo := (div_le_iff₀ hlog).mp
    (one_sub_binaryEntropy_ge (show 0 < q by linarith) (show q < 1 by linarith))
  have hhi := (le_div_iff₀ hlog).mp (one_sub_binaryEntropy_le hq0 hq1)
  have h : 1 - 2 * q = ξ := by dsimp [q]; ring
  rw [h] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma normalized_bias_loss_limit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun ξ => scaledBiasLoss (a * ξ) / ξ^2) (𝓝[>] (0:ℝ)) (𝓝 (a^2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1/2) ε, lt_min (by norm_num) hε, ?_⟩
  intro ξ hξ hd
  have hx : 0 < ξ := hξ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.le] at hd
  have hhalf := (lt_min_iff.mp hd).1
  have he := (lt_min_iff.mp hd).2
  have haξ : a * ξ ≤ ξ := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) hx.le]
  have haξ0 : 0 ≤ a * ξ := mul_nonneg ha0 hx.le
  have hb := scaled_bias_loss_bounds haξ0 (haξ.trans hhalf.le)
  have hd0 : 0 < ξ^2 := pow_pos hx _
  have hlo : a^2 ≤ scaledBiasLoss (a * ξ) / ξ^2 := by
    apply (le_div_iff₀ hd0).mpr
    nlinarith only [hb.1]
  have hhi : scaledBiasLoss (a * ξ) / ξ^2 ≤ a^2 + ξ^2/2 := by
    apply (div_le_iff₀ hd0).mpr
    have h4 := pow_le_pow_left₀ haξ0 haξ 4
    nlinarith only [hb.2, h4]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  nlinarith only [hhi, he, mul_nonneg hx.le (show 0 ≤ 1 - ξ by linarith only [hhalf])]

/-- The information gain per pipe bit of the explicit symmetric test tends to the
CF ceiling coefficient. The tested pipe budgets are eventually strictly positive. -/
theorem symmetricCf_gain_budget_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto (fun ξ => symmetricCfGain p ξ / symmetricCfBudget p ξ)
      (𝓝[>] (0:ℝ)) (𝓝 (cfSlope p)) ∧
      ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < symmetricCfBudget p ξ := by
  set k := 1 - 2*p
  have hk0 : 0 ≤ k := by dsimp [k]; linarith
  have hk1 : k < 1 := by dsimp [k]; linarith
  have hk2 : k^2 ≤ 1 := by nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk1.le), hk1]
  have hc : 0 < 1-k^4 := by
    have h := pow_lt_pow_left₀ hk1 hk0 (show (4:ℕ) ≠ 0 by decide)
    linarith only [h]
  let L := 2 * Real.log 2
  have hL : 0 < L := by positivity [Real.log_pos one_lt_two]
  have h0 : Tendsto (fun ξ => scaledBiasLoss ξ / ξ^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [one_mul, one_pow] using
      (normalized_bias_loss_limit (ha0 := (zero_le_one : (0:ℝ) ≤ 1)) le_rfl)
  have h1 := normalized_bias_loss_limit hk0 hk1.le
  have h2 : Tendsto (fun ξ => scaledBiasLoss (k^2 * ξ) / ξ^2)
      (𝓝[>] (0:ℝ)) (𝓝 (k^4)) := by
    have h := normalized_bias_loss_limit (sq_nonneg k) hk2
    convert h using 2 <;> ring
  have hB : Tendsto (fun ξ => L * symmetricCfBudget p ξ / ξ^2)
      (𝓝[>] (0:ℝ)) (𝓝 (1-k^4)) := by
    convert h0.sub h2 using 1
    funext ξ
    change L * (biasEntropy (k^2 * ξ) - biasEntropy ξ) / ξ^2 =
      scaledBiasLoss ξ / ξ^2 - scaledBiasLoss (k^2 * ξ) / ξ^2
    unfold scaledBiasLoss
    dsimp [L]
    ring
  have hG : Tendsto (fun ξ => L * symmetricCfGain p ξ / ξ^2)
      (𝓝[>] (0:ℝ)) (𝓝 (k^2-k^4)) := by
    convert h1.sub h2 using 1
    funext ξ
    change L * (biasEntropy (k^2 * ξ) - biasEntropy (k * ξ)) / ξ^2 =
      scaledBiasLoss (k * ξ) / ξ^2 - scaledBiasLoss (k^2 * ξ) / ξ^2
    unfold scaledBiasLoss
    dsimp [L]
    ring
  have hBpos := hB.eventually (eventually_gt_nhds hc)
  have hpos : ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < symmetricCfBudget p ξ := by
    filter_upwards [self_mem_nhdsWithin, hBpos] with ξ hξ hB
    have hx : 0 < ξ := hξ
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (pow_pos hx 2)).mp hB) hL.le
  refine ⟨?_, hpos⟩
  have hcoef : (k^2-k^4)/(1-k^4) = cfSlope p := by
    change _ = k^2/(1+k^2)
    field_simp [hc.ne', show (1+k^2:ℝ) ≠ 0 by positivity]
    ring
  have h := hG.div hB hc.ne'
  rw [hcoef] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, hpos] with ξ hξ hB0
  have hx : 0 < ξ := hξ
  change (L * symmetricCfGain p ξ / ξ^2) / (L * symmetricCfBudget p ξ / ξ^2) =
    symmetricCfGain p ξ / symmetricCfBudget p ξ
  field_simp [hL.ne', hx.ne', hB0.ne']

private lemma symmetricCf_budget_continuous {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    ContinuousOn (symmetricCfBudget p) (Icc 0 1) := by
  have hk : 0 ≤ 1-2*p := by linarith
  have hk1 : 1-2*p ≤ 1 := by linarith
  have hk2 : (1-2*p)^2 ≤ 1 := by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hk1), hk1]
  have hcont (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
      ContinuousOn (fun ξ => biasEntropy (a*ξ)) (Icc 0 1) := by
    unfold biasEntropy
    have hc : Continuous (fun ξ : ℝ => (1-a*ξ)/2) := by fun_prop
    refine binaryEntropy_continuousOn.comp hc.continuousOn ?_
    intro ξ hξ
    have hh := mul_le_mul ha1 hξ.2 hξ.1 zero_le_one
    have hl := mul_nonneg ha0 hξ.1
    exact ⟨by dsimp; linarith only [hh], by dsimp; linarith only [hl]⟩
  unfold symmetricCfBudget
  exact (hcont _ (sq_nonneg _) hk2).sub (by simpa using hcont 1 zero_le_one le_rfl)

/-- Theorem 1(c), both right derivatives at zero. The difference quotients are
anchored at the direct-link value, which is also the zero-budget value of each rate. -/
theorem cf_initial_slopes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let raw := primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith)
    let shared := primitiveBscCFRateConcave p p hp0.le (by linarith) hp0.le (by linarith)
    let c := 1 - binaryEntropy p
    raw 0 = c ∧ shared 0 = c ∧
    Tendsto (fun r => (raw r - c) / r) (𝓝[>] (0:ℝ)) (𝓝 (cfSlope p)) ∧
    Tendsto (fun r => (shared r - c) / r) (𝓝[>] (0:ℝ)) (𝓝 (cfSlope p)) := by
  dsimp only
  have hp' : p ≤ 1 := by linarith
  let raw := primitiveBscCFRate p p hp0.le hp' hp0.le hp'
  let shared := primitiveBscCFRateConcave p p hp0.le hp' hp0.le hp'
  let c := 1 - binaryEntropy p
  let s := cfSlope p
  have hfinal (r : ℝ) (hr : 0 ≤ r) : raw r ≤ shared r ∧ shared r ≤ c+s*r :=
    cf_rates_universal_ceiling hp0 hp1 hr
  have hbase := hfinal 0 le_rfl
  have h0 : raw 0 = c := by
    apply le_antisymm
    · simpa using hbase.1.trans hbase.2
    · have hw := (symmetricCf_witness hp0 hp1 (ξ := 0) le_rfl zero_le_one).2.2
      have h : 1 ≤ raw 0 + binaryEntropy p := by
        simpa [raw, symmetricCfGain, symmetricCfBudget] using hw
      dsimp only [c]
      linarith only [h]
  have h0' : shared 0 = c := by
    refine le_antisymm (by simpa using hbase.2) ?_
    rw [← h0]
    exact hbase.1
  have hband (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ t, 0 < t → t < r → s-ε < (raw t-c)/t ∧ (shared t-c)/t ≤ s := by
    obtain ⟨hlim, hpos⟩ := symmetricCf_gain_budget_limit hp0 hp1
    have hclose := hlim.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp (hpos.and hclose)
    set u := min (1/2) (δ/2)
    have hu0 : 0 < u := lt_min (by norm_num) (by linarith)
    have hu1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have huδ : u < δ := (min_le_right _ _).trans_lt (by linarith)
    have hin (ξ : ℝ) (hξ0 : 0 < ξ) (hξu : ξ ≤ u) :
        0 < symmetricCfBudget p ξ ∧
          dist (symmetricCfGain p ξ / symmetricCfBudget p ξ) s < ε := by
      have hm : ξ ∈ Metric.ball (0:ℝ) δ ∩ Ioi (0:ℝ) := by
        refine ⟨?_, hξ0⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ0]
        exact hξu.trans_lt huδ
      exact hδsub hm
    have hB0 : symmetricCfBudget p 0 = 0 := by simp [symmetricCfBudget]
    have hc : ContinuousOn (symmetricCfBudget p) (Icc 0 u) :=
      (symmetricCf_budget_continuous hp0 hp1).mono (Icc_subset_Icc_right hu1)
    refine ⟨symmetricCfBudget p u, (hin u hu0 le_rfl).1, ?_⟩
    intro r hr0 hru
    have hm : r ∈ Icc (symmetricCfBudget p 0) (symmetricCfBudget p u) :=
      ⟨by simpa [hB0] using hr0.le, hru.le⟩
    obtain ⟨ξ, hξ, rfl⟩ := intermediate_value_Icc hu0.le hc hm
    have hξ0 : 0 < ξ := by
      refine lt_of_le_of_ne hξ.1 ?_
      intro h
      rw [← h, hB0] at hr0
      exact (lt_irrefl _) hr0
    have hg := (symmetricCf_witness hp0 hp1 hξ0.le (hξ.2.trans hu1)).2.2
    have hquot : symmetricCfGain p ξ / symmetricCfBudget p ξ ≤
        (raw (symmetricCfBudget p ξ) - c) / symmetricCfBudget p ξ :=
      div_le_div_of_nonneg_right (by change _ ≤ _; linarith only [hg]) hr0.le
    have hdist := (hin ξ hξ0 hξ.2).2
    rw [Real.dist_eq, abs_lt] at hdist
    have hgain : s - ε < symmetricCfGain p ξ / symmetricCfBudget p ξ := by
      linarith only [hdist.1]
    refine ⟨hgain.trans_le hquot, ?_⟩
    apply (div_le_iff₀ hr0).mpr
    linarith only [(hfinal _ hr0.le).2]
  have horder (r : ℝ) (hr : 0 < r) : (raw r-c)/r ≤ (shared r-c)/r :=
    div_le_div_of_nonneg_right (sub_le_sub_right (hfinal r hr.le).1 c) hr.le
  refine ⟨h0, h0', ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r, hr, hb⟩ := hband ε hε
    refine ⟨r, hr, ?_⟩
    intro t ht hdt
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdt
    obtain ⟨hlo, hhi⟩ := hb t ht0 hdt
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith only [hlo]
    · linarith only [hhi, horder t ht0, hε]
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r, hr, hb⟩ := hband ε hε
    refine ⟨r, hr, ?_⟩
    intro t ht hdt
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdt
    obtain ⟨hlo, hhi⟩ := hb t ht0 hdt
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith only [hlo, horder t ht0]
    · linarith only [hhi, hε]

end InfoTheory.PaperProofs.PrimitiveBscRelay
