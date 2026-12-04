module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentRival

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Y] {M : MacroscopicExperiment H A Y}

/-- Fixed prices are represented by price scale one, prior to dividing by
the logarithm of the confidence. -/
def OperationalTest.fixedCost (X : M.OperationalTest) (a₀ : A) (j : H) : ℝ :=
  ∫ ω, M.normalizedCost X.trace X.policy X.stopped a₀ 1 ω ∂X.law j

def OperationalTest.fixedCostExtended (X : M.OperationalTest) (a₀ : A) (j : H) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (M.normalizedCost X.trace X.policy X.stopped a₀ 1 ω) ∂X.law j

theorem OperationalTest.fixedCost_eq_toReal (X : M.OperationalTest) (a₀ : A) (j : H) :
    X.fixedCost a₀ j = (X.fixedCostExtended a₀ j).toReal := by
  apply integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (M.normalizedCost_nonneg X.trace X.policy X.stopped a₀ 1 zero_le_one))
  exact ((X.trace.measurable_policyCost X.policy M.sampling (M.price 1) a₀ X.stopped.time
    X.stopped.measurable_time (measurable_of_countable _) (measurable_of_countable _)).div_const _).aestronglyMeasurable

theorem OperationalTest.fixedCost_integrable_of_finite (X : M.OperationalTest) (a₀ : A) (j : H)
    (h : X.fixedCostExtended a₀ j ≠ ⊤) :
    Integrable (M.normalizedCost X.trace X.policy X.stopped a₀ 1) (X.law j) := by
  refine ⟨((X.trace.measurable_policyCost X.policy M.sampling (M.price 1) a₀ X.stopped.time
    X.stopped.measurable_time (measurable_of_countable _) (measurable_of_countable _)).div_const _).aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _
    (M.normalizedCost_nonneg X.trace X.policy X.stopped a₀ 1 zero_le_one))).mpr
    (lt_top_iff_ne_top.mpr h)

end MacroscopicExperiment

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
  [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype A] [DecidableEq A] [Nonempty A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The realized causal test using the support-only prefix and then the
fresh fallback on the prefix's restart paths. -/
def fixedPrefixDeploymentTest (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) (a₀ : A) (label : H → ℕ)
    (trees : (a : A) → AdaptiveTree M.divergence a) (qF : ℝ≥0∞) : M.OperationalTest := by
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let f := M.fixedFallbackSuffix trees qF i label (fixedFallbackConfidence L)
  let c := p.spliceFallback f a₀ (label i)
  let policy := c.policy (Measure.dirac PUnit.unit)
  exact
    { Outcomes := LaunchOutcomes Y
      Seed := LaunchSeed
      outcomeMeasurable := inferInstance
      seedMeasurable := inferInstance
      trace := launchTrace
      policy := policy
      stopped := c.stopped launchTrace
      law := fun j => policy.realizedLaw (M.law j)
      law_probability := fun _ => inferInstance
      causal := fun j => policy.realizedLaw_hasCausalLaw (M.law j) }

private theorem exp_fixedPrefix_threshold_le (L : ℝ) :
    Real.exp (-fixedPrefixThreshold H L) ≤ Real.exp (-L)/2 := by
  have hm : 1 ≤ (Fintype.card H:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card H)
  have hp : 0 < (2:ℝ)*(Fintype.card H:ℝ) := by positivity
  rw [fixedPrefixThreshold,neg_add,Real.exp_add,Real.exp_neg (Real.log (2*(Fintype.card H:ℝ))),Real.exp_log hp,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) (by linarith)

private theorem exp_fixedFallbackConfidence (L : ℝ) :
    Real.exp (-fixedFallbackConfidence L) = Real.exp (-L)/2 := by
  rw [fixedFallbackConfidence,neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact (div_eq_mul_inv _ _).symm

private theorem reciprocal_rate_pos (j : H) : 0 < 1/M.fixedFallbackRate j := by
  have hsep (u v : H) (h : u ≠ v) : ∃ a, 0 < M.divergence a u v := by
    obtain ⟨a,ha⟩ := M.distinguishable u v h
    exact ⟨a,(M.divergence_pos_iff a u v).mpr ha⟩
  obtain ⟨x,hx⟩ := exists_fixedFallback_minimizers M.divergence M.sampling M.divergence_nonneg
    M.samplingPositive hsep
  rw [← M.fixedFallbackRate_reciprocal j (x j) (hx j).1 (hx j).2]
  by_contra! h
  have hz (a : A) : x j a = 0 := by
    have hu := Finset.single_le_sum (f := fun b => M.sampling b*x j b)
      (fun b _ => mul_nonneg (M.samplingPositive b).le ((hx j).1.1 b)) (Finset.mem_univ a)
    have hprod : M.sampling a*x j a ≤ 0 := hu.trans h
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod (M.samplingPositive a)) ((hx j).1.1 a)
  obtain ⟨k,hk⟩ := exists_ne j
  have hOne := (hx j).1.2 ⟨k,hk⟩
  norm_num [dose,hz] at hOne

private theorem eventually_shifted_cost_bounds (rate η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      L*(rate-η) ≤ fixedFallbackConfidence L*(rate-η/2) ∧
      fixedFallbackConfidence L*(rate+η/2) ≤ L*(rate+η) := by
  let c := Real.log 2
  filter_upwards [eventually_ge_atTop (-(c*(rate-η/2))/(η/2)),
    eventually_ge_atTop (c*(rate+η/2)/(η/2))] with L hL hU
  have hl := (div_le_iff₀ (by positivity : 0 < η/2)).mp hL
  have hu := (div_le_iff₀ (by positivity : 0 < η/2)).mp hU
  change L*(rate-η) ≤ (L+c)*(rate-η/2) ∧ (L+c)*(rate+η/2) ≤ L*(rate+η)
  constructor <;> nlinarith only [hl,hu]

set_option maxHeartbeats 1500000 in
/-- For any choice of the internal stage schedules, the deployed test is
simultaneously reliable and first-order optimal under every rival. Its
cost under the designated hypothesis is bounded by the exact capped
prefix cost plus a uniform linear charge on the restart event. -/
theorem exists_fixedPrefix_deployment (start : B.support)
    (configs : ℝ → FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a → CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q)
    (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label) :
    ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧ (X L).integrableCost a₀ 1) ∧
      (∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
        (𝓝 (1/M.fixedFallbackRate j.val))) ∧
      (∀ᶠ L : ℝ in atTop,
        let p := B.fixedPrefixLaunchController (R := LaunchSeed) start (configs L) q L
        let ν := B.launchPrefixLaw start (configs L) q L i
        (X L).fixedCost a₀ i ≤ (B.launchPrefixCost start (configs L) q L a₀ i).toReal +
          C*fixedFallbackConfidence L*ν.real {ω | (p.stopped (launchTrace (Y := Y))).report ω = 1}) := by
  classical
  obtain ⟨trees,qF,C,_,_,hC,hFallback⟩ := M.exists_fixedFallbackSplice_bounds i label
  let tr := launchTrace (Y := Y)
  let seed : Measure LaunchSeed := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  let p (L : ℝ) := B.fixedPrefixLaunchController (R := LaunchSeed) start (configs L) q L
  let f (L : ℝ) := M.fixedFallbackSuffix trees qF i label (fixedFallbackConfidence L)
  let c (L : ℝ) := (p L).spliceFallback (f L) a₀ (label i)
  let ν (L : ℝ) (j : H) := B.launchPrefixLaw start (configs L) q L j
  let X (L : ℝ) := B.fixedPrefixDeploymentTest start (configs L) q L a₀ label trees qF
  let E (L : ℝ) := {ω | ((p L).stopped tr).report ω = 1}
  let pre (L : ℝ) (j : H) := B.launchPrefixCost start (configs L) q L a₀ j
  let full (L : ℝ) (j : H) := (X L).fixedCostExtended a₀ j
  let rate (j : H) := 1/M.fixedFallbackRate j
  have hE (L : ℝ) : MeasurableSet (E L) := ((p L).stopped tr).measurable_report (measurableSet_singleton 1)
  have hPrec (L : ℝ) (j : H) : pre L j ≠ ⊤ :=
    B.launchPrefixCost_ne_top start (configs L) q L a₀ j
  have hShift : Tendsto fixedFallbackConfidence atTop atTop :=
    tendsto_atTop_add_const_right _ (Real.log 2) tendsto_id
  have hAccept (L : ℝ) (j : H) : (X L).law j (E L)ᶜ = ν L j (E L)ᶜ :=
    (p L).splice_prefix_acceptance_eq (f L) a₀ (label i) tr seed (M.law j)
      ((X L).causal j) (B.launchPrefixLaw_hasCausalLaw start (configs L) q L j)
  have hMass (L : ℝ) (j : H) : (X L).law j (E L) = ν L j (E L) := by
    have hProb₁ : IsProbabilityMeasure ((X L).law j) := (X L).law_probability j
    have hProb₂ : IsProbabilityMeasure (ν L j) := B.launchPrefixLaw_probability start (configs L) q L j
    have hs (ξ : Measure (LaunchOutcomes Y)) [IsProbabilityMeasure ξ] :
        ξ (E L) = 1-ξ (E L)ᶜ := by
      calc
        ξ (E L) = ξ (E L)ᶜᶜ := by rw [compl_compl]
        _ = _ := by rw [measure_compl (hE L).compl (measure_ne_top ξ _), measure_univ]
    calc
      _ = 1-(X L).law j (E L)ᶜ := @hs ((X L).law j) hProb₁
      _ = 1-ν L j (E L)ᶜ := congrArg (fun m : ℝ≥0∞ => 1-m) (hAccept L j)
      _ = _ := (@hs (ν L j) hProb₂).symm
  have hBound (η : ℝ) (hη : 0 < η) : ∀ᶠ L : ℝ in atTop, ∀ j : H,
      (X L).law j {ω | (X L).stopped.report ω ≠ label j} ≤
        (if label i = label j then 0 else ν L j (E L)ᶜ) +
          ENNReal.ofReal (Real.exp (-fixedFallbackConfidence L))*ν L j (E L) ∧
      pre L j+ENNReal.ofReal (fixedFallbackConfidence L*(rate j-η))*ν L j (E L) ≤ full L j ∧
      full L j ≤ pre L j+ENNReal.ofReal (fixedFallbackConfidence L*(rate j+η))*ν L j (E L) ∧
      full L j ≤ pre L j+ENNReal.ofReal (C*fixedFallbackConfidence L)*ν L j (E L) := by
    filter_upwards [hShift.eventually (hFallback η hη)] with L h
    intro j
    have hC := h LaunchSeed (FixedPrefixPlan.State (Rival i) A) j (p L) a₀ (label i) seed
    dsimp only at hC
    change (X L).law j {ω | (X L).stopped.report ω ≠ label j} ≤
        (if label i = label j then 0 else ν L j (E L)ᶜ) +
          ENNReal.ofReal (Real.exp (-fixedFallbackConfidence L))*(X L).law j (E L) ∧
      pre L j+ENNReal.ofReal (fixedFallbackConfidence L*(rate j-η))*(X L).law j (E L) ≤
        (∫⁻ ω, ENNReal.ofReal ((X L).trace.policyCost (X L).policy M.sampling (M.price 1) a₀
          (X L).stopped.time ω) ∂(X L).law j) ∧
      (∫⁻ ω, ENNReal.ofReal ((X L).trace.policyCost (X L).policy M.sampling (M.price 1) a₀
          (X L).stopped.time ω) ∂(X L).law j) ≤
        pre L j+ENNReal.ofReal (fixedFallbackConfidence L*(rate j+η))*(X L).law j (E L) ∧
      (∫⁻ ω, ENNReal.ofReal ((X L).trace.policyCost (X L).policy M.sampling (M.price 1) a₀
          (X L).stopped.time ω) ∂(X L).law j) ≤
        pre L j+ENNReal.ofReal (C*fixedFallbackConfidence L)*(X L).law j (E L) at hC
    rw [hMass L j] at hC
    simpa only [full,MacroscopicExperiment.OperationalTest.fixedCostExtended,
      MacroscopicExperiment.normalizedCost,div_one] using hC
  have hFinite (L : ℝ) (j : H)
      (h : full L j ≤ pre L j+ENNReal.ofReal (C*fixedFallbackConfidence L)*ν L j (E L)) :
      full L j ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hPrec L j,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (ν L j) _)⟩) h
  have hFalse (L : ℝ) (j : Rival i) : ν L j.val (E L)ᶜ ≤ ENNReal.ofReal (Real.exp (-L)/2) :=
    (B.launchPrefix_false_accept start (configs L) q L j).trans
      (ENNReal.ofReal_le_ofReal (exp_fixedPrefix_threshold_le (H := H) L))
  refine ⟨X,C,hC,?_,?_,?_⟩
  · filter_upwards [hBound 1 zero_lt_one] with L h
    refine ⟨fun j => ?_,fun j => (X L).fixedCost_integrable_of_finite a₀ j (hFinite L j (h j).2.2.2)⟩
    have hh := (h j).1
    have ha : (if label i = label j then 0 else ν L j (E L)ᶜ) ≤ ENNReal.ofReal (Real.exp (-L)/2) := by
      by_cases he : label i = label j
      · simp [he]
      · rw [ite_eq_right he]
        exact hFalse L ⟨j,fun h => he (congrArg label h.symm)⟩
    have hb : ENNReal.ofReal (Real.exp (-fixedFallbackConfidence L))*ν L j (E L) ≤
        ENNReal.ofReal (Real.exp (-L)/2) := by
      rw [exp_fixedFallbackConfidence]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (-L)/2)*1 := by
          gcongr
          exact prob_le_one
        _ = _ := mul_one _
    have hErr := hh.trans (add_le_add ha hb)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at hErr
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hErr).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  · intro j
    have hp : Tendsto (fun L : ℝ => (pre L j.val).toReal/L) atTop (𝓝 0) :=
      B.launchPrefix_rival_sublinear start q configs a₀ j hq hQ hAff
    have hTail : Tendsto (fun L : ℝ => (ν L j.val (E L)ᶜ).toReal) atTop (𝓝 0) := by
      have hx : Tendsto (fun L : ℝ => Real.exp (-L)/2) atTop (𝓝 0) :=
        by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const (2:ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        (Filter.Eventually.of_forall fun L => (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hFalse L j)).trans_eq (ENNReal.toReal_ofReal (by positivity)))
    have hPr : Tendsto (fun L : ℝ => (ν L j.val (E L)).toReal) atTop (𝓝 1) := by
      refine (by simpa only [sub_zero] using hTail.const_sub 1 :
        Tendsto (fun L : ℝ => 1-(ν L j.val (E L)ᶜ).toReal) atTop (𝓝 1)).congr' ?_
      exact Filter.Eventually.of_forall fun L => by
        symm
        have hM := measureReal_compl (μ := ν L j.val) (hE L).compl
        rw [probReal_univ,compl_compl] at hM
        exact hM
    have hh := tendsto_splice_firstOrder (reciprocal_rate_pos (M := M) j.val)
      (Filter.Eventually.of_forall fun L => ⟨hPrec L j.val,measure_ne_top (ν L j.val) _⟩) hp hPr
      (fun η hη => by
        filter_upwards [hBound (η/2) (by positivity),eventually_shifted_cost_bounds (rate j.val) η hη]
          with L hb hS
        exact ⟨(add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal hS.1) zero_le)).trans (hb j.val).2.1,
          (hb j.val).2.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal hS.2) zero_le))⟩)
    simpa only [full,(MacroscopicExperiment.OperationalTest.fixedCost_eq_toReal)] using hh
  · filter_upwards [hBound 1 zero_lt_one,eventually_ge_atTop (1:ℝ)] with L h hL
    have hh := (h i).2.2.2
    have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hPrec L i,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν L i) _)⟩) hh
    have hcf : 0 ≤ C*fixedFallbackConfidence L := by
      apply mul_nonneg hC
      exact add_nonneg (zero_le_one.trans hL) (Real.log_nonneg (by norm_num))
    rw [ENNReal.toReal_add (hPrec L i) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (ν L i) _)),ENNReal.toReal_mul,ENNReal.toReal_ofReal hcf] at he
    rw [MacroscopicExperiment.OperationalTest.fixedCost_eq_toReal]
    exact he

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_mode_at_probeEnd,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_rival_late_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_target_probe_reject_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.controller_prefix_cost_lintegral_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.support_distinguishes_rival,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.fixedPrefixProbe_error_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.fixedPrefixProbe_ratio_tendsto_zero,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCap_le_linear,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_false_accept,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_rival_late,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_target_probe_reject,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_rival_sublinear,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_fixedPrefix_deployment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
