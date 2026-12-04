module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentMoments
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixMeanCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace StoppedPolicy

variable {Ω : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  {tr : CausalTrace Ω R Y}

/-- Surviving the current decision is observable in the current history. -/
theorem measurableSet_survive (d : StoppedPolicy tr) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | n < d.time ω} := by
  have he : {ω | n < d.time ω} =
      (⋃ k : Fin (n+1), {ω | d.time ω = k.val})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion]
    constructor
    · intro h hex
      obtain ⟨k,hk⟩ := hex
      have := k.isLt
      omega
    · intro h
      by_contra! hn
      exact h ⟨⟨d.time ω,by omega⟩,rfl⟩
  rw [he]
  exact (@MeasurableSet.iUnion Ω (Fin (n+1)) (tr.historySigma n) _ _
    (fun k => tr.historyFiltration.mono (Nat.le_of_lt_succ k.isLt) _ (d.time_slice k))).compl

end StoppedPolicy

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

section FixedLaunch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "t" => launchTrace (Y := Y)
local notation "d" => FiniteController.stopped p (launchTrace (Y := Y))
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "μ" => B.launchPrefixLaw start st q L i
local notation "S" => B.support

def launchTerminalCoordinate (a : B.support) (ω : LaunchOutcomes Y) : ℝ :=
  ∑ j : B.active, B.inverse a j*B.launchResidual start st q L j.val ω

theorem launchTerminalCoordinate_eq_controller (a : B.support) (ω : LaunchOutcomes Y) :
    B.launchTerminalCoordinate start st q L a ω =
      (T).coordinate (((p).replay ((d).time ω) ((t).atTime ((d).time ω) ω)).2.2.1) a.val := by
  unfold launchTerminalCoordinate launchResidual
  change _ = (if ha : a.val ∈ B.support then
    B.coordinate (fixedPrefixThreshold H L)
      (fun j => ((p).replay ((d).time ω) ((t).atTime ((d).time ω) ω)).2.2.1 j.val) ⟨a.val,ha⟩ else 0)
  rw [dite_eq_left a.property]
  unfold coordinate
  apply Finset.sum_congr rfl
  intro j _
  have hScore := (T).controller_score_eq_logLikelihood (M.law i) (fun j : Rival i => M.law j.val)
    seed B.deploymentGain B.deploymentGain_measurable (fun _ _ _ => rfl)
    j.val ((d).time ω) ((t).atTime ((d).time ω) ω)
  congr 1
  exact (congrArg (fixedPrefixThreshold H L - ·) hScore).symm

theorem launchResidual_eq_terminalCoordinate (j : B.active) (ω : LaunchOutcomes Y) :
    B.launchResidual start st q L j.val ω =
      ∑ a : B.support, M.divergence a.val i j.val.val * B.launchTerminalCoordinate start st q L a ω := by
  unfold launchTerminalCoordinate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,B.inverse_right]
  simp

private theorem launchTime_lintegral_finite :
    (∫⁻ ω, ((d).time ω : ℝ≥0∞) ∂μ) ≠ ∞ := by
  have hh (ω : LaunchOutcomes Y) : (d).time ω ≤ B.launchCap L :=
    (T).controller_stops_by_cap B.deploymentGain B.deploymentGain_measurable t ω
  apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top (B.launchCap L))
  have h : (∫⁻ ω, ((d).time ω : ℝ≥0∞) ∂μ) ≤ ∫⁻ (_ : LaunchOutcomes Y), (B.launchCap L:ℝ≥0∞) ∂μ :=
    lintegral_mono fun ω => by exact_mod_cast hh ω
  simpa only [lintegral_const,measure_univ,mul_one] using h

def launchPrefixSampling (ω : LaunchOutcomes Y) : ℝ :=
  stoppedSum ((d).time) (fun n ω => M.sampling ((t).sampleAction ((p).policy seed) n ω)) ω

def launchPrefixSwitching (a₀ : A) (ω : LaunchOutcomes Y) : ℝ :=
  (t).stoppedSwitchCost ((p).policy seed) a₀ (M.price 1) ((d).time) ω

/-- On the actual capped prefix under the designated hypothesis, the
sample cost identity uses exactly the tight active likelihood rows. -/
theorem launchPrefix_target_sampling_identity
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support) :
    Integrable (B.launchPrefixSampling start st q L) μ ∧
      (∫ ω, B.launchPrefixSampling start st q L ω ∂μ) =
        fixedPrefixThreshold H L*(1/B.rate) -
          ∑ j : B.active, B.dual j * ∫ ω, B.launchResidual start st q L j.val ω ∂μ := by
  have hs : ∀ ω n, n < (d).time ω → (t).sampleAction ((p).policy seed) n ω ∈ B.support := by
    intro ω n _
    exact (T).controller_actions_in_support B.deploymentGain B.deploymentGain_measurable
      seed B.support start.property (fun _ => B.launchProbeActions_mem q L) hCore hNoncore n ((t).atTime n ω)
  have htight (a : A) (ha : a ∈ B.support) :
      CausalTrace.actionDualSlack (M.law i) (fun j : B.active => M.law j.val.val) M.sampling B.dual a = 0 := by
    have hr (j : B.active) : CausalTrace.actionExpectedLogRatio (M.law i)
        (M.law j.val.val) a = M.divergence a i j.val.val :=
      CausalTrace.actionExpectedLogRatio_eq_klDiv _ _ a (M.absolutelyContinuous i j.val.val a)
    simp_rw [CausalTrace.actionDualSlack,hr,mul_comm (B.dual _)]
    rw [B.dual_tight a ha,sub_self]
  obtain ⟨_,hInt,hMean⟩ := (t).fixed_prefix_mean_cost_identity ((p).policy seed) (M.law i)
    (fun j : B.active => M.law j.val.val) (B.launchPrefixLaw_hasCausalLaw start st q L i)
    ((d).time) (d).measurable_time (B.launchTime_lintegral_finite start st q L)
    (d).measurableSet_survive B.support hs M.sampling B.dual htight (fixedPrefixThreshold H L)
    (fun j a => (B.ratio_memLp a j).integrable (by norm_num))
  rw [B.rate_eq_dual,one_div_one_div]
  exact ⟨hInt,hMean⟩

theorem launchPrefix_cost_split (a₀ : A)
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support) :
    (B.launchPrefixCost start st q L a₀ i).toReal =
      (∫ ω, B.launchPrefixSampling start st q L ω ∂μ) +
      ∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂μ := by
  let raw := (t).policyCost ((p).policy seed) M.sampling (M.price 1) a₀ ((d).time)
  let sc := B.launchPrefixSampling start st q L
  let sw := B.launchPrefixSwitching start st q L a₀
  have hm : Measurable raw := (t).measurable_policyCost ((p).policy seed) _ _ _ _ (d).measurable_time
    (measurable_of_countable _) (measurable_of_countable _)
  have hNon (ω : LaunchOutcomes Y) : 0 ≤ raw ω := CausalTrace.actionCost_nonneg _ _ _ _ _
    (fun a => (M.samplingPositive a).le) (M.price_nonneg zero_le_one)
  have hRaw : Integrable raw μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hNon)).mpr
      (lt_top_iff_ne_top.mpr (B.launchPrefixCost_ne_top start st q L a₀ i))⟩
  have hSc : Integrable sc μ := (B.launchPrefix_target_sampling_identity start st q L hCore hNoncore).1
  have hSplit (ω : LaunchOutcomes Y) : raw ω = sc ω+sw ω := by
    unfold raw sc sw launchPrefixSampling launchPrefixSwitching CausalTrace.policyCost
      CausalTrace.stoppedSwitchCost CausalTrace.sampleAction actionCost stoppedSum stepCost
    exact Finset.sum_add_distrib
  have hSw : Integrable sw μ := (hRaw.sub hSc).congr (ae_of_all _ fun ω => by
    change raw ω-sc ω = sw ω
    rw [hSplit]
    ring)
  have he : (∫ ω, raw ω ∂μ) = (B.launchPrefixCost start st q L a₀ i).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNon) hm.aestronglyMeasurable
  rw [← he]
  rw [← integral_add hSc hSw]
  exact integral_congr_ae (ae_of_all _ hSplit)

end FixedLaunch

set_option maxHeartbeats 950000 in
/-- The target's expected cost follows from the successful-path
coordinate overshoots, the measured restart probability, and the
switch cost on the actual capped prefix. -/
theorem exists_launchPrefix_target_cost_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A)
      (q : ℝ≥0∞) (L : ℝ) (a₀ : A), 1 ≤ L →
      (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) →
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let μ := B.launchPrefixLaw start st q L i
      let A := {ω | (p.stopped (launchTrace (Y := Y))).report ω ≠ 1}
      let θ := B.launchTerminalCoordinate start st q L
      (B.launchPrefixCost start st q L a₀ i).toReal ≤
        fixedPrefixThreshold H L*(1/B.rate) +
          (∑ j : B.active, B.dual j*∑ a : B.support, M.divergence a.val i j.val.val *
            (∫ ω in A, |θ a ω| ∂μ)) +
          Real.sqrt (μ.real Aᶜ)*(C*L)*(∑ j : B.active, B.dual j) +
          ∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂μ := by
  obtain ⟨C,hC,hMom⟩ := B.exists_launchResidual_second_bound
  refine ⟨C,hC,fun start st q L a₀ hL hCore hNoncore => ?_⟩
  let ctl := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let d := ctl.stopped (launchTrace (Y := Y))
  let μ := B.launchPrefixLaw start st q L i
  let success := {ω | d.report ω ≠ 1}
  let θ := B.launchTerminalCoordinate start st q L
  let r (j : B.active) := B.launchResidual start st q L j.val
  have hS : MeasurableSet success := (d.measurable_report (measurableSet_singleton 1)).compl
  have hLp (j : B.active) : MemLp (r j) 2 μ := (hMom start st q L j.val hL).1
  have hInt (a : B.support) : Integrable (θ a) μ := by
    apply integrable_finsetSum
    intro j _
    exact ((hLp j).integrable (by norm_num)).const_mul _
  have hSqrt (j : B.active) : Real.sqrt (∫ ω, (r j ω)^2 ∂μ) ≤ C*L := by
    have h := Real.sqrt_le_sqrt (hMom start st q L j.val hL).2
    rw [← mul_pow,Real.sqrt_sq (mul_nonneg hC (zero_le_one.trans hL))] at h
    exact h
  have hWeighted := fixed_prefix_weighted_shortfall_bound success hS
    (fun a : B.support => fun j : B.active => M.divergence a.val i j.val.val) B.dual θ r
    (fun a j => M.divergence_nonneg a.val i j.val.val) (fun j => (B.dual_positive j).le)
    hInt hLp (B.launchResidual_eq_terminalCoordinate start st q L)
  have hSum : (∑ j : B.active, B.dual j*Real.sqrt (∫ ω, (r j ω)^2 ∂μ)) ≤
      (C*L)*(∑ j : B.active, B.dual j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm (C*L)]
      exact mul_le_mul_of_nonneg_left (hSqrt j) (B.dual_positive j).le
  have hRare := mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg (μ.real successᶜ))
  dsimp only
  rw [B.launchPrefix_cost_split start st q L a₀ hCore hNoncore,
    (B.launchPrefix_target_sampling_identity start st q L hCore hNoncore).2]
  change _ ≤ fixedPrefixThreshold H L*(1/B.rate) +
    (∑ j : B.active, B.dual j*∑ a : B.support, M.divergence a.val i j.val.val * (∫ ω in success, |θ a ω| ∂μ)) +
    Real.sqrt (μ.real successᶜ)*(C*L)*(∑ j : B.active, B.dual j) + _
  rw [mul_assoc (Real.sqrt (μ.real successᶜ))]
  linarith only [hWeighted,hRare]

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.capped_logLikelihood_shortfall_second,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchResidual_second_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchTerminalCoordinate_eq_controller,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchResidual_eq_terminalCoordinate,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_target_sampling_identity,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_cost_split,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchPrefix_target_cost_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
