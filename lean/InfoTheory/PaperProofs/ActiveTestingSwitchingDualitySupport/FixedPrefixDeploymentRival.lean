module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentPlan
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixRivalCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

abbrev LaunchSeed := PUnit.{u+1}

abbrev LaunchOutcomes (Y : Type u) := (n : ℕ) → CausalHistory LaunchSeed Y n

def launchTrace : CausalTrace (LaunchOutcomes Y) LaunchSeed Y := CausalTrace.realizedTrace

def launchPrefixLaw (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞)
    (L : ℝ) (j : H) : Measure (LaunchOutcomes Y) :=
  ((B.fixedPrefixLaunchController (R := LaunchSeed) start st q L).policy
    (Measure.dirac PUnit.unit)).realizedLaw (M.law j)

instance launchPrefixLaw_probability (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) (j : H) :
    IsProbabilityMeasure (B.launchPrefixLaw start st q L j) := by
  unfold launchPrefixLaw
  infer_instance

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "T" => B.fixedPrefixLaunch start st q L
local notation "d" => FiniteController.stopped p (launchTrace (Y := Y))
local notation "μ" => B.launchPrefixLaw start st q L

theorem launchPrefixLaw_hasCausalLaw (j : H) :
    (launchTrace (Y := Y)).HasCausalLaw (μ j) ((p).policy (Measure.dirac PUnit.unit)) (M.law j) :=
  ((p).policy (Measure.dirac PUnit.unit)).realizedLaw_hasCausalLaw (M.law j)

theorem launchPrefix_false_accept (j : Rival i) :
    (μ j.val) {ω | (d).report ω ≠ 1} ≤ ENNReal.ofReal (Real.exp (-fixedPrefixThreshold H L)) := by
  let tr := launchTrace (Y := Y)
  have h := (T).fixed_prefix_false_accept (M.law i) (fun j : Rival i => M.law j.val)
    (fun j => M.absolutelyContinuous i j.val) (fun j => M.absolutelyContinuous j.val i)
    tr (Measure.dirac PUnit.unit) B.deploymentGain B.deploymentGain_measurable
    (fun _ _ _ => rfl) (fixedPrefixThreshold H L) (fun _ h => h)
    (μ i) (fun j => μ j.val) (B.launchPrefixLaw_hasCausalLaw start st q L i)
    (fun j => B.launchPrefixLaw_hasCausalLaw start st q L j.val) j
  have hEq : {ω | (d).report ω ≠ 1} = {ω | (d).report ω = 0} := by
    ext ω
    have hc := (T).controller_report_cases B.deploymentGain B.deploymentGain_measurable tr ω
    change (d).report ω = 0 ∨ (d).report ω = 1 at hc
    change (d).report ω ≠ 1 ↔ (d).report ω = 0
    omega
  rw [hEq]
  exact h

theorem launchPrefix_rival_late (hQ : q ≤ 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q) (j : Rival i) :
    (μ j.val) {ω | (B.launchProbeActions q L).length < (d).time ω} ≤ q^fixedPrefixProbeBudget q L := by
  obtain ⟨a,ha,hD⟩ := B.support_distinguishes_rival j
  exact (T).controller_rival_late_le B.deploymentGain B.deploymentGain_measurable
    (Measure.dirac PUnit.unit) (M.law i) (fun j : Rival i => M.law j.val)
    (fun j => M.absolutelyContinuous i j.val) (fun j => M.absolutelyContinuous j.val i)
    (fun _ _ _ => rfl) (fun _ h => h) launchTrace j
    (B.launchPrefixLaw_hasCausalLaw start st q L j.val) a (fixedPrefixProbeBudget q L)
    (B.launchProbeActions_occurs q L ha) q hQ (hAff a j.val i hD.symm)

theorem launchPrefix_target_probe_reject (hQ : q ≤ 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q) :
    let n := (B.launchProbeActions q L).length
    (μ i) {ω | ¬ (T).probePasses (((p).replay n ((launchTrace (Y := Y)).atTime n ω)).2.2.1)} ≤
      (Fintype.card (Rival i):ℝ≥0∞)*q^fixedPrefixProbeBudget q L := by
  apply (T).controller_target_probe_reject_le B.deploymentGain B.deploymentGain_measurable
    (Measure.dirac PUnit.unit) (M.law i) (fun j : Rival i => M.law j.val)
    (fun j => M.absolutelyContinuous i j.val) (fun j => M.absolutelyContinuous j.val i)
    (fun _ _ _ => rfl) (fun _ => Iff.rfl) launchTrace
    (B.launchPrefixLaw_hasCausalLaw start st q L i) _ q hQ
  intro j
  obtain ⟨a,ha,hD⟩ := B.support_distinguishes_rival j
  exact ⟨a,B.launchProbeActions_occurs q L ha,hAff a i j.val hD⟩

/-- The cost of the standalone capped prefix, with the actual external
initial action charged on the first sample. -/
def launchPrefixCost (a₀ : A) (j : H) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((launchTrace (Y := Y)).policyCost ((p).policy (Measure.dirac PUnit.unit))
    M.sampling (M.price 1) a₀ (d).time ω) ∂μ j

private def unitCostBound : ℝ :=
  (∑ a, M.sampling a) + ∑ ab : A×A, M.κ*M.transition ab.1 ab.2

private theorem unitCostBound_nonneg : 0 ≤ unitCostBound (M := M) :=
  add_nonneg (Finset.sum_nonneg fun a _ => (M.samplingPositive a).le)
    (Finset.sum_nonneg fun ab _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _))

private theorem unitCost_le_bound (a b : A) :
    M.sampling b + M.price 1 a b ≤ unitCostBound (M := M) := by
  apply add_le_add
  · exact Finset.single_le_sum (fun a _ => (M.samplingPositive a).le) (Finset.mem_univ b)
  · simp only [MacroscopicExperiment.price,mul_one]
    exact Finset.single_le_sum (f := fun ab : A×A => M.κ*M.transition ab.1 ab.2)
      (fun ab _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)) (Finset.mem_univ (a,b))

theorem launchPrefixCost_ne_top (a₀ : A) (j : H) :
    B.launchPrefixCost start st q L a₀ j ≠ ⊤ := by
  let W := unitCostBound (M := M)
  have hh := (T).controller_prefix_cost_lintegral_le B.deploymentGain B.deploymentGain_measurable
    launchTrace (Measure.dirac PUnit.unit) a₀ M.sampling (M.price 1)
    (unitCostBound_nonneg (M := M)) (unitCost_le_bound (M := M)) (μ j)
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (μ j) _)⟩) hh

/-- The capped prefix is sublinear under every rival for any family of
rotation or cleanup configurations. The probe contributes logarithmic
cost, and proceeding beyond it has fourth-order probability. -/
theorem launchPrefix_rival_sublinear (configs : ℝ → FixedPrefixDeploymentStages A)
    (a₀ : A) (j : Rival i) (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q) :
    Tendsto (fun L : ℝ => (B.launchPrefixCost start (configs L) q L a₀ j.val).toReal/L)
      atTop (𝓝 0) := by
  let W := unitCostBound (M := M)
  let K := 2*(∑ a : B.support, B.count a.val)+2
  have hW : 0 ≤ W := unitCostBound_nonneg (M := M)
  have hK : 0 ≤ K := by
    have hS : 0 ≤ ∑ a : B.support, B.count a.val :=
      Finset.sum_nonneg fun a _ => (B.count_positive a.val a.property).le
    exact add_nonneg (mul_nonneg (by norm_num) hS) (by norm_num)
  have h₄ : Tendsto (fun L : ℝ => ((L+1)^4)⁻¹) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
    simpa only [id_eq,Function.comp_def,inv_pow,zero_pow (by norm_num : (4:ℕ) ≠ 0)] using hInv.pow 4
  have hBound : Tendsto (fun L : ℝ =>
      (B.support.card*W)*((fixedPrefixProbeBudget q L:ℝ)/L)+(K*W)*((L+1)^4)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((fixedPrefixProbe_ratio_tendsto_zero hq hQ).const_mul
      ((B.support.card:ℝ)*W)).add (h₄.const_mul (K*W))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hL)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    let plan := B.fixedPrefixLaunch start (configs L) q L
    let ctl := B.fixedPrefixLaunchController (R := LaunchSeed) start (configs L) q L
    let law := B.launchPrefixLaw start (configs L) q L j.val
    let E := {ω | (B.launchProbeActions q L).length < (ctl.stopped launchTrace).time ω}
    let length := (B.launchProbeActions q L).length
    let cap := B.launchCap L
    have hLate := B.launchPrefix_rival_late start (configs L) q L hQ.le hAff j
    have hMass := (ENNReal.toReal_mono (ENNReal.pow_ne_top (hQ.trans ENNReal.one_lt_top).ne) hLate).trans
      (fixedPrefixProbe_error_le hq hQ (zero_le_one.trans hL))
    have hMain := plan.controller_prefix_cost_lintegral_le B.deploymentGain B.deploymentGain_measurable
      launchTrace (Measure.dirac PUnit.unit) a₀ M.sampling (M.price 1) hW (unitCost_le_bound (M := M)) law
    have hMain' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top law E)⟩) hMain
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top law E)),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hW),
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hW)] at hMain'
    have hp : 0 < L := zero_lt_one.trans_le hL
    change (B.launchPrefixCost start (configs L) q L a₀ j.val).toReal ≤
      (length:ℝ)*W+(cap:ℝ)*W*(law E).toReal at hMain'
    have hTail : (cap:ℝ)*W*(law E).toReal ≤ (K*W)*((L+1)^4)⁻¹*L := by
      have hC := B.launchCap_le_linear L hL
      have hP : 0 ≤ (law E).toReal := ENNReal.toReal_nonneg
      calc
        _ ≤ (K*L)*W*((L+1)^4)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC hW) hMass hP (by positivity)
        _ = _ := by ring
    have hh := div_le_div_of_nonneg_right (hMain'.trans (add_le_add le_rfl hTail)) hp.le
    rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at hh
    convert hh using 1
    rw [show (length:ℝ) = (B.support.card:ℝ)*fixedPrefixProbeBudget q L by
      exact_mod_cast B.launchProbeActions_length q L]
    ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
