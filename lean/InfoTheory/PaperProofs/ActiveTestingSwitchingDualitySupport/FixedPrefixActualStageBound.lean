module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochLanding
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CanonicalCoreModel
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentConcentration
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAScaleBudgets

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

theorem launch_coordinate_affine (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) (score : Rival i → ℝ) (a : A) (y : Y) (c : A) :
    (B.fixedPrefixLaunch start st q L).coordinate (fun j => score j+B.deploymentGain a j y) c =
      (B.fixedPrefixLaunch start st q L).coordinate score c+B.fullReward a c y := by
  by_cases hc : c ∈ B.support
  · simp only [fixedPrefixLaunch,dif_pos hc,B.fullReward_of_support a c hc]
    unfold coordinate reward canonicalCoordinateReward ratio deploymentGain
    rw [← sub_eq_add_neg,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · simp [fixedPrefixLaunch,fullReward,hc]

/-- A single coordinate's monitor violation in the actual Phase A
epoch has conditional mass at most 2/u¹² times the entry mass. -/
theorem launch_phaseA_epoch_bound (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) (k j : ℕ) (c : B.support)
    (reference : LaunchOutcomes Y) (u C K : ℝ) (hr : 0 < st.core.length)
    (hu : 1 < u) (hK : 0 < K)
    (hC : 144*K*(16*(st.core.length:ℝ))^2 ≤ C^2)
    (hLocalCap : st.localCap k = ⌈2*u⌉₊)
    (hRad : st.radius k = phaseAMargin C u/(16*(st.core.length:ℝ)))
    (hAct : (B.fixedPrefixLaunch start st q L).stageAction k j ∈ B.support)
    (hMom : let t := st.radius k/(2*K*(st.localCap k:ℝ))
      0 < t ∧ ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t * B.launchCenteredReward (Sum.inl c) a y))
        ∂M.law i a) ≤ ENNReal.ofReal (Real.exp (K*t^2)) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-t * B.launchCenteredReward (Sum.inl c) a y))
        ∂M.law i a) ≤ ENNReal.ofReal (Real.exp (K*t^2))) :
    let T := B.fixedPrefixLaunch start st q L
    let tr := launchTrace (Y := Y)
    let hGain := B.deploymentGain_measurable
    let e := T.epochEntry tr B.deploymentGain hGain k j
    let f := T.epochExit tr B.deploymentGain hGain k j
    let θ := T.observedCoordinate tr B.deploymentGain hGain c.val
    let E := T.epochReached tr B.deploymentGain hGain k j
    let ν := B.launchPrefixLaw start st q L i
    ν (E ∩ {ω | ∃ s, e ω+s ≤ f ω ∧
      st.radius k < |θ (e ω+s) ω-θ (e ω) ω+(if c.val = T.stageAction k j then (s:ℝ) else 0)|}) ≤
      ENNReal.ofReal (2*u^(-12:ℤ))*ν E := by
  dsimp only
  let T := B.fixedPrefixLaunch start st q L
  let tr := launchTrace (Y := Y)
  let hGain := B.deploymentGain_measurable
  let seed := Measure.dirac (PUnit.unit : LaunchSeed)
  have hSeed : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  letI := hSeed
  let ν := B.launchPrefixLaw start st q L i
  letI : IsProbabilityMeasure ν := B.launchPrefixLaw_probability start st q L i
  let mean (a : A) := ∫ y, B.reward a c y ∂M.law i a
  let t := st.radius k/(2*K*(st.localCap k:ℝ))
  have hN : 0 < st.localCap k := by
    rw [hLocalCap,Nat.ceil_pos]
    linarith
  have hNu : (st.localCap k:ℝ) ≤ 3*u := by
    rw [hLocalCap]
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*u by linarith)
    linarith
  have hCenter (a : A) (y : Y) :
      B.fullReward a c.val y-mean a = B.launchCenteredReward (Sum.inl c) a y := by
    rw [B.fullReward_of_support a c.val c.property]
    rfl
  have hMean : mean (T.stageAction k j) = -(if c.val = T.stageAction k j then 1 else 0) := by
    have hA : T.stageAction k j ∈ B.support := hAct
    simpa [mean,Subtype.ext_iff] using B.reward_mean c (⟨T.stageAction k j,hA⟩ : B.support)
  have hProb := T.epoch_coordinate_deviation tr B.deploymentGain hGain seed
    (B.launchPrefixLaw_hasCausalLaw start st q L i) start.val reference k j hN c.val
    B.fullReward (B.launch_coordinate_affine start st q L) mean hMean
    (by simpa only [Function.uncurry,hCenter] using B.launchCenteredReward_measurable (Sum.inl c))
    t (K*t^2) (st.radius k) hMom.1 (by positivity)
    (fun a => by simpa only [hCenter] using (hMom.2 a).1)
    (fun a => by simpa only [hCenter] using (hMom.2 a).2)
  have hEx := phaseA_optimized_exponential hu hK hr hN hNu hC
  dsimp only at hEx
  refine hProb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  change 2*Real.exp (-t*st.radius k+(K*t^2)*(st.localCap k:ℝ)) ≤ 2*u^(-12:ℤ)
  have htDef : t = (C*Real.sqrt (u*Real.log u)/(16*(st.core.length:ℝ)))/(2*K*(st.localCap k:ℝ)) := by
    dsimp only [t]
    rw [hRad]
    rfl
  rw [htDef,hRad]
  exact mul_le_mul_of_nonneg_left hEx (by norm_num)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
