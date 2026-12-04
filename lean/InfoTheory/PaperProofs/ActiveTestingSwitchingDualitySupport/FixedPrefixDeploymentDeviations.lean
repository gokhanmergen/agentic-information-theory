module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentConcentration
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTarget
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostCap

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "policy" => FiniteController.policy (p) seed

def launchAction (n : ℕ) (ω : LaunchOutcomes Y) : A :=
  (tr).sampleAction policy n ω

def launchPullCount (a : A) (n : ℕ) (ω : LaunchOutcomes Y) : ℕ :=
  fixedPullCount (fun k => B.launchAction start st q L k ω) (fun _ => true) a n

def launchCoordinate (a : B.support) (n : ℕ) (ω : LaunchOutcomes Y) : ℝ :=
  B.coordinate (fixedPrefixThreshold H L)
    (fun j => (policy).logLikelihood (M.law i) (M.law j.val.val) n ((tr).atTime n ω)) a

theorem launchCoordinate_eq_controller (a : B.support) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchCoordinate start st q L a n ω =
      (T).coordinate (((p).replay n ((tr).atTime n ω)).2.2.1) a.val := by
  unfold launchCoordinate
  change _ = if ha : a.val ∈ B.support then
    B.coordinate (fixedPrefixThreshold H L)
      (fun j => ((p).replay n ((tr).atTime n ω)).2.2.1 j.val) ⟨a.val,ha⟩ else 0
  rw [dite_eq_left a.property]
  congr 1
  funext j
  exact ((T).controller_score_eq_logLikelihood (M.law i) (fun j : Rival i => M.law j.val)
    seed B.deploymentGain B.deploymentGain_measurable (fun _ _ _ => rfl)
    j.val n ((tr).atTime n ω)).symm

theorem launchAction_mem_support
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchAction start st q L n ω ∈ B.support :=
  (T).controller_actions_in_support B.deploymentGain B.deploymentGain_measurable
    seed B.support start.property (fun _ => B.launchProbeActions_mem q L)
    hCore hNoncore n ((tr).atTime n ω)

theorem launch_sampledReward_eq (Z : A → Y → ℝ) (n : ℕ) (ω : LaunchOutcomes Y) :
    (tr).sampledReward policy Z n ω =
      Z (B.launchAction start st q L n ω) ((tr).atTime (n+1) ω).2 := by
  dsimp only [CausalTrace.sampledReward,launchAction,CausalTrace.sampleAction]
  rw [(tr).coherent]

theorem launchPullCount_succ (a : A) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchPullCount start st q L a (n+1) ω =
      B.launchPullCount start st q L a n ω +
        (if B.launchAction start st q L n ω = a then 1 else 0) := by
  simp only [launchPullCount,fixedPullCount,Finset.sum_range_succ,true_and]

/-- Each source coordinate is the initial coordinate plus its cumulative
negative inverse-matrix reward. -/
theorem launchCoordinate_eq_reward (a : B.support) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchCoordinate start st q L a n ω = fixedPrefixThreshold H L * B.count a.val +
      (tr).cumulativeReward policy (fun b => B.reward b a) n ω := by
  have hSum :
      (∑ j : B.active, B.inverse a j *
        (policy).logLikelihood (M.law i) (M.law j.val.val) n ((tr).atTime n ω)) =
      -(tr).cumulativeReward policy (fun b => B.reward b a) n ω := by
    simp_rw [(tr).logLikelihood_eq_sum,Finset.mul_sum,CausalTrace.cumulativeReward_eq_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [B.launch_sampledReward_eq start st q L,reward,canonicalCoordinateReward,ratio,neg_neg]
  rw [← B.coordinate_zero_score (fixedPrefixThreshold H L) a]
  unfold launchCoordinate coordinate
  simp only [sub_zero,mul_sub,Finset.sum_sub_distrib,hSum,sub_neg_eq_add]
/-- The coordinate process in the good event is the actual inverse
coordinate minus its starting value, with the pull count restored. -/

theorem launchCenteredDeviation_inl
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (a : B.support) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchCenteredDeviation start st q L (Sum.inl a) n ω =
      B.launchCoordinate start st q L a n ω - fixedPrefixThreshold H L*B.count a.val +
        (B.launchPullCount start st q L a.val n ω:ℝ) := by
  rw [B.launchCoordinate_eq_reward start st q L,add_sub_cancel_left]
  simp only [launchCenteredDeviation,CausalTrace.cumulativeReward_eq_sum]
  unfold launchPullCount fixedPullCount
  simp only [Nat.cast_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [B.launch_sampledReward_eq start st q L,B.launch_sampledReward_eq start st q L]
  let b := B.launchAction start st q L k ω
  have hb : b ∈ B.support := B.launchAction_mem_support start st q L hCore hNoncore k ω
  have hMean : (∫ y, B.reward b a y ∂M.law i b) =
      -(if b = a.val then 1 else 0) := by
    rw [B.reward_mean a ⟨b,hb⟩]
    by_cases h : b = a.val
    · have hs : a = (⟨b,hb⟩ : B.support) := Subtype.ext h.symm
      rw [if_pos hs,if_pos h]
    · have hs : a ≠ (⟨b,hb⟩ : B.support) := fun ha => h ((congrArg Subtype.val ha).symm)
      rw [if_neg hs,if_neg h]
  simp only [launchCenteredReward,launchRawReward,true_and]
  have hMean' : (∫ y, B.reward (B.launchAction start st q L k ω) a y
      ∂M.law i (B.launchAction start st q L k ω)) =
      -(if B.launchAction start st q L k ω = a.val then 1 else 0) := hMean
  rw [hMean']
  by_cases h : B.launchAction start st q L k ω = a.val <;>
    simp [h]

private theorem sum_weighted_pullCount (w : A → ℝ)
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (n : ℕ) (ω : LaunchOutcomes Y) :
    ∑ a ∈ B.support, w a*(B.launchPullCount start st q L a n ω:ℝ) =
      ∑ k ∈ Finset.range n, w (B.launchAction start st q L k ω) := by
  induction n with
  | zero => simp [launchPullCount,fixedPullCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp_rw [B.launchPullCount_succ start st q L,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    congr 1
    let b := B.launchAction start st q L n ω
    have hb : b ∈ B.support := B.launchAction_mem_support start st q L hCore hNoncore n ω
    rw [Finset.sum_eq_single b]
    · simp [b]
    · intro a _ ha
      simp [b,Ne.symm ha]
    · exact fun h => False.elim (h hb)

/-- The likelihood process in the global good event is exactly the causal
likelihood score minus the sum of action divergences times pull counts. -/
theorem launchCenteredDeviation_inr
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (j : Rival i) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchCenteredDeviation start st q L (Sum.inr j) n ω =
      (policy).logLikelihood (M.law i) (M.law j.val) n ((tr).atTime n ω) -
        ∑ a ∈ B.support, M.divergence a i j.val*(B.launchPullCount start st q L a n ω:ℝ) := by
  rw [B.sum_weighted_pullCount start st q L _ hCore hNoncore,
    (tr).logLikelihood_eq_sum]
  simp only [launchCenteredDeviation,CausalTrace.cumulativeReward_eq_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [B.launch_sampledReward_eq start st q L,B.launch_sampledReward_eq start st q L]
  simp only [launchCenteredReward,launchRawReward,deploymentGain]
  congr 1
  exact CausalTrace.actionExpectedLogRatio_eq_klDiv _ _ _
    (M.absolutelyContinuous i j.val _)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoordinate_eq_controller,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchAction_mem_support,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPullCount_succ,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoordinate_eq_reward,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCenteredDeviation_inl,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCenteredDeviation_inr]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
