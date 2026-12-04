module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreStopped
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentDeviations

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "policy" => FiniteController.policy (p) seed

def launchCleanupLevel (a : B.support) (n : ℕ) (h : CausalHistory LaunchSeed Y n) : ℝ :=
  (T).coordinate (((p).replay n h).2.2.1) a.val

theorem launchCleanupLevel_measurable (a : B.support) (n : ℕ) :
    Measurable (B.launchCleanupLevel start st q L a n) :=
  ((T).coordinate_measurable a.val).comp (((p).measurable_replay n).snd.snd.fst)

private theorem launchCoordinate_add_one (a : B.support) (n : ℕ) (ω : LaunchOutcomes Y) :
    B.launchCoordinate start st q L a (n+1) ω =
      B.launchCoordinate start st q L a n ω +
        B.reward (B.launchAction start st q L n ω) a ((tr).atTime (n+1) ω).2 := by
  rw [B.launchCoordinate_eq_reward start st q L,B.launchCoordinate_eq_reward start st q L]
  simp only [CausalTrace.cumulativeReward_eq_sum,Finset.sum_range_succ,add_assoc]
  rw [B.launch_sampledReward_eq start st q L]

/-- As long as the action is held, the launch coordinate follows its
restarted scalar walk exactly. -/
theorem launchCoordinate_eq_cleanupWalk (a : B.support) (ω : LaunchOutcomes Y) (n k : ℕ)
    (hHold : ∀ j < k, B.launchAction start st q L (n+j) ω = a.val) :
    let w := (CausalTrace.restartTrace n).trajectory ((tr).trajectory ω)
    B.launchCoordinate start st q L a (n+k) ω =
      B.launchCleanupLevel start st q L a n (w 0) -
        epochWalk (fun j w => -B.reward a.val a (w (j+1)).2) k w := by
  let w := (CausalTrace.restartTrace n).trajectory ((tr).trajectory ω)
  change B.launchCoordinate start st q L a (n+k) ω =
    B.launchCleanupLevel start st q L a n (w 0) -
      epochWalk (fun j w => -B.reward a.val a (w (j+1)).2) k w
  induction k with
  | zero =>
    change B.launchCoordinate start st q L a n ω = _ - _
    rw [B.launchCoordinate_eq_controller start st q L]
    have hZero : w 0 = (tr).atTime n ω := (tr).restartTrace_atTime_trajectory n 0 ω
    rw [hZero]
    simp [launchCleanupLevel,epochWalk]
  | succ k ih =>
    have hh := hHold k (Nat.lt_succ_self _)
    rw [← Nat.add_assoc,B.launchCoordinate_add_one start st q L,hh,
      ih (fun j hj => hHold j (Nat.lt_succ_of_lt hj)),epochWalk_add_one,Pi.add_apply]
    have hObs : (w (k+1)).2 = ((tr).atTime (n+k+1) ω).2 := by
      have h := (tr).restartTrace_atTime_trajectory n (k+1) ω
      exact congrArg Prod.snd h
    rw [hObs]
    ring

/-- If the current fixed-action epoch clears the coordinate at step
k+1, its overshoot is bounded by the stopped crossing-sum reward. -/
theorem launchCleanup_firstCrossing_le (a : B.support) (ω : LaunchOutcomes Y) (n k N : ℕ)
    (hk : k < N) (hActions : ∀ j ≤ k, B.launchAction start st q L (n+j) ω = a.val)
    (hPos : 0 < B.launchCoordinate start st q L a (n+k) ω)
    (hCross : B.launchCoordinate start st q L a (n+k+1) ω ≤ 0) :
    let w := (CausalTrace.restartTrace n).trajectory ((tr).trajectory ω)
    ENNReal.ofReal |B.launchCoordinate start st q L a (n+k+1) ω| ≤
      oneActionCrossingSum
        (fun j y => (policy).next (n+j) (CausalHistory.extendEquiv n j y))
        a.val (fun y => -B.reward a.val a y) (B.launchCleanupLevel start st q L a n) N w := by
  classical
  let w := (CausalTrace.restartTrace n).trajectory ((tr).trajectory ω)
  let x := B.launchCleanupLevel start st q L a n (w 0)
  let X (j : ℕ) (w : (k : ℕ) → CausalHistory (CausalHistory LaunchSeed Y n) Y k) :=
    -B.reward a.val a (w (j+1)).2
  have hPrior : B.launchCoordinate start st q L a (n+k) ω = x-epochWalk X k w :=
    B.launchCoordinate_eq_cleanupWalk start st q L a ω n k (fun j hj => hActions j hj.le)
  have hAfter : B.launchCoordinate start st q L a (n+k+1) ω = x-epochWalk X (k+1) w :=
    B.launchCoordinate_eq_cleanupWalk start st q L a ω n (k+1)
      (fun j hj => hActions j (Nat.le_of_lt_succ hj))
  have hHold (j : Fin (k+1)) :
      (policy).next (n+j) (CausalHistory.extendEquiv n j (w j)) = a.val := by
    have he : CausalHistory.extendEquiv n j (w j) = (tr).atTime (n+j) ω :=
      (tr).restartTrace_atTime_trajectory n j ω
    rw [he]
    exact hActions j (Nat.le_of_lt_succ j.isLt)
  have he : epochWalk X k w < x := by linarith only [hPrior,hPos]
  have hLe : ENNReal.ofReal |B.launchCoordinate start st q L a (n+k+1) ω| =
      cleanupCrossingReward X x k w := by
    rw [cleanupCrossingReward,if_pos he,abs_of_nonpos hCross,hAfter,neg_sub]
  rw [hLe]
  unfold oneActionCrossingSum
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hk))
  rw [if_pos hHold]

end Launch

/-- At a predictable non-core entry, the capped successful paths on
which this coordinate is cleared and retained have a uniform expected
absolute terminal overshoot. The event is the whole predictable entry
event, so the bound also applies after restricting to successful paths. -/
theorem exists_launchCleanup_expected_overshoot (a : B.support)
    (hExp : ∀ j : B.active, 0 ∈ interior (integrableExpSet (B.ratio a.val j) (M.law i a.val))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A)
      (q : ℝ≥0∞) (L : ℝ) (σ : LaunchOutcomes Y → ℕ) (E F : Set (LaunchOutcomes Y)),
      (∀ n, MeasurableSet[(launchTrace (Y := Y)).historySigma n] (E ∩ {ω | σ ω = n})) → MeasurableSet F →
      F ⊆ E → 1 ≤ L →
      (∀ᵐ ω ∂B.launchPrefixLaw start st q L i, ω ∈ F → ∃ k < B.launchCap L,
        (∀ j ≤ k, B.launchAction start st q L (σ ω+j) ω = a.val) ∧
        0 < B.launchCoordinate start st q L a (σ ω+k) ω ∧
        B.launchCoordinate start st q L a (σ ω+k+1) ω ≤ 0 ∧
        B.launchTerminalCoordinate start st q L a ω =
          B.launchCoordinate start st q L a (σ ω+k+1) ω) →
      (∫ ω in F, |B.launchTerminalCoordinate start st q L a ω| ∂B.launchPrefixLaw start st q L i) ≤
        C*(B.launchPrefixLaw start st q L i).real E := by
  obtain ⟨hg,hgExp,hgMean⟩ := B.noncore_cleanup_increment a hExp
  obtain ⟨C,hC,hBound⟩ := CausalTrace.exists_stopped_oneActionCrossingSum_bound
    (Ω := LaunchOutcomes Y) (R := LaunchSeed) (M.law i) a.val (fun y => -B.reward a.val a y)
    hg hgExp (by rw [hgMean]; norm_num)
  refine ⟨C,hC,?_⟩
  intro start st q L σ E F hE hF hSub hL hPath
  let tr := launchTrace (Y := Y)
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let policy := p.policy (Measure.dirac (PUnit.unit : LaunchSeed))
  let ν := B.launchPrefixLaw start st q L i
  let W (ω : LaunchOutcomes Y) := oneActionCrossingSum
    (fun j y => (policy).next (σ ω+j) (CausalHistory.extendEquiv (σ ω) j y))
    a.val (fun y => -B.reward a.val a y) (B.launchCleanupLevel start st q L a (σ ω))
    (B.launchCap L) ((CausalTrace.restartTrace (σ ω)).trajectory ((tr).trajectory ω))
  let Z (ω : LaunchOutcomes Y) := |B.launchTerminalCoordinate start st q L a ω|
  have hZ : Integrable Z ν := by
    obtain ⟨K,_,hMom⟩ := B.exists_launchResidual_second_bound
    exact (integrable_finsetSum _ fun j _ =>
      ((hMom start st q L (j : B.active).val hL).1.integrable (by norm_num)).const_mul _).abs
  have hAe : ∀ᵐ ω ∂ν.restrict F, ENNReal.ofReal (Z ω) ≤ W ω := by
    apply (ae_restrict_iff' hF).mpr
    filter_upwards [hPath] with ω hw hω
    obtain ⟨k,hk,ha,hPos,hCross,hEnd⟩ := hw hω
    change ENNReal.ofReal |B.launchTerminalCoordinate start st q L a ω| ≤ _
    rw [hEnd]
    exact B.launchCleanup_firstCrossing_le start st q L a ω (σ ω) k (B.launchCap L) hk ha hPos hCross
  have hMain :=
    hBound (tr) (policy) ν (B.launchPrefixLaw_hasCausalLaw start st q L i) σ E hE
      (B.launchCleanupLevel start st q L a) (B.launchCleanupLevel_measurable start st q L a)
      (B.launchCap L)
  have hFin : (∫⁻ ω in F, ENNReal.ofReal (Z ω) ∂ν) ≤ ENNReal.ofReal C * ν E :=
    (lintegral_mono_ae hAe).trans ((lintegral_mono_set hSub).trans hMain)
  rw [← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_of_all _ fun ω => abs_nonneg _),
    ← ofReal_measureReal (measure_ne_top ν E),← ENNReal.ofReal_mul hC] at hFin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC measureReal_nonneg)).mp hFin


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanupLevel_measurable,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoordinate_eq_cleanupWalk,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCleanup_firstCrossing_le,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchCleanup_expected_overshoot]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
