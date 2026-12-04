module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicDesign
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixPhaseATerminal
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageMeasurable
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchEntryAggregation
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupLaunchStageCharge

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} {B : FixedChernoffBasis M i}
    (D : B.CyclicLaunchSchedule) (L : ℝ)

local notation "st" => D.configs L
local notation "T" => B.fixedPrefixLaunch D.start (st) D.affinity L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable
local notation "σ" => FixedPrefixPlan.phaseAExit (T) tr gain hG
local notation "ν" => B.launchPrefixLaw D.start (st) D.affinity L i

def livePhaseADeparture : Set (LaunchOutcomes Y) :=
  (T).epochReached tr gain hG 0 0 ∩ {ω | σ ω < (T).globalCap}

theorem measurableSet_livePhaseADeparture : MeasurableSet (D.livePhaseADeparture L) :=
  ((T).measurableSet_epochReached tr gain hG 0 0).inter
    (measurableSet_lt ((T).measurable_phaseAExit tr gain hG) measurable_const)

/-- Charge the departure score only on paths that actually ran Phase A
and left it below the cap. Rejection before the phase contributes zero. -/
def phaseADepartureNorm : LaunchOutcomes Y → ℝ :=
  (D.livePhaseADeparture L).indicator
    (fun ω => ∑ c ∈ (st).core.toFinset, |(T).observedCoordinate tr gain hG c (σ ω) ω|)

theorem measurable_phaseADepartureNorm : Measurable (D.phaseADepartureNorm L) :=
  (Finset.measurable_sum _ fun c _ =>
    continuous_abs.measurable.comp
      ((T).measurable_observedCoordinate_of_clock tr gain hG c ((T).measurable_phaseAExit tr gain hG))).indicator
    (D.measurableSet_livePhaseADeparture L)

theorem phaseADepartureNorm_nonneg (ω : LaunchOutcomes Y) : 0 ≤ D.phaseADepartureNorm L ω :=
  indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) _

set_option maxHeartbeats 1000000 in
theorem phaseADepartureNorm_eq (ω : LaunchOutcomes Y) (h : ω ∈ D.livePhaseADeparture L) :
    D.phaseADepartureNorm L ω = ∑ c ∈ (st).core.toFinset, |(T).observedCoordinate tr gain hG c (σ ω) ω| :=
  indicator_of_mem h _

set_option maxHeartbeats 1000000 in
/-- Sum the actual late-stage exit charges over the geometrically
shrinking schedule. The successful last stage lands below the fixed
cutoff and contributes a constant. -/
theorem exists_phaseADepartureNorm_uniform :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ ω, ENNReal.ofReal (D.phaseADepartureNorm L ω) ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ V := by
  classical
  obtain ⟨J,hJ,hCharge⟩ := B.exists_launch_stageExit_lateAbort_charge D.start
  let c := 2*(D.core.length:ℝ)*(Fintype.card B.support:ℝ)
  let C := ENNReal.ofReal c
  let A₀ := (D.core.toFinset.card:ℝ≥0∞)*(2+2*ENNReal.ofReal ((3*(Fintype.card A:ℝ))^2)*J+C)
  have hA₀ : A₀ ≠ ⊤ := by
    dsimp only [A₀,C]
    finiteness
  let W := (D.core.toFinset.card:ℝ)*D.cutoff
  let V := ENNReal.ofReal W+ENNReal.ofReal ((32/31:ℝ)*A₀.toReal/D.cutoff^5)
  refine ⟨V,by dsimp only [V]; finiteness,?_⟩
  letI : IsProbabilityMeasure (B.launchPrefixLaw D.start (D.configs 0) D.affinity 0 i) :=
    B.launchPrefixLaw_probability D.start (D.configs 0) D.affinity 0 i
  let reference : LaunchOutcomes Y := Classical.choice
    (nonempty_of_isProbabilityMeasure (B.launchPrefixLaw D.start (D.configs 0) D.affinity 0 i))
  filter_upwards [D.scale_data,D.active_data,D.config_epoch_margins] with L hs ha hb
  let cfg := D.configs L
  let plan := B.fixedPrefixLaunch D.start cfg D.affinity L
  let departure := plan.phaseAExit tr gain hG
  let μ := B.launchPrefixLaw D.start cfg D.affinity L i
  have hCore : (cfg).core = D.core := (D.config_data L).1
  have hr : 0<(cfg).core.length := by rw [hCore]; exact D.core_pos
  have hNu : (cfg).core.Nodup := (D.config_geometry L).2.1
  let E := D.livePhaseADeparture L
  let X := D.phaseADepartureNorm L
  let N := E ∩ {ω | X ω ≤ W}
  let F (k : ℕ) := (E ∩ {ω | departure ω = (plan).stageExit tr gain hG k ω}) ∩ B.launchStageBad D.start (cfg) D.affinity L k
  letI : IsProbabilityMeasure μ := B.launchPrefixLaw_probability D.start (cfg) D.affinity L i
  have hNm : MeasurableSet N := (D.measurableSet_livePhaseADeparture L).inter
    (measurableSet_le (D.measurable_phaseADepartureNorm L) measurable_const)
  have hFm (k : ℕ) : MeasurableSet (F k) := by
    have hσ := (plan).measurable_phaseAExit tr gain hG
    have hf := (plan).measurable_stageExit tr gain hG k
    have hEq : MeasurableSet {ω | departure ω = (plan).stageExit tr gain hG k ω} := by
      simpa only [← Set.ofPred_and,le_antisymm_iff] using
        (measurableSet_le hσ hf).inter (measurableSet_le hf hσ)
    exact ((D.measurableSet_livePhaseADeparture L).inter hEq).inter
        (B.measurableSet_launchStageBad D.start (cfg) D.affinity L k)
  have hCover : E ⊆ N ∪ (∅ : Set (LaunchOutcomes Y)) ∪ ⋃ j : Fin (cfg).stages,F j.val := by
    intro ω hω
    rcases (plan).phaseA_exit_cutoff_or_monitor_bad tr gain hG ω (D.scale L) (D.lower L) D.cutoff
      hr hNu hω.1 (D.config_entry L) hb.1 hb.2 hs.2.2.1.le hω.2 with h | h
    · refine Or.inl (Or.inl ⟨hω,?_⟩)
      change D.phaseADepartureNorm L ω ≤ W
      rw [D.phaseADepartureNorm_eq L ω hω]
      calc
        _ ≤ ∑ _c ∈ (cfg).core.toFinset,D.cutoff :=
          Finset.sum_le_sum (fun c hc => h c (List.mem_toFinset.mp hc))
        _ = W := by simp [W,hCore,nsmul_eq_mul]
    · obtain ⟨k,hk,hReach,he,j,hj,hLive,hBad⟩ := h
      have hBad' : ω ∈ B.launchStageBad D.start (cfg) D.affinity L k := by
        unfold FixedPrefixPlan.epochMonitorGood at hBad
        push Not at hBad
        obtain ⟨s,hS,c,hc,hs⟩ := hBad
        exact ⟨j,hj,hLive,c,hc,s,hS,hs⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨k,hk⟩,⟨⟨hω,he.symm⟩,hBad'⟩⟩)
  have hNormal : (∫⁻ ω in N, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal W := by
    calc
      _ ≤ ∫⁻ _ω in N, ENNReal.ofReal W ∂μ := setLIntegral_mono' hNm (fun ω hω => ENNReal.ofReal_le_ofReal hω.2)
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact (mul_le_mul_of_nonneg_left prob_le_one bot_le).trans_eq (mul_one _)
  have hAbort (k : ℕ) (hk : k<(cfg).stages) :
      (∫⁻ ω in F k, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal (A₀.toReal/(D.scale L k)^5) := by
    let u := D.scale L k
    let E' := (plan).epochReached tr gain hG k 0
    have hu : 1<u := D.cutoff_gt_one.trans_le (hs.2.1 k hk).1
    have hFE : F k ⊆ E' := by
      intro ω hω
      obtain ⟨j,_,hLive,_,_,_,_,_⟩ := hω.2
      exact ((plan).epochFirstEntry_le_entry_of_reached tr gain hG ω k j hr hLive).trans_lt hLive
    have hR := ((D.config_data L).2.2.2.2 k).2.1
    have hT := ((D.config_data L).2.2.2.2 k).1
    have hN := ((D.config_data L).2.2.2.2 k).2.2.1
    have hRadius : (cfg).radius k = phaseAMargin D.margin u/(16*((cfg).core.length:ℝ)) := by
      rw [hR,hT,hCore]
      rfl
    have hCoef : 144*D.mK*(16*((cfg).core.length:ℝ))^2≤D.margin^2 := by rw [hCore]; exact D.radius_coefficient
    have hRare : μ (F k) ≤ C*ENNReal.ofReal ((u^12)⁻¹)*μ E' := by
      have hSub : F k ⊆ B.launchStageBad D.start cfg D.affinity L k := fun _ h => h.2
      refine (measure_mono hSub).trans ?_
      have hLocal := B.launchStageBad_conditional_le D.start (cfg) D.affinity L k u D.margin D.mK
        reference hr hu D.mK_pos hCoef (D.config_core_support L) hN hRadius (ha.2 k hk)
      rw [hCore] at hLocal
      change μ (B.launchStageBad D.start (cfg) D.affinity L k) ≤ ENNReal.ofReal (c*u^(-12:ℤ))*μ E' at hLocal
      rw [ENNReal.ofReal_mul (by dsimp only [c]; positivity),zpow_neg] at hLocal
      exact hLocal
    have hEntry : ∀ ω ∈ (plan).epochReached tr gain hG 0 0, ∀ c ∈ (cfg).core,
         D.lower L 0 ≤ (plan).observedCoordinate tr gain hG c ((plan).epochEntry tr gain hG 0 0 ω) ω ∧
         (plan).observedCoordinate tr gain hG c ((plan).epochEntry tr gain hG 0 0 ω) ω ≤ D.scale L 0 := by
      intro ω hω
      rw [(D.config_entry L).1,(D.config_entry L).2]
      exact (plan).actual_firstStage_entry tr gain hG ω hr hω
    have hCharge' := hCharge (cfg) D.affinity L (D.lower L) (D.scale L) k hr hNu (D.config_core_support L) hk
      hu.le hN hEntry hb.1 hb.2 (F k) (hFm k) hFE C hRare
    calc
      _ = ∫⁻ ω in F k, ∑ c ∈ (cfg).core.toFinset,
          ‖(plan).observedCoordinate tr gain hG c ((plan).stageExit tr gain hG k ω) ω‖ₑ ∂μ := by
        apply setLIntegral_congr_fun (hFm k)
        intro ω hω
        change ENNReal.ofReal (D.phaseADepartureNorm L ω) = _
        have he : (plan).phaseAExit tr gain hG ω = (plan).stageExit tr gain hG k ω := hω.1.2
        rw [D.phaseADepartureNorm_eq L ω hω.1.1,he,ENNReal.ofReal_sum_of_nonneg]
        · simp only [Real.eNorm_eq_ofReal_abs]
          rfl
        · exact fun _ _ => abs_nonneg _
      _ ≤ _ := hCharge'
      _ ≤ ENNReal.ofReal (A₀.toReal/(D.scale L k)^5) := by
        rw [hCore]
        change A₀*ENNReal.ofReal ((u^5)⁻¹)*μ E' ≤ ENNReal.ofReal (A₀.toReal/u^5)
        rw [div_eq_mul_inv,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hA₀]
        exact (mul_le_mul_of_nonneg_left prob_le_one bot_le).trans_eq (mul_one _)
  have hShrink (k : ℕ) (hk : k+1<(cfg).stages) : D.scale L (k+1) ≤ D.scale L k/2 := by
    have h := (hs.2.1 k ((Nat.lt_succ_self k).trans hk)).2.2.1
    have hPos := (hs.2.1 k ((Nat.lt_succ_self k).trans hk)).1
    have hCut := D.cutoff_gt_one
    change 2*phaseAMargin D.margin (D.scale L k) ≤ D.scale L k/2
    change phaseAMargin D.margin (D.scale L k) ≤ D.scale L k/16 at h
    change D.cutoff ≤ D.scale L k at hPos
    linarith only [h,hPos,hCut]
  have hAgg := phaseA_entry_magnitude_lintegral_le_of_cover μ F (fun ω => ENNReal.ofReal (X ω))
    (D.scale L) (cfg).stages (by linarith only [D.cutoff_gt_one]) ENNReal.toReal_nonneg
    (fun k hk => (hs.2.1 k hk).1) hShrink hCover (ENNReal.ofReal W) 0 hNormal (by simp) hAbort
  have hEq : (fun ω => ENNReal.ofReal (X ω)) =
      E.indicator (fun ω => ENNReal.ofReal (X ω)) := by
    funext ω
    by_cases h : ω∈E
    · simp [h]
    · simp [X,phaseADepartureNorm,E,h]
  calc
    _ = ∫⁻ ω in E, ENNReal.ofReal (X ω) ∂μ := by
      rw [← lintegral_indicator (D.measurableSet_livePhaseADeparture L)]
      exact congrArg (fun f => ∫⁻ ω, f ω ∂μ) hEq
    _ ≤ V := by simpa only [V,add_zero] using hAgg

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule
