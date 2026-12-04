module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBillStage
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlModes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectationProcess

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "sd" => FiniteController.stopped (p) (tr)

/-- The actual elapsed core cleanup, including a partially completed
sweep truncated by the global cap. -/
def launchCleanupDuration (ω : LaunchOutcomes Y) : ℕ :=
  B.launchCleanupExit start st q L ω-B.launchCleanupEntry start st q L ω

theorem measurable_launchCleanupDuration : Measurable (B.launchCleanupDuration start st q L) :=
  (T).measurable_cleanupDuration tr B.deploymentGain B.deploymentGain_measurable

private theorem launch_bill_probe_le (W : ℝ) (hW : 0 ≤ W) (hwW : ∀ a b, M.price 1 a b ≤ W)
    (ω : LaunchOutcomes Y) (N : ℕ) :
    let s (n : ℕ) := (B.launchReplay start st q L n ω).1
    (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 0 (s n) (s (n+1))
      (M.price 1 (B.launchAction start st q L n ω) (B.launchAction start st q L (n+1) ω))) ≤
      (B.support.card:ℝ)*W := by
  have h := (T).bill_probe_sum_le tr B.deploymentGain B.deploymentGain_measurable seed ω N
    (M.price 1) (M.price_nonneg zero_le_one)
  refine h.trans ?_
  change directedSwitchCost (M.price 1) start.val (B.launchProbeActions q L) ≤ _
  by_cases hK : fixedPrefixProbeBudget q L = 0
  · have he : B.launchProbeActions q L = [] := by
      apply List.length_eq_zero_iff.mp
      rw [B.launchProbeActions_length q L,hK,Nat.mul_zero]
    rw [he,directedSwitchCost]
    positivity
  · simp only [launchProbeActions]
    rw [routeSamples_switchCost _ _ _ _ (M.price_diagonal 1) _ (fun _ _ => Nat.pos_of_ne_zero hK)]
    simpa only [List.map_id,Finset.length_toList] using
      directedSwitchCost_le_const (M.price 1) start.val B.support.toList hwW

private theorem launch_bill_core_le (W : ℝ) (hW : 0 ≤ W) (ω : LaunchOutcomes Y) :
    let s (n : ℕ) := (B.launchReplay start st q L n ω).1
    (∑ n ∈ Finset.range ((sd).time ω-1), FixedPrefixPlan.billWithin 2 (s n) (s (n+1)) W) ≤
      W*(B.launchCleanupDuration start st q L ω:ℝ) := by
  let s (n : ℕ) := (B.launchReplay start st q L n ω).1
  let S := (Finset.range ((sd).time ω-1)).filter
    (fun n => FixedPrefixPlan.billPhase (s n) = 2 ∧ FixedPrefixPlan.billPhase (s (n+1)) = 2)
  let e := B.launchCleanupEntry start st q L ω
  let f := B.launchCleanupExit start st q L ω
  have hSub : S ⊆ Finset.Ico e f := by
    intro n hn
    obtain ⟨hN,hP,_⟩ := Finset.mem_filter.mp hn
    have hLive : n < (sd).time ω := (Finset.mem_range.mp hN).trans_le (Nat.sub_le _ _)
    obtain ⟨k,hk⟩ : ∃ k, s n = .coreCleanup k := by
      cases hs : s n <;> simp_all [FixedPrefixPlan.billPhase]
    exact Finset.mem_Ico.mpr (B.launchCore_inside_actual_interval start st q L ω hLive k hk)
  have hCard : (S.card:ℝ) ≤ (f-e:ℕ) := by exact_mod_cast
    (show S.card ≤ f-e by simpa only [Nat.card_Ico] using Finset.card_le_card hSub)
  change (∑ n ∈ Finset.range ((sd).time ω-1), FixedPrefixPlan.billWithin 2 (s n) (s (n+1)) W) ≤
    W*(f-e:ℕ)
  rw [show (∑ n ∈ Finset.range ((sd).time ω-1), FixedPrefixPlan.billWithin 2 (s n) (s (n+1)) W) =
    ∑ _n ∈ S, W by simp only [S,Finset.sum_filter,FixedPrefixPlan.billWithin]]
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hCard hW

/-- Pathwise switching bound for the paper's actual, capped prefix.
The rotating stage expense is the exact directed-tour bound. Probes,
phase boundaries, and the non-core cleanup add a fixed charge.
The remaining cost is proportional to the actual core cleanup duration. -/
theorem launchPrefix_switching_bound (a₀ : A) (hEmpty : st.core = [] → st.stages = 0)
    (W : ℝ) (hW : 0 ≤ W) (hwW : ∀ a b, M.price 1 a b ≤ W) (ω : LaunchOutcomes Y) :
    B.launchPrefixSwitching start st q L a₀ ω ≤
      (T).billStageBudget (M.price 1)+((B.support.card:ℝ)+st.noncore.length+5)*W+
      W*(B.launchCleanupDuration start st q L ω:ℝ) := by
  have hw := M.price_nonneg zero_le_one
  have h₀ := (T).bill_stopped_le_sum tr B.deploymentGain B.deploymentGain_measurable seed
    ω (sd).time a₀ (M.price 1) W hW hw hwW (M.price_diagonal 1)
  have hProbe := B.launch_bill_probe_le start st q L W hW hwW ω ((sd).time ω-1)
  have hStage := (T).bill_stage_sum_le tr B.deploymentGain B.deploymentGain_measurable seed
    ω ((sd).time ω-1) (fun hc => hEmpty (List.length_eq_zero_iff.mp hc))
    (M.price 1) hw (M.price_diagonal 1)
  have hCore := B.launch_bill_core_le start st q L W hW ω
  dsimp only at h₀ hStage hProbe hCore
  let N := (sd).time ω-1
  let s (n : ℕ) := (B.launchReplay start st q L n ω).1
  let c (n : ℕ) := M.price 1 (B.launchAction start st q L n ω) (B.launchAction start st q L (n+1) ω)
  change B.launchPrefixSwitching start st q L a₀ ω ≤
    (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 0 (s n) (s (n+1)) (c n)) +
    (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 1 (s n) (s (n+1)) (c n)) +
    (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 2 (s n) (s (n+1)) W) +
    (5+(st.noncore.length:ℝ))*W at h₀
  change (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 0 (s n) (s (n+1)) (c n)) ≤ _ at hProbe
  change (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 1 (s n) (s (n+1)) (c n)) ≤ _ at hStage
  change (∑ n ∈ Finset.range N, FixedPrefixPlan.billWithin 2 (s n) (s (n+1)) W) ≤ _ at hCore
  nlinarith only [h₀,hProbe,hStage,hCore]

/-- The same switching bill averaged under the designated hypothesis.
The only random term is the actual stopped cleanup duration. -/
theorem launchPrefix_expected_switching_bound (a₀ : A) (hEmpty : st.core = [] → st.stages = 0)
    (W : ℝ) (hW : 0 ≤ W) (hwW : ∀ a b, M.price 1 a b ≤ W) :
    let μ := B.launchPrefixLaw start st q L i
    (∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂μ) ≤
      (T).billStageBudget (M.price 1)+((B.support.card:ℝ)+st.noncore.length+5)*W+
      W*(∫ ω, (B.launchCleanupDuration start st q L ω:ℝ) ∂μ) := by
  let μ := B.launchPrefixLaw start st q L i
  let Q := (T).billStageBudget (M.price 1)+((B.support.card:ℝ)+st.noncore.length+5)*W
  have hCap (ω : LaunchOutcomes Y) : (sd).time ω ≤ B.launchCap L :=
    (T).controller_stops_by_cap B.deploymentGain B.deploymentGain_measurable tr ω
  have hf : (∫⁻ ω, ((sd).time ω : ℝ≥0∞) ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (B.launchCap L)) ?_
    calc
      _ ≤ ∫⁻ (_ : LaunchOutcomes Y), (B.launchCap L:ℝ≥0∞) ∂μ :=
        lintegral_mono (fun ω => by exact_mod_cast hCap ω)
      _ = _ := by simp only [lintegral_const,measure_univ,mul_one]
  have hSwitch : Integrable (B.launchPrefixSwitching start st q L a₀) μ :=
    CausalTrace.integrable_stoppedSwitchCost tr ((p).policy seed) a₀ (M.price 1) (sd).measurable_time hf
  have hD : Integrable (fun ω => (B.launchCleanupDuration start st q L ω:ℝ)) μ := by
    apply (integrable_const ((B.launchCap L):ℝ)).mono'
      ((measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp
        (B.measurable_launchCleanupDuration start st q L)).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖(B.launchCleanupDuration start st q L ω:ℝ)‖ ≤ (B.launchCap L:ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast ((Nat.sub_le _ _).trans
      ((B.launchCleanupExit_le_stop start st q L ω).trans (hCap ω)))
  have hQ : Integrable (fun _ : LaunchOutcomes Y => Q) μ := integrable_const _
  have hWR := hD.const_mul W
  have hI := integral_mono hSwitch (hQ.add hWR) (B.launchPrefix_switching_bound start st q L a₀ hEmpty W hW hwW)
  simpa only [Pi.add_apply,integral_add hQ hWR,integral_const,probReal_univ,one_smul,integral_const_mul] using hI

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.bill_edge_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.bill_stopped_le_sum,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.bill_probe_sum_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan.bill_stage_sum_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_switching_bound,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchPrefix_expected_switching_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
