import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.Shift
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.AsymptoticCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.GenericServiceDensity
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.OperationalCoding
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.EarlyDomination

open scoped ENNReal Topology

namespace InfoTheory.Solutions.TimingChannelGeneralQueue

open Filter
open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Solutions.TimingChannelGeneralQueueSupport

private def unitFifoAchievableRates : Set ℝ :=
  {R | 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    HasUnitFifoCode n (fifoCodingMessageCount R n) ε}

/-- Every rate strictly below the unit-service exponential formula is
achievable at the frozen packet rate one half. -/
private theorem unitFifoAchievableRates_of_lt {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : R < Real.log 2 / 2) : R ∈ unitFifoAchievableRates := by
  refine ⟨hR₀, ?_⟩
  intro ε hε
  obtain ⟨a, γ, δ, ha₀, ha₁, hγ₀, hδ₀, hδ₁, hγ₁⟩ := fifoCodingParameters_exists hR₀ hR
  have ha : 0 < a := by linarith
  have hb : 0 < 1 - a := sub_pos.mpr ha₁
  have hsum : a + (1 - a) = 1 := by ring
  let η (n : ℕ) := expVectorMeasure a n (fifoArrivalBad a δ n) +
    expVectorMeasure 1 n (fifoServiceBad δ n)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, fifoArrivalBad, fifoServiceBad, one_mul, add_zero] using
      (expVectorMeasure_sum_lower_tendsto ha hδ₀ hδ₁).add
        (expVectorMeasure_sum_upper_tendsto (a := 1) zero_lt_one hδ₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (fifoCodingSlack_eventually ha₀ ha₁ hγ₀ hε η hη)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn₀ : 0 < n := Nat.zero_lt_one.trans_le ((le_max_left 1 N).trans hn)
  exact unitFifoCode_of_slack hn₀ (fifoCodingMessageCount_pos R n) ha hb hsum hε hγ₁
    (hN n ((le_max_right 1 N).trans hn))

private theorem unitFifoAchievableRates_bddAbove : BddAbove unitFifoAchievableRates := by
  refine ⟨2, ?_⟩
  intro R hR
  obtain ⟨N, hN⟩ := hR.2 (1 / 4) (by norm_num)
  have hMessage : ∀ᶠ n : ℕ in atTop,
      (fifoCodingMessageCount R n : ℝ) ≤ 4 * Real.exp ((n : ℝ) * 4) := by
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have hn₀ : 0 < n := Nat.zero_lt_one.trans_le ((le_max_left 1 N).trans hn)
    obtain ⟨enc, dec, hdec, _, _, hd, he⟩ := hN n ((le_max_right 1 N).trans hn)
    have hb := fifoFiniteCode_message_bound fifoGapEarlyDomination hn₀
      (fifoCodingMessageCount_pos R n) enc dec hdec (gapEpochs_fifoGapRun_zero n) hd he
    simpa only [mul_comm (4 : ℝ) (n : ℝ)] using hb
  exact (fifoCodingRate_le_of_eventual_message_bound (c := 4) (by norm_num) hMessage).trans_eq
    (by norm_num)

private theorem noFeedbackCapacity_unitExponential_lower :
    Real.log 2 / 2 ≤ queueNoFeedbackCapacity unitExponentialService (1 / 2) := by
  change Real.log 2 / 2 ≤ sSup unitFifoAchievableRates
  by_contra! hCap
  have hPos : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨r, hrLow, hrHigh⟩ := exists_between (max_lt_iff.mpr ⟨hPos, hCap⟩)
  have hr₀ : 0 ≤ r := (le_max_left 0 (sSup unitFifoAchievableRates)).trans hrLow.le
  have hrAch := unitFifoAchievableRates_of_lt hr₀ hrHigh
  have hrSup := le_csSup unitFifoAchievableRates_bddAbove hrAch
  exact (not_lt_of_ge hrSup) ((le_max_right 0 (sSup unitFifoAchievableRates)).trans_lt hrLow)

/-- A positive deterministic service delay preserves the two capacities
per packet. The transformed exponential queue gives an admissible
nonmemoryless counterexample to the frozen strict-gain statement. -/
theorem disproof : ¬ InfoTheory.Problems.TimingChannelGeneralQueue.Statement := by
  rw [statement_iff_all_strict]
  intro h
  have hRate : (1 / 2 : ℝ) < 1 / unitExponentialService.mean := by norm_num [unitExponentialService]
  have hStrict := h unitExponentialService (1 / 2) (by norm_num) hRate
  have hUpper : queueFeedbackCapacity unitExponentialService (1 / 2) ≤ Real.log 2 / 2 := by
    simpa only [mul_comm (1 / 2 : ℝ), mul_one_div] using queueFeedbackCapacity_unitExponential_le
  exact (not_lt_of_ge (hUpper.trans noFeedbackCapacity_unitExponential_lower)) hStrict

end InfoTheory.Solutions.TimingChannelGeneralQueue
