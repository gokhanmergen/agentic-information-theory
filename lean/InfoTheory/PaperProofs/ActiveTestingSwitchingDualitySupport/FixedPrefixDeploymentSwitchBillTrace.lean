module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBillModes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTarget
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochTime

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Countable A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

theorem bill_phase_observed_monotone (ω : Ω) :
    Monotone (fun n => billPhase (T.observedState tr gain hGain n ω).1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [T.observedState_succ tr gain hGain n ω]
  exact (T.bill_advanceMode _ _ _).1

/-- Beginning at the first observed sample in Phase A, its three
stage counters are zero, including when the probe list is empty. -/
theorem bill_first_stage_mode (ω : Ω) (e : ℕ)
    (he : billPhase (T.observedState tr gain hGain e ω).1 = 1)
    (hf : ∀ n < e, billPhase (T.observedState tr gain hGain n ω).1 ≠ 1) :
    (T.observedState tr gain hGain e ω).1 = .stage 0 0 0 := by
  cases e with
  | zero => exact T.initialMode_stage_eq he
  | succ n =>
    have pre := T.bill_phase_observed_monotone tr gain hGain ω (Nat.le_succ n)
    have hneq := hf n (Nat.lt_succ_self n)
    have hOld := lt_of_le_of_ne (pre.trans_eq he) hneq
    rw [T.observedState_succ tr gain hGain n ω] at he ⊢
    exact (T.bill_advanceMode _ _ _).2.2 hOld he

variable (seed : Measure R) [IsProbabilityMeasure seed]

/-- Exact chronological decomposition of the switching bill up to any
stopping length. Phase boundaries and starts cost at most five edges;
changes inside the non-core phase cost at most one edge per visit. -/
theorem bill_stopped_le_sum (ω : Ω) (τ : Ω → ℕ) (a₀ : A)
    (w : A → A → ℝ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ a b, 0 ≤ w a b)
    (hwW : ∀ a b, w a b ≤ W) (hw₀ : ∀ a, w a a = 0) :
    let p := (T.controller gain hGain).policy seed
    let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
    let c (n : ℕ) := w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω)
    tr.stoppedSwitchCost p a₀ w τ ω ≤
      (∑ n ∈ Finset.range (τ ω-1), billWithin 0 (s n) (s (n+1)) (c n)) +
      (∑ n ∈ Finset.range (τ ω-1), billWithin 1 (s n) (s (n+1)) (c n)) +
      (∑ n ∈ Finset.range (τ ω-1), billWithin 2 (s n) (s (n+1)) W) +
      (5+(T.noncore.length:ℝ))*W := by
  let p := (T.controller gain hGain).policy seed
  let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
  let c (n : ℕ) := w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω)
  have hStep (n : ℕ) :
      c n ≤ billWithin 0 (s n) (s (n+1)) (c n) +
        billWithin 1 (s n) (s (n+1)) (c n) +
        billWithin 2 (s n) (s (n+1)) W +
        W*((billPhase (s (n+1)):ℝ)-(billPhase (s n):ℝ)) +
        W*((T.billNoncore (s n):ℝ)-(T.billNoncore (s (n+1)):ℝ)) := by
    have he (j : ℕ) : tr.sampleAction p j ω = T.phaseAction (s j) := rfl
    dsimp only [c]
    rw [he n,he (n+1)]
    unfold s
    rw [T.observedState_succ tr gain hGain n ω]
    exact T.bill_edge_le w W hW hw hwW hw₀ _ _ _
  have hSum (N : ℕ) :
      (∑ n ∈ Finset.range N, c n) ≤
      (∑ n ∈ Finset.range N, billWithin 0 (s n) (s (n+1)) (c n)) +
      (∑ n ∈ Finset.range N, billWithin 1 (s n) (s (n+1)) (c n)) +
      (∑ n ∈ Finset.range N, billWithin 2 (s n) (s (n+1)) W) +
      (4+(T.noncore.length:ℝ))*W := by
    have h := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => hStep n)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub'] at h
    rw [Finset.sum_range_sub (fun n => (billPhase (s n):ℝ)) N] at h
    have hp : (billPhase (s N):ℝ) ≤ 4 := by exact_mod_cast billPhase_le_four (s N)
    have hf : (T.billNoncore (s 0):ℝ) ≤ T.noncore.length := by exact_mod_cast T.billNoncore_initialMode
    have hp₀ : 0 ≤ (billPhase (s 0):ℝ) := Nat.cast_nonneg _
    have hfN : 0 ≤ (T.billNoncore (s N):ℝ) := Nat.cast_nonneg _
    have hp' := mul_le_mul_of_nonneg_left (show (billPhase (s N):ℝ)-(billPhase (s 0):ℝ) ≤ 4
      by linarith) hW
    have hf' := mul_le_mul_of_nonneg_left
      (show (T.billNoncore (s 0):ℝ)-(T.billNoncore (s N):ℝ) ≤ T.noncore.length by linarith) hW
    nlinarith only [h,hp',hf']
  dsimp only
  change tr.stoppedSwitchCost p a₀ w τ ω ≤
    (∑ n ∈ Finset.range (τ ω-1), billWithin 0 (s n) (s (n+1)) (c n)) +
    (∑ n ∈ Finset.range (τ ω-1), billWithin 1 (s n) (s (n+1)) (c n)) +
    (∑ n ∈ Finset.range (τ ω-1), billWithin 2 (s n) (s (n+1)) W) +
    (5+(T.noncore.length:ℝ))*W
  unfold CausalTrace.stoppedSwitchCost stoppedSum
  cases hτ : τ ω with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_add,Nat.zero_sub]
    positivity
  | succ N =>
    simp only [Nat.succ_sub_one]
    rw [Finset.sum_range_succ']
    simp only [ite_true,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    change (∑ n ∈ Finset.range N, c n)+w a₀ (tr.sampleAction p 0 ω) ≤ _
    nlinarith only [hwW a₀ (tr.sampleAction p 0 ω),hSum N]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
