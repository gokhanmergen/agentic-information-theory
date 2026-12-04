module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBillModes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreCounts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochSwitchCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochClock

@[expose] public section

open MeasureTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace H]
    [Fintype A] [Countable A] [Countable H] [DecidableEq A]

private theorem listedSchedule_internal_cost_le (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (a₀ : A) (xs : List A) :
    (∑ n ∈ Finset.range (xs.length-1),
      w (listedSchedule a₀ xs n) (listedSchedule a₀ xs (n+1))) ≤ directedSwitchCost w a₀ xs := by
  let a := listedSchedule a₀ xs
  have ht : List.ofFn (fun j : Fin xs.length => a j) = xs := by
    have hfun : (fun j : Fin xs.length => a j) = (fun j => xs[j.val]) := by
      funext j
      simp [a,listedSchedule,List.getElem?_eq_getElem j.isLt]
    rw [hfun,List.ofFn_getElem]
  have he := directedSwitchCost_ofFn w a a₀ xs.length
  rw [ht] at he
  change (∑ n ∈ Finset.range (xs.length-1), w (a n) (a (n+1))) ≤ _
  rw [he]
  cases hl : xs.length with
  | zero => simp [hl]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one,Nat.add_one_ne_zero,ite_false,ite_true]
    linarith only [hw a₀ (a 0)]

private theorem exists_probe_of_billPhase_zero (m : FixedPrefixMode A)
    (h : billPhase m = 0) : ∃ k, m = .probe k := by
  cases m <;> simp_all [billPhase]

/-- Even a capped or interrupted probe can charge at most the full
deterministic probe route's switching cost. Each observation carries
its actual index in that route. -/
theorem bill_probe_sum_le (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed] (ω : Ω) (N : ℕ)
    (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) :
    let p := (T.controller gain hGain).policy seed
    let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
    (∑ n ∈ Finset.range N, billWithin 0 (s n) (s (n+1))
      (w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω))) ≤
      directedSwitchCost w T.initialAction T.probeActions := by
  classical
  dsimp only
  let p := (T.controller gain hGain).policy seed
  let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
  let S := (Finset.range N).filter (fun n => billPhase (s n) = 0 ∧ billPhase (s (n+1)) = 0)
  let a := listedSchedule T.initialAction T.probeActions
  let c (n : ℕ) := w (a n) (a (n+1))
  have hProbe (n : ℕ) (h : billPhase (s n) = 0) :
      tr.sampleAction p n ω = a n ∧ n < T.probeActions.length := by
    obtain ⟨k,hk⟩ := exists_probe_of_billPhase_zero (s n) h
    have hx := T.controller_probe_index gain hGain n (tr.atTime n ω) k hk
    refine ⟨?_,hx.2⟩
    change T.phaseAction (s n) = _
    rw [hk,hx.1]
    rfl
  have hSub : S ⊆ Finset.range (T.probeActions.length-1) := by
    intro n hn
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hn
    have hl := (hProbe (n+1) h.2).2
    exact Finset.mem_range.mpr (by omega)
  change (∑ n ∈ Finset.range N, billWithin 0 (s n) (s (n+1))
    (w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω))) ≤ _
  calc
    _ = ∑ n ∈ S, c n := by
      simp only [S,Finset.sum_filter,billWithin]
      apply Finset.sum_congr rfl
      intro n _
      split
      · rename_i h
        rw [(hProbe n h.1).1,(hProbe (n+1) h.2).1]
      · rfl
    _ ≤ ∑ n ∈ Finset.range (T.probeActions.length-1), c n :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun n _ _ => hw (a n) (a (n+1)))
    _ ≤ _ := listedSchedule_internal_cost_le w hw T.initialAction T.probeActions

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
