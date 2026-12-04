module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBillProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBillTrace
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageCost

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
    (seed : Measure R) [IsProbabilityMeasure seed]

/-- The rotating-tour charge for Phase A, with zero charge for an
empty core. -/
def billStageBudget (w : A → A → ℝ) : ℝ :=
  if hr : 0 < T.core.length then
    let a : Fin T.core.length → A := fun j => T.core[j.val]
    ((((T.core.length-1:ℕ):ℝ)/T.core.length)*T.stages+1) *
      ∑ n ∈ Finset.range T.core.length, w (cyclicTourAction hr a n) (cyclicTourAction hr a (n+1))
  else 0

theorem billStageBudget_nonneg (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) :
    0 ≤ T.billStageBudget w := by
  unfold billStageBudget
  split
  · dsimp only
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => hw _ _)
  · rfl

private theorem exists_stage_of_billPhase_one (m : FixedPrefixMode A)
    (hm : billPhase m = 1) : ∃ k j n, m = .stage k j n := by
  cases m <;> simp_all [billPhase]

/-- All edges charged to Phase A form a contiguous stopped interval
and obey the exact rotating-tour bound, including a partial stage at
the cap or an abort. -/
theorem bill_stage_sum_le (ω : Ω) (N : ℕ)
    (hEmpty : T.core.length = 0 → T.stages = 0)
    (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) (hw₀ : ∀ a, w a a = 0) :
    let p := (T.controller gain hGain).policy seed
    let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
    (∑ n ∈ Finset.range N,
      billWithin 1 (s n) (s (n+1)) (w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω))) ≤
      T.billStageBudget w := by
  classical
  let p := (T.controller gain hGain).policy seed
  let s (n : ℕ) := (T.observedState tr gain hGain n ω).1
  let c (n : ℕ) := w (tr.sampleAction p n ω) (tr.sampleAction p (n+1) ω)
  let P := (Finset.range (N+1)).filter (fun n => billPhase (s n) = 1)
  change (∑ n ∈ Finset.range N, billWithin 1 (s n) (s (n+1)) (c n)) ≤ _
  by_cases he : P.Nonempty
  · let e := P.min' he
    let f := P.max' he
    have heP : e ∈ P := Finset.min'_mem _ _
    have hfP : f ∈ P := Finset.max'_mem _ _
    have hef : e ≤ f := Finset.le_max' _ _ heP
    have hMon := T.bill_phase_observed_monotone tr gain hGain ω
    have heS := (Finset.mem_filter.mp heP).2
    have hfS := (Finset.mem_filter.mp hfP).2
    have hfN : f ≤ N := by
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hfP).1
      omega
    have hInside (n : ℕ) (hen : e ≤ n) (hnf : n ≤ f) : billPhase (s n) = 1 :=
      le_antisymm ((hMon hnf).trans_eq hfS) (heS.symm.trans_le (hMon hen))
    have hFirst : s e = .stage 0 0 0 := by
      apply T.bill_first_stage_mode tr gain hGain ω e heS
      intro n hn hns
      have hnP : n ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hns⟩
      exact (not_le_of_gt hn) (Finset.min'_le _ _ hnP)
    have hCore : 0 < T.core.length := by
      by_contra! h
      have hz : T.core.length = 0 := Nat.le_zero.mp h
      have hNo := T.controller_noCoreMode gain hGain (List.length_eq_zero_iff.mp hz)
        (hEmpty hz) e (tr.atTime e ω)
      change noCoreMode (s e) at hNo
      simp [hFirst,noCoreMode] at hNo
    have hSet : (Finset.range N).filter (fun n => billPhase (s n) = 1 ∧ billPhase (s (n+1)) = 1) =
        Finset.Ico e f := by
      ext n
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      constructor
      · rintro ⟨hn,h0,h1⟩
        have hn₀ : n ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h0⟩
        have hn₁ : n+1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1⟩
        exact ⟨Finset.min'_le _ _ hn₀,Finset.le_max' _ _ hn₁⟩
      · rintro ⟨hen,hnf⟩
        exact ⟨by omega,hInside n hen (by omega),hInside (n+1) (by omega) (by omega)⟩
    have hExact := T.stage_transition_cost_bound tr gain hGain seed ω e (f-e) hCore hFirst
      (fun n hn => exists_stage_of_billPhase_one _ (hInside (e+n) (by omega) (by omega))) w hw₀ hw
    simp only [billStageBudget,dif_pos hCore]
    rw [show (∑ n ∈ Finset.range N, billWithin 1 (s n) (s (n+1)) (c n)) =
        ∑ n ∈ Finset.Ico e f, c n by rw [← hSet,Finset.sum_filter]; rfl,
      Finset.sum_Ico_eq_sum_range]
    dsimp only [c] at hExact ⊢
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hExact
  · have hz : ∀ n < N, billWithin 1 (s n) (s (n+1)) (c n) = 0 := by
      intro n hn
      unfold billWithin
      apply if_neg
      intro h
      exact he ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h.1⟩⟩
    rw [Finset.sum_eq_zero (fun n hn => hz n (Finset.mem_range.mp hn))]
    exact T.billStageBudget_nonneg w hw

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
