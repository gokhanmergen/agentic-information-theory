module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageInitial

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

private theorem nextNoncore_ne_cleanupZero (pending : List A) (score : FixedPrefixScore H) :
    T.nextNoncore pending score ≠ .coreCleanup 0 := by
  classical
  induction pending with
  | nil => simp [nextNoncore]
  | cons a as ih => by_cases h : T.coordinate score a ≤ 0 <;> simp [nextNoncore,h,ih]

private theorem afterProbe_ne_cleanupZero (score : FixedPrefixScore H) (hStage : 0 < T.stages) :
    T.afterProbe score ≠ .coreCleanup 0 := by
  classical
  by_cases hp : T.probePasses score <;> by_cases he : T.probeEntry score <;>
    simp [afterProbe,hp,he,hStage.ne']

private theorem advance_cleanupZero_from_lateStage (old : FixedPrefixMode A)
    (entry : A → ℝ) (score : FixedPrefixScore H) (hStages : 2 ≤ T.stages)
    (hLarge : T.largeStage 0 = true) (hh : T.advanceMode old entry score = .coreCleanup 0) :
    ∃ k j s, 0 < k ∧ old = .stage k j s := by
  classical
  cases old with
  | probe n =>
    by_cases h : n+1<T.probeActions.length
    · simp [advanceMode,h] at hh
    · exact (T.afterProbe_ne_cleanupZero score (by omega)
        (by simpa [advanceMode,h] using hh)).elim
  | stage k j s =>
    by_cases hk : k=0
    · subst k
      by_cases hd : T.stageDeviation 0 j (s+1) entry score
      · rw [T.stageStep_deviates 0 j s entry score hd] at hh
        simp [stageAbort,hLarge] at hh
      have hNext : 0+1<T.stages := by omega
      by_cases hc : T.coordinate score (T.stageAction 0 j) ≤ T.target 0
      · rw [T.stageStep_crosses 0 j s entry score hd hc] at hh
        split at hh
        · simp at hh
        · simp [hNext] at hh
      by_cases hCap : T.localCap 0 ≤ s+1
      · rw [T.stageStep_cap 0 j s entry score hd (lt_of_not_ge hc) hCap] at hh
        simp [stageAbort,hLarge] at hh
      · rw [T.stageStep_continues 0 j s entry score hd (lt_of_not_ge hc) (lt_of_not_ge hCap)] at hh
        simp at hh
    · exact ⟨k,j,s,Nat.pos_of_ne_zero hk,rfl⟩
  | coreCleanup n =>
    have h := (T.advanceMode_coreCleanup_counter n 0 entry score hh).1
    omega
  | noncoreCleanup pending =>
    cases pending with
    | nil => simp [advanceMode] at hh
    | cons a as =>
      by_cases ha : T.coordinate score a ≤ 0
      · exact (T.nextNoncore_ne_cleanupZero as score
          (by simpa [advanceMode,ha] using hh)).elim
      · simp [advanceMode,ha] at hh
  | done a => simp [advanceMode] at hh

/-- If at least two stages are configured and the first stage is
designated as large, a live core cleanup must have just left a later
stage. This includes both a normal end and a late abort. -/
theorem cleanupEntry_after_lateStage (ω : Ω) (hr : 0 < T.core.length)
    (hStages : 2 ≤ T.stages) (hLarge : T.largeStage 0 = true)
    (hLive : T.cleanupEntry tr gain hGain ω < ((T.controller gain hGain).stopped tr).time ω) :
    ∃ k < T.stages, 0 < k ∧ (ω ∈ T.epochReached tr gain hGain k 0) ∧
      T.epochEntry tr gain hGain k 0 ω ≤ T.cleanupEntry tr gain hGain ω := by
  let f := T.cleanupEntry tr gain hGain ω
  have hMode : (T.observedState tr gain hGain f ω).1 = .coreCleanup 0 :=
    T.observedState_at_cleanupEntry tr gain hGain ω hLive
  have hf : 0 < f := by
    by_contra! h
    have hz : f=0 := by omega
    rw [hz] at hMode
    change T.initialMode = _ at hMode
    unfold initialMode at hMode
    split at hMode
    · exact T.afterProbe_ne_cleanupZero _ (by omega) hMode
    · simp at hMode
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  have hAt : (T.observedState tr gain hGain (n+1) ω).1 = .coreCleanup 0 := by rwa [hn] at hMode
  rw [T.observedState_succ tr gain hGain n ω] at hAt
  obtain ⟨k,j,s,hK,hm⟩ := T.advance_cleanupZero_from_lateStage _ _ _ hStages hLarge hAt
  have hv := T.phaseAValid_observedMode tr gain hGain hr ω n
  rw [hm] at hv
  have hnLive : n < ((T.controller gain hGain).stopped tr).time ω :=
    (show n<f by omega).trans hLive
  obtain ⟨hTime,_⟩ := T.observedStage_time_inside_epoch tr gain hGain ω n k j s hr hnLive hm
  have hinj : T.epochEntry tr gain hGain k j ω ≤ n := by omega
  have hReach : ω ∈ T.epochReached tr gain hGain k j := hinj.trans_lt hnLive
  refine ⟨k,hv.1,hK,?_⟩
  by_cases hj : j=0
  · subst j
    exact ⟨hReach,hinj.trans (by omega)⟩
  · have hJ : 0<j := Nat.pos_of_ne_zero hj
    have hEntry : T.epochEntry tr gain hGain k 0 ω ≤ T.epochEntry tr gain hGain k j ω := by
      have hCap (j : ℕ) (h : ω ∈ T.epochReached tr gain hGain k j) :
          T.epochEntry tr gain hGain k 0 ω ≤ T.epochEntry tr gain hGain k j ω := by
        induction j with
        | zero => rfl
        | succ j ih =>
          obtain ⟨k',j',hPrev,hLive',hExit,_,_⟩ :=
            T.previous_live_stage_exit tr gain hGain ω k (j+1) hr (Or.inr (Nat.succ_ne_zero j)) h
          rcases hPrev with ⟨rfl,hEq⟩ | hn
          · have hE : j=j' := by omega
            subst j'
            exact (ih hLive').trans (hExit ▸ (T.epochEntry_lt_exit tr gain hGain k j ω hLive').le)
          · omega
      exact hCap j hReach
    exact ⟨hEntry.trans_lt hReach,hEntry.trans (hinj.trans (by omega))⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
