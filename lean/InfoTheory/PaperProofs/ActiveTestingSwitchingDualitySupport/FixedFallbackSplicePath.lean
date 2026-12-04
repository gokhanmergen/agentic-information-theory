module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceController

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace CausalTrace

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

/-- The future observations of a restart, with the old history erased from
the seed before running a deterministic suffix controller. -/
def spliceTail (n : ℕ) :
    CausalTrace ((m : ℕ) → CausalHistory R Y m) PUnit.{u+1} Y :=
  (restartTrace n).mapRestartSeed (f := fun _ => PUnit.unit) measurable_const

theorem spliceTail_atTime_trajectory {Ω : Type*} [MeasurableSpace Ω]
    (tr : CausalTrace Ω R Y) (n k : ℕ) (ω : Ω) :
    (spliceTail n).atTime k (tr.trajectory ω) =
      CausalHistory.mapRestartSeed (fun _ => PUnit.unit) k
        ((CausalHistory.extendEquiv n k).symm (tr.atTime (n+k) ω)) := by
  change CausalHistory.mapRestartSeed _ _ ((restartTrace n).atTime k (tr.trajectory ω)) = _
  congr 1
  rw [← tr.restartTrace_atTime_trajectory n k ω, MeasurableEquiv.symm_apply_apply]

end CausalTrace

namespace FiniteController

variable {R Y A S U : Type u} {Ω : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace Ω]

variable (p : FiniteController R Y S A) (f : A → FiniteController PUnit.{u+1} Y U A)
  (a₀ : A) (target : ℕ) (tr : CausalTrace Ω R Y) (ω : Ω)

theorem announcement_at_stop :
    p.announcement (p.replay ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω)) =
      (p.stopped tr).report ω + 1 := by
  have h := (p.stopped_outcome_iff tr ω _ _).mp ⟨rfl,rfl⟩
  exact h.1

theorem announcement_before_stop (k : ℕ) (hk : k < (p.stopped tr).time ω) :
    p.announcement (p.replay k (tr.atTime k ω)) = 0 := by
  have h := (p.stopped_outcome_iff tr ω _ _).mp ⟨rfl,rfl⟩
  exact (Set.mem_iInter.mp h.2) ⟨k,hk⟩

theorem splicePredecessor_atTime (seed : Measure R) [IsProbabilityMeasure seed] (n : ℕ) :
    p.splicePredecessor a₀ n (tr.atTime n ω) =
      if n = 0 then a₀ else (p.policy seed).next (n-1) (tr.atTime (n-1) ω) := by
  cases n with
  | zero => simp [splicePredecessor]
  | succ n =>
    simp only [splicePredecessor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [tr.coherent]
    rfl

theorem splice_replay_before_stop {k : ℕ} (hk : k < (p.stopped tr).time ω) :
    (p.spliceFallback f a₀ target).replay k (tr.atTime k ω) =
      .inl (p.replay k (tr.atTime k ω)) := by
  apply p.splice_replay_wait f a₀ target
  · intro j hj
    rw [tr.truncateTo_atTime]
    exact p.announcement_before_stop tr ω j (hj.trans hk)
  · exact p.announcement_before_stop tr ω k hk

theorem splice_actions_before_stop (seed : Measure R) [IsProbabilityMeasure seed]
    {k : ℕ} (hk : k < (p.stopped tr).time ω) :
    ((p.spliceFallback f a₀ target).policy seed).next k (tr.atTime k ω) =
      (p.policy seed).next k (tr.atTime k ω) := by
  change (p.spliceFallback f a₀ target).action
    ((p.spliceFallback f a₀ target).replay k (tr.atTime k ω)) = _
  rw [p.splice_replay_before_stop f a₀ target tr ω hk]
  rfl

theorem splice_announcement_before_stop {k : ℕ} (hk : k < (p.stopped tr).time ω) :
    (p.spliceFallback f a₀ target).announcement
      ((p.spliceFallback f a₀ target).replay k (tr.atTime k ω)) = 0 := by
  rw [p.splice_replay_before_stop f a₀ target tr ω hk]
  simp [spliceFallback, spliceAnnouncement, p.announcement_before_stop tr ω k hk]

/-- A prefix accept stops the combined test at the same time. -/
theorem splice_stopped_accept (h : (p.stopped tr).report ω ≠ 1) :
    ((p.spliceFallback f a₀ target).stopped tr).time ω = (p.stopped tr).time ω ∧
      ((p.spliceFallback f a₀ target).stopped tr).report ω = target := by
  let n := (p.stopped tr).time ω
  let c := p.spliceFallback f a₀ target
  apply (c.stopped_outcome_iff tr ω n target).mpr
  refine ⟨?_,Set.mem_iInter.mpr fun k => p.splice_announcement_before_stop f a₀ target tr ω k.isLt⟩
  change c.announcement (c.replay n (tr.atTime n ω)) = target+1
  rw [p.splice_replay_prefix f a₀ target n (tr.atTime n ω) (fun k hk => by
    rw [tr.truncateTo_atTime]; exact p.announcement_before_stop tr ω k hk)]
  have hAnn := p.announcement_at_stop tr ω
  have h₂ : p.announcement (p.replay n (tr.atTime n ω)) ≠ 2 := by
    change p.announcement (p.replay n (tr.atTime n ω)) = _ at hAnn
    rw [hAnn]
    omega
  have h₀ : p.announcement (p.replay n (tr.atTime n ω)) ≠ 0 := by
    change p.announcement (p.replay n (tr.atTime n ω)) = _ at hAnn
    rw [hAnn]
    omega
  simp [c,spliceFallback,spliceEnter,h₂,spliceAnnouncement,h₀]

theorem splice_replay_after_restart (h : (p.stopped tr).report ω = 1) (k : ℕ) :
    let n := (p.stopped tr).time ω
    let a := p.splicePredecessor a₀ n (tr.atTime n ω)
    (p.spliceFallback f a₀ target).replay (n+k) (tr.atTime (n+k) ω) =
      .inr (a,(f a).replay k ((CausalTrace.spliceTail n).atTime k (tr.trajectory ω))) := by
  dsimp only
  let n := (p.stopped tr).time ω
  let y := tr.atTime (n+k) ω
  have hprefix : CausalHistory.truncate n k y = tr.atTime n ω := tr.prefix_atTime n k ω
  have hbefore (m : ℕ) (hm : m < n) :
      p.announcement (p.replay m (CausalHistory.truncateTo hm.le
        (CausalHistory.truncate n k y))) = 0 := by
    rw [hprefix,tr.truncateTo_atTime]
    exact p.announcement_before_stop tr ω m hm
  have h₂ : p.announcement (p.replay n (CausalHistory.truncate n k y)) = 2 := by
    rw [hprefix]
    have he := p.announcement_at_stop tr ω
    rw [h] at he
    exact he
  have he := p.splice_replay_restart f a₀ target n k y hbefore h₂
  dsimp only at he
  rw [hprefix] at he
  rw [CausalTrace.spliceTail_atTime_trajectory]
  exact he

theorem splice_actions_after_restart (h : (p.stopped tr).report ω = 1)
    (seed : Measure R) [IsProbabilityMeasure seed] (k : ℕ) :
    let n := (p.stopped tr).time ω
    let a := p.splicePredecessor a₀ n (tr.atTime n ω)
    ((p.spliceFallback f a₀ target).policy seed).next (n+k) (tr.atTime (n+k) ω) =
      (f a).action ((f a).replay k ((CausalTrace.spliceTail n).atTime k (tr.trajectory ω))) := by
  dsimp only
  change (p.spliceFallback f a₀ target).action ((p.spliceFallback f a₀ target).replay _ _) = _
  rw [p.splice_replay_after_restart f a₀ target tr ω h k]
  rfl

/-- The actual combined stopping time and report are those of the restart
added to the prefix time on every restart trajectory. -/
theorem splice_stopped_restart (h : (p.stopped tr).report ω = 1) :
    let n := (p.stopped tr).time ω
    let a := p.splicePredecessor a₀ n (tr.atTime n ω)
    let d := (f a).stopped (CausalTrace.spliceTail n)
    ((p.spliceFallback f a₀ target).stopped tr).time ω = n+d.time (tr.trajectory ω) ∧
      ((p.spliceFallback f a₀ target).stopped tr).report ω = d.report (tr.trajectory ω) := by
  dsimp only
  let n := (p.stopped tr).time ω
  let a := p.splicePredecessor a₀ n (tr.atTime n ω)
  let tail := CausalTrace.spliceTail (R := R) (Y := Y) n
  let z := tr.trajectory ω
  let d := (f a).stopped tail
  let c := p.spliceFallback f a₀ target
  apply (c.stopped_outcome_iff tr ω (n+d.time z) (d.report z)).mpr
  refine ⟨?_,Set.mem_iInter.mpr fun k => ?_⟩
  · change c.announcement (c.replay _ _) = _
    rw [p.splice_replay_after_restart f a₀ target tr ω h (d.time z)]
    exact (f a).announcement_at_stop tail z
  · change c.announcement (c.replay k (tr.atTime k ω)) = 0
    by_cases hk : k.val < n
    · exact p.splice_announcement_before_stop f a₀ target tr ω hk
    · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
      have hl' : l < d.time z := by have := k.isLt; omega
      change c.announcement (c.replay k.val (tr.atTime k.val ω)) = 0
      rw [hl,p.splice_replay_after_restart f a₀ target tr ω h l]
      exact (f a).announcement_before_stop tail z l hl'

end FiniteController

/-- Exact additive cost with the action at the prefix endpoint as the
predecessor of the first suffix sample. -/
theorem actionCost_append_actual_predecessor {A : Type*}
    (s : A → ℝ) (w : A → A → ℝ) (a₀ : A) (act : ℕ → A) (n k : ℕ) :
    actionCost s w a₀ act (n+k) = actionCost s w a₀ act n +
      actionCost s w (if n = 0 then a₀ else act (n-1)) (fun l => act (n+l)) k := by
  unfold actionCost
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp [stepCost]
  · have hm : n+j ≠ 0 := by omega
    have he : n+j-1 = n+(j-1) := by omega
    simp [stepCost,hm,hj,he]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
