module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ControllerTrace
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.SuffixProbe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y H A : Type u} {Ω : Type*}
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] [Countable A]
  [MeasurableSingletonClass A] [MeasurableSpace Ω]

namespace TreeControllerPlan

variable (T : TreeControllerPlan H A) (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
    (initial : H) (label : H → ℕ) (tr : CausalTrace Ω R Y) (ω : Ω)
    (seed : Measure R) [IsProbabilityMeasure seed]

local notation "c" => T.controller M initial label
local notation "state " n:arg => T.state M initial label tr ω n
local notation "p" => FiniteController.policy (T.controller M initial label) seed

def routeAt (n : ℕ) : Prop :=
  ∃ j k r, (state n).1 = .inl (j,k,r)

theorem routeAt_zero : T.routeAt M initial label tr ω 0 := ⟨initial,0,_,rfl⟩

theorem routeAt_of_succ (n : ℕ) (h : T.routeAt M initial label tr ω (n+1)) :
    T.routeAt M initial label tr ω n := by
  obtain ⟨j,k,r,he⟩ := h
  cases hs : (state n).1 with
  | inl v =>
    obtain ⟨i,k',r'⟩ := v
    exact ⟨i,k',r',hs⟩
  | inr v =>
    cases v with
    | inl rem =>
      rw [T.state_succ] at he
      simp [step,hs,nextPhase] at he
    | inr j =>
      rw [T.state_succ] at he
      simp [step,hs,nextPhase] at he

theorem fallbackAction_at {n : ℕ} (h : (state n).1 = .inr (.inl T.fallback.length))
    {k : ℕ} (hk : k < T.fallback.length) :
    (p).next (n+k) (tr.atTime (n+k) ω) = listedSchedule T.initialAction T.fallback k := by
  have hstate := T.state_in_fallback M initial label tr ω h k
  change T.phaseAction (state (n+k)).1 = _
  rw [hstate]
  simp [phaseAction,Nat.sub_sub_self hk.le]

theorem followedBatch_of_entry {n : ℕ} (h : (state n).1 = .inr (.inl T.fallback.length))
    {k : ℕ} (hk : k ≤ T.fallback.length) :
    tr.atTime (n+k) ω ∈ (p).followedBatch n (listedSchedule T.initialAction T.fallback) k := by
  induction k with
  | zero => trivial
  | succ k ih =>
    change ((tr.atTime (n+k+1) ω).1,(tr.atTime (n+k+1) ω).2) ∈
      ((p).followedBatch n _ k ∩ (p).next (n+k) ⁻¹' {_}) ×ˢ Set.univ
    simp only [Set.mem_prod,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,
      Set.mem_univ,and_true,tr.coherent]
    exact ⟨ih (by omega),T.fallbackAction_at M initial label tr ω seed h (by omega)⟩

/-- The fallback's stored score is exactly the fresh log-likelihood
on its trailing deterministic sample list. -/
theorem fallbackScore_at {n : ℕ} (h : state n = (.inr (.inl T.fallback.length),fun _ => 0))
    (i j : H) (k : ℕ) :
    (state (n+k)).2 (i,j) = (p).batchScore (M i) (M j) n k (tr.atTime (n+k) ω) := by
  induction k with
  | zero => simpa [CausalPolicy.batchScore,h]
  | succ k ih =>
    have hphase := T.state_in_fallback M initial label tr ω (congrArg Prod.fst h) k
    change (state (n+k+1)).2 (i,j) = _
    rw [T.state_fallback_step M initial label tr ω hphase]
    let f (x : CausalHistory R Y (n+k)) := (p).batchScore (M i) (M j) n k x
    let g (x : CausalHistory R Y (n+k)) :=
      CausalPolicy.actionLogRatio (M i) (M j) ((p).next (n+k) x) (tr.atTime (n+k+1) ω).2
    change (state (n+k)).2 (i,j) + g (tr.atTime (n+k) ω) =
      f (tr.atTime (n+k+1) ω).1 + g (tr.atTime (n+k+1) ω).1
    rw [tr.coherent]
    exact congrArg (fun r : ℝ => r+g (tr.atTime (n+k) ω)) ih

theorem stopped_after_fallback {n : ℕ}
    (h : (state n).1 = .inr (.inl T.fallback.length))
    (hBefore : ∀ k < n, T.routeAt M initial label tr ω k) :
    let m := n+T.fallback.length
    ((c).stopped tr).time ω = m ∧
      ((c).stopped tr).report ω = label (T.reportFallback (state m).2) := by
  dsimp only
  apply ((c).stopped_outcome_iff tr ω _ _).mpr
  constructor
  · have hphase := T.state_in_fallback M initial label tr ω h T.fallback.length
    change T.announcement label (state (n+T.fallback.length)) = _
    simp [announcement,hphase]
  · apply Set.mem_iInter.mpr
    intro ⟨k,hk⟩
    change T.announcement label (state k) = 0
    by_cases hlt : k < n
    · obtain ⟨i,j,r,hs⟩ := hBefore k hlt
      simp [announcement,hs]
    · have hge := Nat.le_of_not_gt hlt
      have hphase := T.state_in_fallback M initial label tr ω h (k-n)
      rw [Nat.add_sub_of_le hge] at hphase
      have hne : T.fallback.length-(k-n) ≠ 0 := by omega
      simp [announcement,hphase,hne]

end TreeControllerPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
