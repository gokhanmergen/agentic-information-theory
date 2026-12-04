module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroPolicySplit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y : Type u} {S A Ω : Type*} [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]

/-- A deterministic controller acting on the current state and the newest
observation. Code zero requests a new sample. A rank strictly decreases
at every requested sample, so all paths terminate. -/
structure FiniteController (R Y : Type u) (S A : Type*) [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace S] [MeasurableSpace A] where
  initial : R → S
  action : S → A
  update : S × Y → S
  announcement : S → ℕ
  rank : S → ℕ
  initial_measurable : Measurable initial
  action_measurable : Measurable action
  update_measurable : Measurable update
  announcement_measurable : Measurable announcement
  progress : ∀ s, announcement s = 0 → ∀ y, rank (update (s,y)) < rank s

namespace FiniteController

variable (c : FiniteController R Y S A)

def replay : (n : ℕ) → CausalHistory R Y n → S
  | 0 => c.initial
  | n+1 => fun h => c.update (replay n h.1,h.2)

theorem measurable_replay : ∀ n, Measurable (c.replay n)
  | 0 => c.initial_measurable
  | n+1 => c.update_measurable.comp (((measurable_replay n).comp measurable_fst).prodMk measurable_snd)

def policy (seed : Measure R) [IsProbabilityMeasure seed] : CausalPolicy R Y A where
  seed := seed
  seed_probability := inferInstance
  next n := c.action ∘ c.replay n
  next_measurable n := c.action_measurable.comp (c.measurable_replay n)

def rule : CausalDecisionRule R Y where
  announce n := c.announcement ∘ c.replay n
  measurable_announce n := c.announcement_measurable.comp (c.measurable_replay n)

theorem exists_announcement_le_rank (tr : CausalTrace Ω R Y) (ω : Ω) :
    ∃ n ≤ c.rank (c.initial (tr.atTime 0 ω)), c.rule.announce n (tr.atTime n ω) ≠ 0 := by
  let N := c.rank (c.initial (tr.atTime 0 ω))
  by_contra! h
  have hb : ∀ n ≤ N+1, c.rank (c.replay n (tr.atTime n ω)) + n ≤ N := by
    intro n
    induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hs := c.progress (c.replay n (tr.atTime n ω)) (h n (by omega))
        (tr.atTime (n+1) ω).2
      have he : c.replay (n+1) (tr.atTime (n+1) ω) =
          c.update (c.replay n (tr.atTime n ω),(tr.atTime (n+1) ω).2) := by
        change c.update (c.replay n (tr.atTime (n+1) ω).1,(tr.atTime (n+1) ω).2) = _
        rw [tr.coherent]
      rw [he]
      omega
  have hcontra := hb (N+1) le_rfl
  omega

theorem trajectory_terminates (tr : CausalTrace Ω R Y) (ω : Ω) :
    ω ∈ c.rule.terminates tr := by
  obtain ⟨n,_,hn⟩ := c.exists_announcement_le_rank tr ω
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

/-- A finite-rank controller produces a genuine stopped policy on its whole
trajectory domain. -/
def stopped (tr : CausalTrace Ω R Y) : StoppedPolicy tr where
  time ω := c.rule.terminalTime tr ⟨ω,c.trajectory_terminates tr ω⟩
  report ω := c.rule.terminalDecision tr ⟨ω,c.trajectory_terminates tr ω⟩
  time_slice n := by
    have h : {ω | c.rule.terminalTime tr ⟨ω,c.trajectory_terminates tr ω⟩ = n} =
        ⋃ i : ℕ, c.rule.decisionAt tr n i := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [show (∃ i, ω ∈ c.rule.decisionAt tr n i) ↔
        ∃ i, c.rule.terminalTime tr ⟨ω,c.trajectory_terminates tr ω⟩ = n ∧
          c.rule.terminalDecision tr ⟨ω,c.trajectory_terminates tr ω⟩ = i from
          exists_congr fun i => c.rule.mem_decisionAt_iff_terminal tr ⟨ω,c.trajectory_terminates tr ω⟩ n i]
      simp
    rw [h]
    exact @MeasurableSet.iUnion Ω ℕ (tr.historySigma n) _ _ (c.rule.measurableSet_decisionAt tr n)
  report_slice n i := by
    have h : {ω | c.rule.terminalTime tr ⟨ω,c.trajectory_terminates tr ω⟩ = n ∧
        c.rule.terminalDecision tr ⟨ω,c.trajectory_terminates tr ω⟩ = i} =
          c.rule.decisionAt tr n i := by
      ext ω
      exact (c.rule.mem_decisionAt_iff_terminal tr ⟨ω,c.trajectory_terminates tr ω⟩ n i).symm
    rw [h]
    exact c.rule.measurableSet_decisionAt tr n i

theorem stopped_time_le_rank (tr : CausalTrace Ω R Y) (ω : Ω) :
    (c.stopped tr).time ω ≤ c.rank (c.initial (tr.atTime 0 ω)) := by
  obtain ⟨n,hn,hAnn⟩ := c.exists_announcement_le_rank tr ω
  let z : c.rule.terminates tr := ⟨ω,c.trajectory_terminates tr ω⟩
  change c.rule.terminalTime tr z ≤ _
  have hm : c.rule.terminalTime tr z ≤ n :=
    Nat.find_min' (c.rule.exists_announcement tr z) hAnn
  exact hm.trans hn

theorem stopped_outcome_iff (tr : CausalTrace Ω R Y) (ω : Ω) (n i : ℕ) :
    (c.stopped tr).time ω = n ∧ (c.stopped tr).report ω = i ↔
      ω ∈ c.rule.decisionAt tr n i :=
  (c.rule.mem_decisionAt_iff_terminal tr ⟨ω,c.trajectory_terminates tr ω⟩ n i).symm

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
