module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixAcceptance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroProbe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {H A : Type*} [DecidableEq A] [Countable A] (T : FixedPrefixPlan H A)
    {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSingletonClass A]

theorem controller_replay_count (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j)) :
    ∀ n (x : CausalHistory R Y n), ((T.controller gain hg).replay n x).2.1 = n := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x
    change ((T.controller gain hg).replay n x.1).2.1+1 = n+1
    rw [ih]

/-- All probe actions are executed in their prescribed order, independent
of the observations and the initial randomization. -/
theorem controller_probe_mode (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j)) :
    ∀ n (x : CausalHistory R Y n), n < T.probeActions.length →
      ((T.controller gain hg).replay n x).1 = .probe n := by
  intro n
  induction n with
  | zero =>
    intro x hn
    have he : T.probeActions.isEmpty = false := by
      cases hh : T.probeActions with
      | nil => simp [hh] at hn
      | cons a as => rfl
    change T.initialMode = _
    simp [initialMode,he]
  | succ n ih =>
    intro x hn
    let old := (T.controller gain hg).replay n x.1
    have ho : old.1 = .probe n := ih x.1 (Nat.lt_of_succ_lt hn)
    change T.advanceMode old.1 old.2.2.2 (T.stepScore gain (old,x.2)) = _
    rw [ho]
    simp [advanceMode,hn]

theorem controller_probe_action (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed] (n : ℕ) (x : CausalHistory R Y n)
    (hn : n < T.probeActions.length) :
    ((T.controller gain hg).policy seed).next n x = listedSchedule T.initialAction T.probeActions n := by
  change T.phaseAction ((T.controller gain hg).replay n x).1 = _
  rw [T.controller_probe_mode gain hg n x hn]
  rfl

private theorem listedSchedule_mem {A : Type*} {S : Finset A} (f : A) (as : List A)
    (hf : f ∈ S) (hs : ∀ a ∈ as, a ∈ S) (n : ℕ) :
    listedSchedule f as n ∈ S := by
  unfold listedSchedule
  cases he : as[n]? with
  | none => simpa using hf
  | some a =>
    have hm : a ∈ as := List.mem_of_getElem? he
    simpa using hs a hm

/-- With probe, core and non-core lists in the support, the finite prefix
never requests samples outside the support before it stops. -/
theorem controller_actions_in_support (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed] (S : Finset A) (hf : T.initialAction ∈ S)
    (hp : ∀ a ∈ T.probeActions, a ∈ S) (hc : ∀ a ∈ T.core, a ∈ S)
    (hnc : ∀ a ∈ T.noncore, a ∈ S) :
    ∀ n (x : CausalHistory R Y n), ((T.controller gain hg).policy seed).next n x ∈ S := by
  classical
  let valid : FixedPrefixMode A → Prop
    | .noncoreCleanup as => ∀ a ∈ as, a ∈ S
    | _ => True
  have hNoncore (as : List A) (ha : ∀ a ∈ as, a ∈ S) (score : FixedPrefixScore H) :
      valid (T.nextNoncore as score) := by
    induction as with
    | nil =>
      change valid (.done (decide (T.terminalPasses score)))
      trivial
    | cons a as ih =>
      by_cases ht : T.coordinate score a ≤ 0
      · exact (by simpa [nextNoncore,ht] using ih (fun z hz => ha z (List.mem_cons_of_mem a hz)))
      · simpa [nextNoncore,ht,valid] using ha
  have hClean (score : FixedPrefixScore H) : valid (T.enterCleanup score) := by
    by_cases ht : T.coreCleared score
    · simpa [enterCleanup,ht] using hNoncore T.noncore hnc score
    · simp [enterCleanup,ht,valid]
  have hProbe (score : FixedPrefixScore H) : valid (T.afterProbe score) := by
    unfold afterProbe
    split
    · split
      · exact hClean _
      · split <;> trivial
    · trivial
  have hAbort (k : ℕ) (score : FixedPrefixScore H) : valid (T.stageAbort k score) := by
    unfold stageAbort
    split
    · trivial
    · exact hClean _
  have hStep (mode : FixedPrefixMode A) (h : valid mode) (entry : A → ℝ) (score : FixedPrefixScore H) :
      valid (T.advanceMode mode entry score) := by
    cases mode with
    | probe n =>
      simp only [advanceMode]
      split
      · trivial
      · exact hProbe _
    | stage k j n =>
      simp only [advanceMode]
      split
      · exact hAbort _ _
      · split
        · split
          · trivial
          · split
            · trivial
            · exact hClean _
        · split
          · exact hAbort _ _
          · trivial
    | coreCleanup n =>
      simp only [advanceMode]
      split
      · exact hNoncore _ hnc _
      · trivial
    | noncoreCleanup as =>
      cases as with
      | nil => trivial
      | cons a as =>
        simp only [advanceMode]
        split
        · exact hNoncore _ (fun z hz => h z (List.mem_cons_of_mem _ hz)) _
        · exact h
    | done b => trivial
  have hValid : ∀ n (x : CausalHistory R Y n), valid ((T.controller gain hg).replay n x).1 := by
    intro n
    induction n with
    | zero =>
      intro _
      change valid T.initialMode
      unfold initialMode
      split
      · exact hProbe _
      · trivial
    | succ n ih =>
      intro x
      exact hStep _ (ih x.1) _ _
  intro n x
  let mode := ((T.controller gain hg).replay n x).1
  have hm : valid mode := hValid n x
  change T.phaseAction mode ∈ S
  cases he : mode with
  | probe n => exact listedSchedule_mem _ _ hf hp _
  | stage k j n => exact listedSchedule_mem _ _ hf hc _
  | coreCleanup n => exact listedSchedule_mem _ _ hf hc _
  | noncoreCleanup as =>
    cases as with
    | nil => exact hf
    | cons a as =>
      have h : ∀ b ∈ a::as, b ∈ S := by simpa [he,valid] using hm
      exact h a (List.mem_cons_self ..)
  | done b => exact hf

theorem controller_probe_sign_le (gain : A → H → Y → ℝ) (hg : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed]
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] :
    let p := (T.controller gain hg).policy seed
    let n := T.probeActions.length
    p.historyLaw P n {x | p.logLikelihood P Q n x ≤ 0} ≤
      ∏ k ∈ Finset.range n, CausalPolicy.halfAffinity P Q (listedSchedule T.initialAction T.probeActions k) := by
  dsimp only
  let p := (T.controller gain hg).policy seed
  let act := listedSchedule T.initialAction T.probeActions
  have hFollow : ∀ n ≤ T.probeActions.length, ∀ x, x ∈ p.followedSchedule act n := by
    intro n
    induction n with
    | zero => exact fun _ _ => Set.mem_univ _
    | succ n ih =>
      intro hn x
      change (x.1,x.2) ∈ (p.followedSchedule act n ∩ p.next n ⁻¹' {act n}) ×ˢ (univ : Set Y)
      exact ⟨⟨ih (Nat.le_of_succ_le hn) x.1,
        T.controller_probe_action gain hg seed n x.1 (Nat.lt_of_succ_le hn)⟩,Set.mem_univ _⟩
  exact p.historyLaw_scheduled_branch_error_le P Q act _
    (measurableSet_le (p.measurable_logLikelihood P Q _) measurable_const)
    (fun x _ => hFollow _ le_rfl x) (fun _ h => h)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
