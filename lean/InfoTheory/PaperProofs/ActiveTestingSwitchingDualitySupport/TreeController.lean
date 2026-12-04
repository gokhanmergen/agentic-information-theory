module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FiniteController
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RouteSchedule

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y H A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
  [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] [Countable A]
  [MeasurableSingletonClass A]

local instance measurableSingletonClass_sum {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Z] :
    MeasurableSingletonClass (X ⊕ Z) where
  measurableSet_singleton x := by
    cases x with
    | inl x =>
      rw [show ({Sum.inl x} : Set (X ⊕ Z)) = Sum.inl '' ({x} : Set X) by simp]
      exact (measurableSet_singleton x).inl_image
    | inr x =>
      rw [show ({Sum.inr x} : Set (X ⊕ Z)) = Sum.inr '' ({x} : Set Z) by simp]
      exact (measurableSet_singleton x).inr_image

scoped instance verificationMeasurableSpace {X : Type*} : MeasurableSpace (Option X) := ⊤
scoped instance verificationMeasurableSingletonClass {X : Type*} :
    MeasurableSingletonClass (Option X) := ⟨fun _ => trivial⟩

/-- Counters for the current route node, the fresh batch, or a completed report.
The route component stores a representative, node index and remaining dwell. -/
abbrev TreePhase (H : Type*) := (H × ℕ × ℕ) ⊕ (ℕ ⊕ H)

abbrev TreeScore (H : Type*) := H × H → ℝ

/-- Configuration of the finite tree traversal and its terminal likelihood tests. -/
structure TreeControllerPlan (H A : Type*) [MeasurableSpace H] where
  path : H → List ℕ
  action : ℕ → A
  count : ℕ → ℕ
  depthBound : ℕ
  countBound : ℕ
  fallback : List A
  initialAction : A
  branch : H → ℕ → TreeScore H → H
  verify : H → ℕ → TreeScore H → Option H
  reportFallback : TreeScore H → H
  measurable_branch : ∀ i k, Measurable (branch i k)
  measurable_verify : ∀ i k, Measurable (verify i k)
  measurable_reportFallback : Measurable reportFallback

namespace TreeControllerPlan

variable (T : TreeControllerPlan H A)

def node (i : H) (k : ℕ) : ℕ :=
  ((T.path i)[k]?).getD 0

def phaseAction : TreePhase H → A
  | .inl (i,k,_) => T.action (T.node i k)
  | .inr (.inl remaining) => listedSchedule T.initialAction T.fallback (T.fallback.length-remaining)
  | .inr (.inr _) => T.initialAction

def phaseRank : TreePhase H → ℕ
  | .inl (_,k,remaining) => (T.depthBound-k)*(T.countBound+1) + remaining + T.fallback.length + 1
  | .inr (.inl remaining) => remaining
  | .inr (.inr _) => 0

def announcement (label : H → ℕ) (state : TreePhase H × TreeScore H) : ℕ :=
  match state.1 with
  | .inl _ => 0
  | .inr (.inl remaining) =>
      if remaining = 0 then label (T.reportFallback state.2)+1 else 0
  | .inr (.inr i) => label i+1

/-- After a route block, continue at a verified child or check the leaf.
After entering the fallback, complete its fixed sample budget. -/
def nextPhase (phase : TreePhase H) (score : TreeScore H) : TreePhase H :=
  match phase with
  | .inl (i,k,remaining) =>
    if 1 < remaining then .inl (i,k,remaining-1)
    else if k+1 < T.depthBound ∧ k+1 < (T.path i).length then
      let j := T.branch i k score
      .inl (j,k+1,min T.countBound (T.count (T.node j (k+1))))
    else
      match T.verify i k score with
      | some j => .inr (.inr j)
      | none => .inr (.inl T.fallback.length)
  | .inr (.inl remaining) => .inr (.inl (remaining-1))
  | .inr (.inr i) => .inr (.inr i)

theorem measurable_announcement (label : H → ℕ) :
    Measurable (T.announcement label) := by
  apply measurable_from_prod_countable_right
  intro phase
  rcases phase with ⟨i,k,r⟩ | (r | i)
  · exact measurable_const
  · by_cases h : r = 0
    · have hMeas : Measurable (fun s => label (T.reportFallback s)+1) :=
        (measurable_of_countable (fun i => label i+1)).comp T.measurable_reportFallback
      simpa [announcement,h] using hMeas
    · simpa [announcement,h] using (measurable_const (a := (0:ℕ)) :
        Measurable (fun _ : TreeScore H => (0:ℕ)))
  · exact measurable_const

theorem measurable_nextPhase :
    Measurable (fun p : TreePhase H × TreeScore H => T.nextPhase p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro phase
  rcases phase with ⟨i,k,r⟩ | (r | i)
  · by_cases hr : 1 < r
    · simpa only [nextPhase,hr,ite_true] using (measurable_const (a := Sum.inl (i,k,r-1)) :
        Measurable (fun _ : TreeScore H => (Sum.inl (i,k,r-1) : TreePhase H)))
    · by_cases hk : k+1<T.depthBound ∧ k+1 < (T.path i).length
      · simpa [nextPhase,hr,hk.1,hk.2,Function.comp_def] using
          (measurable_of_countable (fun j : H =>
            (Sum.inl (j,k+1,min T.countBound (T.count (T.node j (k+1)))) : TreePhase H))).comp
              (T.measurable_branch i k)
      · let f : Option H → TreePhase H
          | some j => .inr (.inr j)
          | none => .inr (.inl T.fallback.length)
        simpa only [nextPhase,hr,hk,ite_false,Function.comp_def,f] using
          (measurable_of_countable f).comp (T.measurable_verify i k)
  · exact measurable_const
  · exact measurable_const

theorem phaseRank_lt {label : H → ℕ} (s : TreePhase H × TreeScore H)
    (h : T.announcement label s = 0) (score : TreeScore H) :
    T.phaseRank (T.nextPhase s.1 score) < T.phaseRank s.1 := by
  rcases s with ⟨⟨i,k,r⟩ | (r | i), old⟩
  · simp only [nextPhase,Prod.fst]
    by_cases hr : 1 < r
    · simp only [hr, ite_true, phaseRank]
      omega
    · rw [ite_eq_right hr]
      by_cases hk : k+1<T.depthBound ∧ k+1 < (T.path i).length
      · rw [ite_eq_left hk]
        simp only [phaseRank]
        have hd : T.depthBound-k = T.depthBound-(k+1)+1 := by omega
        conv_rhs => rw [hd,Nat.add_mul,one_mul]
        have hmin := min_le_left T.countBound (T.count (T.node (T.branch i k score) (k+1)))
        omega
      · rw [ite_eq_right hk]
        split <;> dsimp only [phaseRank] <;> omega
  · have hr : r ≠ 0 := by
      intro hr
      simp [announcement,hr] at h
    dsimp only [nextPhase,phaseRank]
    omega
  · simp [announcement] at h

variable {M : H → Kernel A Y} [∀ i, IsMarkovKernel (M i)]

def stepScore (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
    (p : (TreePhase H × TreeScore H) × Y) : TreeScore H :=
  fun ij => p.1.2 ij + CausalPolicy.actionLogRatio (M ij.1) (M ij.2) (T.phaseAction p.1.1) p.2

theorem measurable_stepScore (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)] :
    Measurable (T.stepScore M) :=
  Measurable.of_eval fun ij =>
    ((measurable_pi_apply ij).comp (measurable_snd.comp measurable_fst)).add
      ((CausalPolicy.measurable_actionLogRatio (M ij.1) (M ij.2)).comp
        (((measurable_of_countable T.phaseAction).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))

def step (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
    (p : (TreePhase H × TreeScore H) × Y) : TreePhase H × TreeScore H :=
  let score := T.stepScore M p
  let phase := T.nextPhase p.1.1 score
  let newScore :=
    match p.1.1,phase with
    | .inl _,.inr (.inl _) => fun _ => 0
    | _,_ => score
  (phase,newScore)

theorem measurable_step (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)] :
    Measurable (T.step M) := by
  let first := (measurable_fst.comp measurable_fst :
    Measurable (fun p : (TreePhase H × TreeScore H) × Y => p.1.1))
  let phase (p : (TreePhase H × TreeScore H) × Y) := T.nextPhase p.1.1 (T.stepScore M p)
  have hp : Measurable phase := T.measurable_nextPhase.comp (first.prodMk (T.measurable_stepScore M))
  let f (phases : TreePhase H × TreePhase H) (score : TreeScore H) :=
    match phases.1,phases.2 with
    | .inl _,.inr (.inl _) => fun _ => (0:ℝ)
    | _,_ => score
  have hm : Measurable (Function.uncurry f) := by
    apply measurable_from_prod_countable_right
    intro ⟨a,b⟩
    rcases a with a | a <;> rcases b with b | (b | b) <;> first | exact measurable_id | exact measurable_const
  exact hp.prodMk (hm.comp ((first.prodMk hp).prodMk (T.measurable_stepScore M)))

/-- The traversal executes as a genuine bounded causal strategy once
the child tests and the leaf and fallback decisions are supplied. -/
def controller (M : H → Kernel A Y) [∀ i, IsMarkovKernel (M i)]
    (initialRoute : H) (label : H → ℕ) :
    FiniteController R Y (TreePhase H × TreeScore H) A where
  initial _ := (.inl (initialRoute,0,min T.countBound (T.count (T.node initialRoute 0))),fun _ => 0)
  action := T.phaseAction ∘ Prod.fst
  update := T.step M
  announcement := T.announcement label
  rank := T.phaseRank ∘ Prod.fst
  initial_measurable := measurable_const
  action_measurable := (measurable_of_countable T.phaseAction).comp measurable_fst
  update_measurable := T.measurable_step M
  announcement_measurable := T.measurable_announcement label
  progress s h y := T.phaseRank_lt s h (T.stepScore M (s,y))

end TreeControllerPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
