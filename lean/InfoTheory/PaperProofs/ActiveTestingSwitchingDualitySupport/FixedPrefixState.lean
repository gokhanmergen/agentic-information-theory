module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FiniteController
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseATourCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RouteSchedule

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

/-- Sampling modes of the initial test. A finished test either accepts
its designated hypothesis or delegates to the fresh fallback. -/
inductive FixedPrefixMode (A : Type*) where
  | probe (sample : ℕ)
  | stage (scale epoch sample : ℕ)
  | coreCleanup (sample : ℕ)
  | noncoreCleanup (pending : List A)
  | done (accept : Bool)

instance {A : Type*} : MeasurableSpace (FixedPrefixMode A) := ⊤

instance {A : Type*} : MeasurableSingletonClass (FixedPrefixMode A) := ⟨fun _ => trivial⟩

instance {A : Type*} [Countable A] : Countable (FixedPrefixMode A) := by
  let f : FixedPrefixMode A → ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ ℕ ⊕ List A ⊕ Bool
    | .probe n => .inl n
    | .stage k j n => .inr (.inl (k,j,n))
    | .coreCleanup n => .inr (.inr (.inl n))
    | .noncoreCleanup as => .inr (.inr (.inr (.inl as)))
    | .done b => .inr (.inr (.inr (.inr b)))
  exact Function.Injective.countable (f := f) (fun x y h => by cases x <;> cases y <;> simpa [f] using h)

abbrev FixedPrefixScore (H : Type*) := H → ℝ

/-- A deterministic target-specific test specification. The coordinate
map evaluates the canonical shortfalls from the current likelihood vector. -/
structure FixedPrefixPlan (H A : Type*) where
  initialAction : A
  probeActions : List A
  core : List A
  noncore : List A
  stages : ℕ
  target : ℕ → ℝ
  radius : ℕ → ℝ
  localCap : ℕ → ℕ
  largeStage : ℕ → Bool
  entryLower : ℝ
  entryUpper : ℝ
  globalCap : ℕ
  coordinate : FixedPrefixScore H → A → ℝ
  probePasses : FixedPrefixScore H → Prop
  terminalPasses : FixedPrefixScore H → Prop
  coordinate_measurable : ∀ a, Measurable (fun x => coordinate x a)
  probe_measurable : MeasurableSet {x | probePasses x}
  terminal_measurable : MeasurableSet {x | terminalPasses x}

namespace FixedPrefixPlan

variable {H A : Type*} (T : FixedPrefixPlan H A)

def stageAction (k j : ℕ) : A :=
  listedSchedule T.initialAction T.core ((k*(T.core.length-1)+j)%T.core.length)

def phaseAction : FixedPrefixMode A → A
  | .probe j => listedSchedule T.initialAction T.probeActions j
  | .stage k j _ => T.stageAction k j
  | .coreCleanup j => listedSchedule T.initialAction T.core (j%T.core.length)
  | .noncoreCleanup pending => pending.headD T.initialAction
  | .done _ => T.initialAction

def nextNoncore : List A → FixedPrefixScore H → FixedPrefixMode A
  | [], score => by
    classical
    exact .done (decide (T.terminalPasses score))
  | a::as, score => by
    classical
    exact if T.coordinate score a ≤ 0 then nextNoncore as score else .noncoreCleanup (a::as)

def coreCleared (score : FixedPrefixScore H) : Prop :=
  ∀ a ∈ T.core, T.coordinate score a ≤ 0

def enterCleanup (score : FixedPrefixScore H) : FixedPrefixMode A := by
  classical
  exact if T.coreCleared score then T.nextNoncore T.noncore score else .coreCleanup 0

def probeEntry (score : FixedPrefixScore H) : Prop :=
  ∀ a ∈ T.core, T.entryLower ≤ T.coordinate score a ∧ T.coordinate score a ≤ T.entryUpper

def afterProbe (score : FixedPrefixScore H) : FixedPrefixMode A := by
  classical
  exact if T.probePasses score then
    if T.stages = 0 then T.enterCleanup score
    else if T.probeEntry score then .stage 0 0 0 else .done false
  else .done false

def initialMode : FixedPrefixMode A :=
  if T.probeActions.isEmpty then T.afterProbe (fun _ => 0) else .probe 0

variable [DecidableEq A]

/-- Centered displacement since this constant-action epoch began.
The active coordinate has deterministic drift minus one. -/
def stageDeviation (k j n : ℕ) (entry : A → ℝ) (score : FixedPrefixScore H) : Prop :=
  ∃ a ∈ T.core, T.radius k <
    |T.coordinate score a - entry a + if a = T.stageAction k j then (n:ℝ) else 0|

def stageAbort (k : ℕ) (score : FixedPrefixScore H) : FixedPrefixMode A :=
  if T.largeStage k then .done false else T.enterCleanup score

/-- Update the mode after taking the requested observation. Boundary checks
and the transition to the next phase do not consume further observations. -/
def advanceMode (old : FixedPrefixMode A) (entry : A → ℝ)
    (score : FixedPrefixScore H) : FixedPrefixMode A := by
  classical
  exact match old with
    | .probe n =>
      if n+1 < T.probeActions.length then .probe (n+1) else T.afterProbe score
    | .stage k j n =>
      if T.stageDeviation k j (n+1) entry score then T.stageAbort k score
      else if T.coordinate score (T.stageAction k j) ≤ T.target k then
        if j+1 < T.core.length then .stage k (j+1) 0
        else if k+1 < T.stages then .stage (k+1) 0 0
        else T.enterCleanup score
      else if T.localCap k ≤ n+1 then T.stageAbort k score
      else .stage k j (n+1)
    | .coreCleanup n =>
      if (n+1)%T.core.length = 0 ∧ T.coreCleared score then T.nextNoncore T.noncore score
      else .coreCleanup (n+1)
    | .noncoreCleanup pending =>
      match pending with
      | [] => .done (decide (T.terminalPasses score))
      | a::as => if T.coordinate score a ≤ 0 then T.nextNoncore as score else .noncoreCleanup pending
    | .done b => .done b

end FixedPrefixPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
