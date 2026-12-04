module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourTerminal
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourErrorEvents

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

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

local notation "c" => T.controller M initial label
local notation "st " n:arg => T.state M initial label tr ω n

/-- The first exit from the tree's route phase is either a verified
leaf announcement or entry into the reset fallback state. -/
theorem first_route_exit :
    ∃ n, (∀ k ≤ n, T.routeAt M initial label tr ω k) ∧
      ((∃ i k j, T.verify i k (T.stepScore M (st n,(tr.atTime (n+1) ω).2)) = some j ∧
          (st (n+1)).1 = .inr (.inr j)) ∨
        st (n+1) = (.inr (.inl T.fallback.length),fun _ => 0)) := by
  classical
  obtain ⟨m,_,hm⟩ := (c).exists_announcement_le_rank tr ω
  have hNot : ∃ n, ¬ T.routeAt M initial label tr ω n := by
    refine ⟨m,?_⟩
    rintro ⟨j,k,r,hj⟩
    apply hm
    change T.announcement label (st m) = 0
    simp [announcement,hj]
  let z := Nat.find hNot
  have hz : ¬ T.routeAt M initial label tr ω z := Nat.find_spec hNot
  have hnz : z ≠ 0 := by
    rintro hh
    exact hz (hh.symm ▸ T.routeAt_zero M initial label tr ω)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  have hBefore : ∀ k ≤ n, T.routeAt M initial label tr ω k := by
    intro k h
    have hh : k < z := by omega
    exact not_not.mp (Nat.find_min hNot hh)
  refine ⟨n,hBefore,?_⟩
  obtain ⟨i,k,r,hState⟩ := hBefore n le_rfl
  have hnRoute : ¬ T.routeAt M initial label tr ω (n+1) := by
    rw [hn] at hz
    exact hz
  let score := T.stepScore M (st n,(tr.atTime (n+1) ω).2)
  have he (h : 1 < r) : (st (n+1)).1 = .inl (i,k,r-1) :=
    T.state_succ_in_block M initial label tr ω hState h
  have hr : ¬ 1 < r := fun h => hnRoute ⟨i,k,_,he h⟩
  have hk : ¬(k+1 < T.depthBound ∧ k+1 < (T.path i).length) := by
    intro hh
    apply hnRoute
    let j := T.branch i k score
    refine ⟨j,k+1,min T.countBound (T.count (T.node j (k+1))),?_⟩
    rw [T.state_succ]
    simp [step,nextPhase,hState,hr,hh,score,j]
  have hnext := T.state_leaf_decision M initial label tr ω hState hr hk
  change st (n+1) = (match T.verify i k score with
    | some j => (.inr (.inr j),score)
    | none => (.inr (.inl T.fallback.length),fun _ => 0)) at hnext
  cases hv : T.verify i k score with
  | none => exact Or.inr (by simpa [hv] using hnext)
  | some j =>
    have he : st (n+1) = (.inr (.inr j),score) := by simpa [hv] using hnext
    exact Or.inl ⟨i,k,j,hv,congrArg Prod.fst he⟩

theorem stopped_at_leaf {n : ℕ} {j : H} (hBefore : ∀ k < n, T.routeAt M initial label tr ω k)
    (hState : (st n).1 = .inr (.inr j)) :
    ((c).stopped tr).time ω = n ∧ ((c).stopped tr).report ω = label j := by
  apply ((c).stopped_outcome_iff tr ω _ _).mpr
  constructor
  · change T.announcement label (st n) = _
    simp [announcement,hState]
  · apply Set.mem_iInter.mpr
    intro ⟨k,hk⟩
    change T.announcement label (st k) = 0
    obtain ⟨i,d,r,hs⟩ := hBefore k hk
    simp [announcement,hs]

end TreeControllerPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
