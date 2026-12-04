module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TreeController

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
  (initialRoute : H) (label : H → ℕ)
  (tr : CausalTrace Ω R Y) (ω : Ω)

abbrev state (n : ℕ) := (T.controller M initialRoute label).replay n (tr.atTime n ω)

theorem state_succ (n : ℕ) :
    T.state M initialRoute label tr ω (n+1) =
      T.step M (T.state M initialRoute label tr ω n,(tr.atTime (n+1) ω).2) := by
  change T.step M ((T.controller M initialRoute label).replay n (tr.atTime (n+1) ω).1,
    (tr.atTime (n+1) ω).2) = _
  rw [tr.coherent]

theorem state_succ_in_block {n k r : ℕ} {i : H}
    (hs : (T.state M initialRoute label tr ω n).1 = .inl (i,k,r)) (hr : 1 < r) :
    (T.state M initialRoute label tr ω (n+1)).1 = .inl (i,k,r-1) := by
  rw [T.state_succ]
  simp [step,hs,nextPhase,hr]

/-- Inside a positive-length dwell block, counting observations leaves
its representative and action fixed. -/
theorem state_in_block {n k r : ℕ} {i : H}
    (hs : (T.state M initialRoute label tr ω n).1 = .inl (i,k,r))
    (d : ℕ) (hd : d < r) :
    (T.state M initialRoute label tr ω (n+d)).1 = .inl (i,k,r-d) := by
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    have hr : 1 < r-d := by omega
    rw [← Nat.add_assoc, T.state_succ_in_block M initialRoute label tr ω (ih (by omega)) hr]
    congr 2 <;> omega

theorem state_block_decision {n k : ℕ} {i : H}
    (hs : (T.state M initialRoute label tr ω n).1 = .inl (i,k,1))
    (hk : k+1 < T.depthBound ∧ k+1 < (T.path i).length) :
    let obs := (tr.atTime (n+1) ω).2
    let score := T.stepScore M (T.state M initialRoute label tr ω n,obs)
    let j := T.branch i k score
    T.state M initialRoute label tr ω (n+1) =
      (.inl (j,k+1,min T.countBound (T.count (T.node j (k+1)))),score) := by
  dsimp only
  rw [T.state_succ]
  simp [step,hs,nextPhase,hk]

theorem state_leaf_decision {n k r : ℕ} {i : H}
    (hs : (T.state M initialRoute label tr ω n).1 = .inl (i,k,r))
    (hr : ¬ 1 < r) (hk : ¬ (k+1 < T.depthBound ∧ k+1 < (T.path i).length)) :
    let obs := (tr.atTime (n+1) ω).2
    let score := T.stepScore M (T.state M initialRoute label tr ω n,obs)
    T.state M initialRoute label tr ω (n+1) =
      match T.verify i k score with
      | some j => (.inr (.inr j),score)
      | none => (.inr (.inl T.fallback.length),fun _ => 0) := by
  dsimp only
  rw [T.state_succ]
  simp only [step,hs,nextPhase,hr,ite_false,hk]
  cases hv : T.verify i k (T.stepScore M
      (T.state M initialRoute label tr ω n,(tr.atTime (n+1) ω).2)) <;> simp [hv]

theorem state_fallback_step {n r : ℕ}
    (hs : (T.state M initialRoute label tr ω n).1 = .inr (.inl r)) :
    T.state M initialRoute label tr ω (n+1) =
      (.inr (.inl (r-1)),T.stepScore M (T.state M initialRoute label tr ω n,
        (tr.atTime (n+1) ω).2)) := by
  rw [T.state_succ]
  simp [step,hs,nextPhase]

theorem state_in_fallback {n r : ℕ}
    (hs : (T.state M initialRoute label tr ω n).1 = .inr (.inl r)) (d : ℕ) :
    (T.state M initialRoute label tr ω (n+d)).1 = .inr (.inl (r-d)) := by
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    rw [← Nat.add_assoc,T.state_fallback_step M initialRoute label tr ω ih]
    simp only
    congr 2 <;> omega

variable (seed : Measure R) [IsProbabilityMeasure seed]

theorem state_stepScore_eq_logLikelihood (n : ℕ)
    (h : ∀ k ≤ n, ∃ j d r, (T.state M initialRoute label tr ω k).1 = .inl (j,d,r))
    (i j : H) :
    T.stepScore M (T.state M initialRoute label tr ω n,(tr.atTime (n+1) ω).2) (i,j) =
      ((T.controller M initialRoute label).policy seed).logLikelihood (M i) (M j) (n+1)
        (tr.atTime (n+1) ω) := by
  let P := (T.controller M initialRoute label).policy seed
  have hs : ∀ m ≤ n, (T.state M initialRoute label tr ω m).2 (i,j) =
      P.logLikelihood (M i) (M j) m (tr.atTime m ω) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨b,k,r,hb⟩ := h m (Nat.le_of_succ_le hm)
      obtain ⟨c,l,s,hc⟩ := h (m+1) hm
      have he : T.nextPhase (T.state M initialRoute label tr ω m).1
          (T.stepScore M (T.state M initialRoute label tr ω m,(tr.atTime (m+1) ω).2)) =
            .inl (c,l,s) := by
        rw [← hc,T.state_succ]
        rfl
      rw [T.state_succ]
      change (match (T.state M initialRoute label tr ω m).1, T.nextPhase _ _ with
          | .inl _, .inr (.inl _) => fun _ => 0
          | _, _ => T.stepScore M (T.state M initialRoute label tr ω m,(tr.atTime (m+1) ω).2)) (i,j) = _
      rw [he,hb]
      change T.stepScore M (T.state M initialRoute label tr ω m,(tr.atTime (m+1) ω).2) (i,j) = _
      change (T.state M initialRoute label tr ω m).2 (i,j) + _ =
        P.logLikelihood (M i) (M j) m (tr.atTime (m+1) ω).1 + _
      rw [tr.coherent,ih (Nat.le_of_succ_le hm)]
      rfl
  change (T.state M initialRoute label tr ω n).2 (i,j) + _ =
    P.logLikelihood (M i) (M j) n (tr.atTime (n+1) ω).1 + _
  rw [tr.coherent,hs n le_rfl]
  rfl

end TreeControllerPlan

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
