module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeCausalLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {A : Type*} {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [DecidableEq A] [Countable A] [MeasurableSingletonClass A]

variable (p : CausalPolicy R Y A) (z : R × (A × ℕ → Y))

def tapeAction (k : ℕ) : A := p.next k (p.tapeHistory k z)

def tapeObservation (k : ℕ) : Y := (p.tapeHistory (k+1) z).2

/-- Future pulls of a selected action consume its tape in order,
regardless of the number or placement of intervening actions. -/
theorem tape_selected_sum_eq_prefix (a : A) (f : Y → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, if p.tapeAction z k = a then f (p.tapeObservation z k) else 0) =
      ∑ k ∈ Finset.range (p.actionCount n (p.tapeHistory n z) a), f (z.2 (a,k)) := by
  induction n with
  | zero => simp [actionCount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : p.tapeAction z n = a
    · have hObs : p.tapeObservation z n = z.2 (a,p.actionCount n (p.tapeHistory n z) a) := by
        change z.2 (p.tapeAction z n, p.actionCount n (p.tapeHistory n z) (p.tapeAction z n)) = _
        rw [h]
      have hCount : p.actionCount (n+1) (p.tapeHistory (n+1) z) a =
          p.actionCount n (p.tapeHistory n z) a+1 := by
        change p.actionCount n (p.tapeHistory n z) a + (if p.tapeAction z n = a then 1 else 0) = _
        rw [if_pos h]
      rw [if_pos h,hObs,hCount,Finset.sum_range_succ]
    · have hCount : p.actionCount (n+1) (p.tapeHistory (n+1) z) a =
          p.actionCount n (p.tapeHistory n z) a := by
        change p.actionCount n (p.tapeHistory n z) a + (if p.tapeAction z n = a then 1 else 0) = _
        rw [if_neg h,add_zero]
      rw [if_neg h,add_zero,hCount]

/-- A single virtual epoch lasts until a different core action is
pulled. Its active action is replayed from a single tape. Peeled
actions contribute zero to the tracked coordinate, and the total
omitted absolute increments bound the remaining error. -/
theorem virtual_epoch_coordinate_le (a : A) (S : Set A) [DecidablePred (· ∈ S)] (aCore : a ∈ S)
    (u : A → Y → ℝ) (n : ℕ)
    (hPeeled : ∀ k < n, p.tapeAction z k ∈ S → p.tapeAction z k ≠ a →
      u (p.tapeAction z k) (p.tapeObservation z k) = 0) :
    |(∑ k ∈ Finset.range n, u (p.tapeAction z k) (p.tapeObservation z k)) -
      ∑ j ∈ Finset.range (p.actionCount n (p.tapeHistory n z) a), u a (z.2 (a,j))| ≤
      ∑ k ∈ Finset.range n, if p.tapeAction z k ∉ S
        then |u (p.tapeAction z k) (p.tapeObservation z k)| else 0 := by
  classical
  rw [← p.tape_selected_sum_eq_prefix z a (u a),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : p.tapeAction z k = a
  · simp [h,aCore]
  · by_cases hS : p.tapeAction z k ∈ S
    · simp [h,hS,hPeeled _ (Finset.mem_range.mp hk) hS h]
    · simp [h,hS]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
