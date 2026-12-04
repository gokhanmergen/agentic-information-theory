module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PredictableSpending

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*}

/-- Restrict an action class to its first `K` selections. The decision
of whether there is budget left is determined by the previous actions. -/
def firstSelections (E : ℕ → Set Ω) (K n : ℕ) : Set Ω := by
  classical
  exact E n ∩ {ω | ((Finset.range n).filter (fun j => ω ∈ E j)).card < K}

theorem firstSelections_history_measurable {R Y : Type u} [MeasurableSpace Ω]
    [MeasurableSpace R] [MeasurableSpace Y] (tr : CausalTrace Ω R Y)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n)) (K n : ℕ) :
    MeasurableSet[tr.historySigma n] (firstSelections E K n) := by
  classical
  have hEarlier (j : ℕ) (hj : j ≤ n) : MeasurableSet[tr.historySigma n] (E j) :=
    (monotone_nat_of_le_succ tr.historySigma_succ hj) _ (hE j)
  letI : MeasurableSpace Ω := tr.historySigma n
  have hSum : Measurable (fun ω : Ω => ∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω) := by
    apply Finset.measurable_sum
    intro j hj
    exact measurable_const.indicator (hEarlier j (Finset.mem_range.mp hj).le)
  have hcount (ω : Ω) : ((Finset.range n).filter (fun j => ω ∈ E j)).card =
      ∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω := by
    simp [Set.indicator_apply,Finset.sum_boole]
  have hset : {ω | ((Finset.range n).filter (fun j => ω ∈ E j)).card < K} =
      {ω | (∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω) < K} := by
    ext ω
    exact Iff.of_eq (congrArg (fun x : ℕ => x < K) (hcount ω))
  unfold firstSelections
  rw [hset]
  exact (hE n).inter (measurableSet_lt hSum measurable_const)

theorem count_firstSelections (E : ℕ → Set Ω) (K : ℕ) (ω : Ω) (n : ℕ) :
    (∑ j ∈ Finset.range n, (firstSelections E K j).indicator (fun _ => (1:ℕ)) ω) =
      min K (∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have hcount : ((Finset.range n).filter (fun j => ω ∈ E j)).card =
      ∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω := by
      simp [Set.indicator_apply,Finset.sum_boole]
    by_cases h : ω ∈ E n
    · by_cases hK : ((Finset.range n).filter (fun j => ω ∈ E j)).card < K
      · have hK' := hcount ▸ hK
        simp only [Set.indicator_of_mem h,firstSelections,Set.mem_inter_iff,Set.mem_ofPred_eq,
          h,hK,and_self,Set.indicator_of_mem]
        rw [min_eq_right (by omega),min_eq_right (by omega : _+1 ≤ K)]
      · have hNK : K ≤ ∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℕ)) ω :=
          hcount ▸ (Nat.le_of_not_gt hK)
        have hnot : ω ∉ firstSelections E K n := by simpa [firstSelections,h] using hK
        rw [Set.indicator_of_notMem hnot,Set.indicator_of_mem h,add_zero,
          min_eq_left hNK,min_eq_left (by omega : K ≤ _+1)]
    · have hnot : ω ∉ firstSelections E K n := by simp [firstSelections,h]
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem hnot,add_zero,add_zero]

theorem firstSelections_tsum_le (E : ℕ → Set Ω) (K : ℕ) (ω : Ω) :
    (∑' n, (firstSelections E K n).indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ K := by
  classical
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hc := (count_firstSelections E K ω n).trans_le (min_le_left _ _)
  simp only [Set.indicator_apply] at hc ⊢
  exact_mod_cast hc

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
