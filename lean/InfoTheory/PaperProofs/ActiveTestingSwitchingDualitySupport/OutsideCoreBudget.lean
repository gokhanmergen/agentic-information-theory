module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EarlyBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace R] [MeasurableSpace Y]

theorem mem_firstSelections_of_bounded_count (E : ℕ → Set Ω) (K : ℕ) (ω : Ω)
    {j τ : ℕ} (hj : j < τ) (he : ω ∈ E j)
    (hCap : (by classical exact ((Finset.range τ).filter fun n => ω ∈ E n).card) ≤ K) :
    ω ∈ firstSelections E K j := by
  classical
  let Q (t : ℕ) := (Finset.range t).filter (fun n => ω ∈ E n)
  have hsub : Q j ⊆ Q τ := by
    intro n hn
    have ⟨hlt,hm⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hlt).trans hj),hm⟩
  have hstrict : Q j ⊂ Q τ := by
    have hm : j ∈ Q τ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,he⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun hEq => ?_⟩
    have h := Finset.mem_range.mp (Finset.mem_filter.mp (hEq.symm ▸ hm)).1
    omega
  exact ⟨he,(Finset.card_lt_card hstrict).trans_le hCap⟩

/-- Until a stopping time, the absolute increments on a predictable
class of actions obey the first-moment tail bound on paths where the
class was used at most `K` times. -/
theorem stopped_selected_reward_tail_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n))
    (τ : Ω → ℕ) (K : ℕ) {h : ℝ≥0∞} (h₀ : h ≠ 0) (hTop : h ≠ ⊤) :
    μ {ω | (by classical exact ((Finset.range (τ ω)).filter fun n => ω ∈ E n).card) ≤ K ∧
      h ≤ ∑ n ∈ Finset.range (τ ω),
        (E n).indicator (fun ω => ‖tr.sampledReward policy Z n ω‖ₑ) ω} ≤ B*K/h := by
  classical
  refine (measure_mono (t := {ω | h ≤ tr.selectedAbsoluteReward policy Z (firstSelections E K) ω})
    (fun ω hω => ?_)).trans (tr.selectedAbsoluteReward_tail_le policy P hLaw hZ hB hMom
      (tr.firstSelections_history_measurable E hE K) K (firstSelections_tsum_le E K) h₀ hTop)
  obtain ⟨hCount,hCost⟩ := hω
  refine hCost.trans ?_
  calc
    _ = ∑ n ∈ Finset.range (τ ω),
        (firstSelections E K n).indicator (fun ω => ‖tr.sampledReward policy Z n ω‖ₑ) ω := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hE' : ω ∈ E n
      · rw [Set.indicator_of_mem hE',Set.indicator_of_mem
          (mem_firstSelections_of_bounded_count E K ω (Finset.mem_range.mp hn) hE' hCount)]
      · have hnot : ω ∉ firstSelections E K n := by simp [firstSelections,hE']
        rw [Set.indicator_of_notMem hE',Set.indicator_of_notMem hnot]
    _ ≤ tr.selectedAbsoluteReward policy Z (firstSelections E K) ω := ENNReal.sum_le_tsum _

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
