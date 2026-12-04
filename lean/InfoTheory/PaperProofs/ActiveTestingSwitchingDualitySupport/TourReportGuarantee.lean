module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourReliability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace Ω]

namespace TreeControllerPlan

def durationBound (T : TreeControllerPlan H A) (initial : H) : ℕ :=
  T.depthBound*(T.countBound+1) + min T.countBound (T.count (T.node initial 0)) + T.fallback.length+1

theorem stopped_time_le_durationBound (T : TreeControllerPlan H A) (M : H → Kernel A Y)
    [∀ i, IsMarkovKernel (M i)] (initial : H) (label : H → ℕ) (tr : CausalTrace Ω R Y) (ω : Ω) :
    ((T.controller M initial label).stopped tr).time ω ≤ T.durationBound initial := by
  simpa only [durationBound,controller,phaseRank,Function.comp_apply,Nat.sub_zero] using
    (T.controller M initial label).stopped_time_le_rank tr ω

end TreeControllerPlan

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
    (count : ℕ → ℕ) (fallback : List A) (initial : H) (threshold : ℝ)
    (label : H → ℕ) (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => t.deploy count fallback initial threshold
local notation "p" => FiniteController.policy
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) seed
local notation "d" => FiniteController.stopped
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) tr

/-- The executed adaptive strategy has a uniform error bound, with a
leaf confidence charge and a finite union over possible fallback entries. -/
theorem deployed_error_le {μ : H → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) p (M.law i)) (i : H) (N : ℕ)
    {q : ℝ≥0∞} (hq : q ≤ 1)
    (hAff : ∀ j ≠ i, ∃ a, N ≤ fallback.count a ∧
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q) :
    μ i {ω | (d).report ω ≠ label i} ≤
      (Fintype.card H : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (-threshold)) + (((T).durationBound initial+1 : ℕ):ℝ≥0∞) * q^N) := by
  classical
  let B := (T).durationBound initial
  let Leaf (j : H) := M.acceptedLeaf t count fallback initial threshold label tr j
  let Sign (n : ℕ) (j : H) := M.fallbackSignError t count fallback initial threshold label tr seed n i j
  have hAnti (n : ℕ) (j : H) := (p).batchScore_antisymm_ae tr (M.law i) (M.law j)
    (M.absolutelyContinuous i j) (M.absolutelyContinuous j i) (hLaw i) n fallback.length
  have hAll := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr (hAnti n)
  have hsubset : ∀ᵐ ω ∂μ i, ω ∈ {ω | (d).report ω ≠ label i} →
      ω ∈ ⋃ j : {j // j ≠ i}, Leaf j.val ∪ ⋃ n : Fin (B+1), Sign n.val j.val := by
    filter_upwards [hAll] with ω hA hErr
    obtain ⟨n,hPre,hLeaf | hFall⟩ := (T).first_route_exit M.law initial label tr ω
    · obtain ⟨r,k,j,_,hEnd⟩ := hLeaf
      obtain ⟨hTime,hReport⟩ := (T).stopped_at_leaf M.law initial label tr ω (fun m hm => hPre m (by omega)) hEnd
      have hji : j ≠ i := fun he => hErr (hReport.trans (congrArg label he))
      refine Set.mem_iUnion.mpr ⟨⟨j,hji⟩, Or.inl ?_⟩
      change ((T).state M.law initial label tr ω ((d).time ω)).1 = _
      rw [hTime]
      exact hEnd
    · let n₀ := n+1
      let m := n₀+fallback.length
      have hPhase : ((T).state M.law initial label tr ω n₀).1 = .inr (.inl fallback.length) :=
        congrArg Prod.fst hFall
      obtain ⟨hTime,hReport⟩ := (T).stopped_after_fallback M.law initial label tr ω hPhase
        (fun k hk => hPre k (by omega))
      let score := ((T).state M.law initial label tr ω m).2
      have hScore (a b : H) : score (a,b) =
          (p).batchScore (M.law a) (M.law b) n₀ fallback.length (tr.atTime m ω) :=
        (T).fallbackScore_at M.law initial label tr ω seed hFall a b fallback.length
      have hnot : AdaptiveTree.fallbackReport initial score ≠ i := by
        intro he
        exact hErr (hReport.trans (congrArg label he))
      have hanti j : score (i,j) + score (j,i) = 0 := by
        rw [hScore,hScore]
        exact hA n₀ j
      have hn₀ : n₀ ≤ B := by
        have hcap := (T).stopped_time_le_durationBound M.law initial label tr ω
        have hM : n₀ ≤ m := Nat.le_add_right _ _
        change (d).time ω = m at hTime
        exact hM.trans (hTime ▸ hcap)
      by_contra hn
      apply hnot (AdaptiveTree.fallbackReport_correct initial i score hanti ?_)
      intro j hji
      by_contra! hneg
      apply hn
      refine Set.mem_iUnion.mpr ⟨⟨j,hji⟩,Or.inr (Set.mem_iUnion.mpr ⟨⟨n₀,by omega⟩,?_⟩)⟩
      exact ⟨(T).followedBatch_of_entry M.law initial label tr ω seed hPhase le_rfl,(hScore i j).symm.le.trans hneg⟩
  refine (measure_mono_ae hsubset).trans ((measure_iUnion_le _).trans ?_)
  let U := ENNReal.ofReal (Real.exp (-threshold)) + ((B+1 : ℕ):ℝ≥0∞)*q^N
  have hEach (j : {j // j ≠ i}) :
      μ i (Leaf j.val ∪ ⋃ n : Fin (B+1), Sign n.val j.val) ≤ U := by
    obtain ⟨a,hn,ha⟩ := hAff j.val j.property
    refine (measure_union_le _ _).trans (add_le_add
      (M.acceptedLeaf_error_le t count fallback initial threshold label tr seed hLaw j.property.symm) ?_)
    calc
      _ ≤ ∑' n : Fin (B+1), μ i (Sign n.val j.val) := measure_iUnion_le _
      _ ≤ ∑' (_ : Fin (B+1)), q^N := ENNReal.tsum_le_tsum fun n =>
        M.fallbackSignError_le t count fallback initial threshold label tr seed i j.val (hLaw i) n.val N hq a hn ha
      _ = _ := by simp [U,tsum_fintype,nsmul_eq_mul]
  calc
    _ ≤ ∑' (_ : {j // j ≠ i}), U := ENNReal.tsum_le_tsum hEach
    _ = (Fintype.card {j // j ≠ i} : ℝ≥0∞)*U := by simp [tsum_fintype,nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
