module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourIntendedRoute

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [Fintype A] [DecidableEq H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    [MeasurableSpace R] [MeasurableSpace Ω]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
    (count : ℕ → ℕ) (fallback : List A) (initial : H) (threshold : ℝ)
    (label : H → ℕ) (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]

local notation "T" => t.deploy count fallback initial threshold
local notation "p" => FiniteController.policy
  (TreeControllerPlan.controller (t.deploy count fallback initial threshold) M.law initial label) seed

/-- Candidate sign failures after a scheduled prefix that leads to
distinct next children. -/
def badBranchComparison (i : H) (kj : Fin (t.topology.path i).length × H) : Set Ω :=
  if (t.topology.path kj.2).take (kj.1.val+1) = (t.topology.path i).take (kj.1.val+1) ∧
      (t.topology.path kj.2).take (kj.1.val+2) ≠ (t.topology.path i).take (kj.1.val+2) then
    let n := (T).blockTime i (kj.1.val+1)
    tr.atTime n ⁻¹' ((p).followedSchedule (listedSchedule a₀ ((T).samples i (kj.1.val+1))) n ∩
      {x | (p).logLikelihood (M.law i) (M.law kj.2) n x ≤ 0})
  else ∅

theorem measurableSet_badBranchComparison (i : H) (kj : Fin (t.topology.path i).length × H) :
    MeasurableSet (M.badBranchComparison t count fallback initial threshold label tr seed i kj) := by
  unfold badBranchComparison
  split
  · exact tr.measurable_atTime _ (((p).measurableSet_followedSchedule _ _).inter
      (measurableSet_le ((p).measurable_logLikelihood _ _ _) measurable_const))
  · exact MeasurableSet.empty

/-- A single finite event controls all mistaken child selections
along the intended route. -/
def badBranch (i : H) : Set Ω :=
  ⋃ kj : Fin (t.topology.path i).length × H,
    M.badBranchComparison t count fallback initial threshold label tr seed i kj

theorem measurableSet_badBranch (i : H) :
    MeasurableSet (M.badBranch t count fallback initial threshold label tr seed i) :=
  MeasurableSet.iUnion fun kj =>
    M.measurableSet_badBranchComparison t count fallback initial threshold label tr seed i kj

theorem badBranch_measure_le {μ : Measure Ω} (i : H) (hLaw : tr.HasCausalLaw μ p (M.law i))
    (probe : ℕ) (hc : ∀ u, probe ≤ count u) {q : ℝ≥0∞} (hq : q ≤ 1)
    (hAff : ∀ a b v, M.law a v ≠ M.law b v →
      CausalPolicy.halfAffinity (M.law a) (M.law b) v ≤ q) :
    μ (M.badBranch t count fallback initial threshold label tr seed i) ≤
      ((t.topology.path i).length : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞) * q^probe := by
  classical
  unfold badBranch
  refine (measure_iUnion_le _).trans ?_
  have hEvent (kj : Fin (t.topology.path i).length × H) :
      μ (M.badBranchComparison t count fallback initial threshold label tr seed i kj) ≤ q^probe := by
    unfold badBranchComparison
    split
    · rename_i hComparison
      let n := (T).blockTime i (kj.1.val+1)
      let E := (p).followedSchedule (listedSchedule a₀ ((T).samples i (kj.1.val+1))) n ∩
        {x | (p).logLikelihood (M.law i) (M.law kj.2) n x ≤ 0}
      have hEm : MeasurableSet E := ((p).measurableSet_followedSchedule _ _).inter
        (measurableSet_le ((p).measurable_logLikelihood _ _ _) measurable_const)
      change μ (tr.atTime n ⁻¹' E) ≤ _
      rw [← Measure.map_apply (tr.measurable_atTime n) hEm,hLaw.map_atTime]
      exact M.traversal_pairwise_branch_error t p count probe hc hq hAff i kj.2
        (kj.1.val+1) hComparison.1.symm (fun he => hComparison.2 he.symm)
    · simp
  calc
    _ ≤ ∑' (_ : Fin (t.topology.path i).length × H), q^probe := ENNReal.tsum_le_tsum hEvent
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,mul_assoc]

theorem ae_intended_route_of_no_badBranch {μ : Measure Ω}
    (i : H) (hLaw : tr.HasCausalLaw μ p (M.law i)) (hc : ∀ u, 0 < count u) :
    ∀ᵐ ω ∂μ, ω ∉ M.badBranch t count fallback initial threshold label tr seed i →
      ∀ k < (t.topology.path i).length,
        (T).followsThrough M.law initial label tr ω i k ∧
          (T).atRouteBlock M.law initial label tr ω i k := by
  have hAnti (k : ℕ) (j : H) :
      let n := (T).blockTime i (k+1)
      ∀ᵐ ω ∂μ, (p).logLikelihood (M.law i) (M.law j) n (tr.atTime n ω) +
        (p).logLikelihood (M.law j) (M.law i) n (tr.atTime n ω) = 0 := by
    dsimp only
    let n := (T).blockTime i (k+1)
    have he := (p).historyLaw_logLikelihood_antisymm (M.law i) (M.law j)
      (M.absolutelyContinuous i j) (M.absolutelyContinuous j i) n
    rw [← hLaw.map_atTime n] at he
    exact ae_of_ae_map (tr.measurable_atTime n).aemeasurable he
  have hAll := ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (hAnti k))
  filter_upwards [hAll] with ω hA hNoBad
  refine t.intended_route_reached count fallback initial threshold M.law label tr seed i ω hc hA ?_
  intro k j hk hEq hNe
  dsimp only
  intro hSc
  by_contra! hsign
  apply hNoBad
  refine Set.mem_iUnion.mpr ⟨(⟨k,by omega⟩,j),?_⟩
  unfold badBranchComparison
  rw [ite_eq_left ⟨hEq,hNe⟩]
  exact ⟨hSc,hsign⟩

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
