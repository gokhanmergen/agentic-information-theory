module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TraversalCosts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.SuffixProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroscopicLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal Topology BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace AdaptiveTree

variable {D : A → H → H → ℝ} {a₀ : A} (t : AdaptiveTree D a₀)

def fallbackReport (dflt : H) (score : TreeScore H) : H :=
  selectAccepted Finset.univ (fun i => ∀ j, j ≠ i → 0 < score (i,j)) dflt

theorem measurable_fallbackReport (dflt : H) : Measurable (fallbackReport dflt) := by
  refine measurable_selectAccepted Finset.univ
    (fun i => {s : TreeScore H | ∀ j, j ≠ i → 0 < s (i,j)}) ?_ dflt
  intro i
  have he : {s : TreeScore H | ∀ j, j ≠ i → 0 < s (i,j)} =
      ⋂ j : {j // j ≠ i}, {s | 0 < s (i,j.val)} := by ext s; simp
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply (i,j.val))

theorem fallbackReport_correct (dflt i : H) (score : TreeScore H)
    (hAnti : ∀ j, score (i,j) + score (j,i) = 0)
    (hPos : ∀ j, j ≠ i → 0 < score (i,j)) : fallbackReport dflt score = i := by
  by_contra hne
  have hPass : ∀ j, j ≠ fallbackReport dflt score → 0 < score (fallbackReport dflt score,j) :=
    (selectAccepted_spec Finset.univ (fun b => ∀ j, j ≠ b → 0 < score (b,j)) dflt
      ⟨i,Finset.mem_univ i,hPos⟩).2
  have hpos := hPos _ hne
  have hneg := hPass i (fun he => hne he.symm)
  linarith only [hpos,hneg,hAnti (fallbackReport dflt score)]

/-- The finite controller for a prescribed fractional switching tree.
Only the sample counts and terminal confidence thresholds depend on the
target error. -/
def deploy (count : ℕ → ℕ) (fallback : List A) (default : H) (threshold : ℝ) :
    TreeControllerPlan H A where
  path := t.topology.path
  action := t.topology.action
  count := count
  depthBound := (Finset.univ : Finset H).sup fun i => (t.topology.path i).length
  countBound := t.topology.nodes.sup count
  fallback := fallback
  initialAction := a₀
  branch := t.topology.chooseBranch
  verify := t.topology.verifyLeaf threshold
  reportFallback := fallbackReport default
  measurable_branch := t.topology.measurable_chooseBranch
  measurable_verify := t.topology.measurable_verifyLeaf threshold
  measurable_reportFallback := measurable_fallbackReport default

variable (count : ℕ → ℕ) (fallback : List A) (default : H) (threshold : ℝ)

theorem deploy_depth (i : H) :
    (t.topology.path i).length ≤ (t.deploy count fallback default threshold).depthBound := by
  change (t.topology.path i).length ≤ (Finset.univ : Finset H).sup (fun j => (t.topology.path j).length)
  exact Finset.le_sup (f := fun j => (t.topology.path j).length) (Finset.mem_univ i)

theorem deploy_count (i : H) {k : ℕ} (hk : k < (t.topology.path i).length) :
    count ((t.deploy count fallback default threshold).node i k) ≤
      (t.deploy count fallback default threshold).countBound := by
  change count (((t.topology.path i)[k]?).getD 0) ≤ t.topology.nodes.sup count
  rw [getElem?_pos (t.topology.path i) k hk]
  exact Finset.le_sup (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
    List.mem_toFinset.mpr (List.getElem_mem hk)⟩)

end AdaptiveTree

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y)

/-- A uniform contraction for *all* distinguishing triples, including
the specific ancestor dictated by a tree's topology. -/
theorem exists_affinity_of_distinguishing :
    ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧ ∀ i j a, M.law i a ≠ M.law j a →
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q := by
  classical
  let I := {p : H × H × A // M.law p.1 p.2.2 ≠ M.law p.2.1 p.2.2}
  let ρ (x : I) := CausalPolicy.halfAffinity (M.law x.val.1) (M.law x.val.2.1) x.val.2.2
  have h (x : I) : ρ x < 1 := by
    obtain ⟨hle,heq⟩ := CausalPolicy.halfAffinity_le_one _ _ _
      (M.absolutelyContinuous x.val.1 x.val.2.1 x.val.2.2)
      (M.absolutelyContinuous x.val.2.1 x.val.1 x.val.2.2)
    exact lt_of_le_of_ne hle fun he => x.property (heq he)
  let q := max (ENNReal.ofReal (1/2)) ((Finset.univ : Finset I).sup ρ)
  refine ⟨q,(ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (le_max_left _ _),?_,?_⟩
  · apply max_lt
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    · exact (Finset.sup_lt_iff (show (⊥:ℝ≥0∞) < 1 by simp)).mpr (fun i _ => h i)
  · intro i j a hia
    exact (Finset.le_sup (f := ρ) (Finset.mem_univ (⟨(i,j,a),hia⟩ : I))).trans (le_max_right _ _)

variable {R : Type u} [MeasurableSpace R]

/-- Each candidate wrong branch is a finite history event where an
earlier separating block supplies at least the requested probe budget. -/
theorem traversal_pairwise_branch_error {a₀ : A} (t : AdaptiveTree M.divergence a₀)
    (p : CausalPolicy R Y A) (count : ℕ → ℕ) (probe : ℕ) (hc : ∀ v, probe ≤ count v)
    {q : ℝ≥0∞} (hq : q ≤ 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a → CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q)
    (i j : H) (k : ℕ) (hEq : (t.topology.path i).take k = (t.topology.path j).take k)
    (hNe : (t.topology.path i).take (k+1) ≠ (t.topology.path j).take (k+1)) :
    let samples := routeSamples t.topology.action count ((t.topology.path i).take k)
    let act := listedSchedule a₀ samples
    let n := samples.length
    p.historyLaw (M.law i) n (p.followedSchedule act n ∩
      {x | p.logLikelihood (M.law i) (M.law j) n x ≤ 0}) ≤ q^probe := by
  classical
  dsimp only
  obtain ⟨u,hu,hd⟩ := (t.observable i j).exists_distinguishing_in_prefix k hEq hNe
  let samples := routeSamples t.topology.action count ((t.topology.path i).take k)
  let act := listedSchedule a₀ samples
  let a := t.topology.action u
  have hCount : probe ≤ ((Finset.range samples.length).filter fun k => act k = a).card := by
    change probe ≤ ((Finset.range samples.length).filter fun k => listedSchedule a₀ samples k = a).card
    exact ((hc u).trans (routeSamples_count_ge_of_mem _ _ _ hu)).trans_eq
      (listedSchedule_filter_card a₀ a samples).symm
  have hAff' : CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q :=
    hAff i j a ((M.divergence_pos_iff a i j).mp hd)
  have h := p.historyLaw_scheduled_branch_error_le_pow (M.law i) (M.law j)
    (M.absolutelyContinuous i j) (M.absolutelyContinuous j i) act samples.length a
    ((p.measurableSet_followedSchedule _ _).inter
      (measurableSet_le (p.measurable_logLikelihood _ _ _) measurable_const))
    Set.inter_subset_left (fun _ hx => hx.2)
  refine h.trans ?_
  exact (pow_le_pow_left' hAff' _).trans (pow_le_pow_right_of_le_one' hq hCount)

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
