module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentDeviations
public import Mathlib.Data.List.Sort

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

namespace CausalTrace

universe u

variable {Ω : Type*} {R Y : Type u} {A : Type*}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

/-- A measurable actionwise almost-sure property holds for the actual
next observation of an adaptive causal policy. -/
theorem ae_action_observation (tr : CausalTrace Ω R Y) (p : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : tr.HasCausalLaw μ p P)
    (S : Set (A × Y)) (hS : MeasurableSet S) (hRow : ∀ a, ∀ᵐ y ∂P a, (a,y) ∈ S)
    (n : ℕ) :
    ∀ᵐ ω ∂μ, (p.next n (tr.atTime n ω),(tr.atTime (n+1) ω).2) ∈ S := by
  let g : Ω → CausalHistory R Y n × Y := tr.atTime (n+1)
  let f (v : CausalHistory R Y n × Y) : A × Y := (p.next n v.1,v.2)
  have hf : Measurable f := ((p.next_measurable n).comp measurable_fst).prodMk measurable_snd
  have hPre : MeasurableSet (f ⁻¹' S) := hS.preimage hf
  have hmap : ∀ᵐ v ∂μ.map g, v ∈ f ⁻¹' S := by
    change ∀ᵐ v ∂μ.map (tr.atTime (n+1)), v ∈ f ⁻¹' S
    rw [hLaw.step_law n]
    apply Measure.ae_compProd_of_ae_ae hPre
    exact ae_of_all _ fun h => hRow (p.next n h)
  have h := (ae_map_iff (tr.measurable_atTime (n+1)).aemeasurable hPre).mp hmap
  filter_upwards [h] with ω hω
  change (p.next n (g ω).1,(g ω).2) ∈ S at hω
  rw [show (g ω).1 = tr.atTime n ω from tr.coherent n ω] at hω
  exact hω

end CausalTrace

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- A transverse edge among removed actions always points to a lower
peeling rank, regardless of whether the core is empty. -/
theorem exists_launchPeeling_rank :
    ∃ rank : B.support → ℕ, ∀ a b : B.support,
      a ∉ B.core → b ∉ B.core → B.transverseEdge a b → rank b < rank a := by
  classical
  let S : Finset B.support := Finset.univ
  let e := B.transverseEdge
  have hExists (a : B.support) (ha : a ∉ B.core) : ∃ n, a ∉ peelingStage e S n :=
    ⟨S.card,ha⟩
  let rank (a : B.support) := if ha : a ∉ B.core then Nat.find (hExists a ha) else 0
  refine ⟨rank,?_⟩
  intro a b ha hb hEdge
  have hDrop (x : B.support) (hx : x ∉ B.core) : x ∉ peelingStage e S (rank x) := by
    simpa only [rank,dif_pos hx] using Nat.find_spec (hExists x hx)
  have hAlive (x : B.support) (hx : x ∉ B.core) (n : ℕ) (hn : n < rank x) :
      x ∈ peelingStage e S n := by
    have hh : n < Nat.find (hExists x hx) := by simpa only [rank,dif_pos hx] using hn
    exact not_not.mp (Nat.find_min (hExists x hx) hh)
  by_contra! ho
  have hpos : 0 < rank a := by
    by_contra! hz
    have h := hDrop a ha
    rw [show rank a = 0 by omega] at h
    exact h (Finset.mem_univ a)
  let n := rank a-1
  have he : n+1 = rank a := by dsimp only [n]; omega
  have han : n < rank a := by omega
  have hbn : n < rank b := by omega
  apply hDrop a ha
  rw [← he]
  exact mem_peelSinks.mpr ⟨hAlive a ha n han,b,hAlive b hb n hbn,hEdge⟩

/-- There is a list of exactly the removed actions in cleanup order.
An action later in the list has no transverse edge to an earlier one. -/
theorem exists_launchNoncore_order :
    ∃ order : List B.support, order.Nodup ∧
      (∀ a : B.support, a ∈ order ↔ a ∉ B.core) ∧
      order.Pairwise (fun a b => ¬ B.transverseEdge b a) := by
  classical
  obtain ⟨rank,hRank⟩ := B.exists_launchPeeling_rank
  let S : Finset B.support := Finset.univ \ B.core
  let order := S.toList.mergeSort (fun a b => decide (rank b ≤ rank a))
  have hp : order.Perm S.toList := List.mergeSort_perm _ _
  have hMem (a : B.support) : a ∈ order ↔ a ∉ B.core := by
    rw [hp.mem_iff,Finset.mem_toList,Finset.mem_sdiff]
    simp
  refine ⟨order,hp.nodup_iff.mpr S.nodup_toList,hMem,?_⟩
  have hSort : order.Pairwise (fun a b => rank b ≤ rank a) := by
    simpa [order] using List.pairwise_mergeSort
      (le := fun a b : B.support => decide (rank b ≤ rank a))
      (fun a b c => by simpa using (fun hab hbc => (le_trans hbc hab : rank c ≤ rank a)))
      (fun a b => by simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total (rank b) (rank a)) S.toList
  apply List.pairwise_iff_getElem.mpr
  intro k l hk hl hkl hEdge
  have ha := (hMem order[k]).mp (List.getElem_mem hk)
  have hb := (hMem order[l]).mp (List.getElem_mem hl)
  exact (not_lt_of_ge ((List.pairwise_iff_getElem.mp hSort) k l hk hl hkl)) (hRank _ _ hb ha hEdge)

theorem reward_zero_ae_of_no_edge (b a : B.support) (hba : b ≠ a)
    (hEdge : ¬ B.transverseEdge b a) :
    ∀ᵐ y ∂M.law i b.val, B.reward b.val a y = 0 := by
  have hVar := le_antisymm
    (le_of_not_gt fun hp => hEdge ⟨hba,hp⟩) (variance_nonneg _ _)
  have hMean : (∫ y, B.reward b.val a y ∂M.law i b.val) = 0 := by
    simp [B.reward_mean a b,Ne.symm hba]
  simpa only [hMean] using ae_eq_integral_of_variance_eq_zero (B.reward_memLp a b.val) hVar

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "policy" => FiniteController.policy (p) seed

/-- On one common full-measure launch event, any sampled support action
with no edge to a distinct coordinate preserves that coordinate. -/
theorem launchCoordinate_ae_preserved (a b : B.support) (hba : b ≠ a)
    (hEdge : ¬ B.transverseEdge b a) :
    ∀ᵐ ω ∂B.launchPrefixLaw start st q L i, ∀ n,
      B.launchAction start st q L n ω = b.val →
        B.launchCoordinate start st q L a (n+1) ω = B.launchCoordinate start st q L a n ω := by
  classical
  let S : Set (A × Y) := {z | z.1 = b.val → B.reward b.val a z.2 = 0}
  have hSm : MeasurableSet S := by
    have he : S = ({z : A × Y | z.1 = b.val})ᶜ ∪ {z : A × Y | B.reward b.val a z.2 = 0} := by
      ext z
      simp only [S,mem_union,mem_compl_iff,mem_ofPred_eq,imp_iff_not_or]
    rw [he]
    exact (measurableSet_singleton _ |>.preimage measurable_fst).compl.union
      ((measurableSet_singleton (0:ℝ)).preimage ((B.reward_measurable a b.val).comp measurable_snd))
  have hRow (c : A) : ∀ᵐ y ∂M.law i c, (c,y) ∈ S := by
    by_cases h : c = b.val
    · subst c
      exact (B.reward_zero_ae_of_no_edge b a hba hEdge).mono fun _ hy _ => hy
    · exact ae_of_all _ fun _ hc => (h hc).elim
  have h := ae_all_iff.mpr fun n => (tr).ae_action_observation policy (M.law i)
    (B.launchPrefixLaw_hasCausalLaw start st q L i) S hSm hRow n
  filter_upwards [h] with ω hw n hn
  have hZ := hw n
  change B.launchAction start st q L n ω = b.val →
    B.reward b.val a ((tr).atTime (n+1) ω).2 = 0 at hZ
  rw [B.launchCoordinate_eq_reward start st q L,B.launchCoordinate_eq_reward start st q L,
    (tr).cumulativeReward_eq_sum,(tr).cumulativeReward_eq_sum,Finset.sum_range_succ]
  change _ + (_ + B.reward ((policy).next n ((tr).atTime (n+1) ω).1) a
    ((tr).atTime (n+1) ω).2) = _
  rw [(tr).coherent]
  change _ + (_ + B.reward (B.launchAction start st q L n ω) a ((tr).atTime (n+1) ω).2) = _
  rw [hn,hZ hn,add_zero]

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.ae_action_observation,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchPeeling_rank,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchNoncore_order,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.reward_zero_ae_of_no_edge,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoordinate_ae_preserved]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
