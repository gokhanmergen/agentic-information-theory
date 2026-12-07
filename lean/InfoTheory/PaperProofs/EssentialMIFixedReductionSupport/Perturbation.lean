import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.LeftRightNhds

/-! Positive finite-law approximation for a finite family of deterministic quantizers. -/

open InfoTheory Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private noncomputable def mixWeight (t : ℝ) : ℝ := min (max t 0) 1

private theorem mixWeight_nonneg (t : ℝ) : 0 ≤ mixWeight t :=
  le_min (le_max_right _ _) zero_le_one

private theorem mixWeight_le_one (t : ℝ) : mixWeight t ≤ 1 := min_le_right _ _

private theorem continuous_mixWeight : Continuous mixWeight :=
  (continuous_id.max continuous_const).min continuous_const

private noncomputable def positivePerturbation {X : Type*} [Fintype X] [Nonempty X]
    (P : ProbDist X) (t : ℝ) : ProbDist X where
  pmf := fun x => (1 - mixWeight t) * P.pmf x + mixWeight t * ProbDist.uniform.pmf x
  nonneg := fun x =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr (mixWeight_le_one t)) (P.nonneg x))
      (mul_nonneg (mixWeight_nonneg t) (ProbDist.uniform.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one,
      (ProbDist.uniform : ProbDist X).sum_one]
    ring

private theorem positivePerturbation_zero {X : Type*} [Fintype X] [Nonempty X] (P : ProbDist X) :
    positivePerturbation P 0 = P := by
  cases P
  simp [positivePerturbation, mixWeight]

private theorem positivePerturbation_pmf_pos {X : Type*} [Fintype X] [Nonempty X]
    (P : ProbDist X) {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) :
    0 < (positivePerturbation P t).pmf x := by
  have hweight : mixWeight t = t := by
    unfold mixWeight
    rw [max_eq_left ht.1.le, min_eq_left ht.2.le]
  have hU : 0 < (ProbDist.uniform : ProbDist X).pmf x := by
    change 0 < 1 / (Fintype.card X : ℝ)
    exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)
  change 0 < (1 - mixWeight t) * P.pmf x + mixWeight t * ProbDist.uniform.pmf x
  rw [hweight]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (P.nonneg x))
    (mul_pos ht.1 hU)

private theorem continuous_perturbation_pmf {X : Type*} [Fintype X] [Nonempty X]
    (P : ProbDist X) (x : X) : Continuous (fun t => (positivePerturbation P t).pmf x) := by
  change Continuous (fun t => (1 - mixWeight t) * P.pmf x + mixWeight t * ProbDist.uniform.pmf x)
  exact ((continuous_const.sub continuous_mixWeight).mul continuous_const).add
    (continuous_mixWeight.mul continuous_const)

private theorem continuous_entropy_summand : Continuous negPLogP := by
  have h : negPLogP = fun p : ℝ => -(max p 0 * Real.log (max p 0)) / Real.log 2 := by
    funext p
    unfold negPLogP log2
    by_cases hp : p ≤ 0
    · simp [hp]
    · simp only [ite_eq_right hp, max_eq_left (le_of_lt (lt_of_not_ge hp))]
      ring
  rw [h]
  exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _

private theorem continuous_entropy_of_pmf {X : Type*} [Fintype X]
    (P : ℝ → ProbDist X) (h : ∀ x, Continuous (fun t => (P t).pmf x)) :
    Continuous (fun t => shannonEntropy (P t)) := by
  unfold shannonEntropy
  exact continuous_finsetSum _ (fun x _ => continuous_entropy_summand.comp (h x))

private theorem continuous_mutualInfo_of_pmf {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ℝ → ProbDist (X × Y)) (h : ∀ xy, Continuous (fun t => (P t).pmf xy)) :
    Continuous (fun t => mutualInfo (P t)) := by
  have hfst (x : X) : Continuous (fun t => (P t).fst.pmf x) :=
    continuous_finsetSum _ (fun y _ => h (x,y))
  have hsnd (y : Y) : Continuous (fun t => (P t).snd.pmf y) :=
    continuous_finsetSum _ (fun x _ => h (x,y))
  unfold mutualInfo
  exact ((continuous_entropy_of_pmf _ hfst).add
    (continuous_entropy_of_pmf _ hsnd)).sub (continuous_entropy_of_pmf _ h)

private theorem continuous_map_pmf {X A : Type*} [Fintype X] [Fintype A]
    (P : ℝ → ProbDist X) (h : ∀ x, Continuous (fun t => (P t).pmf x)) (f : X → A) (a : A) :
    Continuous (fun t => ((P t).map f).pmf a) := by
  classical
  change Continuous (fun t => ∑ x, if f x = a then (P t).pmf x else 0)
  apply continuous_finsetSum
  intro x _
  by_cases hx : f x = a
  · simpa only [ite_eq_left hx] using h x
  · simp only [ite_eq_right hx]
    exact continuous_const

/-- An upper bound on the least loss among finitely many fixed quantizers, proved
for strictly positive joint laws, extends to all laws with positive information. -/
theorem exists_quantizer_bound_of_positive_pmf
    {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty (X × Y)]
    (S : Finset (X → A)) (C : ℝ) (P : ProbDist (X × Y)) (hP : 0 < mutualInfo P)
    (hpositive : ∀ Q : ProbDist (X × Y), (∀ xy, 0 < Q.pmf xy) → 0 < mutualInfo Q →
      ∃ f ∈ S, mutualInfo Q - mutualInfo (Q.map (fun xy => (f xy.1, xy.2))) ≤ C * mutualInfo Q) :
    ∃ f ∈ S, mutualInfo P - mutualInfo (P.map (fun xy => (f xy.1, xy.2))) ≤ C * mutualInfo P := by
  classical
  by_contra! hbad
  let Q := positivePerturbation P
  have hpmf := continuous_perturbation_pmf P
  have hI : Tendsto (fun t => mutualInfo (Q t)) (𝓝[>] 0) (𝓝 (mutualInfo P)) := by
    have h := (continuous_mutualInfo_of_pmf Q hpmf).continuousWithinAt (s := Ioi 0) (x := 0)
    simpa only [ContinuousWithinAt, Q, positivePerturbation_zero] using h
  have hQpos : ∀ᶠ t in 𝓝[>] 0, 0 < mutualInfo (Q t) :=
    tendsto_const_nhds.eventually_lt hI hP
  have hsim : ∀ᶠ t in 𝓝[>] 0, ∀ f ∈ S,
      C * mutualInfo (Q t) < mutualInfo (Q t) - mutualInfo ((Q t).map (fun xy => (f xy.1, xy.2))) := by
    apply (Filter.eventually_all_finset S).2
    intro f hf
    let g := fun (xy : X × Y) => (f xy.1, xy.2)
    have hIf : Tendsto (fun t => mutualInfo ((Q t).map g)) (𝓝[>] 0)
        (𝓝 (mutualInfo (P.map g))) := by
      have h := (continuous_mutualInfo_of_pmf (fun t => (Q t).map g)
        (continuous_map_pmf Q hpmf g)).continuousWithinAt (s := Ioi 0) (x := 0)
      simpa only [ContinuousWithinAt, Q, positivePerturbation_zero] using h
    exact (hI.const_mul C).eventually_lt (hI.sub hIf) (hbad f hf)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ 0 < mutualInfo (Q t) ∧
      ∀ f ∈ S, C * mutualInfo (Q t) < mutualInfo (Q t) -
        mutualInfo ((Q t).map (fun xy => (f xy.1, xy.2))) := ht.and (hQpos.and hsim)
  obtain ⟨t, ht', htI, hstrict⟩ := hex.exists
  obtain ⟨f, hf, hle⟩ := hpositive (Q t) (positivePerturbation_pmf_pos P ht') htI
  exact (not_lt_of_ge hle) (hstrict f hf)

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms ``exists_quantizer_bound_of_positive_pmf
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in exists_quantizer_bound_of_positive_pmf"

end InfoTheory.PaperProofs.EssentialMIFixedReduction
