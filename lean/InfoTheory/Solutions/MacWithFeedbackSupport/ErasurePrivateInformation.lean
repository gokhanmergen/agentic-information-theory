import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyLaw

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open InfoTheory.Bridge (dmcPrecomp dmcPrecomp_mutualInfo_eq sum_pmf_mul_comp)

variable {k : ℕ} {U : Type*} [Fintype U]

/-- Exchange a mask average with the average over the auxiliary and the fixed strategy. -/
private theorem weighted_context_sum_comm {A M : Type*} [Fintype A] [Fintype M]
    (p : U → ℝ) (q : U → A → ℝ) (w : M → ℝ) (f : U → A → M → ℝ) :
    (∑ u, p u * ∑ a, q u a * ∑ m, w m * f u a m) =
      ∑ m, w m * ∑ u, p u * ∑ a, q u a * f u a m := by
  simp only [Finset.mul_sum]
  trans ∑ u, ∑ m, ∑ a, p u * (q u a * (w m * f u a m))
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

open Classical in
/-- The first private information is preserved by averaging the compressed, mask-fixed
strategy laws. The first-input law is independent of the second strategy given the auxiliary. -/
theorem half_firstPrivate (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (p : ProbDist U)
    (P₁ P₂ : U → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    firstPrivate (strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k) p P₁ P₂ =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        firstPrivate (strategyChannel W mask.card) p
          (fun u => (P₁ u).map (compressStrategy mask))
          (fun u => (P₂ u).map (compressStrategy mask)) := by
  unfold firstPrivate
  simp_rw [half_strategy_precomp_mutualInfo]
  rw [weighted_context_sum_comm]
  refine Finset.sum_congr rfl fun mask _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  simp_rw [dmcPrecomp_mutualInfo_eq, Bridge.map_comp_eq]
  rfl

open Classical in
/-- The second private information has the same mask average with the first strategy fixed. -/
theorem half_secondPrivate (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (p : ProbDist U)
    (P₁ P₂ : U → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    secondPrivate (strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k) p P₁ P₂ =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        secondPrivate (strategyChannel W mask.card) p
          (fun u => (P₁ u).map (compressStrategy mask))
          (fun u => (P₂ u).map (compressStrategy mask)) := by
  unfold secondPrivate
  simp_rw [half_strategy_precomp_mutualInfo]
  rw [weighted_context_sum_comm]
  refine Finset.sum_congr rfl fun mask _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  simp_rw [dmcPrecomp_mutualInfo_eq, Bridge.map_comp_eq]
  rfl

open Classical in
/-- Mask averaging for the first private-information projection in the frozen law. -/
theorem half_strategyLaw_firstPrivate {u : ℕ} (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    condMutualInfo ((strategyLaw (thinBinary W (1 / 2) (by norm_num) (by norm_num)) p P₁ P₂).map
        (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        condMutualInfo ((strategyLaw W p (fun u => (P₁ u).map (compressStrategy mask))
          (fun u => (P₂ u).map (compressStrategy mask))).map
            (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) := by
  simp_rw [strategyLaw_firstPrivate_eq]
  exact half_firstPrivate W p P₁ P₂

open Classical in
/-- Mask averaging for the second private-information projection in the frozen law. -/
theorem half_strategyLaw_secondPrivate {u : ℕ} (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    condMutualInfo ((strategyLaw (thinBinary W (1 / 2) (by norm_num) (by norm_num)) p P₁ P₂).map
        (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        condMutualInfo ((strategyLaw W p (fun u => (P₁ u).map (compressStrategy mask))
          (fun u => (P₂ u).map (compressStrategy mask))).map
            (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) := by
  simp_rw [strategyLaw_secondPrivate_eq]
  exact half_secondPrivate W p P₁ P₂

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_firstPrivate,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_secondPrivate,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_strategyLaw_firstPrivate,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_strategyLaw_secondPrivate] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
