import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Asymptotic

/-!
# Entropic doubling of exchangeable binary laws

* `projectionEntropy_submodular`, `minimizers_extremal`, and
  `extremal_minimizers_invariant` give the entropy lattice argument.
* `exchangeable_minimizer`, `blockExchangeable_minimizer`, and
  `blockInterval_quotient` give exact searches under permutation symmetry.
* `latent_bounds_of_joint` gives the two approximation inequalities for a finite label.
* `exchangeable_asymptotic_upper` and `sphere_asymptotic_sharp` give the sharp
  coefficient when the doubling dominates the logarithm of the dimension.
-/

open scoped BigOperators Classical

open InfoTheory.Known.Operational InfoTheory.PaperProofs.ShearerGibbsStability

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

open InfoTheory.Problems.EntropicDoublingConstant

/-- The quotient minimization computes the minimum for the original Ruzsa distance. -/
theorem nearestDistance_isLeast {n : ℕ} (P : ProbDist (Word n)) :
    IsLeast {r | ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U = r} (nearestDistance P) := by
  classical
  constructor
  · obtain ⟨W, hW⟩ := minimizers_nonempty P
    exact ⟨uniformSubspace W, uniformSubspace_isUniform W,
      (subspaceCost_eq_ruzsaDist P W).symm.trans hW.cost_eq⟩
  · rintro r ⟨U, ⟨W, hW⟩, rfl⟩
    have he : uniformSubspace W = U :=
      probDist_eq_of_pmf fun x => (uniformSubspace_pmf_finrank W x).trans (hW x).symm
    rw [← he, ← subspaceCost_eq_ruzsaDist]
    exact nearestDistance_le P W

/-- The finite latent comparison expressed directly for a joint law of the word and label. -/
theorem latent_bounds_of_joint {n : ℕ} {T : Type*} [Fintype T] (J : ProbDist (Word n × T)) :
    let w := J.snd
    let K := conditionalRow J
    |nearestDistance J.fst - marginalDistance w K| ≤ latentError w K / 2 ∧
      |doubling J.fst - marginalDoubling w K| ≤ latentError w K := by
  have h : mixture J.snd (conditionalRow J) = J.fst := by
    rw [mixture, taggedLaw_conditionalRow]
  simpa only [h] using And.intro (nearestDistance_latent_bound J.snd (conditionalRow J))
    (doubling_latent_bound J.snd (conditionalRow J))

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``nearestDistance_isLeast,
      ``latent_bounds_of_joint] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
