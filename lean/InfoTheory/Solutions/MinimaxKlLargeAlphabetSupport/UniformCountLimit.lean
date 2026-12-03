import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.PoissonTransfer
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Lean.Util.CollectAxioms

/-! # Count limits for the uniform-support lower test -/

open Filter
open scoped Topology

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

/-- The test with sample size `6*m` and support size `5*m` has Poisson
intensity `6/5` in the limit. -/
theorem uniformTest_binomialCountMass_tendsto (j : ℕ) :
    Tendsto (fun m : ℕ => binomialCountMass (6 * m) (1 / (5 * (m : ℝ))) j)
      atTop (𝓝 (poissonCountMass (6 / 5) j)) := by
  have hs : Tendsto (fun m : ℕ => 6 * m) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    omega
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * ((6 / 5 : ℝ) / n)) atTop (𝓝 (6 / 5)) := by
    refine (tendsto_const_nhds (x := (6 / 5 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have h :=
    (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j hnp).comp hs
  change Tendsto (fun m : ℕ => binomialCountMass (6 * m) ((6 / 5 : ℝ) / (6 * m : ℕ)) j)
    atTop (𝓝 (poissonCountMass (6 / 5) j)) at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  congr 1
  push_cast
  field_simp

/-- The probability that a fixed support symbol is unseen in the uniform test. -/
theorem uniformTest_absence_tendsto :
    Tendsto (fun m : ℕ => (1 - 1 / (5 * (m : ℝ))) ^ (6 * m))
      atTop (𝓝 (Real.exp (-(6 / 5)))) := by
  simpa [binomialCountMass, poissonCountMass] using uniformTest_binomialCountMass_tendsto 0

run_cmd do
  for decl in [`uniformTest_binomialCountMass_tendsto, `uniformTest_absence_tendsto] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "Nonstandard axioms in {decl}: {axioms}"

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
