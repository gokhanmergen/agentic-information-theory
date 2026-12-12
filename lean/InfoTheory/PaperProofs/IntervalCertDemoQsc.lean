import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.TwoValued
import InfoTheory.PaperProofs.IntervalCertDemoQscSupport.Cert

/-!
# Interval-certificate demo: two-valued QSC hypercontractivity, Theorem 3(b), Case A

Parameters `m = 3`, `λ = -1/2`, `p = 29/20`, `q = 161/50`.

* `phi_witness_gt`: the witness value `Φ(f*) > 1.007253` for `f* = (2155/10000, 5354/10000, 1)`,
  written out (`T_λ f* = (7677/10000, 60775/100000, 37545/100000)`, uniform power means);
* `rw_one_third_lt`: the two-point function of eq. (Rw) satisfies `R_{1/3}(t) < 1.008` for all
  `t ∈ [0, 1]` (a box certificate with 144 cells, stated for the paper's `Rw`).

The full numerical hypothesis of `theorem3b_of_bounds` (`R_{k/3} ≤ U < Φ(f*)` for `k = 1, 2`)
needs about 3200 cells with the natural interval extension (margin `≈ 1.5e-5`), which is beyond the
build budget of a demo; see `scripts/interval_cert_examples/qsc_theorem3b_case_a.json`.
Generated part: `scripts/interval_cert_examples/qsc_case_a_demo.json`.
-/

namespace InfoTheory.PaperProofs.IntervalCertDemoQsc

open InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
open InfoTheory.PaperProofs.IntervalCertDemoQscSupport.Cert

/-- `Φ(f*) > 1.007253` at the Case A witness, in expanded form. -/
theorem phi_witness_gt : (1007253 / 1000000 : ℝ) < phiWitness.F := phiWitness.main

/-- `R_{1/3}(t) < 1.008` on `[0, 1]` for the paper's `Rw` at Case A parameters. -/
theorem rw_one_third_lt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Rw (-1/2) (29/20) (161/50) (1/3) t < 1008 / 1000 := by
  have h := rOneThird.main t h0 h1
  have e1 : (-1/2 : ℝ) * t + (1 - -1/2) * (1/3 * t + (1 - 1/3)) = 1 := by ring
  have e2 : (-1/2 : ℝ) + (1 - -1/2) * (1/3 * t + (1 - 1/3)) = 1/2 * t + 1/2 := by ring
  unfold Rw
  rw [e1, e2, Real.one_rpow]
  unfold rOneThird.F at h
  norm_num at h ⊢
  exact h

end InfoTheory.PaperProofs.IntervalCertDemoQsc

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.IntervalCertDemoQsc.phi_witness_gt,
      ``InfoTheory.PaperProofs.IntervalCertDemoQsc.rw_one_third_lt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
