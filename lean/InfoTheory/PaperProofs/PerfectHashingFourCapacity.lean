import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm3

/-!
# Lean proofs for "Improved Upper and Lower Bounds on the Zero-Error List-of-3 Capacity of the
4/3 Channel and (b, 4)-Hashing"

Kernel-checked proofs of results of `paper/perfect-hashing-four-capacity/main.tex`, stated for
the frozen catalog objects `IsFourHashCode` and `fourHashRate` (`R₄` as a `limsup`, written as
the `sInf` of eventual upper bounds) of `InfoTheory.Problems.PerfectHashingFourCapacity`.
The coupling machinery (channel `W_{1/4}^{⊗ m}` on the prefix `{0, …, m-1}`, posterior law
`pXY`, column frequencies `colFreq`) is that of `InfoTheory.Solutions.PerfectHashingFourCapacity`.

| paper | Lean |
|---|---|
| Lemma 1 at `b = 4` | `lemma1_b4` |
| Lemma 2 at `b = 4` (prefix `S`), parts (1), (2) | `lemma2_symm`, `lemma2_marginal`, `lemma2_collision` |
| Lemma 3 at `b = 4`: identity, (1), (2) | `lemma3_identity`, `lemma3_ind`, `lemma3_sep` |
| Lemma 4 at `b = 4` (+ equality at `u₄`) | `lemma4_ind`, `lemma4_sep`, `lemma4_uniform` |
| Thm 1 at `b = 4`: `R₄ ≤ 9 log₂3/(8(3 log₂3+1)) < 0.309838 < 6/19` | `theorem1_b4`, `theorem1_b4_numeric` |
| Lemma 5 (`Δ(C)` via `topTwo p = max_{a≠b}(p_a+p_b) = p_(1)+p_(2)`) | `lemma5` (+ `excess_mem`) |
| Aaltonen's `q = 4` MRRW1 bound (cited, eq. (mrrw1)) | hypothesis `MRRW1Bound4` |
| Thm 3: `R₄ ≤ 0.309011` (given `MRRW1Bound4`) | `theorem3` |
| Thm 3 numerics: `R_MRRW1(δ₀) < 0.30900909`, `λ`, `g₀(Δ₀) < 0.30901065` | `theorem3_numerics` |
| Thm 3 coordinate Lagrangian bound on `Δ₄` | `lagrangian_bound` |
-/

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

-- Fail the build if any headline theorem uses a non-standard axiom.
run_cmd do
  for result in #[``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma1_b4,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma2_symm,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma2_marginal,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma2_collision,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma3_identity,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma3_ind,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma3_sep,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma4_ind,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma4_sep,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma4_uniform,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.hansel_coupling_psi,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem1_b4,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem1_b4_numeric,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma5,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.excess_mem,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lagrangian_bound,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem3,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem3_numerics] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
