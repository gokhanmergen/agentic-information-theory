import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm3
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.InnerCode
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Len2
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Tensorization
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm1B
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.InnerCodes

/-!
# Lean proofs for "Improved Upper and Lower Bounds on the Zero-Error List-of-3 Capacity of the
4/3 Channel and (b, 4)-Hashing"

Kernel-checked proofs of results of `paper/perfect-hashing-four-capacity/main.tex`, stated for
the frozen catalog objects `IsFourHashCode` and `fourHashRate` (`R₄` as a `limsup`, written as
the `sInf` of eventual upper bounds) of `InfoTheory.Problems.PerfectHashingFourCapacity`.
The coupling machinery (channel `W_{1/4}^{⊗ m}` on the prefix `{0, …, m-1}`, posterior law
`pXY`, column frequencies `colFreq`) is that of `InfoTheory.Solutions.PerfectHashingFourCapacity`.

Lemmas 1–4 and Theorem 1 are proved for every integer `b ≥ 4` (`(b, 4)`-hash codes
`IsB4HashCode`, rate `b4HashRate`, which are the catalog objects at `b = 4` by `rfl`); the original
`b = 4` proofs on the catalog objects are kept.  Paper theorem numbers below are the paper's
(Thm 2 = label `thm:tensorization`, Thm 3 = label `thm:mrrw1`, Thm 4 = label `thm:lower_bound`).

| paper | Lean |
|---|---|
| `(b,4)`-hash codes and `R_(b,4)`; equal to the catalog objects at `b = 4` | `IsB4HashCode`, `b4HashRate`, `isB4HashCode_four`, `b4HashRate_four` |
| Lemma 1, every `b ≥ 4` | `lemma1` |
| Lemma 2, every `b ≥ 4` (prefix `S`): (1), (2) | `GenB.lemma2B_symm`, `GenB.lemma2B_marginal`, `GenB.lemma2B_collision` |
| Lemma 3, every `b ≥ 4`: identity, (1), (2) | `GenB.lemma3B_identity`, `GenB.lemma3B_ind`, `GenB.lemma3B_sep` |
| Lemma 3 proof: identity `(x - Q_{sep,b}(x))(1-2x) = φ_{sep,b}(x)` | `GenB.QsepB_sub_identity` |
| Lemma 4, every `b ≥ 4` (+ equality at `u_b`) | `GenB.lemma4B_ind`, `GenB.lemma4B_sep`, `GenB.lemma4B_uniform` |
| Lemma 4 proof: eq. (bivariate_tangent), `P₀(4+t)`, `P₁(4+t)` | `GenB.phiSepB_tangent_identity`, `GenB.P0_shift`, `GenB.P1_shift` |
| Thm 1, every `b ≥ 4`: `R_(b,4) ≤ R^cc_(b,4)`; `R^cc_(4,4) = 9 log₂3/(8(3 log₂3+1))` | `GenB.theorem1B`, `GenB.rccB_four` |
| Table II, column `R^cc_(b,4)`, `b = 4..8` | `GenB.table2_rcc` |
| Lemma 1 at `b = 4` | `lemma1_b4` |
| Lemma 2 at `b = 4` (prefix `S`), parts (1), (2) | `lemma2_symm`, `lemma2_marginal`, `lemma2_collision` |
| Lemma 3 at `b = 4`: identity, (1), (2) | `lemma3_identity`, `lemma3_ind`, `lemma3_sep` |
| Lemma 4 at `b = 4` (+ equality at `u₄`) | `lemma4_ind`, `lemma4_sep`, `lemma4_uniform` |
| Thm 1 at `b = 4`: `R₄ ≤ 9 log₂3/(8(3 log₂3+1)) < 0.309838 < 6/19` | `theorem1_b4`, `theorem1_b4_numeric` |
| Thm 2, eq. (tensor_ineq), every `b ≥ 4`, `k`, law `q` on `[b]^k` | `tensorization_ineq` |
| Thm 2, eq. (channel_opt) (finite `U`, uniform `X`), additive and ratio forms | `channel_opt`, `channel_opt_ratio` |
| Thm 2, equality for `W_{1/b}^{⊗ k}` (`I = k((b-2)/b) log₂(b-1)`) | `channel_opt_equality`, `channel_opt_equality_ratio` |
| Thm 2 proof: single-letter `F_b ≤ 0` on `Δ_b`; one-dimensional `h_b ≤ 0` on `[1/b, 1]` | `Tensorization.single_letter`, `Tensorization.hT_nonpos` |
| Lemma 5 (`Δ(C)` via `topTwo p = max_{a≠b}(p_a+p_b) = p_(1)+p_(2)`) | `lemma5` (+ `excess_mem`) |
| Aaltonen's `q = 4` MRRW1 bound (cited, eq. (mrrw1)) | hypothesis `MRRW1Bound4` |
| Thm 3: `R₄ ≤ 0.309011` (given `MRRW1Bound4`) | `theorem3` |
| Thm 3 numerics: `R_MRRW1(δ₀) < 0.30900909`, `λ`, `g₀(Δ₀) < 0.30901065` | `theorem3_numerics` |
| Thm 3 coordinate Lagrangian bound on `Δ₄` | `lagrangian_bound` |
| Lemma 6 (any distribution `P` on `[4]^ℓ`): `π(P) < 1`, `R₄ ≥ (1/(3ℓ)) log₂(1/(1-π(P)))` | `lemma6` |
| Lemma 6, uniform `P` on a code: `π = #(ordered separated 4-tuples)/M⁴` | `piSep_codeDist` |
| Egorychev–Falikman (van der Waerden) theorem (cited) | hypothesis `VanDerWaerdenBound` |
| Prop 1 (length-2 barrier, uniform marginals) | `prop1_len2_barrier` |
| Thm 4 (1): the nine lines form a maximal partial spread missing `{9,11,20,22}` | `theorem4_lines` |
| Table III rows `A_{8,32}`, `A_{10,32}`: lines (partial spread / not), distinct codewords, `S`, `N = 24 S`, `π`, rate bound and its decimal | `InnerA8.lines`, `InnerA8.countS_eq`, `InnerA8.table3_row`, `InnerA10.lines`, `InnerA10.countS_eq`, `InnerA10.table3_row` |
| Thm 4 (2), (3): distinct codewords, `S = 26840`, `24 S` ordered, `π = 10065/16384`, `R₄ ≥ (1/27) log₂(16384/6319) > 0.05090812` | `theorem4` |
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
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.Tensorization.hT_nonpos,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.isB4HashCode_four,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.b4HashRate_four,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma1,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma2B_symm,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma2B_marginal,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma2B_collision,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma3B_identity,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma3B_ind,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma3B_sep,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.QsepB_sub_identity,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma4B_ind,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma4B_sep,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.lemma4B_uniform,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.phiSepB_tangent_identity,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.hansel_coupling_psiB,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.theorem1B,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.rccB_four,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.GenB.table2_rcc,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA8.lines,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA8.countS_eq,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA8.table3_row,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA10.lines,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA10.countS_eq,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.InnerA10.table3_row,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.Tensorization.single_letter,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.Tensorization.entropy_subadditive,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.tensorization_ineq,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.channel_opt,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.channel_opt_ratio,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.channel_opt_equality,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.channel_opt_equality_ratio,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma5,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.excess_mem,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lagrangian_bound,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem3,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem3_numerics,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.lemma6,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.piSep_codeDist,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem4_lines,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.theorem4,
      ``InfoTheory.PaperProofs.PerfectHashingFourCapacity.prop1_len2_barrier] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
