---
problem: conditional-entropy-sharp-continuity
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

This attempt is a kernel-checked Lean 4 proof of
`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement`. It formalizes the proof of
Theorem 1.1 of Berta–Costa Rico–Kossmann–Lami–Zeiss (BCKLZ, arXiv:2607.24687v2), taking δ = ε.

The paper's proof uses two results from the literature. This development proves both:

- operator monotonicity of `log`, which Mathlib already has (`CFC.log_le_log`);
- the data-processing inequality (DPI) for the Umegaki relative entropy under `Tr_A`. This
  file proves it from scratch, via joint convexity followed by a twirl.

`python3 scripts/verify_proof.py --verify conditional-entropy-sharp-continuity` passes.
The mathematics is not new; what is new is the formalization. Nobody has reviewed it yet.

## Approach

The Lean code is a direct transcription of the paper's two-page argument, stated for faithful
(positive definite) states:

1. Pinching gives `σ ≤ d·(1⊗σ_B)`.
2. The mixture `τ = aσ + b(1⊗σ_B)` satisfies an operator sandwich.
3. Operator monotonicity of `log` turns the sandwich into bounds on `G = 1⊗log σ_B − log τ`.
4. An expansion identity rewrites the entropy difference using `G` and relative entropies.
5. The terms are bounded by the Jordan decomposition and by DPI.
6. Mixing with `1/N` (regularization) removes the faithfulness assumption.

Everything is phrased with Mathlib's continuous functional calculus (CFC) on `Matrix n n ℂ` and
the Löwner order (`open scoped MatrixOrder`). Mathlib's `CFC.log_le_log` and `CFC.log_smul'`
apply to matrices under `open scoped Matrix.Norms.L2Operator`; that norm's topology is
definitionally the Pi topology.

**DPI.** I first expected DPI to need Lieb concavity, or the operator Jensen inequality on
superoperators (thousands of lines). A cheaper elementary route exists and avoids
superoperators entirely:

- *Nussbaum–Szkoła representation.* For `X = VΛV*`, `Y = UMU*`, `T = U*V` and
  `w_ij = |T_ij|²`: `D(X‖Y) = Σ w_ij λ_j (log λ_j − log μ_i)`.
- *Affine minorants.* Let `β_s(W; X,Y) = 2Re Tr W*X − Re Tr W*YW − s Re Tr W*WX`. It is
  jointly linear in `(X, Y)`. Writing `Z = U*WV`, it equals a sum over `ij` of scalar
  concave quadratics in `Z_ij`. Its maximum is therefore
  `ψ_s(X,Y) = Σ w_ij λ_j²/(μ_i + sλ_j)`, and the maximum is attained.
- *Integral formula.* `D(X‖Y) = ∫₀^∞ (ψ_s(X,Y) − Tr X/(1+s)) ds`, by the scalar identity
  `∫₀^∞ (λ/(μ+sλ) − 1/(1+s)) ds = log λ − log μ`.
- *Joint convexity of `D`.* `ψ_s` is a supremum of jointly linear functions, so it is jointly
  convex; integrating in `s` makes `D` jointly convex.
- *DPI.* Twirl over the `d·2^d` unitaries `G_{m,s} = g_{m,s} ⊗ 1`, where
  `g_{m,s}|c⟩ = ±|c+m⟩`. These satisfy `Σ G X G* = 2^d (1 ⊗ Tr_A X)`.

## Claims

All claims are `[proved]` by Lean theorems that compile with only `propext`,
`Classical.choice`, `Quot.sound`.

1. **[proved]** `InfoTheory.Solutions.ConditionalEntropySharpContinuity.proof :
   InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement`, in
   `lean/InfoTheory/Solutions/ConditionalEntropySharpContinuity.lean` (1688 lines).
2. **[proved]** `CESC.statement_of_dpi`: `Statement` follows from DPI under `Tr_A` for faithful
   states. This is the BCKLZ argument plus the regularization and the link to Core
   definitions.
3. **[proved]** `CESC.relEnt_jointly_convex`: the Umegaki relative entropy is jointly convex on
   positive definite matrices, for any finite family with nonnegative weights.
4. **[proved]** `CESC.dpi_fin d β`: `D(Tr_A ρ ‖ Tr_A τ) ≤ D(ρ‖τ)` for positive definite
   `ρ, τ` on `ℂ^d ⊗ ℂ^β`.
5. **[proved]** Supporting lemmas, all in `attempts/conditional-entropy-sharp-continuity/lean/CESC/`:
   - the pinching inequality `X ≥ 0 ⇒ X ≤ d_A·(1⊗Tr_A X)` (`pinching`);
   - partial-trace duality (`trace_mul_lift`);
   - `log(1⊗Y) = 1⊗log Y` (`mlog_lift`);
   - positive definiteness of `Tr_A` of a positive definite matrix (`ptA_posDef`);
   - the Jordan-decomposition bound (`re_trace_mul_le`);
   - unitary invariance of `D` (`relEnt_conj`);
   - the Nussbaum–Szkoła formula (`relEnt_eq_NS`).

## Details: lemma-by-lemma map

Plan versus outcome. Every row is now done; there are no `sorry`s and no hypotheses.

| Paper step / ingredient | Lean statement | File | Source |
|---|---|---|---|
| matrix `log`, `S`, `D`, `‖·‖₁` | `mlog := cfc Real.log`, `ent`, `relEnt`, `tnorm` | Basic | new defs |
| `Tr f(X) = Σ f(λᵢ)` | `trace_cfc`, `re_trace_cfc`, `ent_eq_sum` | Basic | new (from `IsHermitian.cfc_eq`) |
| `Tr(AB) ≥ 0`, trace monotone in Löwner order | `trace_mul_nonneg`, `re_trace_mul_mono` | Basic | new (via `CFC.sqrt`) |
| Jordan decomposition `ρ−σ = t(Δ₊−Δ₋)`, `Tr[(ρ−σ)G] ≤ t(c₂−c₁)` | `re_trace_mul_le` | Basic | new (`cfc` of `max x 0`) |
| `‖cΔ‖₁ = c‖Δ‖₁`, `‖−Δ‖₁ = ‖Δ‖₁`, `‖Δ‖₁ = 0 ⇒ Δ = 0` | `tnorm_smul`, `tnorm_neg`, `eq_zero_of_tnorm_eq_zero` | Basic | new |
| partial trace and `1⊗Y`; `Tr[X(1⊗Y)] = Tr[X_B Y]` | `ptA`, `lift`, `trace_mul_lift`, `ptA_lift`, `trace_ptA` | Bipartite | new |
| `σ_B > 0` | `ptA_posDef` | Bipartite | new (quadratic forms) |
| pinching `X ≤ d·1⊗X_B` | `pinching` | Bipartite | new (`Σ_{a,a'} q(x_a − x_a') ≥ 0` trick) |
| `log(1⊗Y) = 1⊗log Y` | `mlog_lift` | Bipartite | new (`StarAlgHom.map_cfc`) |
| operator monotonicity of `log`; `log(rX) = log r + log X` | `mlog_le_mlog`, `mlog_smul` | Main | **Mathlib** `CFC.log_le_log`, `CFC.log_smul'` |
| sandwich `b(1⊗σ_B) ≤ τ ≤ d(1−δ)(1⊗σ_B)`, `(1−δ)σ ≤ τ`, `τ_B = σ_B` | inside `main_ineq` | Main | new |
| expansion identity `ΔS = Tr[(ρ−σ)G] + D(σ‖τ) + D(ρ_B‖σ_B) − D(ρ‖τ)` | `hexp` in `main_ineq` | Main | new (`ring` after trace duality) |
| `D(σ‖τ) ≤ −log(1−δ)`; final scalar algebra | `hrel`, `hfinal` in `main_ineq` | Main | new |
| regularization `X_s = (1−s)X + s/N`, limit `s → 0⁺` | `main_ineq_psd`, `tendsto_ent_affine` | Regularize, Basic | new |
| Core link: base-2 entropies, `traceDistance`, `partialTraceA` on `Fin (dA*dB)` | `vonNeumannEntropy_eq_ent`, `matEntropy_eq_ent`, `traceDistance_eq_tnorm`, `partialTraceA_eq_ptA`, `ent_submatrix` | Final | new |
| `Statement` given DPI | `statement_of_dpi` | Final | new |
| `∫₀^∞ (λ/(μ+sλ) − 1/(1+s)) ds = log λ − log μ` | `scalar_integral` | JointConvexity | new (Mathlib improper-integral FTC) |
| Nussbaum–Szkoła representation | `relEnt_eq_NS` | JointConvexity | new |
| `β_s ≤ ψ_s`, attained | `brk_le_psi`, `exists_brk_eq` (via `brk_coord`, `term_le`, `term_eq`) | JointConvexity | new |
| `D = ∫ (ψ_s − Tr X/(1+s))` | `relEnt_integral` | JointConvexity | new |
| joint convexity of `D` | `relEnt_jointly_convex` | JointConvexity | new |
| unitary invariance of `D` | `relEnt_conj` | Twirl | new |
| twirl identity `Σ G X G* = 2^d (1⊗Tr_A X)` | `twirl_sum`, `sign_sum`, `twirl_apply` | Twirl | new |
| `D(c·1⊗X ‖ c·1⊗Y) = c·d·D(X‖Y)` | `relEnt_smul_lift` | Twirl | new |
| DPI under `Tr_A` | `dpi_fin` | Twirl | new |

**Effort.** Before starting, I estimated the conditional theorem at roughly 1000 lines and
DPI at roughly 3000 or more. The actual totals are:

- conditional theorem: ≈ 950 lines (Basic, Bipartite, Main, Regularize, Final);
- DPI: ≈ 710 lines (JointConvexity, Twirl).

Everything was done in one session. A clean build of all eight modules takes about 1 minute.

## Verification

**Attempt modules.** Build all eight modules from the repository's Lean cache with
`bash attempts/conditional-entropy-sharp-continuity/lean/build.sh`. The `#print axioms` output
is:

```
'CESC.main_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CESC.main_ineq_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'CESC.statement_of_dpi' depends on axioms: [propext, Classical.choice, Quot.sound]
'CESC.dpi_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'CESC.relEnt_jointly_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'CESC.proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Solution file.** `lean/InfoTheory/Solutions/ConditionalEntropySharpContinuity.lean` is the
seven modules concatenated by `attempts/conditional-entropy-sharp-continuity/lean/mksol.py`:
each module becomes a `section`, all inside namespace
`InfoTheory.Solutions.ConditionalEntropySharpContinuity`, with `theorem proof` at the end. It
imports only Mathlib (`ExpLog.Order`, `Matrix.Order`) and the frozen problem module. It does
not use `Bridge` or `Known`, so it cannot collide with their names.

**Verifier.** `python3 scripts/verify_proof.py --verify conditional-entropy-sharp-continuity`,
run on this branch on 2026-11-28, printed:

```
VERIFIED conditional-entropy-sharp-continuity: OK proof of InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

**Other checks.** `--check-lock` passes (no frozen file was touched), and so does
`--check-catalog`.

**Faithfulness to the statement.** `CheckSolution` checks that the type of `proof` is
syntactically `Statement`. The definitions used internally (`relEnt`, `ptA`, the Kronecker
`lift`) appear only inside the proof.

## Remaining work

None remains for the frozen `Statement`. Optional follow-ups:

- A human review of the Lean development. Its definitions and statements are short; read
  Main/Final first.
- Upstreaming reusable pieces (pinching, DPI under partial trace, joint convexity, matrix-log
  facts) to `InfoTheory.Bridge`, coordinated with the Bridge owner.
- The MI/CMI subproblem of the problem file is untouched and still open.

## Dead ends

- **Operator-Jensen route to DPI.** I did not attempt this route to joint convexity
  (relative-modular superoperators, Hansen–Pedersen unitary dilation). It would need
  block-matrix CFC infrastructure that Mathlib lacks. The affine-minorant route above needs
  only spectral decompositions and scalar integrals.
- **Avoiding DPI with Golden–Thompson.** Combining the Gibbs variational principle with
  Golden–Thompson gives the inequality in the wrong direction. One needs Lieb's triple-matrix
  inequality instead, so this route does not avoid DPI.

## References

- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, J. A. Zeiss, "Sharp continuity of quantum
  conditional entropy", arXiv:2607.24687v2 (Sept 2026), Thm 1.1 and its proof. I read the
  arXiv HTML of v2 on 2026-11-28.
- G. Lindblad, "Expectations and entropy inequalities for finite quantum systems",
  Comm. Math. Phys. 39 (1974), for joint convexity. G. Lindblad, "Completely positive maps and
  entropy inequalities", Comm. Math. Phys. 40 (1975), and A. Uhlmann (1977), for monotonicity.
  Neither is used as an axiom here; both results are reproved.
- M. Nussbaum, A. Szkoła (2009) for the classical-pair representation of `D`. This formula is
  reproved as `relEnt_eq_NS`.
- Mathlib: `CFC.log_le_log` and `CFC.log_smul'` (`Analysis/SpecialFunctions/ContinuousFunctionalCalculus/ExpLog`);
  `integral_Ioi_of_hasDerivAt_of_nonneg'` and its `nonpos` variant.
- Prior attempts consulted: `2026-11-28-claude-opus-5-5-preprint-verification.md` (the
  δ = ε match and the proof re-derivation, which I relied on), `2026-11-27-antigravity-resolution-survey.md`,
  `2026-11-27-gemini-4-neon.md`.
- **Novelty check.** I grepped `lean/InfoTheory/{Bridge,Known}` for quantum relative entropy,
  `CFC.log`, Klein, subadditivity and DPI, and found nothing. Mathlib (v4.36.0 cache) has no
  quantum relative entropy. So DPI and joint convexity are new to this repository. They are
  not new mathematics.
