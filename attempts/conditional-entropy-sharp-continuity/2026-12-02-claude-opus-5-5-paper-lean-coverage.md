---
problem: conditional-entropy-sharp-continuity
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Kernel-checked Lean 4 proofs of the classical continuity upper bounds in the manuscript
`paper/mutual-information-sharp-continuity/main.tex` ("Sharp Continuity Phenomena for Classical
and Quantum Mutual Information"). The paper's upper bounds in Theorem 1 (equal one marginal)
and Theorem 2(1) (general bound and combined bound) are now formal theorems about the Core
definitions. So is the external ingredient the paper cites, the Alhejji–Smith sharp classical
conditional-entropy bound [AS20], with a short self-contained proof, and Theorem 3's binary
MI upper bound `min(1, h(ε)+ε)`. The explicit constructions are formalized as well: Theorem 1
sharpness, the Theorem 2(2) block family, the Theorem 2(3) binary CMI example and the Theorem 3
family, each as exact identities. For Theorem 4 (Parts 1–2), formalized are the lower bounds for exact extremizers, the
attaining pairs (so the minimum TV over exact extremizers equals `ε*_MI(d)`, resp.
`ε*_CMI(d)`), and the gap identity (cmi-mi-gap).

*Update (same day, second campaign).* Also formalized now: Lemma 1, Part 1 (classical
stability reduction, with the paper's constant), Theorem 4 Parts 1–2 as the paper states them
(`ε*` defined by sup/inf over all finite alphabets), Corollary 1, and all classical asymptotic
statements (Theorem 2(2) with an explicit `−24ε/√d`, the `O(ε²)` expansions in Theorem 2(3) and
Theorem 3). Proposition 1 and Table II are certified by an exact/interval script
(`code/certify_prop1_qcmi.py`). On the quantum side (Core `DensityMatrix`, eigenvalue-based
`vonNeumannEntropy`/`traceDistance`, `partialTraceA/B`), Theorem 5(1) and the attaining pair of
Theorem 4 Part 3 are formalized (`QuantumPure`). Not formalized: Lemma 1 Part 2 and the threshold
equality of Theorem 4 Part 3; a plan is in the paper's `REVIEW.md`
("Lean campaign (2026-12-02)"). *Third round:* Theorem 5(2) is formalized
(`QuantumBlock`: `theorem5_block`, `theorem5_block_asymp`), and so is the exact-extremizer
lower bound of Theorem 4 Part 3 (`QuantumSubadd`, `QuantumExtremizer`: `theorem4_qmi_converse`,
`theorem4_qmi_exact`), via subadditivity and Araki–Lieb with equality cases and one explicit test
projection instead of the paper's recovery channel, twirl and interlacing.

No paper statement was found to be false. Numerical searches (code below) found no
counterexample to Theorem 3's bound `min(1, h(ε)+ε)` or to the exact-distance bound of
Theorem 1, eq. (equal-marginal-exact). Lean confirms the latter bound for every
`δ ∈ [0, 1]`, as the paper claims.

## Lean module

`lean/InfoTheory/PaperProofs/MutualInformationSharpContinuity.lean`, with helper modules in
`lean/InfoTheory/PaperProofs/MutualInformationSharpContinuitySupport/` (`Basic`, `Mixture`,
`General`, `Coupling`, `Phi`, `AlhejjiSmith`, `EqualMarginal`, `Binary`, `Sharpness`,
`SatAlgebra`, `SatConverse`, `SatAttain`, and, from the second campaign, `Stability`,
`Thresholds`, `Dichotomy`, `Asymptotics`, `QuantumPure`). The namespace is
`InfoTheory.PaperProofs.MutualInformationSharpContinuity`. All statements are about Core's
`ProbDist`, `tvDistance`, `binaryEntropy`, `log2`, `condEntropy`, `mutualInfo` and
`condMutualInfo`. `d = min(|X|,|Y|)`, and `phi d ε` is the paper's `φ_d(ε)` (`h(ε)+ε log₂(d-1)`
for `ε ≤ 1-1/d`, `log₂ d` otherwise).

Checks: `lake build InfoTheory.PaperProofs.MutualInformationSharpContinuity` passes. There is
no `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern`. `#print axioms` of every
headline theorem gives `[propext, Classical.choice, Quot.sound]`; the module also ends with a
`run_cmd` that fails the build on any other axiom. `lake env leanchecker` exits 0 on the main
module and on each support module.

## Coverage table

| Paper statement | Lean theorem | Status |
|---|---|---|
| [AS20] `\|H(X\|Y)_P - H(X\|Y)_Q\| ≤ φ_{\|X\|}(TV)` (cited, used in Thm 1 Case 1, Thm 2, Thm 3 Case 1) | `alhejjiSmith` | covered (proved from scratch, not assumed) |
| Thm 1, eq. (equal-marginal), CMI, either `P_XZ=Q_XZ` or `P_YZ=Q_YZ` | `theorem1_cmi` | covered (Lean version does not need `ε ≤ 1`) |
| Thm 1, MI version (`P_X=Q_X` or `P_Y=Q_Y`) | `theorem1_mi` | covered |
| Thm 1, eq. (equal-marginal-exact), all `δ ∈ [0,1]` | `theorem1_exact` | covered; the Lean statement drops the paper's hypothesis `\|X\| ≤ \|Y\|` (stronger) |
| Thm 1, sharpness of (equal-marginal) and (equal-marginal-exact) | `theorem1_sharp`, `theorem1_sharp_exact` | covered (trivial `Z`, as in the paper) |
| Thm 2(1), eq. (general-upper), CMI and MI | `theorem2_cmi`, `theorem2_mi` | covered (Lean version holds for `d ≥ 1`) |
| Thm 2(1), eq. (general-upper-combined), CMI and MI | `theorem2_cmi_combined`, `theorem2_mi_combined` | covered |
| Thm 2(1), closed form `min(log d, 2h + ε min(log d, 2log(d-1)))` for `ε ≤ 1-1/d` | `theorem2_combined_closed_form` | covered |
| Thm 2(2), block lower bound (classical-block) | `theorem2_block` | covered (alphabet `Fin k ⊕ Fin (d-k)` of size `d`) |
| Thm 2(2), `k = max(2,⌊√d⌋)`, `≥ 2h(ε) + ε log₂ d − 24ε/√d` (paper's `O(ε/√d)`, now printed with the constant) | `theorem2_block_sqrt` | covered |
| Thm 2(3), binary CMI lower bound (binary-cmi-lower), exact identity and value 1 at `ε = 1/3` | `theorem2_binary_cmi`, `theorem2_binary_cmi_third` | covered (identity for all `ε ∈ [0,1]`; the paper states `[0,1/3]`) |
| Thm 2(3), expansion `2ε log(1/ε) + (2/ln2 - 3)ε + O(ε²)` | `theorem2_binary_cmi_expansion` (`IsBigO` along `𝓝[>] 0`) | covered |
| Thm 3, eq. (binary-mi-upper) `min(1, h(ε)+ε)`, arbitrary `\|Y\|` | `theorem3_upper` | covered |
| Thm 3, family (binary-family-val) | `theorem3_family` | covered, for all `0 < ε ≤ p ≤ 1` |
| Thm 3, expansion (binary-expansion) | `theorem3_expansion` | covered |
| Cor. 1 (small-ε dichotomy) | `cor1_mi_two`, `cor1_mi_ge3`, `cor1_cmi` | covered (`M_d`, `M_d^c` = `miModulus`, `cmiModulus`: suprema over all finite alphabets) |
| Lemma 1, Part 1 (classical stability reduction) | `lemma1_classical` | covered (no `d ≤ \|Y\|`, any `η ≥ 0`) |
| Lemma 1, Part 2 (quantum) | — | not covered |
| Thm 4 Parts 1–2, lower bounds `TV ≥ ε*_MI(d)`, `TV ≥ ε*_CMI(d)` for **exact** extremizers (`I_P = log₂ d`, `I_Q = 0`, `\|X\| = d`) | `theorem4_mi_converse`, `theorem4_cmi_converse` | covered |
| Thm 4 Parts 1–2, eqs. (eps-mi), (eps-cmi) for the sup/inf thresholds | `theorem4_mi_threshold`, `theorem4_cmi_threshold` | covered |
| Thm 4, attaining constructions (`P = I/d`, `Q = ssᵀ`; the `\|Z\| = 2` pair) and exact-extremizer minima | `theorem4_mi_exact`, `theorem4_cmi_exact` (`IsLeast` over pairs on `[d]×[d]`, resp. `[d]×[d]×{0,1}`) | covered for exact extremizers |
| Thm 4, eq. (cmi-mi-gap); strict separation iff `d` non-square | `theorem4_gap`, `theorem4_gap_pos_iff` | covered (as identities about the closed forms) |
| Thm 4 Part 3, lower bound `T ≥ √(1−1/d)` for exact extremizers, and the minimum over exact extremizers on `ℂ^d⊗ℂ^d` | `theorem4_qmi_converse`, `theorem4_qmi_exact` | covered (third round) |
| Thm 4 Part 3, eq. (eps-qmi) as a sup/inf threshold | — | not covered (needs Lemma 1 Part 2) |
| Thm 4 Part 3, attaining pair `(Φ_d, \|00⟩)` | `theorem5_pure_refutation` | covered |
| Prop. 1 (two-qubit QCMI drop) | `code/certify_prop1_qcmi.py` | certified by exact arithmetic (NUMERIC), not Lean |
| Thm 5(1) (pure-state refutation of the full-range BLT extension, all `d ≥ 2`; `d = 2` classical comparison) | `theorem5_pure_refutation`, `theorem5_binary_classical` | covered |
| Thm 5(2) (quantum block-isotropic family): `T = ε`, eq. (quantum-block-val), and eq. (quantum-block-asymp) with remainder in `[−27ε/d, 0]` for `d ≥ 8` | `theorem5_block`, `theorem5_block_asymp` | covered |

## Claims

1. **[proved]** (Alhejji–Smith.) For finite `X` with `|X| ≥ 2`, any finite `Y`, and
   distributions `P, Q` on `X × Y`: `|H(X|Y)_P - H(X|Y)_Q| ≤ φ_{|X|}(TV(P,Q))`.
2. **[proved]** Theorem 1, eqs. (equal-marginal) and (equal-marginal-exact), and the MI version.
3. **[proved]** Theorem 2(1), eqs. (general-upper) and (general-upper-combined), and the MI versions.
4. **[proved]** Theorem 3, eq. (binary-mi-upper).
5. **[proved]** The exact identities behind the constructions: Theorem 1 sharpness (equal
   marginals, `TV = δ`, gap `h(δ)+δ log₂(d-1)` for all `δ ∈ [0,1]`), (classical-block),
   (binary-cmi-lower) first line, and (binary-family-val).
6. **[proved]** (Theorem 4, exact extremizers.) If `|X| = d ≥ 2`, `I(X;Y|Z)_P = log₂ d` and
   `I(X;Y|Z)_Q = 0`, then `TV(P,Q) ≥ 1 - (d+m²+m)/(d(2m+1))` with `m = ⌊√d⌋`. For MI,
   `TV ≥ 1 - m/d - (1-m/√d)²`. Both bounds are attained (`IsLeast`). Also eq. (cmi-mi-gap),
   and strictness iff `d` is not a square.
7. **[proved]** (Lemma 1, Part 1.) If `|X| = d ≥ 2`, `η ≥ 0`, `I(X;Y|Z)_P ≥ log₂ d − η` and
   `I(X;Y|Z)_Q ≤ η`, there are `P̃, Q̃` on `X × (Y ⊔ X) × Z` with `I_{P̃} = log₂ d`, `I_{Q̃} = 0`,
   `TV(P̃, Q̃) ≤ TV(P,Q) + 2(ln 2)η + √(2(ln 2)η)`. Consequently (Theorem 4, Parts 1–2) the
   sup/inf thresholds equal `1 − m/d − (1 − m/√d)²` and `1 − (d+m²+m)/(d(2m+1))`.
8. **[proved]** Corollary 1 and the expansions of Theorems 2(2), 2(3) and 3.
9. **[proved]** (Theorem 5(1).) For `d ≥ 2`, `T(Φ_d, |00⟩) = √(1−1/d) < 1 − d⁻²`,
   `I(A;B)_{Φ_d} = 2 log₂ d`, `I(A;B)_{|00⟩} = 0`, and `2 log₂ d > h(ε) + ε log₂(d²−1)` at
   `ε = √(1−1/d)`. Route: `Σ|λᵢ(A)| = tr B` for `B ⪰ 0`, `B² = A²`; for two pure states
   `A³ = (1−|c|²)A`, so `B = A²/√(1−|c|²)`; strict concavity of `log` for the inequality.

## Details

*Proof route for Claim 1 (`Support/AlhejjiSmith.lean`).* Write
`H(X|Y) = Σ_y G(P(·,y))`, where `G(v) = Σ_x n(v_x) - n(Σ v)` and `n = negPLogP`. `G` is
coordinatewise nondecreasing because `n` has decreasing increments. Split `P = M + A` and
`Q = M + B` with `M = min(P,Q)`; then `G(Q_y) - G(P_y) ≤ G(M_y + B_y) - G(M_y)`. Each map
`m ↦ n(m+β) - n(m) - n(β) = -G₂(m,β)` satisfies the chord bound
`m G₂(T,β) ≤ T G₂(m,β)` (from 1-homogeneity and monotonicity of `G₂`). Hence
`G(M+B) - G(M) ≤ Σ_x (M_x/T) G(B + T e_x)`. Fano bounds each vertex value by
`w φ_d(b/w)`, and Jensen for the concave `φ_d` sums the fibres to `φ_d(TV)`. We did not check
whether this short proof appears in the literature; it is used here only as a formalization
route.

*Claim 2.* Case 1 (`P_XZ = Q_XZ`) uses `I(X;Y|Z) = H(X|Z) - H(X|Y,Z)` and Claim 1. Case 2
(`P_YZ = Q_YZ`) builds the paper's conditional maximal coupling explicitly:
`R(x,x',w) = [x=x'] min(P,Q)(x,w) + (P-Q)_+(x,w)(Q-P)_+(x',w)/D(w)`. It has marginals `P`, `Q`
and `Pr[X≠X'] = TV(P,Q)`. The chain rule then gives `ΔI ≤ H(X|X')`, and Fano (Bridge
`fano_inequality`) finishes. The case `|Y| < |X|` is handled by swapping `X` and `Y`.

*Claim 3.* The coupling proof is formalized as a flag mixture. `P` is the `E`-mixture of
`M = min(P,Q)` and `A = (P-Q)_+`, and `|I(X;Y|Z) - I(X;Y|Z,E)| ≤ H(E) = h(δ)` follows from
submodularity of entropy, which is the paper's eqs. (coupling-step1) and (coupling-step2). The
step `J(A) - J(B) ≤ δ log₂ d` (eq. (coupling-step3)) uses the unnormalized CMI functional.
Monotonicity of `min(log d, 2h(ε)+ε log d)` comes from concavity, as in the paper.

*Claim 4* follows the paper's proof closely: Case 1 uses Claim 1 with `d = 2` and
`1 - h(1/2-ε) ≤ ε` on `[0,1/4]` (concavity plus `h(1/4) ≥ 3/4`, i.e. `27 ≤ 32`). Case 2
telescopes the two-point entropy `H₂`. Property (ii) of the paper (decreasing increments in one
argument) is obtained as subadditivity of `H₂(·, v)` from the chord bound, and (iv) comes from
Jensen. The relabelling `X ↔ 1-X` is done by choosing which of the two symbols plays the
role of `1`.

*Claim 6* follows the paper. Equality `I_P = log₂ d` forces `H(X|Y,Z)_P = 0`, which makes `X`
a function of `(Y,Z)` on the support: strict positivity of the two-point entropy. It also
forces `H(X|Z)_P = log₂ d`, which makes `P_{X|Z=z}` uniform via `D(p‖U) = log₂ d - H(p) = 0`.
`I_Q = 0` gives `Q = Q_{XZ}Q_{YZ}/Q_Z` (Bridge `condMutualInfo_eq_zero_iff`). The paper's
convex-maximization step `f_d(r) ≤ L_m(r)` is replaced by two lemmas. The first is
`∑ tᵢ² ≤ ⌊S⌋ + {S}²` for `tᵢ ∈ [0,1]`, proved by induction with `g(x) = x(1-x)` and fractional
parts. The second is the paper's eq. (affine-gap). Together they give
`(2m+1)∑t² ≤ (∑t)² + m(m+1)`; Cauchy–Schwarz is replaced by AM–GM `√(uw) ≤ (u+w)/2`. For MI the
monotonicity of `S ↦ ⌊S⌋ + {S}²` gives `f_d(1)`.

## Verification

Lean, as described above. Numerical sanity checks (Python and SciPy Nelder–Mead, 300 random
restarts per configuration) were run on Theorem 3's bound for `|X| = 2`, `|Y| ∈ {2,3,4}`, and
on (equal-marginal-exact) for `(d,|Y|,|Z|) ∈ {(2,3,1),(2,2,2),(2,4,1),(3,3,1),(3,4,2)}`. The
largest violation found was `≤ 2·10⁻¹⁴`, i.e. floating-point noise. The checks also confirmed
numerically the per-fibre inequality `H(M+B) - G(M) ≤ φ_d(|B|)` behind Claim 1. These scripts
lived in a scratch directory; they establish nothing beyond the sampled configurations.

## Dead ends

- A direct coupling proof of [AS20] (disagreement flag on the whole pair) only gives
  `h(δ) + δ log₂ d`, not `log₂(d-1)`. The fibrewise vertex argument above was needed instead.
- A crude bound `G(M) ≥ Σ M_x log(|M|/p_x)` in the per-fibre lemma fails near
  `|B| = 1 - 1/d`, so the vertex (extreme-point) reduction is needed there.

## Registration needed for CI

`lean/lakefile.toml` declares a single `lean_lib InfoTheory` with default roots, so plain
`lake build` only builds modules reachable from `lean/InfoTheory.lean`, which imports only
`Core` and `Problems`. CI's leanchecker loop covers only `Known/`, `Bridge/` and `External/`.
To build and kernel-replay these proofs in CI, add a step to `.github/workflows/lean.yml`
analogous to the "supplementary Solutions modules" step:
`lake build InfoTheory.PaperProofs.MutualInformationSharpContinuity` followed by
`lake env leanchecker` on the main module and on each of the 17 modules in
`InfoTheory/PaperProofs/MutualInformationSharpContinuitySupport/`. The main module already ends
with a `run_cmd` axiom check. No edit to the root import file is needed.

## References

- Y. Alhejji, G. Smith, "A tight uniform continuity bound for equivocation," arXiv:1909.00787.
- `paper/mutual-information-sharp-continuity/main.tex` (the manuscript being backed).
- `lean/InfoTheory/Bridge/CoverThomas.lean` (`fano_inequality`, `condMutualInfo_nonneg`),
  `lean/InfoTheory/Bridge/ContinuityAndShearer.lean` (TV lemmas).
