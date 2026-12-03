---
paper: mutual-information-sharp-continuity
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: entropy-inequalities
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone IEEE T-IT Regular Paper proving sharp classical/quantum MI and CMI continuity bounds, leading-coefficient dichotomies, and exact saturation thresholds. Every classical result (Thms 1-3, Cor 1, Lemma 1(1), Thm 4 Parts 1-2 with the sup/inf thresholds, all asymptotic expansions), Thm 5(1) and the Thm 4(3) attaining pair are Lean-verified (MATCH); Prop 1 and Table II are NUMERIC (exact/interval certificate); Lemma 1(2), the threshold equality (eps-qmi) and Thm 5(2) are not yet formalized."
next_steps: "LEAN GATE (2026-12-02 campaign): classical part, Thm 5(1) and the Thm 4(3) attaining pair done (PaperProofs/MutualInformationSharpContinuity + 17 support modules, leanchecker OK, standard axioms); Prop 1 and Table II certified by attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py. Remaining before t-it-ready: formalize Thm 5(2), then the Thm 4(3) lower bound and Lemma 1(2) (plan in the Lean campaign section below; optionally upgrade Prop 1 to Lean); then a fresh-context referee pass and human author sign-off."
tags: [mutual-information, conditional-mutual-information, continuity-bounds, quantum-information, total-variation]
human_signoff_required: true
---

# Editorial Review Record: Sharp Continuity Phenomena for Classical and Quantum Mutual Information

## Round 2 — Senior Editor Pass 1 Revision (2026-12-01)

**Verdict:** Ready for human author verification and submission to *IEEE Transactions on Information Theory* (Regular Paper). Every mathematical proof is complete and self-contained, all codebase/repository leakage has been removed, and `main.tex` compiles cleanly under `tectonic -X compile main.tex` with 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

### Critical Mathematical Fix Closed in Round 2
- **Theorem 4 non-compactness gap closed (new Lemma 1, *Stability Reduction to Exact Extremizers*):** Because $|\mathcal{Y}|$, $|\mathcal{Z}|$, and $d_B$ are unbounded in the suprema defining $M_d(\varepsilon)$, $M_d^{\mathrm{c}}(\varepsilon)$, and $M_d^{\mathrm{Q}}(\varepsilon)$, exact attainment at the saturation threshold could not be assumed without proof. Lemma 1 rigorously perturbs any $\eta$-near-extremizer to an exact extremizer while preserving $d$ and $|\mathcal{Z}|$:
  - *Classical:* Pinsker's inequality projects $Q$ onto $\tilde{Q} = Q_Z Q_{X|Z} Q_{Y|Z}$ within $\sqrt{\frac{\ln 2}{2}\eta}$; the elementary bound $1 - p_{\max} \le (\ln 2)H(p)$ projects $P$ onto a deterministic-in-$X$ distribution $P'$ within $(\ln 2)\eta$; adjoining $d$ fresh deterministic symbols to $\mathcal{Y}$ transports excess fiber mass to achieve $\tilde{P}_{XZ} = U_d \times P_Z$ and $H(X\mid Y,Z)_{\tilde{P}} = 0$ within $(\ln 2)\eta + \sqrt{\frac{\ln 2}{2}\eta}$, giving $\TV(\tilde{P},\tilde{Q}) \le \TV(P,Q) + 2(\ln 2)\eta + \sqrt{2\ln 2\,\eta}$.
  - *Quantum:* Quantum Pinsker projects $\sigma_{AB}$ onto $\sigma_A\otimes\sigma_B$ within $\sqrt{\frac{\ln 2}{2}\eta}$; for a purification $\ket{\psi}_{ABE}$ of $\rho_{AB}$, $D(\rho_{AE}\|(I_A/d)\otimes\rho_E) = \log_2 d + S(A)_\rho - I(A;B)_\rho \le \eta$; quantum Pinsker, Fuchs--van de Graaf, and Uhlmann's theorem (with ancilla $\mathbb{C}^{d^2}$ on $B$) produce $\tilde{\rho}_{A\tilde{B}}$ with $I(A;\tilde{B})_{\tilde{\rho}} = 2\log_2 d$ within $(2\ln 2\,\eta)^{1/4}$.
  Sending $\eta \to 0^+$ rigorously reduces Theorem 4 to the exact-extremizer analysis.

### Literature, Proof Polish, and Standalone IEEE T-IT Formatting Fixes
- **Bibliography (`references.bib`):** Removed withdrawn preprint `Tan, arXiv:1204.0431` from Remark 1 and cited `Zhang07` directly; corrected `HY10` DOI to `10.1109/TIT.2010.2080452`; added `HoVerdu10`, `CoverThomas06`, and `Wilde17`; cleaned `BLT25` `note` field; standardized IEEE journal abbreviations and months (19 entries, 0 uncited).
- **Proof & theorem polish:** Added explicit TV data-processing justification in Theorem 2 proof; removed unnecessary $\varepsilon$ range restrictions in Theorem 2(2) and Theorem 5(2).
- **Standalone IEEE T-IT compliance:** Condensed abstract to a single 208-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no arXiv IDs); added `\begin{IEEEkeywords}`; removed `\tableofcontents`, `\IEEEpeerreviewmaketitle`, `\markboth` placeholders, `\paragraph{Overview in plain terms}`, and all repository/catalog/agent/Lean paths; enlarged Fig. 1 legends to `\scriptsize`; standardized `Fig.~\ref{...}`; replaced AI-use changelog with a concise 2-sentence `\section*{Acknowledgment}`.

---

## Round 1 — Independent Technical Audit Summary (2026-11-28)

- Verified all five main theorems, Proposition 1, and Corollary 1 line by line and via independent numerical spot-checks.
- Flagged and resolved two framing overstatements (the $d=2$ triangle-inequality comparison in Theorem 2 / Remark 1 and the small-$\varepsilon$ versus full-range scope of BLT Eq.~(106) in Theorem 5 / Remark 3), plus prior-work comparisons (`Zhang07`, `Shirokov23`) and honest review-status disclosure.

---

## Lean campaign (2026-12-02)

**Scope.** Close the Lean-coverage gaps left by the first formalization pass. Modules:
`lean/InfoTheory/PaperProofs/MutualInformationSharpContinuity.lean` (headline theorems,
`run_cmd` axiom guard) and `lean/InfoTheory/PaperProofs/MutualInformationSharpContinuitySupport/`
(17 modules; new in this campaign: `Stability`, `Thresholds`, `Dichotomy`, `Asymptotics`,
`QuantumPure`). All classical statements are about the Core definitions `ProbDist`, `tvDistance`,
`binaryEntropy`, `log2`, `mutualInfo`, `condMutualInfo`; the quantum ones about Core's
`DensityMatrix`, `vonNeumannEntropy`, `matEntropy`, `partialTraceA/B` (index `a·dB + b`),
`traceDistance` (½ Σ|eigenvalues of ρ−σ|), with `qMutualInfo dA dB ρ = S(tr_B ρ) + S(tr_A ρ) − S(ρ)`.

**Checks.** `lake build InfoTheory.PaperProofs.MutualInformationSharpContinuity` passes;
`lake env leanchecker` exits 0 on the main module and on `Stability`, `Thresholds`,
`Dichotomy`, `Asymptotics`, `QuantumPure`; `#print axioms` of every headline theorem is
`[propext, Classical.choice, Quot.sound]`; no `sorry`, `axiom`, `native_decide`,
`implemented_by` or `extern`. The NUMERIC certificate
`attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py` (sympy 1.14, mpmath 1.3)
prints `ALL CERTIFIED` and exits 0.

**Definitions unfolded (faithfulness).** `miModulus d ε = sSup {|I(X;Y)_P − I(X;Y)_Q| : α β : Type,
Fintype, min(|α|,|β|) = d, TV(P,Q) ≤ ε}`, `cmiModulus` likewise with an arbitrary finite `γ`;
`epsStarMI d = sInf {ε ∈ [0,1] : miModulus d ε = log₂ d}`, `epsStarCMI` likewise. These are
the paper's `M_d`, `M_d^c`, `ε*_MI`, `ε*_CMI` of Section II verbatim (every finite alphabet is a
finite type in `Type`). `epsMI d = 1 − m/d − (1 − m/√d)²`, `epsCMI d = 1 − (d+m²+m)/(d(2m+1))`
with `m = ⌊√d⌋₊`. The `O(·)` statements are Mathlib `Asymptotics.IsBigO` along `𝓝[>] 0`.

| Paper result | Lean theorem | Verdict |
|---|---|---|
| [AS20] eq. (alhejji-smith) (cited; exempt) | `alhejjiSmith` | MATCH (reproved from scratch) |
| Thm 1, eq. (equal-marginal), CMI | `theorem1_cmi` | MATCH (Lean drops `ε ≤ 1`) |
| Thm 1, MI version | `theorem1_mi` | MATCH |
| Thm 1, eq. (equal-marginal-exact) | `theorem1_exact` | MATCH (stronger: no `|X| ≤ |Y|`) |
| Thm 1, sharpness of both bounds | `theorem1_sharp_exact`, `theorem1_sharp` | MATCH |
| Thm 2(1), eq. (general-upper), CMI and MI | `theorem2_cmi`, `theorem2_mi` | MATCH |
| Thm 2(1), eq. (general-upper-combined) and closed form | `theorem2_cmi_combined`, `theorem2_mi_combined`, `theorem2_combined_closed_form` | MATCH |
| Thm 2(2), eq. (classical-block) | `theorem2_block` (alphabet `Fin k ⊕ Fin (d−k)`, card `d`) | MATCH |
| Thm 2(2), `k = max(2,⌊√d⌋)`: `≥ 2h(ε) + ε log₂ d − 24ε/√d` (paper now prints the constant) | `theorem2_block_sqrt` | MATCH |
| Thm 2(3), eq. (binary-cmi-lower), first line; value 1 at `ε = 1/3` | `theorem2_binary_cmi` (`ε ∈ [0,1]`), `theorem2_binary_cmi_third` | MATCH |
| Thm 2(3), eq. (binary-cmi-lower), second line (`O(ε²)`) | `theorem2_binary_cmi_expansion` | MATCH |
| Thm 3, eq. (binary-mi-upper) | `theorem3_upper` | MATCH |
| Thm 3, eqs. (binary-family), (binary-family-val) | `theorem3_family` (`0 < ε ≤ p ≤ 1`) | MATCH (stronger range) |
| Thm 3, eq. (binary-expansion) (`p = √ε/2`, `O(ε²)`) | `theorem3_expansion` | MATCH |
| Cor 1 (all three limits) | `cor1_mi_two`, `cor1_mi_ge3`, `cor1_cmi` | MATCH |
| Lemma 1(1), eq. (stab-classical) | `lemma1_classical` | MATCH (stronger: no `d ≤ |Y|`, any `η ≥ 0`) |
| Lemma 1(2), eq. (stab-quantum) | — | NONE |
| Thm 4(1), eq. (eps-mi) | `theorem4_mi_threshold` (+ `theorem4_mi_exact`, `theorem4_mi_converse`) | MATCH |
| Thm 4(2), eq. (eps-cmi), attained with `|Z| = 2` | `theorem4_cmi_threshold`, `theorem4_cmi_exact` | MATCH |
| Thm 4(2), eq. (cmi-mi-gap); strict iff `d` non-square | `theorem4_gap`, `theorem4_gap_pos_iff` | MATCH |
| Thm 4(3), eq. (eps-qmi) (threshold equality) | — | NONE |
| Thm 4(3), attaining pair `(Φ_d, |00⟩)`: `I_ρ = 2 log₂ d`, `I_σ = 0`, `T = √(1−1/d)` | `theorem5_pure_refutation` | MATCH (attainment only) |
| Prop 1 (two-qubit QCMI drop) | `attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py` (exact arithmetic in Q(√5)) | NUMERIC |
| Table II (closed forms and decimals) | same script (exact + mpmath interval) | NUMERIC |
| Thm 5(1) (pure-state refutation, all `d ≥ 2`) | `theorem5_pure_refutation` | MATCH |
| Thm 5(1), `d = 2` classical comparison (`≤ h(ε)+ε log₂ 3` on `[0,3/4]`) | `theorem5_binary_classical` | MATCH |
| Thm 5(1), `d = 2` decimals (1.99317) | `certify_prop1_qcmi.py` | NUMERIC |
| Thm 5(2), eqs. (quantum-block-states), (quantum-block-val): `T = ε` and the MI gap, all `2 ≤ k ≤ d−1`, `ε ∈ [0,1]` | `theorem5_block` | MATCH |
| Thm 5(2), eq. (quantum-block-asymp), `k = max(2,⌊d^{1/3}⌋)`; paper now prints the remainder in `[−27ε/d, 0]` for `d ≥ 8` | `theorem5_block_asymp` | MATCH |
| Remarks (Exact-Distance Asymmetry, Comparison, BLT status), Figs. 1–2, Conjectures, Sec. VI numerics | — (labelled "not formally verified") | NONE (not results) |

**Paper → Lean alignment edits in `main.tex`.**
- Thm 2(2): "`−O(ε/√d)`" replaced by the explicit Lean bound `≥ 2h(ε) + ε log₂ d − 24ε/√d`; the
  proof's last paragraph now proves it (`−ln r ≤ 1/r − 1 = (k²−k+d)/((k−1)(d−k)) ≤ 16/√d`,
  `16/ln 2 < 24`). The intro summary "matched up to `O(ε/√d)`" is implied.
- Cor 1 now has a proof (it previously had none): two-sided bounds `cεL ∓ Kε` from Thms 1–3 and
  `εL ≤ h(ε) ≤ εL + ε/ln 2`, plus `(1+ε)h(2ε/(1+ε)) − ε ≥ 2εL − 3ε` for `d = 2` CMI.
- Prop 1 carries the label "Numerically proved by an exact computer-algebra computation"; its
  proof adds the exact comparison `(3√5+3)/14 < 1/√2` (`1620 < 44²`).
- The three remarks are labelled "not formally verified".
- New Remark (Formal verification) before Section VI lists exactly what is verified (all
  classical results, Thm 5(1), the attaining pair of Thm 4(3); Prop 1 by exact computation)
  and what is not (Lemma 1(2), the threshold equality (eps-qmi), Thm 5(2), remarks, figures,
  Sec. VI numerics). Lean/Mathlib cited (`MouraUllrich21`, `Mathlib20`).
- Typesetting: four pre-existing overfull boxes removed (`\emergencystretch`, two displayed
  formulas, two rephrasings). `tectonic -X compile main.tex`: 0 errors, 0 undefined, 0 overfull.

No paper statement was found false. Lemma 1(1)'s proof was formalized exactly along the paper's
route (Pinsker for `Q`, MAP projection with `1 − p_max ≤ (ln 2) H(p)`, fresh-symbol lift).

### Plan for the quantum part (next session)

Infrastructure already present: `Core/Quantum.lean` (`DensityMatrix (Fin d)`, `vonNeumannEntropy` and
`matEntropy` via Hermitian eigenvalues, `partialTraceA/B` on `Fin (dA*dB)`, `kronMat`,
`traceDistance` = ½ Σ|eigenvalues of ρ−σ|) and `Bridge/Quantum.lean` (charpoly ⇒ equal eigenvalue
multisets and spectral sums, `matEntropy_diag_real`, unitary/permutation invariance, pure and
maximally mixed entropies, `S(MM†) = S(M†M)`, `matEntropy_kronMat`, partial-trace PSD/trace,
concavity). Missing: quantum relative entropy, data processing for trace distance, Araki–Lieb,
Uhlmann, quantum Pinsker.

Definitions (new support module `Quantum.lean`): `qMI dA dB ρ = S(tr_B ρ) + S(tr_A ρ) − S(ρ)`;
`maxEntVec d : Fin (d*d) → ℂ`; `qmiModulus d ε = sSup {|qMI ρ − qMI σ| : min(dA,dB) = d,
T(ρ,σ) ≤ ε}` and `epsStarQMI` (same pattern as `Thresholds.lean`); for Prop 1 (Lean upgrade) a
tripartite `qCMI` via reindexing `Fin (dA*dB*dC)`.

Lemma DAG and size estimates:
1. **Trace-norm toolkit** (~250 lines). (a) `Σ|λᵢ(A)| = tr B` for Hermitian `A`, PSD `B`,
   `B² = A²` (spectral theorem: charpoly of `A²` is `∏(X − λᵢ²)`, then the Bridge multiset lemma).
   (b) Pure states: `T(ψ, φ) = √(1 − |⟨ψ,φ⟩|²)` via `A³ = (1 − |c|²)A`, `B = A²/√(1−|c|²)`.
2. **Entropy toolkit** (~250 lines). `S(c·I) `; `S(Σ cᵢPᵢ) = Σ rank(Pᵢ)·η(cᵢ)` for orthogonal
   projections; reduced states of `Φ_d` are `I/d`; product pure states have zero reduced entropy.
3. **Thm 5(1) + Thm 4(3) attaining pair — DONE in this campaign** (`QuantumPure.lean`, ~420
   lines): items 1(a), 1(b) (`sum_abs_eigenvalues_eq`, `traceDistance_pure`), the reduced states
   of `Φ_d` and `|00⟩`, and the strict Jensen inequality `fano_strict`.
4. **Thm 5(2) — DONE in round 3** (`QuantumBlock.lean`, ~960 lines; route as planned, with the
   entropy of `aP + bQ` by interpolating `η` on the spectrum `{0,a,b}`) (~700 lines planned): `S(σ_AB)` by 2; `T(ρ,σ) = ε` by 1(a) with
   `B = ε(Φ_{d−k} + (Π−Φ_k)/(k²−1))`; reduced states diagonal; then (quantum-block-asymp) as an
   explicit bound in the style of `block_sqrt_gap` (with `k = max(2,⌊d^{1/3}⌋)`).
5. **Prop 1 Lean upgrade** (~400 lines): tripartite `qCMI`, block-diagonal entropies (2), trace
   distance by 1(a) with an explicit `B = |ρ−σ|` (`(3/(7√5))[[2,1],[1,3]]` on span{00,11} ⊕ `(I−Φ)/7`).
6. **Thm 4(3) lower bound for exact extremizers** (~1500 lines): Araki–Lieb with its equality case
   (`I(A;B) = 2 log d` ⇒ `ρ_A = I/d` and `ρ_AE = I/d ⊗ ρ_E` for a purification), isometric
   equivalence of purifications, the recovery channel, a *finite* phase twirl over `(ℤ_N)^d`
   replacing the integral, Weyl interlacing for a rank-one perturbation, the secular equation and
   the inequality (secular-ineq). Needs data processing of `T` under CPTP maps (variational form
   `T = max_{0≤Π≤I} tr Π(ρ−σ)`, ~300 lines).
7. **Lemma 1(2) and the threshold equality (eps-qmi)** (~2500+ lines): quantum relative entropy,
   quantum Pinsker (via monotonicity of `D` under the two-outcome measurement — the hardest single
   step, as it needs operator concavity/convexity not in Mathlib), Fuchs–van de Graaf, Uhlmann's
   theorem; then the sup/inf argument exactly as in `Thresholds.lean`.

Hardest step: (7), monotonicity of quantum relative entropy under measurement (Lieb concavity /
operator convexity of `x log x`). Items 1–3 are done; recommended order for the rest: 4, 5, then
6, then 7. Item 1(a) (`sum_abs_eigenvalues_eq`) already gives the trace distances needed in 4
and 5.
