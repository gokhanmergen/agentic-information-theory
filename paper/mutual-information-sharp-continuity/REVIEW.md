---
paper: mutual-information-sharp-continuity
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: entropy-inequalities
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone Agentic T-IT Regular Paper proving sharp classical/quantum MI and CMI continuity bounds, leading-coefficient dichotomies, and exact saturation thresholds. Every classical result (Thms 1-3, Cor 1, Lemma 1(1), Thm 4 Parts 1-2 with the sup/inf thresholds, all asymptotic expansions), Thm 5(1), Thm 5(2) (with an explicit remainder) and the exact-extremizer core of Thm 4(3) (T >= sqrt(1-1/d) for every exact pair, attained) are Lean-verified (MATCH); Prop 1 and Table II are NUMERIC (exact/interval certificate); Lemma 1(2), and hence the passage to the sup/inf threshold equality (eps-qmi), is not yet formalized."
next_steps: "LEAN GATE (2026-12-02 campaign, round 3): classical part, Thm 5 (both parts) and the Thm 4(3) exact-extremizer lower bound + attainment done (PaperProofs/MutualInformationSharpContinuity + 20 support modules, leanchecker OK, standard axioms); Prop 1 and Table II certified by attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py. Remaining before t-it-ready: Lemma 1(2) (needs quantum Pinsker; see 'Round 3' plan below), then (eps-qmi) by the Thresholds.lean sup/inf pattern; optionally Prop 1 in Lean; then a fresh-context referee pass."
tags: [mutual-information, conditional-mutual-information, continuity-bounds, quantum-information, total-variation]
---

# Editorial Review Record: Sharp Continuity Phenomena for Classical and Quantum Mutual Information

## Round 2 — Senior Editor Pass 1 Revision (2026-12-01)

**Verdict:** Ready for human author verification and submission to *AI (Agentic) Transactions on Information Theory* (Regular Paper). Every mathematical proof is complete and self-contained, all codebase/repository leakage has been removed, and `main.tex` compiles cleanly under `tectonic -X compile main.tex` with 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

### Critical Mathematical Fix Closed in Round 2
- **Theorem 4 non-compactness gap closed (new Lemma 1, *Stability Reduction to Exact Extremizers*):** Because $|\mathcal{Y}|$, $|\mathcal{Z}|$, and $d_B$ are unbounded in the suprema defining $M_d(\varepsilon)$, $M_d^{\mathrm{c}}(\varepsilon)$, and $M_d^{\mathrm{Q}}(\varepsilon)$, exact attainment at the saturation threshold could not be assumed without proof. Lemma 1 rigorously perturbs any $\eta$-near-extremizer to an exact extremizer while preserving $d$ and $|\mathcal{Z}|$:
  - *Classical:* Pinsker's inequality projects $Q$ onto $\tilde{Q} = Q_Z Q_{X|Z} Q_{Y|Z}$ within $\sqrt{\frac{\ln 2}{2}\eta}$; the elementary bound $1 - p_{\max} \le (\ln 2)H(p)$ projects $P$ onto a deterministic-in-$X$ distribution $P'$ within $(\ln 2)\eta$; adjoining $d$ fresh deterministic symbols to $\mathcal{Y}$ transports excess fiber mass to achieve $\tilde{P}_{XZ} = U_d \times P_Z$ and $H(X\mid Y,Z)_{\tilde{P}} = 0$ within $(\ln 2)\eta + \sqrt{\frac{\ln 2}{2}\eta}$, giving $\TV(\tilde{P},\tilde{Q}) \le \TV(P,Q) + 2(\ln 2)\eta + \sqrt{2\ln 2\,\eta}$.
  - *Quantum:* Quantum Pinsker projects $\sigma_{AB}$ onto $\sigma_A\otimes\sigma_B$ within $\sqrt{\frac{\ln 2}{2}\eta}$; for a purification $\ket{\psi}_{ABE}$ of $\rho_{AB}$, $D(\rho_{AE}\|(I_A/d)\otimes\rho_E) = \log_2 d + S(A)_\rho - I(A;B)_\rho \le \eta$; quantum Pinsker, Fuchs--van de Graaf, and Uhlmann's theorem (with ancilla $\mathbb{C}^{d^2}$ on $B$) produce $\tilde{\rho}_{A\tilde{B}}$ with $I(A;\tilde{B})_{\tilde{\rho}} = 2\log_2 d$ within $(2\ln 2\,\eta)^{1/4}$.
  Sending $\eta \to 0^+$ rigorously reduces Theorem 4 to the exact-extremizer analysis.

### Literature, Proof Polish, and Standalone Agentic T-IT Formatting Fixes
- **Bibliography (`references.bib`):** Removed withdrawn preprint `Tan, arXiv:1204.0431` from Remark 1 and cited `Zhang07` directly; corrected `HY10` DOI to `10.1109/TIT.2010.2080452`; added `HoVerdu10`, `CoverThomas06`, and `Wilde17`; cleaned `BLT25` `note` field; standardized IEEE journal abbreviations and months (19 entries, 0 uncited).
- **Proof & theorem polish:** Added explicit TV data-processing justification in Theorem 2 proof; removed unnecessary $\varepsilon$ range restrictions in Theorem 2(2) and Theorem 5(2).
- **Standalone Agentic T-IT compliance:** Condensed abstract to a single 208-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no arXiv IDs); added `\begin{IEEEkeywords}`; removed `\tableofcontents`, `\IEEEpeerreviewmaketitle`, `\markboth` placeholders, `\paragraph{Overview in plain terms}`, and all repository/catalog/agent/Lean paths; enlarged Fig. 1 legends to `\scriptsize`; standardized `Fig.~\ref{...}`; replaced AI-use changelog with a concise 2-sentence `\section*{Acknowledgment}`.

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
| Thm 4(3), eq. (eps-qmi) as a sup/inf threshold (needs Lemma 1(2)) | — | NONE |
| Thm 4(3), lower bound for exact extremizers: `I_ρ = 2 log₂ d`, `I_σ = 0` ⇒ `T ≥ √(1−1/d)` (`d = d_A`, the paper's WLOG; any `d_B`) | `theorem4_qmi_converse` | MATCH (proof of Steps 1–3 by a different route, see round 3) |
| Thm 4(3), minimum over exact extremizers on `ℂ^d⊗ℂ^d` is `√(1−1/d)`, attained by `(Φ_d, |00⟩)` | `theorem4_qmi_exact` (`IsLeast`), `theorem5_pure_refutation` | MATCH |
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
6. **Thm 4(3) lower bound for exact extremizers — DONE in round 3** (`QuantumSubadd.lean`,
   `QuantumExtremizer.lean`, ~1300 lines, by the route described in round 3 below) (~1500 lines planned): Araki–Lieb with its equality case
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

### Round 3 (2026-12-02, same day): Thm 5(2) and the Thm 4(3) exact-extremizer bound

**New modules.** `QuantumBlock.lean` (Thm 5(2)), `QuantumSubadd.lean` (subadditivity with
equality, maximal-entropy equality, test-operator bound), `QuantumExtremizer.lean` (Thm 4(3)
exact extremizers). Headline theorems (added to the `run_cmd` guard):

```lean
theorem theorem5_block {d k : ℕ} (hk : 2 ≤ k) (hkd : k < d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    traceDistance (blockRho d k hk hkd ε h0 h1) (blockSigma d k hk hkd ε h0 h1) = ε ∧
      qMutualInfo d d (blockRho d k hk hkd ε h0 h1) - qMutualInfo d d (blockSigma d k hk hkd ε h0 h1) =
        2 * binaryEntropy ε + ε * log2 (((k : ℝ) ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / (k : ℝ) ^ 2)
theorem theorem5_block_asymp {d : ℕ} (hd : 8 ≤ d) :
    ∃ (hk : 2 ≤ kCube d) (hkd : kCube d < d), ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      traceDistance (blockRho ..) (blockSigma ..) = ε ∧
      2h(ε) + 2ε log₂ d - (3/ln 2) ε d^(-2/3) - 27ε/d ≤ I_ρ - I_σ ∧
      I_ρ - I_σ ≤ 2h(ε) + 2ε log₂ d - (3/ln 2) ε d^(-2/3)      -- kCube d = max 2 ⌊d^(1/3)⌋₊
theorem theorem4_qmi_converse {d dB : ℕ} (hd : 2 ≤ d) (ρ σ : DensityMatrix (d * dB))
    (hρ : qMutualInfo d dB ρ = 2 * log2 d) (hσ : qMutualInfo d dB σ = 0) :
    Real.sqrt (1 - 1 / d) ≤ traceDistance ρ σ
theorem theorem4_qmi_exact {d : ℕ} (hd : 2 ≤ d) :
    IsLeast {t : ℝ | ∃ ρ σ : DensityMatrix (d * d), qMutualInfo d d ρ = 2 * log2 d ∧
      qMutualInfo d d σ = 0 ∧ t = traceDistance ρ σ} (Real.sqrt (1 - 1 / d))
```

`blockRho`/`blockSigma` are literally `(1-ε)|Φ_k⟩⟨Φ_k| + ε|Φ_{d-k}⟩⟨Φ_{d-k}|` and
`(1-ε)|Φ_k⟩⟨Φ_k| + (ε/(k²-1))(Π_{k×k} - |Φ_k⟩⟨Φ_k|)` on Core's `Fin (d*d)`.

**Checks.** `lake build InfoTheory.PaperProofs.MutualInformationSharpContinuity` passes;
`lake env leanchecker` exits 0 on `QuantumBlock`, `QuantumSubadd`, `QuantumExtremizer` and the
main module; `#print axioms` of the four new headline theorems is `[propext, Classical.choice,
Quot.sound]`; no `sorry`/`axiom`/`native_decide`/`implemented_by`/`extern`.

**Formal route for Thm 4(3) (differs from the paper's Steps 1–3, same statement).**
(i) Subadditivity with equality: measure `ρ_AB` in the eigenbasis of `ρ_A ⊗ ρ_B`; the outcome law
`r` has the spectra of `ρ_A, ρ_B` as marginals, `S(AB) ≤ H(r)` (Schur concavity, equality only
for diagonal matrices) and `H(r) ≤ H(r_A)+H(r_B)` (classical); so `I = 0` ⇒ product.
(ii) Araki–Lieb with equality without tripartite partial traces: for `ρ = Σ μₖ|ψₖ⟩⟨ψₖ|` the Gram
matrix `G = MM†`, `M_{(a,k),b} = √μₖ ψ̄ₖ(a,b)`, has `S(G) = S(ρ_B)` (Bridge `S(MM†)=S(M†M)`),
`tr_E G = ρ_Aᵀ`, `tr_A G = diag μ`; subadditivity of `G` gives `I_ρ ≤ 2S(A) ≤ 2 log d`, and
equality gives `ρ_A = I/d` and `ψₗψₖ† = δₖₗ I/d` (as `d×d_B` matrices) on the support.
(iii) One explicit test projection `X = Σ_{μₖ>0} |xₖ⟩⟨xₖ|`, `xₖ = √d·U diag(v) U†ψₖ` (`U`
eigenbasis of `σ_A`), gives `T ≥ Re tr X(ρ−σ) = (Σv)²/d − Σ vᵢ² pᵢ qᵢ` with `qᵢ ≥ 0`, `Σqᵢ ≤ 1`;
(iv) the secular inequality `Σ 1/(λ₀+sᵢ²) ≥ d` (paper's (secular-ineq), same case split) with
`vᵢ ∝ 1/(λ₀+pᵢqᵢ)`. This replaces the recovery channel, the phase twirl, Weyl interlacing and the
secular equation; main.tex's formal-verification remark says so in one sentence.

**main.tex changes (round 3).** Thm 5(2): explicit remainder "for every `d ≥ 8` the remainder in
(quantum-block-asymp) lies in `[−27ε/d, 0]`", with its proof (cube identity
`x+2y−3/t² = (t−k)²(t+2k)/(k²t³)`, `−u−4u²/3 ≤ ln(1−u) ≤ −u`, `t⁴ ≥ 2d`, `ln 2 > 2/3`).
Remark (Formal verification): Thm 5 both parts and the exact-extremizer core of Thm 4(3) are now
listed as verified; not verified: Lemma 1(2) and hence the passage to (eps-qmi), the labelled
remarks, figures, Sec. VI numerics. `tectonic -X compile main.tex`: 0 errors, 0 undefined,
0 overfull.

### Plan for what remains (next session)

**A. Lemma 1(2) ⇒ (eps-qmi).** Given Lemma 1(2), (eps-qmi) follows exactly as in
`Thresholds.lean` (define `qmiModulus d ε = sSup{|I_ρ − I_σ| : min(d_A,d_B) = d, T ≤ ε}` over
all `dA dB : ℕ`; `epsStarQMI d = sInf{ε ∈ [0,1] : qmiModulus d ε = 2 log₂ d}`; attainment from
`theorem4_qmi_exact`; lower bound from Lemma 1(2) + `theorem4_qmi_converse` + `η → 0`), plus a
swap lemma `qMutualInfo` / `traceDistance` invariant under `A ↔ B` (permutation conjugation,
Bridge `matEntropy_submatrix_equiv`) for the case `d_B = d < d_A` (~150 lines). Note that only a
vanishing error `f(η) → 0` is needed for (eps-qmi); the constants matter only for Lemma 1(2)
itself.

**B. Minimal quantum facts Lemma 1(2) uses** (re-read of its proof):
1. `T(σ_AB, σ_A⊗σ_B) ≤ √((ln 2/2) I(A;B)_σ)` (quantum Pinsker for `D(σ_AB‖σ_A⊗σ_B) = I`).
2. Same for the Gram state: `T(G, (I/d)⊗ρ_E) ≤ √((ln 2/2) η)` (here `G` from round 3 plays
   `ρ_AE`; `D(G‖(I/d)⊗diag μ) = log d + S(ρ) − S(ρ_B) ≤ η` is an identity once `D` is defined).
3. `1 − F ≤ T` and an "Uhlmann" purification with overlap `F`. **Route avoiding Uhlmann and
   Fuchs–van de Graaf:** use canonical purifications `|ω^{1/2}⟩` (Mathlib `CFC.sqrt`) and the
   Powers–Størmer inequality `‖√ω − √τ‖₂² ≤ ‖ω − τ‖₁`, i.e. `Re tr √ω√τ ≥ 1 − T(ω,τ)`
   (elementary: split `√ω − √τ` into positive/negative parts; ~200 lines with the round-3
   spectral toolkit). The isometry relating `ψ_ABE` to `|G^{1/2}⟩` is the polar part of
   `M` (`M = G^{1/2} W`, `W = G^{-1/2}M` on `supp G`; ~250 lines). Then `T(ψ, ψ̃) =
   √(1 − |⟨ψ,ψ̃⟩|²)` is `traceDistance_pure` (done), and contraction under `tr_E` is the
   test-operator lemma `trace_test_le_traceDistance` applied to `X ⊗ I_E` (done, ~80 lines of
   glue). `B̃ = B ⊗ ℂ^{d²}` as in the paper.
4. Quantum Pinsker (items 1–2) is the only genuinely hard step. Elementary attempts checked
   and rejected this session: (a) measuring in the eigenbasis of `σ` gives `D ≥ D(r‖q)` (Schur)
   but bounds `T` of the *dephased* pair, the wrong direction; (b) splitting
   `I = I_cl(r) + D(N‖Δ(N))` (round-3 decomposition) reduces to Pinsker for a state vs its
   dephasing, still a quantum Pinsker, and Hilbert–Schmidt bounds are dimension-dependent while
   `d_B` is unbounded; (c) pinching + operator-monotone `log` (`P(σ) ≥ σ/2`) loses an additive
   `log 2`. Viable routes: (i) Gibbs variational principle (from Klein, which round 3 has in
   eigenbasis form) + Golden–Thompson `tr e^{A+B} ≤ tr e^A e^B` for the two-outcome projective
   measurement `H = aΠ + b(1−Π)`; Golden–Thompson via Lie–Trotter and iterated Cauchy–Schwarz
   (`|tr (XY)^{2^k}| ≤ tr (X²Y²)^{2^{k−1}}`), ~1200 lines, Mathlib has `Matrix.exp` but no
   Lie product formula; (ii) Lieb concavity / operator convexity of `x log x` (not in Mathlib),
   larger. Recommended: (i). Matrix `log` via Mathlib `CFC.log` (continuous functional
   calculus) and `D(ρ‖ρ_A⊗ρ_B) = I(A;B)` via the product eigenbasis `W` of round 3 (~200 lines).
   Total for Lemma 1(2): ~2000–2500 lines.

**C. Optional: Prop 1 in Lean** (~400 lines): classical-`C` QCMI `Σ_c p_c I(A;B)_{ρ_c}` on two
blocks; entropies by `matEntropy_twoProj` (round 3) and `qMI_phi`/`qMI_e00`; trace distance by
`traceDistance_eq_of_sq` with `B = |ρ−σ|` explicit. Still NUMERIC; acceptable.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
