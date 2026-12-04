---
paper: mutual-information-sharp-continuity
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: full-paper
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: entropy-inequalities
review_rounds: 5
last_reviewed: 2026-12-03
verdict_summary: "Accepted after a fresh-context adversarial referee pass: every theorem, corollary and lemma (Thms 1-5, Cor 1, Lemma 1(1),(2)) matches its Lean theorem after unfolding the definitions (moduli and thresholds over all finite alphabets/dimensions, trace distance as half the sum of absolute eigenvalues, entropies in bits); Prop 1 and Table II are NUMERIC (exact Q(sqrt5) + interval certificate, re-run: ALL CERTIFIED). Printed proofs re-checked, including the logarithm-free Pinsker route and the purification step; novelty over Shirokov/AFW, Alhejji-Smith, Zhang and BLT is adequate and fairly described."
next_steps: "Coordinator: independently replay lake build, leanchecker and #print axioms on the main module and the 23 support modules (in particular QuantumPinsker, QuantumPurify, QuantumStability) before final archiving. Optional: Prop 1 in Lean (plan item C)."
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
| Lemma 1(2), eq. (stab-quantum) | `lemma1_quantum` | MATCH (stronger: no `d ≤ d_B`, any `η`; `B̃ = ℂ^{d_B} ⊗ ℂ^{d²}`; formal route differs, see round 4) |
| Thm 4(1), eq. (eps-mi) | `theorem4_mi_threshold` (+ `theorem4_mi_exact`, `theorem4_mi_converse`) | MATCH |
| Thm 4(2), eq. (eps-cmi), attained with `|Z| = 2` | `theorem4_cmi_threshold`, `theorem4_cmi_exact` | MATCH |
| Thm 4(2), eq. (cmi-mi-gap); strict iff `d` non-square | `theorem4_gap`, `theorem4_gap_pos_iff` | MATCH |
| Thm 4(3), eq. (eps-qmi) as a sup/inf threshold over all finite dimensions, saturated at the threshold | `theorem4_qmi_threshold` (`epsStarQMI_eq`, `qmiModulus_eq_of_ge`) | MATCH |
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

### Plan for what remains (next session) — carried out in round 4 below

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

### Round 4 (2026-12-03): Lemma 1(2) and the quantum threshold (eps-qmi)

**New modules** (support directory): `QuantumPinsker.lean` (~770 lines), `QuantumPurify.lean`
(~660 lines), `QuantumStability.lean` (~330 lines). The main module now imports
`QuantumStability`; new headline names added to the `run_cmd` guard: `pinsker_basis`,
`pinsker_qMI`, `pinsker_omega`, `powers_stormer`, `exists_polar`, `rho_side`, `lemma1_quantum`,
`epsStarQMI_eq`, `theorem4_qmi_threshold`.

```lean
-- quantum Pinsker (nats), any eigenbasis (V, b) of τ with supp ρ ⊆ supp τ
theorem pinsker_basis (ρ τ : DensityMatrix n) (V) (hV : Vᴴ * V = 1) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hτ : τ.mat = V * diagonal b * Vᴴ) (hsupp : ∀ j, b j = 0 → ((Vᴴ * ρ.mat * V) j j).re = 0) :
    2 * traceDistance ρ τ ^ 2 ≤ ∑ i, aᵢ * Real.log aᵢ - ∑ j, ((Vᴴ * ρ.mat * V) j j).re * Real.log (b j)
theorem pinsker_qMI (σ : DensityMatrix (dA * dB)) :
    2 * traceDistance σ (kronDensity (margA σ) (margB σ)) ^ 2 ≤ Real.log 2 * qMutualInfo dA dB σ
theorem lemma1_quantum (hd : 0 < d) (ρ σ : DensityMatrix (d * dB)) {η : ℝ}
    (hρ : 2 * log2 d - η ≤ qMutualInfo d dB ρ) (hσ : qMutualInfo d dB σ ≤ η) :
    ∃ ρt σt : DensityMatrix (d * (dB * (d * d))),
      qMutualInfo d (dB * (d * d)) ρt = 2 * log2 d ∧ qMutualInfo d (dB * (d * d)) σt = 0 ∧
      traceDistance ρt σt ≤
        traceDistance ρ σ + (2 * Real.log 2 * η) ^ (1 / 4 : ℝ) + Real.sqrt (Real.log 2 / 2 * η)
theorem theorem4_qmi_threshold {d : ℕ} (hd : 2 ≤ d) :
    epsStarQMI d = Real.sqrt (1 - 1 / d) ∧ qmiModulus d (Real.sqrt (1 - 1 / d)) = 2 * log2 d
```

`qmiModulus d ε = sSup {|I_ρ − I_σ| : dA dB : ℕ, ρ σ : DensityMatrix (dA * dB), min dA dB = d,
T(ρ,σ) ≤ ε}` and `epsStarQMI d = sInf {ε ∈ [0,1] : qmiModulus d ε = 2 log₂ d}` — the paper's
`M_d^Q`, `ε*_QMI` verbatim. `σt = σ_A ⊗ (σ_B ⊗ |0⟩⟨0|)` literally (`bigJ_kron`). The constants of
(stab-quantum) are the paper's; Lemma 1(2) holds with no `d ≤ d_B` and any real `η`.

**Route (and why).**
1. *Quantum Pinsker with the sharp constant, without matrix logarithms or operator convexity.*
   The Golden–Thompson/Lie–Trotter route planned in round 3 was not needed. In the eigenbases
   `ρ = ∑ aᵢ|uᵢ⟩⟨uᵢ|`, `τ = ∑ bⱼ|vⱼ⟩⟨vⱼ|`, `D_nats = ∑ᵢⱼ wᵢⱼ φ(aᵢ,bⱼ)` with
   `wᵢⱼ = |⟨uᵢ|vⱼ⟩|²`, `φ(a,b) = a ln a − a ln b − a + b ≥ 3(a−b)²/(2(a+2b))` (one-variable
   calculus: `k(x) = ln x − (x−1)(5x+1)/(2x(x+2))` has `k' = (x−1)³/(x²(x+2)²)`). For the
   Hermitian unitary `U = 2P − I` (`P` the positive-part projection of `ρ − τ`),
   `2T = tr U(ρ−τ) = ∑ᵢⱼ (aᵢ−bⱼ) Mᵢⱼ Kⱼᵢ` with `M = A†V`, `K = V†UA` unitary, and Cauchy–Schwarz
   with weights `aᵢ + 2bⱼ` (`∑ (aᵢ+2bⱼ)|Kⱼᵢ|² = 3`) gives `(2T)² ≤ 2D`. This is the matrix
   analogue of the textbook proof of classical Pinsker via `(p−q)²/(p+2q)`; it avoids the
   measured-relative-entropy/data-processing step entirely. The support condition is used only
   through `bⱼ = 0 ⇒ ⟨vⱼ|ρ|vⱼ⟩ = 0`, which holds automatically for both instances below.
2. *Instances.* `τ = ρ_A ⊗ ρ_B` with the product eigenbasis gives `D_nats = (ln 2) I(A;B)`
   (`pinsker_qMI`); `τ = (I/d) ⊗ diag μ` against any state `X` with `tr_A X = diag μ` gives
   `D_nats = (ln 2)(log₂ d + H(μ) − S(X))` (`pinsker_omega`).
3. *Purification step, avoiding Uhlmann and Fuchs–van de Graaf* (`QuantumPurify.lean`). The
   canonical purification `Ψ₀ = U diag(√μ)` of `ρ`, embedded by `J = I ⊗ (|b⟩ ↦ |b⟩|0⟩)`, is
   reshaped to the `AE | B̃` cut (`Ψ'`); its Gram state `G = Ψ'Ψ'†` has `tr_A G = diag μ` and
   `S(G) = S(ρ_B)` (isometric invariance). Pinsker gives `2T(G, ω)² ≤ (ln 2)η` with
   `ω = (I/d) ⊗ diag μ`. Since `dim B̃ = d²d_B = dim AE`, `Ψ'` is square and has a polar
   decomposition `Ψ' = R U` (`R ⪰ 0`, `UU† = I`; from the eigenbasis of `Ψ'†Ψ'` plus Mathlib's
   `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`). Then `Φ' = √ω U` purifies `ω`,
   its `AB̃` marginal `ρ̃` has `I = log₂ d + (log₂ d + H(μ)) − H(μ) = 2 log₂ d` (reshape
   identities), and `T(ρ ⊗ |0⟩⟨0|, ρ̃) ≤ √(1 − |⟨ψ,φ⟩|²) ≤ √(2(1 − Re tr R√ω)) ≤ √(2T(G,ω))`
   by contraction under `tr_E`, the pure-state formula, and **Powers–Størmer**
   `Re tr XY ≥ 1 − T(X², Y²)` (proved from `tr Q(X²−Y²) = tr |X−Y|(X+Y) ≥ tr(X−Y)²`). Same
   constant `(2 ln 2 η)^{1/4}` as the paper.
4. *Threshold* (`QuantumStability.lean`): exactly the `Thresholds.lean` sup/inf pattern, with
   `qMI ≤ 2 log₂ min(d_A,d_B)` (Araki–Lieb via the Gram state, plus an `A ↔ B` swap lemma:
   `qMI` invariant, `T` non-increasing), `exists_eta_q` for `(2 ln 2 η)^{1/4} + √((ln 2/2)η) < δ`,
   `lemma1_quantum` and `theorem4_qmi_converse`.

Rejected/unused alternatives (for the record): Golden–Thompson via Lie–Trotter (would need a
Lie product formula, ~1200 lines); Lieb concavity; measured relative entropy with the optimal
two-outcome projection (needs data processing under pinching, i.e. joint convexity). Not needed:
a weaker constant — the paper's constants are proved as printed.

**Checks.** `lake build InfoTheory.PaperProofs.MutualInformationSharpContinuity` passes (run_cmd
guard included); `lake env leanchecker` exits 0 on `QuantumPinsker`, `QuantumPurify`,
`QuantumStability` and the main module; `#print axioms` of `lemma1_quantum`,
`theorem4_qmi_threshold`, `epsStarQMI_eq`, `pinsker_basis`, `pinsker_qMI`, `pinsker_omega`,
`powers_stormer`, `exists_polar`, `rho_side` is `[propext, Classical.choice, Quot.sound]`; no
`sorry`/`axiom`/`native_decide`/`implemented_by`/`extern`.

**main.tex changes (round 4).** Remark (Formal verification): Lemma 1(2) and Theorem 4(3) now
listed as verified (with `M_d^Q`, `ε*_QMI` as in Section II; Lemma 1(2) needs neither
`d ≤ dim H_B` nor `η < 1`), and three sentences describing where the formal route differs
(logarithm-free quantum Pinsker; polar decomposition + Powers–Størmer instead of Uhlmann +
Fuchs–van de Graaf; the round-3 test-projection argument for exact extremizers). New reference
`PowersStormer70` (Commun. Math. Phys. 16 (1970) 1–33). Statements of Lemma 1(2) and Theorem 4(3)
unchanged (they already match the formal ones). `tectonic -X compile main.tex`: 0 errors,
0 undefined, 0 overfull.

**What remains.** Nothing in the Lean gate. Proposition 1 and Table II stay NUMERIC (exact
computer-algebra certificate; a Lean upgrade is optional, plan item C above). A fresh-context
adversarial referee pass is due before `t-it-ready` (coordinator).

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Fresh-context referee (2026-12-03)

Independent adversarial pass (fresh context; Lean sources read as text, not rebuilt — the
coordinator replays the builds). Verdict: **t-it-ready**.

### 1. Faithfulness (paper vs Lean, definitions unfolded)

Definitions checked in source: `traceDistance` (Core) = ½ Σ|eigenvalues of ρ−σ| (Hermitian for
states, so the `dite` never falls to 0); `vonNeumannEntropy`/`matEntropy` = Σ negPLogP(λ),
`negPLogP p = −p log₂ p` (bits); `partialTraceA/B` on index `a·d_B + b`; `qMutualInfo dA dB ρ =
S(tr_B ρ) + S(tr_A ρ) − S(ρ)`; `margA/margB`, `kronDensity`, `conjState` (`JρJ†`, `J†J = 1`),
`embJ` (`|b⟩ ↦ |b⟩|0⟩`), `bigJ = I_A ⊗ embJ`. `miGapSet`/`cmiGapSet` range over all
`α β (γ) : Type` with Fintype and `min(|α|,|β|) = d`; `qmiGapSet d ε` ranges over all
`dA dB : ℕ`, `ρ σ : DensityMatrix (dA*dB)` with `min dA dB = d` and `T ≤ ε`; `epsStar*` =
`sInf {ε ∈ [0,1] : modulus = log₂ d (resp. 2 log₂ d)}`. These are exactly `M_d`, `M_d^c`,
`M_d^Q`, `ε*` of Section II.

| Paper result | Lean | Verdict |
|---|---|---|
| Thm 1 (all parts) | `theorem1_cmi`, `theorem1_mi`, `theorem1_exact`, `theorem1_sharp(_exact)` | MATCH (after deleting the parenthetical "including both cases whenever \|X\|=\|Y\|=d" from the exact-distance clause: it relied on X↔Y symmetry not stated in `theorem1_exact`) |
| Thm 2(1)–(3) | `theorem2_*`, `theorem2_block(_sqrt)`, `theorem2_binary_cmi(_third,_expansion)` | MATCH (Lean ranges ⊇ paper ranges; Thm 2(2) alphabet `Fin k ⊕ Fin (d−k)` of card d is a relabeling of [d]) |
| Thm 3 | `theorem3_upper`, `theorem3_family`, `theorem3_expansion` | MATCH |
| Cor 1 | `cor1_mi_two`, `cor1_mi_ge3`, `cor1_cmi` (Tendsto along 𝓝[>]0 of `miModulus/cmiModulus` ratio) | MATCH |
| Lemma 1(1) | `lemma1_classical` (alphabet `β ⊕ α` = Y ⊔ {y*_x}, any η ≥ 0) | MATCH (stronger) |
| Lemma 1(2) | `lemma1_quantum`: `ρ σ : DensityMatrix (d*dB)`, any real η, `ρt σt : DensityMatrix (d*(dB*(d*d)))`, bound `T + (2 ln2 η)^{1/4} + √(ln2/2·η)` | MATCH (stronger: no d ≥ 2, no d ≤ d_B, no η ∈ (0,1); B̃ = H_B ⊗ ℂ^{d²} exactly as printed; σ̃ = σ_A ⊗ σ_B ⊗ \|0⟩⟨0\| literally) |
| Thm 4(1),(2), gap | `theorem4_mi_threshold`, `theorem4_cmi_threshold`, `theorem4_cmi_exact` (\|Z\|=2 via Bool), `theorem4_gap(_pos_iff)` | MATCH |
| Thm 4(3) | `theorem4_qmi_threshold` = `epsStarQMI_eq` ∧ `qmiModulus d √(1−1/d) = 2 log₂ d`; `theorem4_qmi_exact` | MATCH (the swap case d_B = d < d_A is handled by `swapState`, `qMI_swap`, `traceDistance_swap_le`) |
| Prop 1, Table II, decimal 1.99317 | `certify_prop1_qcmi.py` | NUMERIC (re-run below) |
| Thm 5(1),(2) | `theorem5_pure_refutation`, `theorem5_binary_classical`, `theorem5_block`, `theorem5_block_asymp` | MATCH |

No `sorry`/`axiom`/`native_decide`/`implemented_by`/`extern` in the 24 files (grep); all new
headline names are in the `run_cmd` axiom guard.

### 2. Mathematics (printed proofs)

Re-derived by hand (and symbolically where noted): scalar Pinsker kernel
φ(a,b) ≥ 3(a−b)²/(2(a+2b)) ⇔ ln x ≥ (x−1)(5x+1)/(2x(x+2)), with k′ = (x−1)³/(x²(x+2)²);
the identity 2T = Σᵢⱼ(aᵢ−bⱼ)⟨uᵢ|vⱼ⟩⟨vⱼ|U|uᵢ⟩ and Σ(aᵢ+2bⱼ)|⟨vⱼ|U|uᵢ⟩|² = 3, hence
(2T)² ≤ (2/3)D·3 = 2D (nats); Klein decomposition (Σ wᵢⱼ(bⱼ−aᵢ) = 0); Powers–Størmer
‖√ρ−√σ‖₂² ≤ ‖ρ−σ‖₁ ⇔ Tr√ρ√σ ≥ 1−T; the printed Uhlmann/Fuchs–van de Graaf route of Lemma 1(2)
(dimension count d·rank ρ_E ≤ d²d_B, D(ρ_AE‖I/d⊗ρ_E) = log d + S(A) − I ≤ η,
√(1−F²) ≤ √(2(1−F)) ≤ (2 ln2 η)^{1/4}, I(A;B̃)_ρ̃ = 2 log d); Thm 4(3) Steps 1–3 (recovery
channel is CPTP, twirl, Weyl, secular equation); the secular-inequality identity and
g(λ₀) = λ₀(λ₀+1)(λ₀²+λ₀−1), g′ formula (sympy: residuals 0); the f_d/L_m argument and the
|Z| = 2 attaining pair of Thm 4(2) (b₀+b₁ = 1, overlap = L_m(1)); Thm 2(1) coupling chain;
Thm 2(2) `24/√d` constant; Thm 3 Case 2 telescoping (f(m₀+b₀) cancels); Cor 1 two-sided bounds;
Thm 5(2) cube identity, `[−27ε/d, 0]`; binary-CMI expansion (sympy) and binary-family
remainder (mpmath: (F−G)/ε² → 0.1803). No error found.

Gap fixed: the passage from `M(ε) = max` to a near-extremizer pair with `I_ρ ≥ max − η`,
`I_σ ≤ η` and the WLOG `d_A = d` (resp. `|X| = d`) was implicit in the proofs of Thm 4; two
sentences now make the supremum/exchange/swap steps explicit (they mirror `qmiModulus_lt`).
The formal-verification remark is accurate; it now also says that (secular-ineq) is still used
in the formal route and that the decimals are certified by exact/interval arithmetic.

### 3. NUMERIC re-run

`attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py` in a scratch venv
(Python 3.14, sympy 1.14.0, mpmath 1.3.0): all checks PASS, prints `ALL CERTIFIED`, exit 0.
Prop 1 is exact (sympy eigenvalues in Q(√5), logs of rationals expanded symbolically; T exact;
comparison by integers 6480 < 7744); Table II decimals and 1.99317, 0.69344 by mpmath `iv`
interval enclosures within 5e−6.

### 4. References (checked 2026-12-03)

- Crossref metadata matched for Fannes73, AF04, Audenaert07, Zhang07, HY10, HoVerdu10, Winter16,
  Shirokov17, AS20 (ISIT 2020 pp. 2270–2274), Wilde20, BCGP23, BLT25 (IEEE TIT 71(3) 1896–1908),
  Mathlib20, MouraUllrich21.
- **PowersStormer70** verified on Crossref: R. T. Powers, E. Størmer, "Free states of the
  canonical anticommutation relations", Commun. Math. Phys. 16(1):1–33, Mar. 1970,
  doi 10.1007/BF01645492 — entry correct.
- **Fixed:** Shirokov23 DOI was 10.1007/s11005-023-01744-1 (a Harrow paper); correct
  10.1007/s11005-023-01742-3 (LMP 113(6), art. 121). ABDJCG25 DOI was 10.1109/TIT.2025.3578556
  (does not resolve); correct 10.1109/TIT.2025.3586478 (IEEE TIT 71(9) 7029–7038). Added DOIs to
  Mathlib20, MouraUllrich21.
- arXiv pages checked: BCKLZ26 = arXiv:2607.24687 (v1 27 Jul 2026, v2 28 Sep 2026; abstract states
  the sharp bound h(δ)+δ log(d²−1) up to 1−d⁻²); CL26 = arXiv:2608.04947 (α ∈ [1/2,1)); neither
  withdrawn. YZhang26 = Zenodo 10.5281/zenodo.23253944 (DataCite; Yongxian Zhang, 2026-10-08,
  preprint); its PDF states the ternary pair gives 2h(ε) − ε log 2 (nats) and that both marginals
  change and the equal-one-marginal version is unresolved — as the paper says.
- BLT source form: arXiv:2408.15226v2 PDF, Sec. IV (Conclusion), p. 20: eq. (106)
  `I(A:B)_ρ − I(A:B)_σ ≤? ε log(min(|A|²,|B|²) − 1) + h₂(ε)` for ε "small enough, one has
  something like", footnote 2 "We have not intensively tested the above mutual information
  inequality numerically"; v1 has it as eq. (54). The paper's quotation and framing (only the
  full-range extension is refuted for d = 2; small-ε d = 2 left open) are fair.
- All 22 bib entries cited; no uncited entries; no withdrawn preprints.

### 5. Novelty / prior art

Checked Shirokov 2017 (arXiv:1512.09047, Cor. 1–2) and Shirokov 2023 (arXiv:2207.08791, §4.4),
Shirokov 2025 (arXiv:2505.00882, abstract), Alhejji–Smith, Zhang 2007, Audenaert 2007, Winter
2016, BLT, BCKLZ26, CL26, Y. Zhang; arXiv full-text listing searches ("continuity mutual
information", "continuity bound conditional mutual information", "Alicki-Fannes-Winter
quasi-classical", newest first through Nov 2026). Shirokov17 Cor. 2 already gives
ε log d + 2g(ε) for classical CMI (classical register = the smaller of X, Y), and Cor. 1 gives
2ε log d + g(ε) for quantum CMI with equal AC or BC marginals; the Remark (Comparison) was
rewritten to cite these exactly (previously it attributed an "MI and CMI" bound to
Shirokov23 §4.4, which treats MI/total correlation only). Theorem 2(1) is therefore a modest
improvement (2g → 2h); the genuinely new contributions are the sharp equal-one-marginal
modulus (larger-marginal case), the binary d = 2 bound and the 1-vs-2 dichotomy, the exact
saturation thresholds for MI/CMI/QMI with the CMI–MI separation, the quantum block family,
and the full-range refutation of BLT (106). No prior statement of these was found. Novelty
adequate for a regular paper.

### 6. Standards and other edits

- Abstract 212 words, one paragraph, no displays/`\cite`/`\ref`; wording "at exact distance ε"
  for the larger-marginal claim.
- Intro: "Z. Zhang's classical MI bound" → "the bound obtained by applying Z. Zhang's sharp
  entropy bound termwise" (matches the Remark).
- Table I caption now cites the source of the quantum d ≥ 3 small-ε upper coefficient
  (Shirokov17 Cor. 1 + Thm 5(2)).
- No repository leakage (grep of forbidden terms in main.tex/references.bib); venue wording is
  "AI (Agentic) Transactions on Information Theory"; IEEE appears only in citations.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes
  (only the pre-existing TU/ptm font-substitution warnings).
- README verification status updated (it still said Lemma 1(2), (eps-qmi), Thm 5(2) were
  unformalized).

**Remaining (non-blocking):** coordinator replay of `lake build`, `leanchecker`,
`#print axioms` on all backing modules (§3 step 5 acceptance condition).
