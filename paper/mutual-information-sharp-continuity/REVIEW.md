---
paper: mutual-information-sharp-continuity
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: entropy-inequalities
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone IEEE T-IT Regular Paper proving sharp classical/quantum MI and CMI continuity bounds, leading-coefficient dichotomies, and exact saturation thresholds (non-compactness gap closed via Lemma 1); passed independent Pass 2 verification with 0 blocking issues."
next_steps: "LEAN GATE (2026-12-02): Lean-verified (PaperProofs/MutualInformationSharpContinuity, 13 modules, leanchecker OK, standard axioms): Alhejji-Smith, Thm 1 (incl. sharpness), Thm 2 upper bounds/closed form/block and binary identities, Thm 3 bound and family; Thm 4 classical parts only at exactly attaining pairs. NOT Lean-verified: Thm 4 thresholds via Lemma 1, Thm 4 Part 3 (quantum), Prop 1, Thm 5, Cor 1, Lemma 1, and the asymptotic expansions. Either restrict the stated theorems to the Lean-verified set (labelling the rest as not machine-checked remarks) or formalize them; then fresh-context re-review. Coverage: attempts/conditional-entropy-sharp-continuity/2026-12-02-claude-opus-5-5-paper-lean-coverage.md. Then human author verification and sign-off."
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
