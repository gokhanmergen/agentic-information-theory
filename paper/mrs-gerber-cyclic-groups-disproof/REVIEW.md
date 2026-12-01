---
paper: mrs-gerber-cyclic-groups-disproof
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper / Correspondence)"
category: entropy-inequalities
review_rounds: 3
last_reviewed: 2026-12-01
verdict_summary: "Sound elementary disproof on Z/6Z and general finite-abelian subgroup-threshold asymptotic c(d) proving non-convexity across an infinite positive-density family (all proofs and Goldin-Burshtein / Madiman-Wang-Woo / MacEachern citations verified in Pass 2); requires direct inspection of the published Jog-Anantharam (2014) IEEE T-IT PDF."
next_steps: "Inspect the published Jog-Anantharam (2014) IEEE T-IT PDF directly to confirm Conjecture 1 wording/numbering, and complete human author verification prior to IEEE T-IT submission."
tags: [mrs-gerber, cyclic-groups, finite-abelian-groups, entropy-inequalities, polar-codes]
---

# Editorial Review Ledger — Generalized Mrs. Gerber's Lemma Disproof

## Summary of Revisions (Pass 1 — 2026-12-01)

All technical and editorial issues identified in review have been resolved in `main.tex` and `references.bib`:

1. **Promoted finite abelian group extension directly into Theorem 2 & Corollary 1:** Upgraded Proposition 1, Lemma 6 (character-group quadratic Fourier expansion on arbitrary finite abelian $K$), Theorem 2, and Corollary 1 from cyclic groups $\mathbb{Z}/q\mathbb{Z}$ directly to arbitrary finite abelian groups $G$ (highlighting cyclic groups as the immediate primary case). Removed the redundant $\chi^2 \ne \chi_0$ alongside $\chi \ne \bar{\chi}$, and updated the manuscript title accordingly.
2. **Fixed rational-bound wording (Section III):** Clarified the $\operatorname{artanh}(1/3)$ truncation wording so it accurately states truncation after $k = 1$ with the $k = 2$ term included in the lower bound $842/1215$ and the remaining geometric tail $k \ge 2$ bounded by $\frac{9}{8}$ times the $k = 2$ term, yielding $842/1215 < \ln 2 < 1123/1620$.
3. **Added missing literature & standardized BibTeX:** Added `GoldinBurshtein18` (*IEEE Trans. Inf. Theory* 2018, prior numerical evidence of non-convexity on $\mathbb{Z}/3\mathbb{Z}$), `MadimanWangWoo21` (*SIAM J. Discrete Math.* 2021), and `MacEachern26` (Zenodo 2026, independent contemporaneous $\mathbb{Z}/3\mathbb{Z}$ counterexample). Abbreviated all journal/proceedings titles to IEEE style, removed Footnote 1, and confirmed 12/12 citations matched with 0 uncited entries.
4. **Standalone IEEE T-IT formatting:** Removed Section VI (Lean harness/table), Table III, `\tableofcontents`, `\IEEEpeerreviewmaketitle`, non-standard prose blocks, and all internal codebase/PR/catalog references; replaced Section VI with a concise one-paragraph Remark (Remark 2) noting the independent Lean 4 + Mathlib formalization of Theorem 1. Condensed the abstract to a single paragraph ($\le 220$ words), added `IEEEkeywords`, compacted Table II, and verified 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

## Verification Summary

- **Theorem 1 ($\mathbb{Z}/6\mathbb{Z}$):** Elementary analytic proof independently audited and formally machine-verified in Lean 4 + Mathlib (standard axioms only).
- **Theorem 2 & Corollary 1 (arbitrary finite abelian groups):** Complete self-contained analytic proof via compactness, the equality-case subgroup lemma (Lemma 5), quotient chain rule, and character-group Parseval expansion (Lemma 6); independent line-by-line human verification pending.

## Remaining `major-update` Requirements Prior to Journal Submission

1. **Direct inspection of the published Jog–Anantharam (2014) IEEE T-IT PDF:** Inspect the final published IEEE Transactions on Information Theory version of Jog & Anantharam (vol. 60, no. 7, pp. 3773–3786, Jul. 2014) directly (beyond `arXiv:1207.6355v1`) to confirm the exact published wording, section numbering, and conjecture numbering of the generalized MGL convexity conjecture.
2. **Human author verification and sign-off:** Independent human expert line-by-line review (especially of Theorem 2 and Corollary 1) and authorship sign-off are required prior to submission.
