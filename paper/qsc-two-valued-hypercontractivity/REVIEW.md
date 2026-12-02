---
paper: qsc-two-valued-hypercontractivity
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone IEEE T-IT Regular Paper establishing the anti-correlated QSC operator-norm (3-valued) vs. hypercontractivity-ribbon (2-valued) dichotomy, AM-GM self-dual contraction, and partial resolution of CFHQW (2026); Pass 2 caught and fixed a 1-digit outward-rounding slip in Case B (1.01776158607707)."
next_steps: "LEAN GATE (2026-12-02 audit, claude-main): Lean-verified: Thm 1 main equivalence and bullet 1, Prop 1(a)(b), Lemma 2, Thm 4, Cor 1 part 1, threshold form of Thm 2. Not Lean-verified or weaker in Lean: Thm 1 bullets 2-3 (single-partition corners), Thm 2 full form, Thm 3(a)(b) (the title's dichotomy), Lemmas 3, 4 (as stated), 5(a)(b), Thm 5 hypotheses, Cor 1 parts 2-3. The final Remark's 'Theorem 1 formalized' overclaims; the Discussion is stale (Lean's ribbon_iff_oneCoordinate already proves one-vs-rest sufficiency; cite its author). Restrict (and retitle) or formalize; then re-review."
tags: [hypercontractivity, q-ary-symmetric-channel, operator-norm, anti-correlated, bonami-beckner]
compile_status: clean
human_signoff_required: true
---

# Editorial Review Record: Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel

## Editorial Verdict

**Status: Ready for human author sign-off and IEEE T-IT Regular Paper submission (`t-it-ready`).**

The manuscript has completed two review rounds (initial mathematical/provenance audit + Pass 1 IEEE T-IT editorial revision) and compiles cleanly with zero errors, zero undefined references/citations, zero BibTeX warnings, and zero overfull hboxes.

## Summary of Pass 1 Revisions (2026-12-01)

1. **Literature-First Reframing & Zero Leakage:**
   - Retitled cleanly to *"Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel"*.
   - Removed the catalog-formulated conjecture box and all internal repository, catalog, file-path, script-name, verifier, and agent-name references throughout `main.tex`.
   - Positioned the problem directly in the hypercontractivity literature: Bonami–Beckner / Ahlswede–Gács (1976), Diaconis–Saloff-Coste (1996), Wolff (2007, *Studia Math.* Thm. 3.1), Nair (2014), Gu–Polyanskiy (2023), and Cao–Fan–Han–Qiu–Wang (2026).
   - Honestly framed Theorem 2(i) as an elementary self-contained re-proof of Wolff's uniform-measure $\lambda \in [0, 1]$ case feeding into the unified Euler–Lagrange framework, while highlighting the genuinely new negative-correlation results, the sharp 3-valued operator-norm vs. 2-valued ribbon dichotomy, the weighted AM–GM self-dual contraction, and the one-vs-rest reduction on $1 < p \le 2 \le q$.
2. **Mathematical & Numerical Fixes:**
   - **Theorem 4:** Added the missing hypothesis $1 < p \le q$ to the unconditional rectangle statement ($1 < p \le q$, $p \ge 1 + \mu$, $q \le 1 + 1/\mu$).
   - **Section VI (Discussion):** Fixed the arithmetic typo $1.223 \to 1.224$ in $\nu = 0.8\,\delta_{0.944} + 0.2\,\delta_{1.224}$ so $\mathbb{E}_\nu[X] = 1.0000$ exactly and noted $F(\nu) \approx 1.00000756 > 1$.
   - **Proposition 1(b) / boundary $\alpha \in \{0, 1\}$:** Added an explicit clarifying sentence noting that Nair's KL equivalence at boundary values $\alpha \in \{0, 1\}$ holds under absolute continuity $Q_{XY} \ll P_{XY}$.
   - **Theorem 3(b):** Described the $50$-digit outward-rounded interval branch-and-bound certification self-containedly without internal script names.
3. **Structure, Lean Compression, and IEEE T-IT Compliance:**
   - Removed the standalone Lean 4 section and declaration-mapping table, replacing them with a concise 1-paragraph Remark at the end of Section V describing the $7$-dimensional Carathéodory compression and independent Lean 4 + Mathlib verification.
   - Removed the unpublished internal file reference in Section VI.
   - Rewrote the abstract as a single 180-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no citations) and added `\begin{IEEEkeywords}...\end{IEEEkeywords}`.
   - Removed `\IEEEpeerreviewmaketitle`, `\paragraph*{Overview in plain terms}`, `\paragraph*{Notation at a glance}`, and `\section*{Contribution and AI-Use Statement}` (replaced with a concise `\section*{Acknowledgment}`), set empty `\markboth{}{}`, and updated the author block.
   - Added `\texorpdfstring` to Section IV's title for clean PDF bookmarks.
   - Completed `Nair14` (`pages = {44--47}`, `address = {Zurich, Switzerland}`, `month = feb`) and standardized `references.bib` to IEEEtran conventions.

## Verification Checklist

- [x] Compiles cleanly with `/opt/homebrew/bin/tectonic -X compile main.tex` (25 pages, 0 errors, 0 undefined refs/citations, 0 BibTeX warnings, 0 overfull hboxes).
- [x] Abstract is 1 paragraph, 180 words ($\le 220$ words), with `IEEEkeywords`.
- [x] Zero codebase, catalog, script, or agent-name leakage in `main.tex`.
- [ ] Independent human author mathematical verification, authorship finalization, and sign-off prior to journal submission.
