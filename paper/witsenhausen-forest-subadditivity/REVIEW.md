---
paper: witsenhausen-forest-subadditivity
editorial_status: t-it-ready
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: zero-error
review_rounds: 3
last_reviewed: 2026-12-01
verdict_summary: "Standalone IEEE T-IT Regular Paper developing Berge-hyperforest and Euler-forest bounds for Witsenhausen's R_0 and Korner's complementary graph entropy, one-sided perfect-graph subadditivity, exact powers of C_5 OR C_5, and C_5^{v s} barriers; Pass 2 caught and fixed two inward-rounded Table I bounds."
next_steps: "Final literature sweep against zero-error OR-product combinatorics papers (Simonyi, Alon-Lubetzky) and independent human author sign-off prior to IEEE T-IT submission."
tags: [zero-error, witsenhausen-rate, graph-entropy, shannon-capacity, subadditivity]
compile_status: clean
human_signoff_required: true
---

# Editorial Review Record: Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy

## Editorial Verdict

**Status: Ready for human author sign-off and IEEE T-IT Regular Paper submission (`t-it-ready`).**

The manuscript has completed two review rounds (Round 1 mathematical audit + Round 2 / Pass 1 IEEE T-IT editorial revision) and compiles cleanly with zero errors, zero undefined references/citations, zero hyperref warnings, zero BibTeX warnings, and zero overfull hboxes.

## Summary of Pass 1 Revisions (2026-12-01)

1. **Title, Abstract, and Scope Harmonization ($R_0$ and $\bar{H}$):**
   - Retitled to *"Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy"*.
   - Compressed the 3-paragraph abstract to a single 195-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no inline citations) and added `\begin{IEEEkeywords}...\end{IEEEkeywords}`.
   - Added an explicit scope paragraph in Section I explaining how the Berge-hyperforest and Euler–forest bounds apply uniformly to both $R_0$ and $\bar{H}(\cdot, P)$, whereas the exact OR-power, finite-block violation, and $C_5^{\vee s}$ barrier analysis specializes to the unweighted capacity setting ($R_0$ and $\Theta$).
2. **Mathematical, Table, and Typesetting Fixes:**
   - **Lemma 1:** Added an explicit justification for passing from multiples $K = \ell t$ to general block lengths $K = \ell t + r$ ($0 \le r < \ell$) via existence of the chromatic-entropy limit (Koulgi *et al.* 2003) or trivial coordinate padding at $O(1/K)$ rate cost.
   - **Section II:** Defined binary entropy $h_2(p) := -p\log_2 p - (1-p)\log_2(1-p)$ prior to its use in Theorem 2(b).
   - **Theorem 3(a):** Replaced the script reference for $\alpha(F) = 2$ with the 1-line multiplicative-subgroup proof $(H_0 - 1) \cap H_0 = \{0,4,7,11\} \cap \{1,5,8,12\} = \emptyset$; noted $\alpha(F^{\boxtimes 2}) \le \lfloor \vartheta(F)^2 \rfloor = 6$ analytically and described the exact clique-search verification self-containedly.
   - **Table I:** Reworded the rightmost column header to *"Implied lower bound on $\Theta(F \OR C_5)$"* (eliminating the sign contradiction on row 3) and formatted cleanly with zero overfull hbox.
   - **Table II:** Corrected the mislabeled column 5 header from $\chi_f/\chi_\infty$ to $\chi_f(P_q)/\chi_\infty(P_q)$.
   - **Section V & VI titles:** Wrapped math macros in clean `\texorpdfstring{...}{...}` strings (zero `hyperref` PDF bookmark warnings).
3. **Standalone IEEE T-IT Hygiene & Zero Leakage:**
   - Removed all references to `REVIEW.md` (including Remark 2), internal repositories, repository scripts, and agent names.
   - Removed `\IEEEpeerreviewmaketitle`, `\paragraph*{Overview in plain terms}`, `\paragraph*{Notation at a glance}`, and `\section*{Contribution and AI-Use Statement}` (replaced with a concise `\section*{Acknowledgment}`), set empty `\markboth{}{}`, and updated the author block.
4. **Bibliography Updates (`references.bib`):**
   - Added **N. Alon and E. Lubetzky** (*IEEE Trans. Inf. Theory*, vol. 52, no. 5, pp. 2172–2176, May 2006) and **T. Bohman** (*Proc. Amer. Math. Soc.*, vol. 131, no. 11, pp. 3559–3569, Nov. 2003), cited naturally in Sections V and VI.
   - Corrected `CLR24` $\to$ `CLR23` as `@inproceedings` (*Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, Taipei, Taiwan, Jun. 2023, `arXiv:2305.07577`).

## Round 1 Audit Summary (2026-11-28, Resolved)

The Round 1 line-by-line mathematical audit verified Proposition 1, Theorem 1(a), Lemma 2, Theorem 2(a)–(c), Corollaries 1–3, Theorem 3 (including independent recomputation of $\alpha(F)=2$, $\alpha(F^{\boxtimes 2})=5$, $\vartheta(F)\approx 2.508811$), Theorem 4 (independent exact max-clique verification for $k=1,2$), and Theorem 5; flagged the projection gap in Theorem 6(a) for cross-factor blowups (resolved by restricting Theorem 6(a) to coordinate-factorized $s$-partite forest codes and documenting the explicit $2$-vertex counterexample in Remark 2); noted the one-sided perfect-graph corollary for $\bar{H}$ (now Corollary 2); and prompted adding Koulgi–Tuncel–Regunathan–Rose (2003) for the chromatic-entropy equivalence.

## Verification Checklist

- [x] Compiles cleanly with `/opt/homebrew/bin/tectonic -X compile main.tex` (0 errors, 0 undefined refs/citations, 0 hyperref warnings, 0 BibTeX warnings, 0 overfull hboxes).
- [x] Abstract is 1 paragraph, 195 words ($\le 220$ words), with `IEEEkeywords`.
- [x] Zero codebase, catalog, `REVIEW.md`, script, or agent-name leakage in `main.tex`.
- [ ] Independent human author mathematical verification, authorship finalization, and sign-off prior to journal submission.
