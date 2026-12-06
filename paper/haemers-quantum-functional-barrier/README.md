# Collapse of Clique-Fitting Tensor Ranks and Upper Quantum Functionals to Haemers Minrank, with Odd-Cycle and Perfect-Hashing Barriers

**Plain-language summary:** Higher-order tensor methods—partition rank, slice rank, and the upper quantum functionals of Christandl, Vrana, and Zuiddam—have been proposed as stronger algebraic upper bounds on the Shannon zero-error capacity of graphs. We prove that when applied to clique-fitting tensors, all of these asymptotic bounds collapse identically to the regularized scalar Haemers minrank over every field. On odd cycles $C_n$ ($n \ge 5$), this locks every such bound at $n/2 > \vartheta(C_n)$ and yields the exact fitting ranks $14$ and $49$ for $C_7^{\boxtimes 2}$ and $C_7^{\boxtimes 3}$ over every field. A separate two-leg restriction theorem establishes a blocklength-uniform $2/q$ quantum-functional barrier for perfect $q$-hashing tensors retaining repeated-word support. All main results are formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
