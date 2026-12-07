# A Universal Pure-Shannon Proof of the Exact MBR-Adjacent Facet for All $(n, k, d)$ Regenerating Codes

**Plain-language summary:** In distributed storage systems, exact-repair regenerating codes trade per-node storage against repair bandwidth, but their exact tradeoff has remained open outside special regimes ($d = k$ or $k = 3$). We prove a single closed-form pure-Shannon converse valid for all $3 \le k \le d < n$ that matches both the Minimum-Bandwidth-Regenerating (MBR) point (mode $\mu = 1$ of Elyasi and Mohajer's Cascade codes) and the adjacent Cascade corner (mode $\mu = 2$) with exact equality, settling the entire MBR-adjacent boundary segment of both the exact-repair region and the Shannon outer bound. The proof relies on a nonnegative dual certificate obtained from an explicit $\ell_\infty$-contraction obeying an exact conservation law. All converse, contraction, and endpoint-equality theorems are formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
