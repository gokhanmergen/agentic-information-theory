# An Analytic Coded-Placement Converse and Exact Optimality at the $t = 1$ Maddah-Ali--Niesen Caching Corner

**Plain-language summary:** In centralized coded caching with $N$ files and $K$ users, the Maddah-Ali--Niesen (MAN) scheme achieves broadcast rate $(K - 1)/2$ at cache memory $M = N/K$ using uncoded prefetching, but determining whether arbitrary coded cache placement can beat this rate has remained open for general $(N, K)$ below $N = \binom{K}{2}$. We prove a single parameter-uniform analytic Shannon converse $R + \frac{K(K - 2) + K \cdot 2^{-(K - 3)}}{2N} M \ge K - \frac{3}{2} + 2^{-(K - 2)}$ valid for every $K \ge 7$ and $\lceil (K - 1)^2 / 2 \rceil \le N \le \binom{K}{2}$ (plus $(5, 4)$ and $(13, 6)$), settling exact coded-placement optimality $R^*(N, K, N/K) = (K - 1)/2$ and strictly improving Yu--Maddah-Ali--Avestimehr (2019) Theorem 2 on $\lfloor (K - 1)/2 \rfloor$ integer file counts per $K \ge 7$. The proof combines $S_N \times S_K$-symmetrization, MAN-centered Shannon inequalities, a width-2 geometric concavity telescope, and closed-form credit elimination. All operational converse, telescope, sign, and achievability theorems are formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
