# Sharp Minimax Redundancy and Exact Context-Tree Weighting Penalty for Power-Tailed Stationary Renewal Sources

**Plain-language summary:** Stationary binary renewal processes with power-law inter-arrival tail bounds $\mathbb{P}(T > k) \le C k^{-\beta}$ ($\beta > 1$) sit between finite-order Markov chains and arbitrary infinite-memory sources. We prove that the optimal minimax expected compression redundancy scales exactly as $\Theta(n^{1/(1+\beta)})$ and construct a single parameter-free universal code achieving this rate for all $(\beta, C)$ simultaneously, whereas Willems's classic unknown-past Context-Tree Weighting (KT-CTW) algorithm incurs an unavoidable $\log_2 n$ penalty—scaling as $\Theta(n^{1/(1+\beta)} \log_2 n)$ in the worst case and even along a subsequence for one fixed stationary ergodic renewal source. Every main theorem is formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
