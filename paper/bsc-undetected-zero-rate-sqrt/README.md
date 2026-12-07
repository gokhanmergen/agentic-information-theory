# Exact Zero-Rate Square-Root Scaling of the Undetected-Error Exponent on the Binary Symmetric Channel

**Plain-language summary:** On a binary symmetric channel with crossover probability $p \in (0, 1/2)$, the undetected-error exponent under erasure decoding approaches Telatar's zero-rate limit $J/2 = D_2(p \| 1 - p)/2$ as the rate $R \to 0^+$. Classical distance-based converses built from linear programming or spherical packing certify only a weaker $\Omega(\sqrt{R / \log(1/R)})$ deficit. We prove the exact two-sided square-root scaling $c_p \sqrt{R} \le J/2 - E_u(\mathrm{BSC}_p, R) \le C_p \sqrt{R}$ for all sufficiently small $R > 0$ with explicit positive constants, combining Gilbert–Varshamov pairwise-test achievability with a self-contained finite Bernoulli Sudakov minoration proved directly by exponential weights on the channel noise cube. Every main theorem and explicit constant is formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
