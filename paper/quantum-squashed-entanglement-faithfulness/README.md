# Sharp Inverse-Minimum-Dimension Faithfulness of Squashed Entanglement

**Plain-language summary:** Squashed entanglement is one of the most well-behaved ways to measure quantum entanglement between two systems, and a key question is how small it can be for a state that is a given distance away from being unentangled (separable). Earlier universal bounds either degraded with the product of both subsystem sizes $d_A d_B$ or suffered a fourth-power loss in the trace distance, whereas the antisymmetric state shows that no quadratic trace-distance lower bound can improve beyond $1/\min(d_A, d_B)$. This paper proves that for every finite-dimensional bipartite state of any rank, squashed entanglement is at least $T(\rho, \mathrm{SEP})^2 / (6\min(d_A, d_B)\ln 2)$ bits, settling the optimal inverse-minimum-dimension exponent $\alpha = 1$. The proof is completely self-contained: it separates the state from all separable states via Sion's minimax theorem, constructs a finite one-way measurement from a 12-atom complex Gaussian quadrature whose unbiased score has second moment at most $2\min(d_A, d_B) + 1$, applies a strictly positive quadratic score tilt, and bounds the resulting logarithmic gain by conditional mutual information via resolvent-integral data processing, twice-pinched local recovery, potential cancellation, and $n$-copy spectral pinching. All numbered results are kernel-verified in Lean 4.

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF.
- `REVIEW.md` — Peer-review ledger and Paper-to-Lean verification map.
