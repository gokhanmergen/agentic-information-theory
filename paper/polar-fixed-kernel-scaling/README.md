# Fixed-Kernel Binary Polar Codes Approaching Optimal Scaling Exponent Two on the Binary Symmetric Channel

**Plain-language summary:** Polar codes achieve Shannon capacity with $O(N \log N)$ complexity, but Arıkan's $2\times 2$ kernel converges to capacity much more slowly than random codes (scaling exponent $\mu \approx 3.63$ on the erasure channel and $\le 4.63$ on general symmetric channels, versus the optimal $\mu = 2$). While prior work reached $\mu \to 2$ on the binary symmetric channel only by dynamically changing kernels across the polarization tree or preparing $O(\sqrt{\ell})$ distinct kernels, this paper proves that a single fixed invertible binary kernel $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ achieves scaling exponent arbitrarily close to $2$ on every binary symmetric channel under Arıkan's plain successive cancellation decoder. The proof establishes a uniform one-step entropy-potential contraction over all finite-output BMS channels by combining a monotone quantile-bracket degradation mesh, truncated prefix hashing over finite-field multiplication kernels $\mathbb{F}_{2^\ell}^\times$, universal binary-surprisal exponential tails, and Bhattacharyya/Walsh endpoint distance bounds.

## Files

- `main.tex` — Standalone manuscript (`IEEEtran` single-column draft format).
- `references.bib` — Complete BibTeX bibliography.
- `REVIEW.md` — Peer-review ledger, paper-to-Lean verification map, and primary-source verification log.
- `main.pdf` — Compiled PDF (generated via Tectonic).
