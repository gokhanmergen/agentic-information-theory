# Log-Free Minimax Forward Kullback--Leibler Risk for Hölder Densities Without a Density Floor

**Plain-language summary:** In nonparametric density estimation under forward Kullback–Leibler (KL) loss, densities that are allowed to vanish suffer a slower minimax rate ($n^{-\beta/(\beta+d)}$) than densities bounded away from zero ($n^{-2\beta/(2\beta+d)}$), and standard Hellinger-based upper bounds carry an extra logarithmic factor $(\log n)^{d/(\beta+d)}$. This note eliminates that logarithmic factor for every dimension $d \ge 1$, smoothness $\beta > 0$, and Hölder seminorm radius $L > 0$ by additively shifting a proper supremum-norm cover and averaging its sequential Bayesian predictors, establishes the matching $O(N^{d/(\beta+d)})$ pointwise redundancy bound and self-contained uniform metric entropy for seminorm-only densities, and proves the matching lower bound whenever the class contains a density with radius slack vanishing on an open subcube.

## Files

- `main.tex` — Standalone manuscript (`IEEEtran` single-column draft format).
- `references.bib` — Complete BibTeX bibliography.
- `REVIEW.md` — Peer-review ledger, paper-to-Lean verification map, and primary-source verification log.
- `main.pdf` — Compiled PDF (generated via Tectonic).
