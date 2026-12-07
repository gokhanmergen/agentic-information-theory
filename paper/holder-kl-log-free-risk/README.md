# Minimax Kullback–Leibler Density Estimation Without a Density Floor: Log-Free Rates and an Exact Critical Hölder Radius

**Plain-language summary:** When a smooth (Hölder) probability density is estimated under Kullback–Leibler loss, densities that can vanish are harder to estimate (rate $n^{-\beta/(\beta+d)}$) than densities bounded away from zero (rate $n^{-2\beta/(2\beta+d)}$), and earlier upper bounds carried an extra $(\log n)^{d/(\beta+d)}$ factor. This paper removes that logarithm in every dimension. It then shows that, on an interval, the size $L$ of the Hölder constant alone decides which rate applies. Because a density must integrate to one, it cannot vanish on any interval when $L$ is at most the explicit critical radius $L_0(\beta)=\Gamma(\beta+2)/\Gamma(\beta-\lceil\beta\rceil+2)$. Above that radius the slow rate is exact for every smoothness $\beta$. At or below it, for $\beta\le 2$, the fast rate holds exactly, even at the critical radius, where densities such as $(\beta+1)x^\beta$ vanish at an endpoint. The cases $\beta>2$ below the threshold and dimensions $d\ge2$ remain open. Every theorem has a machine-checked Lean 4 proof.

## Files

- `main.tex`: standalone manuscript (`IEEEtran` single-column draft format).
- `references.bib`: BibTeX bibliography.
- `REVIEW.md`: peer-review ledger, paper-to-Lean verification map and primary-source log.
- `main.pdf`: compiled PDF (Tectonic).
