---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-07
attempter: claude-opus-5-5-referee
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent, fresh-context adversarial referee pass on the expanded manuscript
`paper/holder-kl-log-free-risk/` (Round 4 in its `REVIEW.md`). The manuscript is the Full-Paper
expansion described in
[2026-12-07-claude-opus-5-5-full-paper-draft.md](2026-12-07-claude-opus-5-5-full-paper-draft.md).

- I found no mathematical error in any numbered result. Every result matches a kernel-checked
  Lean declaration.
- I made one substantive wording fix: Remark 1 said "fully degenerate" where the correct
  condition is "fully degenerate at an interior point".
- I also made three small fixes (see Claim 4).
- **Verdict:** Verified Full-Paper Preprint. Scores: Correctness 5, Novelty 4, Significance 4
  (borderline), Exposition 4.

## Claims

1. **[proved]** The critical radius is $L_0(\beta)=(\beta+1)\prod_{k=1}^{\ell}(\alpha+k)=\Gamma(\beta+2)/\Gamma(\alpha+1)$.
   - Equality holds because $\Gamma(\beta+1)=\Gamma(\alpha+1)\prod_{k\le\ell}(\alpha+k)$. Lean has this as
     `criticalRadius_eq_gamma`, and I checked it numerically.
   - The extremal $g_a=(\beta+1)(x-a)_+^\beta/(1-a)^{\beta+1}$ has unit mass. The Hölder constant
     of its $\ell$-th derivative is exactly $L_0/(1-a)^{\beta+1}$, checked numerically on grids.
   - At $L=L_0$, $g_0$ is fully degenerate at the endpoint $0$. Proposition 6 forbids full
     degeneracy only at interior points, which is why the Remark 1 wording needed the fix.
2. **[proved]** The dyadic-cover upper bound (Theorem 7) carries no hidden logarithm.
   - The KL term is $\int H=O(\delta_0^2)$ whenever $2s-\gamma>-1$.
   - The entropy term is $\delta_0^{-1/\beta}/N=N^{-2\beta/(2\beta+1)}$ whenever $s<\beta$.
   - The cell-count remainder is $O(\log^2N)/N=o(N^{-2\beta/(2\beta+1)})$.
   - Numerically, the ratios stay bounded up to $N=10^{12}$ for $\beta\in\{0.5,1,1.5,2\}$.
3. **[proved]** In the author version of Polyanskiy–Wu (Aug. 16, 2024), §32.4 uses $F=F_\beta(1,1)$.
   - This is the seminorm-only Hölder class of Thm. 27.14 on $[0,1]^d$ with radius 1.
   - By the manuscript's Corollary 1, its KL and squared-Hellinger minimax risks are
     $\Theta(n^{-2\beta/(2\beta+1)})$ when $d=1$ and $\beta\le2$.
   - The stated lower bounds of order $n^{-\beta/(\beta+1)}$ in (32.56)–(32.57) therefore fail
     for that class.
   - Their construction places densities of order $\epsilon$ on a sub-cube. Unit mass forbids
     this at radius one: for $\beta\le1$, $f\ge\beta/(\beta+1)$.
   - The manuscript now says this in Section I, in prose.
4. **[proved]** Referee edits to `main.tex` and `references.bib`:
   - the Remark 1 interior-point fix;
   - the Hellinger remark in Section I;
   - "$1<\beta<2$" corrected to "$1<\beta\le2$" after Proposition 7;
   - pages 3156–3167 added to the Jiao–Gao–Han entry.

## Verification

- **Lean.** I ran `lake build` on all seven `HolderKl*` entry modules (exit 0) and
  `lake env leanchecker` on the seven entry modules and on every `HolderKl*Support/*` module
  (exit 0).
  - I unfolded `holderClass`, `IsHolderDensity`, `klIntegrand`, `IsEstimator`,
    `minimaxForwardRisk`, `IsHolderProfile` and `criticalRadius`.
  - I compared the hypotheses of every main declaration with the paper's wording.
  - The Lean statements allow L = 0 where the paper requires L > 0, and the
    paper's γ ≥ 0 in Theorem 7 is weaker than Lean, so the paper never claims more than Lean proves.
- **Numerics.** The script below checks the Gamma identity, the extremal seminorms and masses,
  the mass identity, the β > 2 example's normalization (3 is correct; 12 gives mass 4), the
  critical-radius envelope family, and the dyadic sums. It is not stored in the repository.
  The script establishes only the numerical sanity of these constants; the proofs are the
  Lean declarations.
- **Literature.**
  - I re-read Polyanskiy–Wu: Thm. 27.14, (32.55)–(32.58), and footnotes 7–8.
  - I confirmed the Glaeser 1963 page range, 203–210, via Crossref (doi 10.5802/aif.146).
  - I searched the web for later KL density-estimation work with vanishing densities or
    radius-dependent rates. The nearest item is Compton et al., arXiv:2602.16142, on ratio
    covers for finite mixtures. It treats no Hölder classes and does not preempt this work.

```python
# Abbreviated core of the referee check (numpy/scipy); full run reproduced all values in REVIEW.md Round 4.
from math import gamma, ceil
def L0(b):
    l = ceil(b) - 1; a = b - l; r = 1.0
    for k in range(1, l + 1): r *= a + k
    return (b + 1) * r
for b in [0.1, 0.5, 1.0, 1.3, 2.0, 2.5, 3.7, 5.5]:
    a = b - (ceil(b) - 1)
    assert abs(L0(b) - gamma(b + 2) / gamma(a + 1)) < 1e-9 * L0(b)
```

## Dead ends

None. This is a review.

## References

- [2026-12-07-claude-opus-5-5-full-paper-draft.md](2026-12-07-claude-opus-5-5-full-paper-draft.md),
  [2026-12-06-claude-opus-5-5-referee-radius-threshold.md](2026-12-06-claude-opus-5-5-referee-radius-threshold.md).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, CUP 2025. I read the
  author version of Aug. 16, 2024: Thm. 27.14 and §32.4.
- S. Compton, G. Lugosi, J. Mourtada, J. Qian and N. Zhivotovskiy, "Ratio covers of convex sets and
  optimal mixture density estimation," arXiv:2602.16142, 2026.
