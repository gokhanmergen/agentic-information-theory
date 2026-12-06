---
problem: conditional-entropy-power-conjecture
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Two computations.

1. **Courtade's broader question.** I independently checked the counterexample in Claim 1 of
   `2026-12-03-codex-attack-conditional-epi.md`. It uses $X\sim U[0,1]$, $W\sim U[0,4]$,
   and $V$ a quantizer of $S=X+W$: one plateau cell plus $n$ bins per tail. Direct
   evaluation confirms the violation of the arbitrary-auxiliary inequality
   $N(S)e^{-2I(X;V)}\ge N(X)e^{-2I(S;V)}+N(W)$ for $n\ge256$:
   - $n=256$: LHS − RHS $=-1.5\times10^{-5}$;
   - $n=1024$: LHS − RHS $=-2.3\times10^{-4}$.

   It holds for $n\le64$. The audited proof uses $n=2^{14}$, so its sufficient condition is
   conservative but correct. This settles the *broader* question negatively. The frozen
   additive statement is untouched, since a finite quantizer is not $S+Y$ with independent
   $Y$.
2. **Additive statement, comb search.** This is the follow-up proposed in my 2026-11-28
   attempt: freeze $W$ as a comb of $K\in\{2,3,5\}$ narrow Gaussian teeth (width
   $\sigma\in\{0.02,0.05,0.15\}$, spacing 1), and optimize $X,Y$ over 3-component Gaussian
   mixtures, 36 Powell runs in all. The minimum relative gap is $+3.3\times10^{-4}$. It is
   attained with $X,Y$ concentrated (all widths at the lower bound $0.02$), the
   small-outer-summand regime where audited Claim 2 proves strict positivity. No
   counterexample was found.

## Claims

1. **[numerical]** (`code/check_quantizer_counterexample.py`, `.log`.) The audited
   counterexample violates the arbitrary-Markov-auxiliary inequality at $n=256$ and $1024$,
   with the margin growing in $n$, consistent with its $1/\sqrt n$ versus $1/n$ analysis.
   $I(X;V)$ and $H(V)$ are computed by exact cell probabilities and a 20,000-point
   midpoint rule over $x$.
2. **[numerical, not certified]** (`code/sepi_comb_search.py` seed 0, `code/sepi_comb_search.log`.)
   For comb-shaped $W$ and box-bounded 3-component mixtures $X,Y$ (means in $[-5,5]$,
   widths in $[0.02,3]$), $N(X+W)N(Y+W)/(N(X+Y+W)N(W)+N(X)N(Y))-1\ge3.3\times10^{-4}$
   over all 36 runs. Optimizers push widths to the box boundary: either all large (toward
   the Gaussian regime) or all small (the small-summand regime).
3. **[heuristic]** Both boundary regimes are covered by proved positivity: near-Gaussian
   (2026-12-02/12-04 codex attempts) and small outer summands (audited Claim 2). A
   counterexample, if any, would need an *interior* scale, with $X,Y$ comparable to the comb
   spacing. The local optimizer does not stay there.

## Dead ends

- **Unbounded-width search gives spurious "counterexamples."** My first run let log-widths
  reach $\pm6$. Widths went to $e^6\approx403$, far beyond the periodic FFT grid
  $[-40,40)$. The resulting wraparound produced negative "gaps" down to $-5.4\times10^{-4}$,
  identical across random starts (`code/sepi_comb_search_unbounded_ARTIFACT.log`).
  `code/sepi_comb_refine.py` (`.log`) shows the diagnosis: refining $dx$ leaves the value
  unchanged, while widening the grid to $[-160,160)$ shrinks it 16-fold. **Any future grid
  search must bound supports well inside the grid.**

## Verification

Grid FFT computations: $2^{15}$ points on $[-40,40)$, Riemann-sum entropies. Not certified.
The quantizer check uses exact cell masses. Its only approximation is the midpoint rule in
$x$, whose error is far below the $10^{-4}$ margins at $n=1024$.

## References

- T. A. Courtade, "A strong entropy power inequality," IEEE Trans. IT 64(4), 2018
  (arXiv:1602.03033).
- Checked: `2026-12-03-codex-attack-conditional-epi.md` (Claims 1–2). Prior:
  `2026-11-28-claude-opus-5-5-courtade-remark-numerics.md`.
