---
problem: li-medard-conjecture
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This file is an independent check of the conjectured inequality
$\mathbb E[(T_\rho f)^q]\le(\alpha^q+(1-\alpha)^q)/2$ for balanced Boolean $f$. The grid is
$\alpha\in\{0.02,0.1,0.2,0.3,0.4,0.48\}$ and $q\in\{1.05,1.3,1.6,1.9,2\}$, 30 settings in all.

- **Exhaustive for n ≤ 4.** All balanced functions were checked, including all 12,870 at
  $n=4$. No violation was found.
- **Local search for n = 5, 6.** Best-improvement swap search from random balanced starts
  (30 starts at $n=5$, 12 at $n=6$) ended at a dictator in every run that reached the
  maximum. No violation was found.
- **Runner-up.** At every grid point, the best non-dictator for $n\ge3$ is majority on three
  coordinates or a relabeling of it.
- **Exact deficit at q = 2.** Here the margin is exactly $(\rho^2-\rho^6)/16$. This vanishes at
  $\rho\to0$ and at $\rho\to1$, which matches the weak margins seen at $\alpha=0.48$ (for
  example $-5\times10^{-6}$ at $q=1.05$).

None of this bears on the claimed proof by L. Yu, which is audited in the earlier files in this
folder. The evidence is only that small cases show no counterexample.

## Claims

1. **[numerical]** (`code/lm_small_n.py`, `.log`.)
   - **Exhaustive range.** No balanced $f$ on $n\le4$ variables violates the inequality on the
     grid. The maximum of LHS − RHS is $\le 4\times10^{-16}$, which is rounding, and it is
     attained only at dictators.
   - **Local search.** For $n=5,6$, swap local search found nothing above dictators.
   - **Reading the log.** An entry of $-1.00$ in the non-dictator column means that every
     local-search run ended at a dictator.
2. **[proved]** At $q=2$, Maj3 satisfies
   $\mathrm{RHS}-\mathbb E[(T_\rho\mathrm{Maj}_3)^2]=(\rho^2-\rho^6)/16$.
   - **Proof.** For a 0/1 function, $\mathbb E[(T_\rho f)^2]=\sum_S\rho^{2|S|}\hat f(S)^2$.
   - Maj3 has $\hat f(\emptyset)^2=1/4$, three level-1 coefficients each with
     $\hat f(\{i\})^2=1/16$, and one level-3 coefficient with $\hat f^2=1/16$.
   - A dictator has $\hat f(\emptyset)^2=1/4$ and $\rho^2/4$ at level one.
   - The difference is $\rho^2/4-3\rho^2/16-\rho^6/16=(\rho^2-\rho^6)/16$. At $\alpha=0.1$
     ($\rho=0.8$) this is $0.023616$, matching the log.

## Dead ends

None.

## Verification

No reviewer.

## References

- Problem file; earlier attempts in this folder, for L. Yu, arXiv:2611.00868, and its audit.
