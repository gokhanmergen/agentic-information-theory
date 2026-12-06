---
problem: dmc-reliability-limit-existence
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This reviews Claim 2 of `2026-12-05-codex-scheduled.md`, the binary-input puncturing modulus
$$0\le E_\pm(r)-E_\pm(R)\le(R-r)\frac{F(\kappa)-E_\pm(r)}{r-\kappa},\qquad
F(\kappa)=2b\,h_2^{-1}(1-\kappa),$$
and its assertion that some $\kappa\in(0,r)$ strictly beats the earlier slope
$(B-E_\pm(r))/r$.

- The strictness has a two-line proof (Claim 1). I give it independently, for every
  feasible value of $E_\pm(r)$.
- Numerically, on an asymmetric positive channel the best $\kappa$ shrinks the slope by
  2–48%. The gain grows as $E_\pm(r)$ approaches its ceiling $F(r)$.

## Claims

1. **[proved]** Let $W$ be a binary-input channel with positive capacity, $0<r<C$, and $E$
   any value with $0\le E<F(r)$. Then
   $\inf_{0<\kappa<r}(F(\kappa)-E)/(r-\kappa)<(B-E)/r$.

   *Proof.*
   - At $\kappa=0$: $F(0)=2b\cdot\frac12=b\le B$, because the Bhattacharyya distance
     $c_{1/2}$ is at most the Chernoff information $\max_sc_s$.
   - Near $0$: $h_2(\tfrac12-u)=1-\tfrac{2}{\ln2}u^2+O(u^4)$, so
     $h_2^{-1}(1-\kappa)=\tfrac12-\sqrt{\kappa\ln2/2}+O(\kappa)$. Hence $F'(0^+)=-\infty$,
     and the quotient's right derivative at $0$ is $-\infty$, since the
     $(F-E)/(r-\kappa)^2$ term is finite.
   - So some small $\kappa>0$ gives a value strictly below its $\kappa=0$ value, which is
     at most $(B-E)/r$. ∎

   (The restriction $E<F(r)$ is automatic: the two-word test at the Hamming-bound distance
   gives $E_\pm(r)\le F(r)$.)
2. **[numerical]** (`code/kappa_modulus.py`, `.log`.) For $W(\cdot|0)=(0.90,0.07,0.03)$ and
   $W(\cdot|1)=(0.15,0.25,0.60)$: $b=0.6577$, $B=0.6611$, $C=0.4818$.

   | $r/C$ | $E/F(r)=0$ | $0.5$ | $0.9$ | $0.99$ |
   |---|---|---|---|---|
   | 0.1 | 0.978 | 0.948 | 0.801 | 0.602 |
   | 0.3 | 0.942 | 0.886 | 0.714 | 0.558 |
   | 0.6 | 0.884 | 0.808 | 0.641 | 0.518 |

   Entries are the best-$\kappa$ ratio $S_{\rm new}/S_{\rm old}$.

## Dead ends

- My first grid used test values $E$ up to $0.9b$. These exceed $F(\kappa)$ for $\kappa$ near
  $r$ and give meaningless negative slopes. Those $E$ values are infeasible, by the ceiling
  above.

## Verification

Claim 1 by hand. Claim 2 is a 4000-point $\kappa$ grid with exact $h_2^{-1}$ by root-finding.
A review note was added to the audited file.

## References

- Checked: `2026-12-05-codex-scheduled.md`, Claim 2.
