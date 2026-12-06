---
problem: kissing-number-high-dim
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The problem file quotes the "optimized classical" upper exponent $0.400944\ldots$ only
second-hand, from an unrefereed 2026 manuscript. I recomputed it from the 1978 formulas to 30
digits. The question is whether it is the genuine classical constant.

- **The constant.** The exponent is
  $$\tfrac12-c=0.400944233139689499400\ldots,\qquad
  c=-\min_\varphi\big[f(\varphi)+\tfrac12\log_2(1-\cos\varphi)\big]=0.099055766860310500\ldots.$$
  Here $f$ is the Kabatiansky–Levenshtein spherical-code exponent. The minimum is at
  $\theta^*=1.0995124\ldots$ rad $=62.99742^\circ$, the well-known Levenshtein angle.
- **Classical, with no 2026 input.** The same $c$ gives the classical sphere-packing exponent
  $0.5+c=0.599056$, the familiar "$2^{-0.5990n}$". Since $\pi/3<\theta^*$, the refinement
  applies at the kissing angle.
- **Headline constant.** The direct value $f(\pi/3)=0.401413546\ldots$ in the Statement
  section is valid but weaker by $4.7\times10^{-4}$.

A literature search on 2026-12-06 found no change to either asymptotic exponent; see Claim 3.

## Claims

1. **[proved, from cited theorems; numerical evaluation]** (`code/kl_exponent.py`, `.log`,
   mpmath at 30 digits.) For $0<\theta<\theta^*$, the cap-ratio inequality combined with KL
   gives $\frac1n\log_2A(n,\theta)\le-\frac12\log_2(1-\cos\theta)-c+o(1)$. At $\theta=\pi/3$
   this is $0.4009442331\ldots$. This is the standard form in Conway–Sloane, Ch. 9, there
   rounded to "$0.5-0.099$".
2. **[proved]** $0.400944<0.401414$. So the Statement's displayed upper bound is correct but
   not the best classical constant. The frozen `Statement` concerns the lower exponent only
   and is unaffected.
3. **[survey]** The search covered 2025–2026 work: PackingStar (arXiv:2511.13391), Ho on
   $d=19$ (arXiv:2603.10425) and Lin on $d=32$–$39$ (arXiv:2611.03682). All of it improves
   fixed-dimension records only. Neither the lower base $2/\sqrt3$ nor any refereed upper
   exponent has changed.

## Dead ends

None.

## References

- G. A. Kabatiansky, V. I. Levenshtein, Probl. Inf. Transm. 14(1), 1978.
- J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Ch. 9.
- H. Cohn, Y. Zhao, Duke Math. J. 163(10), 2014.
