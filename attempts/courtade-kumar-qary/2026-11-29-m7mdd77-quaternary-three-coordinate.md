---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=4$ and $n=3$, the unique maximizers are the
   permuted coordinate projections for every $0<\alpha<3/4$.

We use the [coordinate compression and cubic posterior profiles](2026-11-29-m7mdd77-ternary-three-coordinate.md)
from the ternary case. Recursing over the heights of one coordinate
gives 232,847 nonempty downsets and 40,233 distinct profiles. The
verifier checks that a size-sixteen downset has the slab profile
exactly when it is a slab. The middle comparison aggregates
independent bounds over all 2,279 unbalanced size patterns.

## High noise

Write $\rho=1-\tfrac43\alpha$. The coefficient of $\rho^2/2$ for a
slab is $3/4$. The exact coefficient gaps are $13/128$ for the
competing size-sixteen profiles and $9/85$ for unbalanced patterns
using per-size maxima. On $0\le\rho\le1/16$ the product kernel
gives $u\ge p/2$, $|u'|\le13p$, $|u''|\le65p$, and $|u'(0)|\le9p$.
Taylor expansion in the ternary proof bounds the error per term by
$$
\frac{4(13p\rho)^3}{6p^2}+\frac{(33p\rho^2)(22p\rho)}{2p}
<2048p\rho^3 .
$$
Thus the gap is at least $\tfrac{13}{256}\rho^2-4096\rho^3>0$
for $0<\rho\le2^{-17}$, for either the competing equal-size fibers
or the full unbalanced comparison.

## Low noise

A size-sixteen downset other than a slab has at most 86 ordered
internal distance-one pairs. At least $16\cdot9-86=58$ ordered
distance-one pairs leave it, compared with 48 for a slab. Outside
the fiber $u_y\le3\alpha$ by the union bound. For exactly one error
the competitor's entropy contribution is at least
$$
\frac{58}{64\cdot3}\alpha(1-\alpha)^2\bigl(\ln(1/\alpha)-\ln3\bigr)
\ge\frac{\alpha}{4}\frac{119}{100}\bigl(\ln(1/\alpha)-\ln3\bigr)
$$
for $0<\alpha\le2^{-32}$. The slab's contribution is at most
$(\alpha/4)(\ln(1/\alpha)+1+\ln3)$. The excess of the former
bound after division by $\alpha/4$ is positive, since
$$
\frac{19}{100}\ln(1/\alpha)-\frac{219}{100}\ln3-1
\ge\frac{17}{10}\ln2-1>0 .
$$
An unbalanced label law has entropy at most $\ln4-1/4096$ by
the quadratic tangent bound at $1/4$. The dictator loses at most
$2\sqrt\alpha+3\alpha<1/4096$ in the given interval.

## Exact middle interval

The verifier covers $[2^{-17},1-2^{-32}]$ in $\rho$. Its right
endpoint corresponds to $\alpha=\tfrac34 2^{-32}$, so the
computational and analytic regions cover every admissible value.
The verifier uses dyadic interval enclosures for the cubic
posteriors and their derivatives.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_quaternary_three_coordinates.py

The exact run covers 168 intervals, with maximum bisection depth 30.
