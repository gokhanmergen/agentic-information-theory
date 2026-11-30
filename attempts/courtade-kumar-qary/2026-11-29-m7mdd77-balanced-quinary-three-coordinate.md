---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** With five input symbols and three coordinates, the
   permuted coordinate projections uniquely maximize mutual information
   among quantizers with five equiprobable output labels for every
   $0<\alpha<4/5$.

## Balanced compressed fibers

Each fiber has size $25$ in the $125$-point grid. The
[coordinate compression](2026-11-29-m7mdd77-ternary-three-coordinate.md)
bounds each fiber score above by that of a downset of the same size,
with a strict improvement if a fiber other than a slab becomes a
slab. A partition into five slabs must use a common coordinate.

Each downset is an initial segment in the third coordinate above
each cell of a five-by-five matrix, with row and column heights
weakly decreasing. The verifier generates every decreasing row
and recurses over rows that are pointwise bounded by the previous
row. It uses the sum of available heights to count and enumerate
exactly those matrices of total size $25$. There are $82,430$ such
matrices. Transposition of the matrix and repeated profiles are
removed, leaving $13,891$ posterior profiles. The verifier checks
that the slab profile occurs precisely for slabs.

The cubic posterior and its derivative are computed as in the
[three-coordinate certificate](2026-11-29-m7mdd77-ternary-three-coordinate.md).
The verifier compares each other size-$25$ profile with a slab.
This implies the balanced quantizer comparison by summing fiber
scores. For equality, every fiber must be a slab on the same
coordinate, and the labels specify a permutation.

## High noise

Set $\rho=1-\tfrac54\alpha$ and let $\Delta=44/625$. For a
size-$25$ fiber, the verifier bounds the degree-one coefficient
$Q_A$ of $\rho^2/2$ in its score by $Q_\ell-\Delta$ if the
profile differs from the slab, where $Q_\ell=4/5$.
Write $p=1/5$ and $u_y=P(X\in A\mid Y=y)$. The same spectral
estimate as in the unrestricted ternary four-coordinate proof yields
$$
\mathbb E[(u_Y-p)^2]/p
\le\rho^2(Q_\ell-\Delta+\Delta\rho^2).
$$
For the competitor $u_y/p\ge(1-\rho)^3\ge1-3\rho$.
For a slab $u_y/p\le1+4\rho$. The second derivative
$\phi_p''(u)=1/u$ gives a lower bound on the score gap of
$$
\frac{\rho^2}{2}\left[\frac{Q_\ell}{1+4\rho}
 -\frac{Q_\ell-\Delta+\Delta\rho^2}{1-3\rho}\right].
$$
It is positive for $0<\rho\le2^{-7}$. Indeed, after cross
multiplication the numerator in brackets is
$\Delta-(7Q_\ell-4\Delta)\rho-\Delta\rho^2(1+4\rho)$,
and the rational lower bound at cutoff checked by the verifier
is strictly positive.

## Low noise

A size-$25$ downset other than a slab has at most $186$ ordered
Hamming-distance-one pairs inside it. Thus at least
$25\cdot12-186=114$ ordered pairs leave it, compared with $100$
for a slab. Outside the fiber $u_y\le3\alpha$. Counting a single
coordinate error gives an entropy contribution at least
$$
\frac{114}{125\cdot4}\alpha(1-\alpha)^2
          (\ln(1/\alpha)-\ln3)
\ge\frac{\alpha}{5}\frac{1139}{1000}(\ln(1/\alpha)-\ln3)
$$
for $0<\alpha\le2^{-40}$. The slab contribution is at most
$(\alpha/5)(\ln(1/\alpha)+1+\ln4)$. The excess of the former
bound, divided by $\alpha/5$, is at least
$$
\frac{139}{1000}\ln(1/\alpha)
 -\frac{1139}{1000}\ln3-\ln4-1
\ge\frac{1086}{625}\ln2-1>0.
$$
Here $3^5<2^8$ and $\ln2\ge2/3$. The fibers have the same
prior, so the larger entropy contribution gives the smaller score.

## Exact middle interval

The verifier covers $[2^{-7},1-2^{-40}]$ in $\rho$. Its right
endpoint corresponds to $\alpha=\tfrac45 2^{-40}$, so it overlaps
the low-noise proof. The exact dyadic comparison certified $79$
subintervals at maximum depth $38$.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_quinary_three_coordinates.py
