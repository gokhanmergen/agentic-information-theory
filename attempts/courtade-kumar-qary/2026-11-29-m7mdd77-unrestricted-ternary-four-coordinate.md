---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For the ternary symmetric channel with four input
   coordinates, every function to three output symbols satisfies the
   conjectured bound throughout $0<\alpha<2/3$. Equality holds exactly
   for the permuted coordinate projections. This completes the case
   with unbalanced output probabilities and uses the
   [balanced proof](2026-11-29-m7mdd77-balanced-ternary-four-coordinate.md)
   for the remaining functions.

## Enumeration of compressed fibers

Write $N=81$, $k=|A|$, $p=k/N$, $\rho=1-\tfrac32\alpha$ and
$s=(1-\rho)/3$. [Coordinate compression](2026-11-29-m7mdd77-ternary-three-coordinate.md)
allows us to upper bound each fiber score by that of an order ideal
of size $k$. Along the first coordinate an order ideal has three
nested slices in $[3]^3$. The verifier lists the 980 three-dimensional
order ideals as height matrices and, for each middle slice, pairs
every containing top slice with every contained bottom slice.
There are 17,792,748 resulting order ideals including the empty one.

Each coordinate has a vector of three slice sizes. A permutation of
coordinates preserves the posterior profile, so it suffices to require
these vectors to be lexicographically nonincreasing across coordinates.
The lexicographic order is the order of the base-32 encodings, as every
slice size is at most 27. The verifier retains 868,646 grids, then
deduplicates their posterior profiles to obtain 763,852 profiles,
including the empty one. In particular, the size-27 count of 10,518
agrees with the separate balanced verifier.

At each output $y$, let $c_j(y)$ count the pairs of a point in $A$ and
a choice of $j$ matching coordinates with $y$. The posterior is
$$
u_y=\sum_{j=0}^4 c_j(y)s^{4-j}\rho^j,\qquad c_0=k.
$$
The first coordinate either adds a match or does not, so the coefficient
vectors are obtained by adding the three vectors for the slices and a
shifted vector for the slice matching the first output symbol. In the
whole grid $c_j=\binom4j3^{4-j}$, so for a fiber these are upper bounds.
The integer encoding of the last four coefficients therefore has no
overlapping fields. Sorting the encoded values at all outputs gives
the profile used for deduplication.

Let $F_A=N^{-1}\sum_y \phi_p(u_y)$ be the fiber score, where
$\phi_p(u)=u\ln(u/p)-u+p$. For the slab $F_\ell$, the one-coordinate
value is $3F_\ell$. Given a size-$k$ fiber, set
$$B_A=kF_\ell-27F_A.$$
For a genuine partition $\sum_A B_A=27(I_{\rm dict}-I_f)$.
The verifier uses the lower bound from the worst profile of each size,
allowing these bounds to combine independently. It checks all 587
unordered unbalanced size patterns, padding with zero sizes if fewer
than three labels are used. A size-27 term has $B_A\ge0$ by the previous
balanced fiber comparison, and a size-zero term has value zero.

## High-noise endpoint

For a fiber define $Q_A$ to be the coefficient of $\rho^2/2$ in
$F_A$. It is the normalized level-one squared norm
$\|g_1\|_2^2/p$ of $g=\mathbf1_A$. The verifier computes it as
$\sum_y(3c_1(y)-4k)^2/(N^2 k)$. The slab has $Q_\ell=2/3$.
By checking every size pattern against the per-size maxima, it finds
that the sum of these coefficients for any compressed unbalanced
pattern is at most $2-\Delta$ with $\Delta=6/91$.

The noise operator on the mean-zero degree-$j$ coordinate spaces
multiplies by $\rho^j$. Therefore, for each nonempty fiber,
$$
\mathbb E_Y[(u_Y-p)^2]/p
\le \rho^2 Q_A+\rho^4(1-p-Q_A).
$$
Summing over a size pattern uses $\sum_A(1-p)\le2$. The sum is at
most $\rho^2(2-\Delta+\Delta\rho^2)$, since
$\rho^2-\rho^4>0$ and the exact enumeration bounds $\sum_A Q_A$.
The estimate applies directly to the compressed fibers before
they bound an arbitrary partition.

For every fiber $u_y/p\ge(1-\rho)^4\ge1-4\rho$. The second derivative
$\phi_p''(u)=1/u$ bounds its score above by
$\mathbb E[(u_Y-p)^2]/[2p(1-4\rho)]$ when $\rho<1/4$.
For a slab, $u_y/p\le1+2\rho$, so the corresponding lower bound
for the coordinate information is $\rho^2/(1+2\rho)$.
The gap is positive for $0<\rho\le2^{-8}$ because
$$
2(1-4\rho)-(1+2\rho)(2-\Delta+\Delta\rho^2)
=\Delta-(12-2\Delta)\rho-\Delta\rho^2(1+2\rho)>0.
$$
The verifier checks the last inequality using the rational cutoff.

## Low-noise endpoint

For an unbalanced pattern, at least two output probabilities
differ from $1/3$ by at least $1/81$. The quadratic tangent bound
from $(t\ln t)''\ge1$ for $t\le1$ gives
$H(f(X))\le\ln3-1/6561$, including padded zero probabilities by
continuity. The coordinate information equals
$\ln3-h_{\rm nat}(\alpha)-\alpha\ln2$. Its loss from $\ln3$ is
at most $\alpha(\ln(1/\alpha)+1+\ln2)$. The latter is increasing on
$0<\alpha\le2^{-17}$, and at the right endpoint it is at most
$19/2^{17}<1/6561$. This is a strict comparison for all unbalanced
patterns on that endpoint range.

## Exact middle interval

For $[2^{-8},1-2^{-17}]$ in $\rho$, the verifier uses integer
dyadic enclosures of the posterior, its derivative, and the logarithm.
The right endpoint corresponds to $\alpha=(2/3)2^{-17}$ and
overlaps the low-noise proof.

The logarithm reduces its argument by a power of two to a mantissa
in $[1,2)$ and then divides by the largest anchor $1+i/256$ below it.
The anchors are enclosed by the existing atanh series. The residual
ratio lies in $[1,1+1/256]$. With $w=(r-1)/(r+1)$ for this ratio
$r$, the seven-term series for $2\operatorname{atanh}(w)$ has
a positive tail below one unit in the last place at scale $2^{128}$,
as the verifier checks using $w\le1/513$.

For a center lower bound $v$ and derivative interval $[d_-,d_+]$
of a signed comparison, the mean value theorem gives the lower
bound $\min(v+rd_-,v-rd_+)$ on an interval of radius $r$.
The verifier computes each linear form by bounding the slab sum
below and bounding all competing profile sums above. Before returning
the maximum of those sums, it rounds each competing contribution up
to a common coarser dyadic unit. If $b$ is the bit length of the
largest absolute unrounded integer and $\ell$ is the bit length of
81, shifting by $\max(0,b+\ell-62)$ bounds every partial sum by
$2^{62}$ in absolute value. Thus NumPy accumulates exact signed 64-bit
integers, and the rounding direction keeps the overall gap bound
conservative. All other enclosure operations use Python integers.

Run from the repository root with NumPy available.

    python3 attempts/courtade-kumar-qary/code/verify_unbalanced_ternary_four_coordinates.py

The verifier certified 109 intervals at maximum bisection depth 12.
