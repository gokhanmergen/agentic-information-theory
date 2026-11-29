---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** For $q=3$ and $n=3$, the permuted coordinate projections
   are the unique maximizers for every $0<\alpha<2/3$.
2. **[proved]** In any dimension and alphabet size, at each fixed fiber
   size a maximum individual fiber score is attained by a coordinate
   downset. The comparison works for every convex function of the
   posterior, and is strict for strictly convex functions when two
   incomparable slices are compressed.

## Compressing one coordinate

Let $A$ be an input fiber and $g=\mathbf1_A$. Use the symmetric
retention-or-uniform-resampling representation with parameter
$\rho=1-q\alpha/(q-1)\in(0,1)$. The posterior $u_y=P(X\in A\mid Y=y)$
is the product noise operator applied to $g$, since the input and output
are uniform and the kernel is symmetric. Its score is
$\mathbb E[\phi_p(u_Y)]$ with $p=|A|/q^n$ and
$\phi_p(u)=u\ln(u/p)-u+p$. The scores sum to mutual information in nats.

Fix a coordinate and two ordered symbols $a<b$ in it. Write $g_c$
for the slice with symbol $c$ and let $T$ apply noise in the other
coordinates. Compression replaces $g_a,g_b$ by their pointwise maximum
and minimum, putting the maximum in slice $a$. The sum of the slices
is unchanged. For each fixed output in the other coordinates,
the posterior at symbol $c$ is
$$
\frac{1-\rho}{q}\sum_j T g_j+\rho T g_c.
$$
Only the posteriors at $a,b$ change. Their sum is fixed and their
absolute difference increases from $\rho|T(g_a-g_b)|$ to
$\rho T|g_a-g_b|$. Positivity of the kernel gives the inequality.
It is strict when the slices are incomparable, since in that case
$g_a-g_b$ takes both signs and the kernel has full support.
The sum of a convex function at two values increases with their
spread at fixed sum, strictly for a strictly convex function.

Whenever a compression changes $A$, the sum of the coordinate indices
of all its points decreases. Continuing until no compression changes
$A$ gives a downset. A compression between comparable slices either
leaves the slices unchanged or interchanges them. Therefore any fiber
that becomes a full coordinate slab undergoes a strict increase unless
it was already a slab on that coordinate up to relabeling. In a
partition all full slabs must use the same coordinate, because two
slabs on different coordinates intersect.

## Profiles and grouping

For $q=n=3$ set $s=(1-\rho)/3$. A downset consists of initial segments
of the third coordinate, represented by a $3$-by-$3$ matrix of heights
weakly decreasing in both indices. The verifier recursively enumerates
all height matrices and obtains 979 nonempty fibers and 225 distinct
profiles. At each output $y$, for $0\le j\le3$ define
$$
c_j=\sum_{x\in A}\binom{|\{i:x_i=y_i\}|}{j},
\qquad
u_y=\sum_{j=0}^3 c_j s^{3-j}\rho^j.
$$
This expands the factors $s+\rho$ for matching symbols. Here $c_0=k$
is the fiber size. The score depends only on the multiplicities of
$(k,c_1,c_2,c_3)$. The verifier checks that a compressed size-nine
fiber has the slab profile exactly when it is a slab.

Let $F_\ell$ be the slab score and $B_A=kF_\ell-9F_A$. Over a partition
$\sum_A B_A=9(I_{\rm dict}-I_f)$. For the equal-size partition the
verifier compares every size-nine profile other than the slab.
For each of the 74 unbalanced size patterns, with at most three
nonempty sizes summing to 27, it adds the minimum lower bound at each
size. The calculation permits profiles independently of one another
and thus includes every genuine partition.

## Endpoint arguments

At high noise the coefficient of $\rho^2/2$ for a fiber is
$\sum_y (3c_1-3k)^2/(27^2 k)$, since $u_y'(0)=(3c_1-3k)/27$.
The slab coefficient is $2/3$. The exact gaps are $4/27$ for the
competing size-nine profiles and $1/6$ for the unbalanced size
patterns using the per-size maxima. On $0\le\rho\le1/16$, the three
kernel factors give $u\ge p/2$, $|u'|\le8p$, $|u''|\le28p$,
and $|u'(0)|\le6p$. Taylor expansion of $\phi_p$ bounds its error
from $\rho^2u'(0)^2/(2p)$ by
$$
\frac{4(8p\rho)^3}{6p^2}+\frac{(14p\rho^2)(14p\rho)}{2p}
<512p\rho^3 .
$$
The gap to a non-slab size-nine comparison or an unbalanced partition
is at least $\frac2{27}\rho^2-1024\rho^3>0$ for $\rho\le2^{-14}$
and $\rho>0$.

At low noise a compressed size-nine fiber other than a slab has at
most 30 ordered internal pairs of neighboring words. Thus at least
$9\cdot6-30=24$ ordered pairs cross out of the fiber, compared with 18
for a slab. If $y$ is outside the fiber, $u_y\le3\alpha$ by the union
bound. Exactly one channel error gives a lower bound on the entropy
contribution of that fiber,
$$
\frac1{27}\sum_y -u_y\ln u_y\ \ge\
\frac{24}{27\cdot2}\alpha(1-\alpha)^2(\ln(1/\alpha)-\ln3).
$$
The slab's contribution is at most
$(\alpha/3)(\ln(1/\alpha)+1+\ln2)$. For $0<\alpha\le2^{-24}$ the
coefficient in the lower bound is at least $(13/10)(\alpha/3)$.
The resulting excess is positive since
$(3/10)\ln(1/\alpha)-(13/10)\ln3-\ln2-1>0$ in that range.
This settles the equal-size comparison. An unbalanced output law
has an entropy deficit at least $1/729$ by the quadratic tangent
bound at $1/3$. The dictator loses at most $2\sqrt\alpha+3\alpha<
1/729$ in the same range.

## Middle interval and verification

The verifier uses integer dyadic enclosures for the center values and
derivatives of the signed gaps. On each subinterval with radius $r$
it bounds a gap below by $\min(v+rd_-,v-rd_+)$, where $v$ is the
center lower bound and $[d_-,d_+]$ encloses the derivative. The
accepted subintervals cover $[2^{-14},1-2^{-24}]$ in $\rho$.
The right endpoint gives $\alpha=(2/3)2^{-24}$, so the analytic
estimates and the exact check cover the full admissible interval.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_ternary_three_coordinates.py

The exact run covers 115 intervals, with maximum bisection depth 22.
