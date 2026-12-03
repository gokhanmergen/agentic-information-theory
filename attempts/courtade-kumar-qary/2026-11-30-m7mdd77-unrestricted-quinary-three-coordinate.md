---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[5]^3$ and independent five-symbol
   symmetric noise on each coordinate, the only maximizers of
   $I(f(X);Y)$ over $f:[5]^3\to[5]$ are the permuted coordinate
   projections, at every crossover probability $0<\alpha<4/5$.
   All output-size patterns and all numbers of used labels are covered.

Set $\rho=1-5\alpha/4$, $b=(1-\rho)/5$, and $N=125$. Work in nats.
Let $C_5(\rho)$ denote one-coordinate mutual information. For a
nonempty fiber $A$ of size $k$, write $p=k/N$ and
$u_y=\Pr(X\in A\mid Y=y)$. Its contribution to the information
is $F_A=N^{-1}\sum_y\phi_p(u_y)$ where
$\phi_p(u)=u\ln(u/p)-u+p$ and $\sum_y u_y=Np$.

The [balanced three-coordinate proof](2026-11-29-m7mdd77-balanced-quinary-three-coordinate.md)
gives $F_A\le C_5/5$ for $k=25$ and the equality characterization
for a balanced partition. A constant output has information zero.
This proof treats every other size pattern.

## High-noise endpoint

For a used label with fiber probability $p$, decompose its indicator
into constant, degree-one, and higher-degree parts, written $p+G+R$.
The decomposition uses independent uniform coordinates and is
orthogonal. The product noise operator multiplies the component of
degree $j$ by $\rho^j$. Define $A_f=\sum\mathbb E G^2/p$, summing
over used labels. With $L$ used labels the identity
$A_f=L-1-\sum\mathbb E R^2/p$ follows by the indicator variance.

If $L<5$ then $A_f\le3$. For a nonprojection using all five labels,
some fiber indicator is nonadditive. In fact, an additive $0,1$
indicator can depend on at most one coordinate because nonzero
increments on two coordinates would give three strictly increasing
values along a two-step path. Additive indicators of disjoint
nonempty fibers must then use the same coordinate. If all five
indicators are additive the resulting coordinate map is a permutation.

A nonadditive indicator has an alternating sum different from zero
on some two-coordinate rectangle. If every such sum vanished, the
increment along any coordinate would be independent of all other
coordinates, giving an additive expression from a fixed base word.
The fiber indicators sum to one, so at least two used labels have
nonzero integer differences on this rectangle. Each corresponding
$R$ has $\mathbb E R^2\ge1/(4N)$ by Cauchy–Schwarz on the four
words. For their probabilities $p_1,p_2$, the inequality
$1/p_1+1/p_2\ge4$ follows from $p_1+p_2\le1$. Thus in every
nonprojection $A_f\le4-\delta$ for $\delta=1/N$.

The normalized posterior variance summed over labels is at most
$\rho^2 A_f+\rho^4(L-1-A_f)
\le\rho^2[4-\delta(1-\rho^2)]$. The density ratio $u_y/p$ is at
least $(1-\rho)^3\ge1-3\rho$. Taylor's theorem for $\phi_p$ bounds
$I(f(X);Y)$ above by this variance divided by $2(1-3\rho)$.
For a projection the normalized variance is $4\rho^2$ and
$u_y/p\le1+4\rho$, giving $C_5\ge4\rho^2/[2(1+4\rho)]$.
The gap has the sign of a quantity bounded below by
$$
\delta(1+4\rho)(1-\rho^2)-28\rho.
$$
It is positive for $0<\rho\le1/3500$. On this interval
$(1+4\rho)(1-\rho^2)>1$ and $28\rho\le\delta$.

## Low-noise endpoint

Among unequal size patterns summing to $125$ with zeros allowed,
the largest entropy occurs at $(24,25,25,25,26)$. To see this,
move one unit at a time from a count above $25$ to a count
below $25$. Each move strictly increases entropy by strict
convexity of $x\ln x$ and decreases the sum of squared deviations
from $25$. The last unequal vector has the stated pattern.
Applying the second derivative bound
$1/(25+x)+1/(25-x)\ge2/25$ to the symmetric perturbation
of the pair $(25,25)$ shows that the deficit from $\ln5$
is at least $1/(125\cdot25)=1/3125$.

For $0<\alpha\le1/40960$, the projection's information loss
from $\ln5$ is at most $\alpha[1+\ln(4/\alpha)]$.
This expression increases on the interval. At the upper endpoint,
$\ln(4/\alpha)=17\ln2+\ln(5/4)<121/10$, using
$\ln2<25/36$ and $\ln(5/4)\le1/4$. The bound on $\ln2$ follows
by bounding the positive tail after the first term of the
$2\operatorname{atanh}(1/3)$ series by a geometric series.
Therefore the projection's loss is below
$131/(10\cdot40960)<1/3125$. The bound $I(f(X);Y)\le H(f(X))$
settles every unequal pattern on this interval.

## Compressing each fiber

Compressing one coordinate replaces its lines by initial segments
of the same sizes. To check that this increases $F_A$, fix the
other output coordinates and apply their noise first. The weights
over symbols on the compressed coordinate are a nonnegative
weighted sum of line indicators. The sum of their largest $j$
entries is at most the weighted sum of $\min(j,s)$ over lines
of sizes $s$. Compression attains all these bounds and preserves
the total. The remaining channel multiplies by $\rho$ and adds
a common mean term, preserving majorization. Convexity of
$\phi_p$ proves the comparison. A later compression preserves
initial segments in each previously compressed axis, because
the line sizes used by the later compression are decreasing
along such an axis. Applying the three compressions therefore
gives a downset of the same size.

Choose an axis of that downset for which the sum of squares of
the five slice sizes is largest. Write these sizes as
$s_1,\ldots,s_5$, their sum as $k$, and their squared sum as $B$.
The two-dimensional slices are nested. For a slice of size $s_i$,
suppose its first row has width $w$. In any other slice of
size $s_j$ the first row has length at least
$$
\max\!\left(\left\lceil s_j/5\right\rceil,\,
            w-\max(s_i-s_j,0)\right).
$$
The first bound follows from monotonicity of row lengths. The
second uses nesting and the total number of points removed when
passing to a smaller slice. Let $R$ be the sum of these bounds over
$j$. The first marginal count along the row axis is at least $R$.
If its actual value is $v$, the squared sum on that axis is at
least $v^2+(k-v)^2/4$ by Cauchy–Schwarz on the other four counts.
This expression increases for $v\ge k/5$, and $R\ge k/5$.
Since the chosen axis maximizes squared sums,
$$
4R^2+(k-R)^2\le4B.
$$
The same argument applies to the first column. The verifier finds
the largest $w$ allowed by this inequality separately for each
slice, giving a bound on both side lengths. It skips size tuples
when some slice cannot fit within its allowed side lengths.

## Upper bounds from the sorted slice probabilities

For a two-coordinate slice of size $s$, its posterior vector
after two channel uses has entries $s b^2+d b\rho+z\rho^2$.
Here $d$ is the sum of the row and column sizes through the
output cell and $z$ is the membership indicator. For every
size and side-length bound the verifier enumerates the
two-dimensional downsets. It takes the maximum across those
shapes of the sum of the largest $j$ entries of $d$, for
each $j=0,\ldots,25$. The slopes of the least concave majorant
of these prefix bounds form a nonincreasing vector
$(d_{1},\ldots,d_{25})$ that majorizes the $d$ vector of
every eligible shape. Its total is $10s$. The sorted $z$
vector is $z_\ell=\mathbf 1_{\{\ell\le s\}}$.

For vectors $v$ and $w$, the sum of the largest $j$ entries
of $v+w$ is at most the sum of their separate largest-$j$
sums. Therefore the $d$ and $z$ majorants can be added in
the same rank order, with their nonnegative weights, to majorize
the two-coordinate posterior vector. The same fact applies to
the mixture over the five slices induced by the last channel
use, separately for each last-coordinate output.

Write $d_{i,\ell},z_{i,\ell}$ for the majorants in slice $i$.
For output symbol $i$ and rank $\ell$ the final majorant is
$$
k b^3+
b^2\rho\left(s_i+\sum_j d_{j,\ell}\right)+
b\rho^2\left(d_{i,\ell}+\sum_j z_{j,\ell}\right)+
\rho^3 z_{i,\ell}.
$$
Convexity of $\phi_p$ now bounds $F_A$ above by its average
over these 125 entries. This bound depends only on the sorted
slice sizes. Maximizing over the allowed size tuples gives a
separate upper bound for each fiber size $k$. Size $25$ uses
the balanced fiber comparison directly.

## Exact verification of the middle range

The [verifier](code/verify_unrestricted_quinary_three_coordinates.py)
covers $[2^{-12},1-2^{-15}]$ in $\rho$. These endpoints overlap
the analytic bounds because $2^{-12}<1/3500$ and
$(4/5)2^{-15}=1/40960$. It enumerates 106,850 unordered
size patterns with zeros permitted, excluding the balanced pattern
and the constant-output pattern, both covered above.
The code checks 136,532 slice-size vectors across 123 sizes and
accepts 126 intervals at maximum bisection depth 16. The certified
middle-interval gap is at least
$104474417/219902325555200000$ nats.

For a virtual profile of size $k$, the comparison uses
$kF_{\ell}-25F_A$ with $F_\ell=C_5/5$. The verifier bounds the
midpoint values and the derivative across each trial interval.
It evaluates the resulting affine lower bounds at both ends.
Their minimum also bounds the center, since the derivative lower
bound is at most the upper bound. It collects the per-size lower
bounds and checks that their sum is positive for every pattern.
Because the sizes sum to 125, dividing this sum by 25 gives
a lower bound on $C_5-I(f(X);Y)$.

The bases and slab reference use 128-bit dyadic interval
arithmetic. Candidate terms use binary64 bounds with outward
rounding via adjacent representable numbers after each operation.
In particular the logarithm routine uses a dyadic anchor and the
first three terms of $2\operatorname{atanh}(w)$, with
$0\le w\le1/512$ and an explicit $2^{-62}$ tail bound. It uses
no floating-point logarithm. Sums over profile entries and
patterns use integer accumulation after conservative rounding,
with magnitudes checked before conversion. Run with Python
assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_unrestricted_quinary_three_coordinates.py
