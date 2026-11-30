---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** For any input length with the uniform input and the
   memoryless q-ary symmetric channel, let $Z$ be a quantizer with
   $m$ used output labels. In nats,
   $$ I(Z;Y)\le\min\{\rho I(Z;X),\,\ln(1+(m-1)\rho^2)\}, $$
   where $\rho=1-q\alpha/(q-1)$ and $0<\rho<1$. This also holds
   for randomized quantizers with $Z-X-Y$ a Markov chain.
2. **[proved]** At every admissible noise value, a quantizer with $m$
   used labels is strictly worse than a coordinate projection if
   $q\ge3m$. The sufficient alphabet sizes for $m=2,\ldots,7$ are
   $3,4,5,7,8,9$, respectively (for $m\ge3$ via claim 3).
3. **[proved]** (computer-assisted, exact) For the listed $(q,m)$, $\lambda\ln m<C_q(\rho)$ on $0<\rho<1$, which gives the
   alphabet thresholds $4,5,7,8,9$ for $m=3,\dots,7$.
4. **[proved]** (computer-assisted) The information-ceiling table: $I(Z;X)\le L$ implies $I(Z;Y)<C_q(\rho)$.
5. **[proved]** (computer-assisted) $D(P_AW^{\otimes2}\,\|\,U)\le(C_5(\rho)/\ln5)\,D(P_A\,\|\,U)$ for uniform laws on subsets of $[5]^2$.
6. **[proved]** (computer-assisted) At $(5,3)$, a deterministic quantizer with $H(Z)\le153/100$ nats is strictly
   suboptimal at every noise level, which covers $86{,}172$ of the $91{,}606$ patterns.

*Claims 3–6 were tagged by the maintainer at merge (PR #26, 2026-11-29). They restate results proved in
the sections below and checked by the two verifiers.*

## Contraction in relative entropy

Write $U$ for the uniform measure on the entire input grid. Conditional
on the coordinates $S$ that are retained, the output of the channel
with any input law $P$ is $P_S\otimes U_{S^c}$. Every coordinate is in
$S$ independently with probability $\rho$. Convexity of relative
entropy in its first argument gives
$$
D(T_\rho P\Vert U)\le \mathbb E_S D(P_S\Vert U_S)
=\rho n\ln q-\mathbb E_S H(P_S).
$$
In the entropy chain rule on $S$, the term at $i\in S$ conditions only on
the earlier coordinates in $S$. Conditioning on all earlier coordinates
can only reduce entropy. Taking expectations in that chain rule gives
$\mathbb E_S H(P_S)\ge\rho H(P)$. Thus
$D(T_\rho P\Vert U)\le\rho D(P\Vert U)$.
Apply this inequality to each conditional law $P_{X\mid Z=z}$ and
average over $z$. Since $X$ and $Y$ are both uniform, this gives
$I(Z;Y)\le\rho I(Z;X)\le\rho H(Z)$.

## Contraction in chi-square divergence

For $p_z=\Pr(Z=z)>0$ put $g_z(x)=\Pr(Z=z\mid X=x)$. The channel is
symmetric, so the output conditional on $Z=z$ has density
$T_\rho g_z/p_z$ relative to the uniform measure. Each coordinate
averaging operator is an orthogonal projection on functions under
that measure. Decomposing into the products of the constant and
mean-zero coordinate spaces, $T_\rho$ multiplies a component of
degree $j$ by $\rho^j$. Hence
$$
\chi^2(P_{ZY}\Vert P_ZP_Y)
=\sum_z \frac{\operatorname{Var}(T_\rho g_z)}{p_z}
\le\rho^2\sum_z\frac{\operatorname{Var}(g_z)}{p_z}
\le\rho^2(m-1).
$$
The last step uses $0\le g_z\le1$ and $\mathbb E[g_z]=p_z$.
For probability measures $P\ll Q$, Jensen's inequality under $P$
gives $D(P\Vert Q)\le \ln(1+\chi^2(P\Vert Q))$. This yields the
other bound in Claim 1.

## A fixed-uniform contraction coefficient

Let $\phi(x)=x\ln x-x+1$ and write $a=q-1$. For a probability
law on one coordinate, its density relative to uniform is
$(1+d_1,\dots,1+d_q)$, where $\sum_i d_i=0$ and $-1\le d_i\le a$.
After the channel the density is $(1+\rho d_i)_i$. For $d\ge0$,
the ratio $\phi(1+\rho d)/\phi(1+d)$ is increasing in $d>0$.
Indeed, the ratio of the second derivatives of numerator and
denominator is $\rho^2(1+d)/(1+\rho d)$, which is increasing.
Both functions and their first derivatives vanish at $d=0$.
Taking weighted averages twice proves the claim about the ratio.
For $d\le0$, writing $e=-d$ instead, the corresponding ratio of the
second derivatives is $\rho^2(1-e)/(1-\rho e)\le\rho^2$.
Integrating gives $\phi(1+\rho d)\le\rho^2\phi(1+d)$, also at
$d=-1$ by continuity.

Let $s$ be the sum of the positive deviations. Their total contribution
to $qD(P\Vert U_q)$ is at most $s^2/2$, since
$\phi(1+d)\le d^2/2$ for $d\ge0$. There are at most $q-1$ negative
deviations, and their contribution is at least $s^2/[2(q-1)]$
by $\phi(1-e)\ge e^2/2$ and Cauchy–Schwarz. Thus the positive
deviations account for at most $a/q$ of the divergence. The ratio
on the positive side is at most $A=\phi(1+a\rho)/\phi(q)$, and
$A\ge\rho^2$ by the same second derivative comparison. Combining
both sides gives the one-coordinate estimate
$$
D(T_\rho P\Vert U_q)\le\eta D(P\Vert U_q),\qquad
\eta=\frac{\rho^2}{q}+\frac{a}{q}
       \frac{\phi(1+a\rho)}{\phi(q)}.
$$

This estimate tensorizes with uniform reference. In the relative
entropy chain rule for $Y$, the term at $i$ bounds above by $\eta$
times the expected divergence of $P_{X_i\mid Y_{<i}}$ from $U_q$.
Here the channel from $X_i$ to $Y_i$ is unchanged by conditioning
on $Y_{<i}$. By convexity of divergence and the Markov relation
$X_i-X_{<i}-Y_{<i}$, this expected input divergence is at most
the one conditioned on $X_{<i}$. Summing gives
$D(P_Y\Vert U_q^{\otimes n})\le\eta D(P_X\Vert U_q^{\otimes n})$.
Apply this to each conditional input law given $Z$ and average
to get $I(Z;Y)\le\eta I(Z;X)\le\eta\ln m$.

## Comparing with one coordinate

The copied coordinate attains
$$C_q(\rho)=\frac{\phi(1+a\rho)+a\phi(1-\rho)}q.$$
Put $L=\ln m$ and $\theta=aL/\phi(q)-1$. Then
$$
q\bigl(C_q(\rho)-\eta L\bigr)
=a\phi(1-\rho)-\rho^2L-\theta\phi(1+a\rho)
\ge\rho^2\left(\frac a2-L-\frac{a^2}{2}\max(0,\theta)\right).
$$
The last step uses the two quadratic bounds on $\phi$ above.
If $q\ge3m$ and $m\ge2$, then
$\phi(q)/a=(q/a)\ln q-1>\ln q-1\ge\ln(3m)-1>L$.
Also $a/2>L$, so the gap is strictly positive. For $m=1$,
the comparison follows because constant outputs have zero information.

For the small cases, the table gives rational bounds on the two
logarithmic quantities. Substituting them into the parentheses gives
the displayed strictly positive lower bounds.

| $m$ | $q$ | Upper bound on $L$ | Lower bound on $\phi(q)$ | Gap coefficient |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | $7/10$ | $5/4$ | $3/50$ |
| 3 | 5 | $11/10$ | $4$ | $1/10$ |
| 4 | 8 | $7/5$ | $19/2$ | $126/95$ |

For larger $q$ it suffices to have $\theta\le0$. The function
$\phi(q)/(q-1)$ is increasing in $q>1$, since its derivative is
$(q-1-\ln q)/(q-1)^2>0$. At $q=4$, $\phi(4)>3\ln2$.
At $q=6$, $\phi(6)>11/2>5\ln3$. At $q=9$, $\phi(9)>23/2>8\ln4$.
In each range $a/2>L$. The constants follow from
$11/16<\ln2<7/10$, $13/12<\ln3<11/10$, and $\ln5>8/5$,
for example by truncating
$\ln((1+t)/(1-t))=2\sum_{j\ge0}t^{2j+1}/(2j+1)$.
For an upper bound, bound the positive tail by
$2t^{2r+1}/[(2r+1)(1-t^2)]$ after $r$ terms.
These comparisons are strict for $0<\rho<1$.

The comparison is with the catalog expression in nats. Dividing
both sides by $\ln2$ gives the same conclusion in bits.

## Sharper finite thresholds

Let $C_q(x)=[\phi(1+ax)+a\phi(1-x)]/q$ as above with $a=q-1$,
and put $G_q(x)=C_q(x)/x^2$, with $G_q(0)=a/2$ by continuity.
For the listed finite pairs $(q,m)$ the verifier establishes
$$
(\ln m)G_q(\rho t)<G_q(\rho)G_q(t)
\quad\text{for all }(\rho,t)\in[0,1]^2 .
$$
This implies that the continuous function
$\rho^2G_q(\rho t)/G_q(t)$ has a maximum $\lambda$ over
$t\in[0,1]$ strictly below $C_q(\rho)/\ln m$ for each
$0<\rho<1$. Its value at $t=0$ is $\rho^2$, so
$\lambda\ge\rho^2$.

To see why this bounds one-coordinate relative entropy for
every input law, set
$\psi(d)=\phi(1+\rho d)-\lambda\phi(1+d)$.
On $-1<d<q-1$, the sign of $\psi''(d)$ is the sign of
$$
(\rho^2-\lambda)+(\rho^2-\lambda\rho)d .
$$
This expression is negative at $d=-1$ and nonpositive at $d=0$.
Thus $\psi$ is concave on an initial segment containing zero,
with a possible strictly convex terminal segment. Maximize
$\sum_i\psi(d_i)$ subject to $-1\le d_i\le q-1$ and $\sum_i d_i=0$.
A maximizer cannot have two entries in the strictly convex
segment. Both would be interior to the upper bound $q-1$,
since one entry equal to $q-1$ forces all others to be $-1$.
Transferring a small amount between two such entries would
strictly increase the sum in at least one direction.
If all entries are in the concave segment, Jensen bounds the
sum by $q\psi(0)=0$. Otherwise put $d$ for the single larger
entry. Jensen bounds the sum of the remaining terms by their
value when all their arguments equal $-d/(q-1)$.
Setting $t=d/(q-1)$ yields a total at most
$q[C_q(\rho t)-\lambda C_q(t)]\le0$ by the choice of $\lambda$.
Hence $\lambda$ is a valid contraction coefficient for uniform
reference. Tensorization as above gives
$I(Z;Y)\le\lambda\ln m<C_q(\rho)$.

To verify the bivariate inequality, note that
$$
G_q(x)=\int_0^1(1-u)C_q''(ux)\,du,\qquad
C_q''(x)=\frac{a}{q}\left(\frac1{1-x}+\frac{a}{1+ax}\right).
$$
Thus $G_q$ is convex on $[0,1]$, using continuity at the right
endpoint. On a dyadic rectangle the verifier bounds
$G_q(\rho)$ and $G_q(t)$ below using support lines at the
midpoints, and bounds $G_q(\rho t)$ above at the endpoints of
the product interval. It bisects unverified rectangles and
uses integer enclosures throughout. The exact rectangle
checks and the analytic tails cover the following ranges.

| Used labels $m$ | Alphabets checked by the rectangle verifier | Analytic range |
| ---: | --- | --- |
| 3 | $4,5$ | $q\ge6$ |
| 4 | $5,6,7,8$ | $q\ge9$ |
| 5 | $7,8,9,10$ | $q\ge11$ |
| 6 | $8,\ldots,13$ | $q\ge14$ |
| 7 | $9,\ldots,15$ | $q\ge16$ |

For each analytic tail the verifier checks at the first $q$ that
$\phi(q)/(q-1)>\ln m$ and $(q-1)/2>\ln m$. Both inequalities
persist by monotonicity. The two-label threshold is proved
analytically above.

## Bounds from input–output information

The rectangle test also works with a rational ceiling $L$ in place
of $\ln m$. If $I(Z;X)\le L$ and
$L G_q(\rho t)<G_q(\rho)G_q(t)$ on the closed unit square, the same
contraction coefficient gives $I(Z;Y)\le\lambda I(Z;X)<C_q(\rho)$
for every $0<\rho<1$. This includes randomized quantizers and
uses their actual input–output information. For a deterministic
quantizer $I(Z;X)=H(Z)$.

The verifier certifies the following ceilings in nats.

| Alphabet size $q$ | $1000L$ |
| ---: | ---: |
| 3 | 896 |
| 4 | 1176 |
| 5 | 1393 |
| 6 | 1571 |
| 7 | 1721 |
| 8 | 1851 |
| 9 | 1965 |
| 10 | 2068 |
| 11 | 2160 |
| 12 | 2245 |

For $q=5$ and three input coordinates, a deterministic five-label
quantizer is specified at the level of output probabilities by a sorted
positive integer pattern $k_1\le\cdots\le k_5$ with sum $125$.
The verifier encloses the entropy
$\ln 125-\sum_i k_i\ln(k_i)/125$ of every pattern and finds that
$60{,}662$ of the $91{,}606$ patterns have entropy below $1393/1000$.
All these patterns are strictly suboptimal at every admissible noise
level. Including the separately settled balanced pattern ([balanced five-symbol attempt](2026-11-29-m7mdd77-balanced-quinary-three-coordinate.md)), $30{,}943$
unequal five-label patterns remain outside these two results.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_small_output_contraction.py

## A stronger bound for deterministic five-symbol quantizers

Write $P_A$ for the uniform law on a nonempty set $A\subset[5]^2$,
$U_2$ for the uniform law on the grid, and $W$ for the five-symbol
channel at retention $\rho$. The following two-coordinate inequality
holds at every $0<\rho<1$:
$$
D(P_A W^{\otimes2}\Vert U_2)
\le r\,D(P_A\Vert U_2),
\qquad r=\frac{C_5(\rho)}{\ln5}.
$$
A point, a full row or column, and the full grid satisfy equality.
For the application only the non-strict inequality is needed for
arbitrary $A$.

To reduce the comparison to downsets, compress each row to an initial
segment, then each column to an initial segment. Each compression
increases the divergence. In a compression on one coordinate, fix
the other output coordinate. Before applying the channel on the
compressed coordinate, the membership weights form a weighted sum of
indicator vectors of lines of $A$. The weights are nonnegative and
independent of the symbol on the compressed coordinate. The sum of
the largest $j$ entries is at most the weighted sum of the smaller
of $j$ and each line's size. Aligned initial segments attain all
these bounds and preserve the total. The coordinate channel maps
each entry to $\rho$ times the entry plus $(1-\rho)$ times their
common mean, so the majorization persists. Convexity of
$s\ln s$ gives the divergence comparison. After the first
compression the column sizes decrease along the ordered coordinates.
The second compression therefore preserves the initial segments of
the rows and produces a downset.

In such a shape let $k=|A|$, let $d$ be the sum of the row and column
sizes through $y$, and let $z=\mathbf 1_A(y)$. The likelihood ratio
at $y$ is
$$
v_y=(1-\rho)^2+\frac{5d}{k}\rho(1-\rho)+\frac{25z}{k}\rho^2.
$$
Hence the target comparison is
$25^{-1}\sum_y\phi(v_y)\le t C_5(\rho)$ for $t=\ln(25/k)/\ln5$.
Put $M$ equal to the sum of the squares of all row sizes and all
column sizes. The verifier checks every one of the 247 shapes
outside the point, lines, empty set and full grid. It verifies
that the squared norm of the degree-one component of the input
likelihood ratio is $(5M-2k^2)/k^2<(15/4)t$, and that
the directed edge boundary, divided by $4k$, is
$(10k-M)/(4k)>(109/100)t$. The degree-one formula follows
from the coordinate marginals. A line with $s$ points contributes
$s(5-s)$ outward edges to the boundary formula.

For $0<\rho\le 2^{-7}$ the noise operator multiplies the degree-one
and degree-two components by $\rho$ and $\rho^2$, respectively.
The total input variance is $25/k-1=5^t-1\le12t$ by convexity on
$0\le t\le2$. Hence the output variance is at most
$$
\rho^2 t\left[\frac{15}4(1-\rho^2)+12\rho^2\right].
$$
Since $v_y\ge(1-\rho)^2\ge1-2\rho$, Taylor's bound $\phi''(v)=1/v$
gives the divergence upper bound of this variance divided by
$2(1-2\rho)$. The same Taylor estimate applied in the other direction
to the one-coordinate law gives $C_5(\rho)\ge2\rho^2/(1+4\rho)$.
The latter strictly wins after multiplication by $t$ because
$4(1-2\rho)>(1+4\rho)(15+33\rho^2)/4$ on this interval.
The left side decreases and the right side increases, so the
verifier checks this inequality at $2^{-7}$.

For $0<\alpha=(4/5)(1-\rho)\le2^{-60}$, write $P=P_AW^{\otimes2}$.
The entropy increase equals $-\sum_y P(y)\ln(kP(y))$. Every term
is nonnegative by double stochasticity. For $y\notin A$ the
quantity $kP(y)$ is at most $1-\rho^2\le(5/2)\alpha$, since
the event that both coordinates are retained has probability
$\rho^2$. The mass outside $A$ is at least
$\alpha(1-\alpha)(109/100)t$ by the single-coordinate errors on
the directed boundary. Thus the entropy increase is greater than
$$
\frac{109}{100}(1-\alpha)\alpha t
\bigl(\ln(1/\alpha)-\ln(5/2)\bigr).
$$
This exceeds $t\alpha[\ln(1/\alpha)+1+\ln4]$, an upper bound on
$t(\ln5-C_5(\rho))$. Indeed
$(109/100)(1-\alpha)>217/200$, $\ln(5/2)<1$,
$1+\ln4<12/5$, and
$(17/200)\ln(1/\alpha)\ge(17/200)60\ln 2>217/200+12/5$.
This proves the divergence comparison at the low-noise endpoint.

The [exact five-by-five verifier](code/verify_quinary_flat_pair.py)
covers the middle interval $[2^{-7},1-2^{-60}]$. It computes
the signed gap $C_5(\rho)\ln(25/k)-D(P\Vert U_2)\ln5$ at the
midpoint and encloses its derivative over the whole interval
with outward-rounded dyadic arithmetic. It checks 114 accepted
intervals, with maximum bisection depth 58. The low-noise
analytic interval overlaps because $\alpha=(4/5)(1-\rho)$.

### Application to three coordinates

Let $P_A$ now be uniform on a nonempty subset of $[5]^3$ and let
$U_3$ be uniform on the cube. Use $\eta$ for the uniform-reference
one-coordinate coefficient from the rectangle comparison above,
so $r\le\eta<C_5(\rho)/(1393/1000)$. The lower inequality follows
by testing a point mass in the scalar coefficient.

For a coordinate $i$, let $s_i=\ln5-H_{P_A}(X_i)$ and write
$S=D(P_A\Vert U_3)$. Expand the output divergence by the chain
rule in the blocks $i$ and its complementary pair. The first
block contributes at most $\eta s_i$. By convexity of divergence
and independent channel noise, conditioning the output pair on
the input $X_i$ gives an upper bound on the conditional divergence
when conditioning on the noisy $Y_i$. Given each possible $X_i$,
the input pair is uniform on a subset, so the two-coordinate
bound applies. Its average contribution is at most $r(S-s_i)$.
Since $\sum_i H_{P_A}(X_i)\ge H_{P_A}(X)$, averaging the three
orders gives
$$
D(P_A W^{\otimes3}\Vert U_3)\le \frac{\eta+2r}{3}S.
$$

For a deterministic quantizer apply this to each nonempty fiber and
average over its label. The input divergences average to $H(Z)$.
Therefore $I(Z;Y)<C_5(\rho)$ whenever $H(Z)\le153/100$ nats.
The verifier checks
$$
\frac{153}{300}\left(\frac{1000}{1393}+\frac{2}{\ln5}\right)<1
$$
and counts 86,172 of the 91,606 five-label size patterns below
that ceiling. This leaves 5,434 patterns above the ceiling,
including the balanced pattern settled separately. The stronger
bound uses the uniform conditional laws of deterministic fibers.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_quinary_flat_pair.py

## Limitation of the capacity-ratio argument

At $q=6$, $m=5$, and $\rho=t=1/2$, the verifier obtains
$(\ln5)C_6(1/4)>C_6(1/2)^2$ by exact enclosures. Thus this
particular uniform-reference contraction comparison fails for
that pair.

## Related work

The [original Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
states the binary problem. [Makur and Polyanskiy](https://arxiv.org/abs/1609.06877)
use chi-square divergence to study comparison of symmetric channels.
The proof above uses the exact spectrum of uniform coordinate
resampling and a direct entropy chain-rule bound.
