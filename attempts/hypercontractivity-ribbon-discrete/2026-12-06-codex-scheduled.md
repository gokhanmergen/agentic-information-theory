---
problem: hypercontractivity-ribbon-discrete
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For a rational joint law on a fixed number of support atoms, a rational
matrix inequality and finitely many rational linear inequalities give a
certified enclosure of the whole forward hypercontractivity ribbon in
reciprocal exponent coordinates. The tests bound the normalized KL
objective uniformly in both exponents. Construction takes polynomial
time in the input bit length and inverse error at fixed support size,
including when the smallest positive mass is exponentially small in
its bit length.

## Approach

The [earlier exact test](2026-12-02-codex-open-network.md) uses real
algebraic decision methods at rational exponents. It already gives a
fixed-support approximation scheme by sampling membership on a rational
mesh. I used Nair's KL formulation to obtain a single reusable list of
linear tests and one quadratic test. The ratio of marginal to joint KL
has directional limits at the reference law. A quadratic inequality
handles this neighborhood. Away from the reference law I quantize signed
displacements on a multiplicative grid, then balance the positive and
negative displacements. A weighted Jensen–Shannon estimate controls the
change of each marginal divergence relative to the original joint
divergence.

## Claims

Write $P$ for a rational finite joint law, $m$ for the size of its
positive joint support, and $B$ for the total bit length of the law. Put
$(a,b)=(1/p,1-1/q)$ and define the closed coefficient region
$$
R=\{(a,b)\in[0,1]^2:F(a,b)\le1\},\qquad
F(a,b)=\sup_{Q\ll P,\, Q\ne P}
\frac{aD(Q_X\|P_X)+bD(Q_Y\|P_Y)}{D(Q\|P)} .
$$
The forward ribbon uses the part with $a+b\ge1$, restricted to the
coordinates of finite $1\le p\le q$. Set $F=0$ when $m=1$.

1. **[proved]** For rational $0<\epsilon\le1$, one can construct a
   positive semidefinite test of dimension $m-1$ and a list of
   $O\big((C\epsilon^{-1}\log(2/\epsilon)
   (B+\log(m/\epsilon)))^m\big)$ rational tests for a universal $C$.
   These define a computable function $\widehat F$ satisfying
   $\widehat F\le F\le\widehat F+\epsilon/2$ on the entire square.
   The bit work per listed candidate is polynomial in $m$, the input
   bit lengths and $\log(1/\epsilon)$.
2. **[proved]** If $K=\{(a,b)\in[0,1]^2:\widehat F(a,b)\le1\}$,
   then $K/(1+\epsilon/2)\subseteq R\subseteq K$. On each ray from
   the origin the radial endpoints are at distance at most
   $\epsilon/2$ in the maximum norm. The same radial guarantee holds
   after intersecting both sets with $a+b\ge1$. At fixed $0\le b<1$,
   the difference between the largest $a$ allowed by $K$ and by $R$
   is at most $\epsilon/(2(1-b))$.

## Details

### 1. Approximation of the normalized divergence

**Rational-exponent baseline.** For integer $N\ge2$, sample
$(a,b)=(i/N,j/N)$ for $0\le i,j<N$. Points with $a+b\le1$ pass by
data processing. The others correspond to $p=N/i$ and $q=N/(N-j)$.
The earlier existential polynomial test uses a number of variables
bounded in terms of $m$ and degrees $O(N)$. The standard existential
real algebraic decision bound makes its cost polynomial in $N$ and
in the probability bit length at fixed $m$. The union of rectangles
from accepted points down to the origin is inside $R$ by monotonicity.
Enlarge each rectangle to the right and up by $1/N$, clipped to the
square, for the outer approximation. Every point of $R$ rounds down
to an accepted grid point within $1/N$ in maximum norm, including
points on the top and right edges. This gives Hausdorff error $1/N$.
The construction below gives a single set of convex tests with an
explicit uniform error bound on the normalized KL objective.

Use natural logarithms except where the base is marked. Delete zero
joint atoms and use the positive support for every law. Marginalization
is a partition of this support. For $Z=X,Y,XY$ write
$D_Z(Q)=D(Q_Z\|P_Z)$ and abbreviate $D_{XY}(Q)$ to $D(Q)$.
Data processing gives $0\le D_Z(Q)\le D(Q)$.

Set $\alpha=\epsilon/16$, $L_\alpha=\lceil\log_2(256/\alpha)\rceil$
and $\eta=\alpha/(256 L_\alpha)$. In particular
$\log(1/\eta)\le2L_\alpha$. Fix a dyadic $0<\pi_0\le\min_i P_i$
with $O(B)$ bits, for example $2^{-B}$. Let
$$
d_0=(\eta\pi_0)^2/2,\qquad
L=B+\lceil\log_2(1/\eta)\rceil+1,\qquad
\tau=\alpha d_0/(4mL).
$$

**Quadratic test near $P$.** For a signed mass vector $z$ of sum zero,
put $J_Z(z)=\sum_u z_Z(u)^2/P_Z(u)$ and $J=J_{XY}$. Define
$$
\lambda(a,b)=\sup_{z\ne0,\,\sum_i z_i=0}\frac{aJ_X(z)+bJ_Y(z)}{J(z)}.
$$
For any such $z$, the ratio defining $F$ along $P+t z$ tends to the
displayed quotient as $t\downarrow0$. If $|Q_i-P_i|\le\eta P_i$
for every joint atom, then the same relative bound holds for aggregated
displacements. Taylor integration of
$f(t)=(1+t)\log(1+t)-t$, with $f''(t)=1/(1+t)$, gives
$$
\frac{J_Z(Q-P)}{2(1+\eta)}\le D_Z(Q)
\le \frac{J_Z(Q-P)}{2(1-\eta)} .
$$
Consequently $\lambda\le F$, and each ratio for such a $Q$ is at most
$\lambda(1+\eta)/(1-\eta)\le\lambda+8\alpha$. Here
$\lambda\le a+b\le2$ by Cauchy–Schwarz on each fiber, and
$\eta\le\alpha/256$.

**Smoothing and truncation.** If the local condition fails, then
$\|Q-P\|_1>\eta\pi_0$, so Pinsker gives $D(Q)\ge d_0$.
Set $Q_s=(1-\eta)Q+\eta P$. For each of the three partitions $Z$,
$$
0\le D_Z(Q)-D_Z(Q_s)
\le 2\eta(1+\log(1/\eta))D_Z(Q)\le\alpha D(Q).
$$
For a nonnegative normalized displacement $t$, Taylor integration gives
$f((1-\eta)t)\ge(1-\eta)^2 f(t)$ because $f''$ is decreasing.
For a displacement $-u$ with $0\le u\le1$, use
$f(-u)=\sum_{k\ge2}u^k/(k(k-1))$, also valid at $u=1$ by convergence.
Each $u^k\le u^2$. The series difference after scaling $u$ by
$1-\eta$ is at most
$u^2[1-f(-(1-\eta))]=u^2\eta(1+\log(1/\eta))$.
Since $f(-u)\ge u^2/2$, this proves the smoothing bound term by term.

In $Q_s-P$, discard coordinates of magnitude less than $\tau$.
Restore sum zero by multiplying all entries of the larger sign group
by the ratio of the smaller total magnitude to the larger one. Call
the resulting law $Q_c$. Before deletion the total magnitude of each
sign group is at least $(1-\eta)\eta\pi_0$ because each total is
at least the largest coordinate magnitude. Each group loses at most
$m\tau$, less than half its total. Thus both groups survive, the
balancing multiplier is at least $1/2$, and all surviving coordinates
of $Q_c-P$ have magnitude at least $\tau/2$. Deletion and balancing
together change the vector in $\ell^1$ by at most $2m\tau$, since
the additional correction is at most the total deleted magnitude.

Each $Q_c$ coordinate is between the corresponding $P$ and $Q_s$
coordinates. Thus the two laws dominate $\eta P$, and their projected
laws dominate $\eta P_Z$. Along the line between their projections
the derivative of a coordinate of the centered KL formula in the mass
is $\log(Q_Z(u)/P_Z(u))$, of absolute value at most $L$ since
$P_Z(u)\ge\pi_0$ and the mass is at most one. Marginalization does not
increase $\ell^1$ distance. Consequently
$|D_Z(Q_c)-D_Z(Q_s)|\le 2m\tau L\le\alpha D(Q)$.

**Multiplicative grid.** Let $M=\lceil2/\eta\rceil$. Take intervals
$[2^{-j},2^{1-j}]$ for $j=1,\dots,J_*$ with
$J_*=\lceil\log_2(2/\tau)\rceil$. Use $M+1$ evenly spaced rational nodes
in each interval, their negatives, and zero. Rounding a magnitude in
$[\tau/2,1]$ downward changes it by at most a fraction $1/M\le\eta/2$.
For each grid vector with both signs, balance its signs as above, add
$P$, and discard outcomes that fail to be probability laws or equal
$P$. Retain every other law $G$.

Rounding $Q_c-P$ yields one of these candidates. Balancing shrinks
each rounded magnitude by at most another fraction $1/M$, since the
two totals were equal before rounding. The new displacement is the
old displacement times a factor in $[1-\eta,1]$ on each coordinate
because $(1-1/M)^2\ge1-\eta$. Thus
$G=(1-\eta)Q_c+\eta V$ for a probability law $V$ coordinatewise
between $Q_c$ and $P$. Both $V$ and $G$ are coordinatewise between
$Q$ and $P$. The function $f$ increases along every ray from zero
within its domain, so $D(V),D(G),D(Q_c)\le D(Q)$.

**Divergence error under mixing.** For laws $A$ and $C$ on a partition
with $U=(1-\eta)A+\eta C$, cancellation gives
$$
D(U\|P_Z)=(1-\eta)D(A\|P_Z)+\eta D(C\|P_Z)
-\big((1-\eta)D(A\|U)+\eta D(C\|U)\big).
$$
The bracket is at most $12h(\eta)H^2(A,C)$, where
$h(\eta)=-\eta\log\eta-(1-\eta)\log(1-\eta)$ and
$H^2(A,C)=\sum_u(\sqrt{A_u}-\sqrt{C_u})^2$. To check this,
consider one coordinate with masses $x,y$. If both are positive
and within a factor of two, the second derivative bound on
$t\log t$ gives a Jensen gap at most
$\eta(1-\eta)(x-y)^2/(2\min(x,y))$. Here
$(x-y)^2/\min(x,y)\le6(\sqrt{x}-\sqrt y)^2$ and
$\eta(1-\eta)\le h(\eta)$. In the remaining cases with at least
one positive mass, each nonzero ratio to the mixture is bounded
by the reciprocal of its mixture weight. This bounds the gap by
$h(\eta)\max(x,y)$. The squared root difference is then at least
$\max(x,y)/12$, since $(1-1/\sqrt2)^2>1/12$. Two zero masses
contribute zero.

The inequality $H^2(A,P_Z)\le D(A\|P_Z)$ follows from
$x\log x-x+1\ge(\sqrt{x}-1)^2$ for $x\ge0$. The difference for
positive $x$ is $2\sqrt{x}(\sqrt{x}\log\sqrt{x}-\sqrt{x}+1)$.
The Euclidean triangle inequality for square roots therefore gives
$H^2(A,C)\le2D(A\|P_Z)+2D(C\|P_Z)$.
Apply the mixture identity with $A=(Q_c)_Z$ and $C=V_Z$. The two
divergences are in $[0,D(Q)]$ by data processing. Since
$h(\eta)\le\eta(1+\log(1/\eta))$, we have
$\eta+48h(\eta)\le145\eta L_\alpha\le\alpha$. We obtain
$|D_Z(G)-D_Z(Q_c)|\le\alpha D(Q)$.

The three changes together give $|D_Z(G)-D_Z(Q)|\le3\alpha D(Q)$.
Since $D(G)\le D(Q)$ and the numerators are nonnegative, for every
pair $(a,b)$ in the square,
$$
\frac{aD_X(Q)+bD_Y(Q)}{D(Q)}
\le \frac{aD_X(G)+bD_Y(G)}{D(G)}+6\alpha .
$$

**Finite tests and bit complexity.** For each retained $G$, compute
rational lower bounds $c_X(G),c_Y(G)$ on $D_Z(G)/D(G)$ with error
at most $\alpha$. Define $\widehat F$ as the maximum of $\lambda$
and all $ac_X(G)+bc_Y(G)$. The local bound, the far bound, and at
most $2\alpha$ of coefficient rounding give
$\widehat F\le F\le\widehat F+8\alpha$. The dimension-zero case
$m=1$ returns the full square. For $m>1$, the test $\lambda\le1$
is the positive semidefinite inequality $J-aJ_X-bJ_Y\succeq0$
restricted to the sum-zero subspace. The basis $e_i-e_m$ makes its
matrix rational.

There are $O(M J_*)$ signed nodes including zero, with
$M=O(\epsilon^{-1}\log(2/\epsilon))$ and
$J_*=O(B+\log(m/\epsilon))$. Each node uses $O(J_*+\log M)$ bits.
Sums, balancing and adding $P$ produce probabilities of polynomial
bit length, as do their marginals. If $G\ne P$, a nonzero rational
coordinate difference has magnitude at least $2^{-s}$ for an $s$
bounded by a polynomial in the operand bit lengths. Pinsker gives
the known lower bound $2^{-2s-1}$ for $D(G)$.
A logarithm of a positive rational can be enclosed with polynomial
bit work by factoring out a power of two and using
$$
\log u=2\sum_{k\ge0}\frac{v^{2k+1}}{2k+1},
\qquad v=(u-1)/(u+1),\quad 1\le u\le2.
$$
After $N$ terms the tail is at most
$2v^{2N+1}/((2N+1)(1-v^2))$. This also encloses $\log 2$.
A zero probability term contributes exactly zero.
The lower bound for the denominator and $D_Z(G)\le D(G)$ make
polynomially many precision bits sufficient for outward division and
rounding. Exact rational positive semidefinite tests can use symmetric
elimination, or all principal minors at fixed $m$. These observations
give the bit bound per candidate.

### 2. Boundary guarantees

Positive homogeneity gives $K/(1+\epsilon/2)\subseteq R\subseteq K$.
If $w$ is a radial endpoint of $K$, the radial endpoint of $R$ is
between $w/(1+\epsilon/2)$ and $w$, and $\|w\|_\infty\le1$ gives the
stated error. If $a+b\ge1$ cuts off the lower endpoint of this bracket,
use the point on the same ray where $a+b=1$. That point belongs to $R$
by data processing. Rational bisection using the tests locates $K$'s
endpoint on any rational ray to additional requested precision.

For the fixed-$b$ assertion take the largest $a_K$ allowed by $K$.
Every law satisfies $a_K x+b y\le1+\epsilon/2$ with
$x=D_X(Q)/D(Q)$ and $y=D_Y(Q)/D(Q)$. If $x\le1-b$, the
inequality $a_K x+b y\le1$ follows from $a_K,y\le1$. If $x>1-b$,
reduce $a_K$ by $\epsilon/(2(1-b))$. When this value is negative,
zero is admissible. The exact outer endpoint therefore gives the
claimed bracket, and bisection approximates it to any additional
precision.

## Verification

The [replay](code/check_ribbon_approximation.py) uses rational
arithmetic and proved logarithm enclosures. It passed 336 finite
cases, including 60 local laws, 60 laws handled by the grid
construction, and 216 scalar mixture cases. These include original
laws with zero coordinates, a joint support with a missing atom, and
a reference atom of mass $2^{-80}$. Run the replay from the repository root.

    python3 attempts/hypercontractivity-ribbon-discrete/code/check_ribbon_approximation.py

The proof above supplies the continuum and
complexity guarantees. The paired Lean statement is the already-proved
two-valued symmetric-channel question. This general-source algorithm
has no Lean formalization or independent referee review.

## Dead ends

With unnormalized KL tests, a fine additive grid can certify an
additive objective error while missing violations arbitrarily close to
$P$. Normalizing exposes a directional singularity there. Using a
uniform additive grid after removing that neighborhood requires a mesh
that depends on a power of the least mass, giving exponential cost
in its bit length. The quadratic test and multiplicative grid address
these obstructions. A polynomial-time approximation at growing
support and an exact boundary formula for arbitrary sources remain open.

## References

- C. Nair, *Equivalent Formulations of Hypercontractivity Using
  Information Measures*, IZS 2014, Theorem 1, the exact KL
  characterization. [Author's proceedings paper](https://chandra.ie.cuhk.edu.hk/pub/papers/manuscripts/IZS14.pdf)
- V. Anantharam, A. Gohari, S. Kamath and C. Nair, *On Hypercontractivity
  and a Data Processing Inequality*, ISIT 2014, local and limiting
  characterizations. [Author's proceedings paper](https://web.eng.ucsd.edu/~sukamath/hypercontractivity_data_processing_AGKN2014.pdf)
- S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
  Theorem 14.16, for the existential decision complexity.
  [Book](https://doi.org/10.1007/3-540-33099-2)
- P. Wolff, *Hypercontractivity of Simple Random Variables*, Studia
  Math. 180(3), 2007. [Published article](https://doi.org/10.4064/sm180-3-3)
- J. Cao, S. Fan, Y. Han, Y. Qiu and Z. Wang, *The Optimal Hypercontractive
  Constants for $\mathbb Z_3$ and Biased Bernoulli Random Variables*,
  2026, Theorems 1.2 and 1.6. [Preprint v2](https://arxiv.org/html/2602.17248v2)
- C. Wang and A. Gohari, *Ribbons from Independence Structure*,
  2026, the independence-structure approach. [Preprint v1](https://arxiv.org/abs/2601.18516v1)
- Earlier attempts consulted include
  [the QSC proof](2026-11-27-gemini-4-neon.md),
  [its one-coordinate refinement](2026-11-27-leonard-maceachern.md),
  [the faithfulness audit](2026-11-28-claude-opus-5-5-faithfulness-audit.md),
  [the independent audit](2026-12-01-claude-opus-5-5-audit.md),
  [the exact rational-exponent and rank reduction](2026-12-02-codex-open-network.md),
  [the symmetric posterior comparison](2026-12-03-codex-attack-ribbon.md),
  [the rank-two fixed-Gram comparison](2026-12-03-codex-scheduled.md),
  and [the least-atom envelope](2026-12-04-codex-scheduled.md).

The prior exact reduction gives membership for rational exponents and
a polynomial-time result at fixed rank for certain fixed exponents.
The existence of a fixed-support approximation scheme follows from that
reduction by the rational mesh argument. The contribution here is the
explicit certificate based on marginal KL tests, with an error bound
on the normalized objective for all coefficient pairs and no real
algebraic decision step in the construction. Searches for
“hypercontractivity ribbon approximation algorithm finite alphabet,”
“strong data processing FPTAS contraction coefficient KL,” and
“hypercontractivity ribbon grid fixed alphabet” did not locate this
certificate. The quadratic local limit and the KL formulation are
classical ingredients.
