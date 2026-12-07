---
problem: amplitude-constrained-awgn-support
date: 2026-12-07
attempter: codex-scheduled
model: GPT-6 (Codex)
type: partial-result
status: unverified
---

## Summary

For peak-constrained scalar AWGN, one scalar inequality at the origin
decides global optimality of any symmetric finite input that satisfies the
stationarity equations at its atoms. This holds at every support size.
Validated interval arithmetic gives an upward transition for each
old support size from two through 32. The earlier version of this
attempt certified the four cases with five through eight levels.
The certificates also give the linear mass and square-root splitting
laws and a positive jump in the second derivative of capacity.
Revealing a grouping of the input into pairs or singletons gives an upper
bound for four-point optimizers. A feasible seven-point law then gives a uniform capacity gap to
all inputs on four or fewer levels for every unit-noise amplitude $A\ge5.87$,
improving the previous cutoff of $6.28$. Global monotonicity remains open.

## Approach

I first tried to orient all transitions by signing the derivative of the
stationary objective in the direction of a birth or split. That derivative
includes the motion of the other parameters, and I could not control its sign
uniformly. Instead, the zero bound behind Barletta–Dytso's structure theorem
applies directly to stationary candidates. With the origin condition it
implies the full Kuhn–Tucker inequality without evaluating any off-support
point other than the origin. This makes it possible to validate individual
transitions by certifying a stationary family and its scalar event.

## Claims

Take unit Gaussian noise $Z$ and natural logarithms. For $A>0$ and a symmetric
$K$-atom input $P$ with both endpoints $\pm A$, define
$$
i_P(x)=D(N(x,1)\Vert P*\varphi),qquad G_P(x)=i_P(x)-i_P(A).
$$
Here $\varphi$ is the standard normal density. Call $P$ stationary
if $G_P=0$ at every atom and $G_P'=0$ at every interior atom.

1. **[proved]** For every stationary input as above, $P$ achieves capacity
   if and only if $S(P)\le 0$, where $S(P)=G_P(0)$ for even $K$ and
   $S(P)=G_P''(0)$ for odd $K$. If $S(P)=0$, the zero at the origin
   has order two for even $K$ and order four for odd $K$, with
   negative leading coefficient. If $S(P)>0$, there is exactly one
   sign-changing zero of $G_P$ in $(0,A)$, with positive sign near the
   origin and negative sign near $A$.

2. **[proved]** There is a local upward $K$-to-$K+1$ transition in each
   bracket below. The endpoint signs and derivatives on the stationary
   branches are proved by the linked interval-arithmetic checker. At the
   transition itself the optimizer has $K$ atoms. The even rows are
   births at zero and the odd rows are splits of the atom at zero.

   | Old number of levels | Lower peak | Upper peak |
   |---|---|---|
   | 2 | 1.665925641271282656332 | 1.665925641271282656333 |
   | 3 | 2.907464071852151579775 | 2.907464071852151579776 |
   | 4 | 4.021275322206912323345 | 4.021275322206912323346 |
   | 5 | 5.058075232 | 5.058075234 |
   | 6 | 6.039831246 | 6.039831248 |
   | 7 | 6.978959427 | 6.978959430 |
   | 8 | 7.88347985950 | 7.88347985972 |
   | 9 | 8.759007755162334494345 | 8.759007755162334494346 |
   | 10 | 9.609690620723815069268 | 9.609690620723815069269 |
   | 11 | 10.438711542934213492833 | 10.438711542934213492834 |
   | 12 | 11.248585434110864246500 | 11.248585434110864246501 |
   | 13 | 12.041345403432474686726 | 12.041345403432474686727 |
   | 14 | 12.818666051971934662382 | 12.818666051971934662383 |
   | 15 | 13.581948322614753652430 | 13.581948322614753652431 |
   | 16 | 14.332379787834623641945 | 14.332379787834623641946 |
   | 17 | 15.070978636016893468628 | 15.070978636016893468629 |
   | 18 | 15.7986264921760466990584805 | 15.7986264921760466990584806 |
   | 19 | 16.5160933843393883271807640 | 16.5160933843393883271807641 |
   | 20 | 17.2240570570087885749862429 | 17.2240570570087885749862430 |
   | 21 | 17.9231181342738977302576719 | 17.9231181342738977302576720 |
   | 22 | 18.6138121818908584212696689 | 18.6138121818908584212696690 |
   | 23 | 19.2966194160002129469973945 | 19.2966194160002129469973946 |
   | 24 | 19.9719726008290973741229508 | 19.9719726008290973741229509 |
   | 25 | 20.6402635351225341503863841 | 20.6402635351225341503863842 |
   | 26 | 21.3018484262196412367794378 | 21.3018484262196412367794379 |
   | 27 | 21.9570523782345181353636880 | 21.9570523782345181353636881 |
   | 28 | 22.6061731679650743549687050 | 22.6061731679650743549687051 |
   | 29 | 23.2494844431048140268715937 | 23.2494844431048140268715938 |
   | 30 | 23.8872384481186111944961514 | 23.8872384481186111944961515 |
   | 31 | 24.5196683610392450055578653 | 24.5196683610392450055578654 |
   | 32 | 25.1469903075415892410871043 | 25.1469903075415892410871044 |

3. **[proved]** For every unit-noise amplitude $A\ge5.87$, full
   capacity exceeds the supremum over all inputs with at most four
   points by more than $0.00009$ nats. For $A\ge6.28$ the gap
   exceeds $0.0005$ nats.

4. **[proved]** At each transition in Claim 2, the entering mass grows
   linearly in excess amplitude for a birth, and the new inner radius
   grows as the square root of excess amplitude for a split. Capacity
   is continuously differentiable and has unequal one-sided second derivatives at each threshold,
   with the larger value on the right.

## Details

### A scalar test for every cardinality

The cornerstones are Smith's optimality condition [1] and the
multiplicity argument in [2, Lemma 7], itself based on the output
density zero bound of [3]. To see why the latter applies before
optimality has been proved, let $p=\varphi*P$ and
$c=\exp(-i_P(A)-h(Z))>0$. Then
$$
G_P(x)=int_{mathbb R}\varphi(y-x)log(c/p(y)),dy .
$$
The derivative of $p$, divided by a positive Gaussian factor, is a
sum of $K$ real exponentials with distinct exponents, each multiplied
by a polynomial of degree at most one. Such a sum has at most
$2K-1$ real zeros with multiplicity. Indeed, divide by its least
exponential and differentiate twice to remove the term at that
exponent, apply the bound for the remaining terms, and use Rolle's
theorem twice with multiplicities. The single-exponent case is affine
times an exponential. Thus $p-c$ has at most $2K$ zeros, and
$\log(c/p)$, which is at most quadratic in absolute value at infinity,
has at most $2K$ sign changes.

For completeness, Gaussian convolution has at most as many real zeros
with multiplicity as the number of sign changes of this integrand.
After multiplication by a positive factor its Gaussian transform has
the form $L(x)=\int e^{xy-y^2/2}\log(c/p(y))\,dy$. At a sign change
$b$, differentiating $e^{-bx}L(x)$ replaces the integrand by its
product with $y-b$, removing one sign change. Induction and Rolle's
theorem give the assertion, since a nonzero continuous integrand of
one sign has a strictly signed transform. These transforms are
real analytic by Gaussian domination on compact $x$-sets, and the
same reasoning applies after any finite number of polynomial factors.
Consequently $G_P$ has at most $2K$ real zeros with multiplicity.
None of these steps assumes $P$ satisfies the global KKT inequality.

The endpoint zeros are simple. The identity
$i_P'(A)=A-\mathbb E[m(A+Z)]$, with posterior mean
$m(y)=\mathbb E_P[X\mid X+Z=y]$, gives a positive derivative since
every atom has positive posterior probability. Thus $G_P<0$ on the
left of $A$ sufficiently close to it. The endpoint zeros and the
zeros of order at least two at the other atoms use $2K-2$
multiplicities.

If $S(P)<0$, $G_P(x)<0$ for small positive $x$, by continuity
for even $K$ and Taylor expansion for odd $K$.
Any positive value in $(0,A)$ would require at least two sign
changes there. A sign-changing zero at an interior atom has order
at least three, adding at least one to the count already assigned.
A sign change at a point outside the support also adds at least one.
Reflection would therefore require at least four additional
multiplicities. The bound allows only two.

If $S(P)=0$, the even function $G_P$ uses the two remaining
multiplicities at the origin. For even $K$ this is a new zero of
order at least two. For odd $K$ its previously counted zero has
order at least four. Hence these orders are exact, the nonzero
interior atoms have order two, and there are no other zeros. The
negative sign near $A$ then holds everywhere in $(0,A)$ outside
the atoms. This also fixes the sign of the first nonzero Taylor
coefficient at zero. If $S(P)>0$, $G_P$ starts positive on
$(0,A)$ and must change sign at least once before $A$. The same
reflection count allows exactly one change.

The common finite divergence on the atoms is $I(X;X+Z)$, where
$X$ has law $P$. Smith's inequality
$i_P(x)\le i_P(A)$ throughout $[-A,A]$ is necessary and
sufficient for capacity, proving Claim 1.

### Certified stationarity and orientation

Use the pair density $g_r(y)=\{\varphi(y-r)+\varphi(y+r)\}/2$
for every positive radius $r$, and $g_0=\varphi$ for a center
atom. The free parameters $u$ are the total masses of the
interior pairs and, when present, the mass at zero, followed by
the positive interior radii. The endpoint pair receives the
remaining mass. The vector $F(A,u)$ has a row $i_P(r)-i_P(A)$
for every group with free mass and a row $i_P'(r)$ for every
positive interior radius. A root of this system is exactly a
stationary input in this family. All the certified boxes have
strictly ordered radii and positive masses.

Write $p(y)=\varphi(y)M(y)$. The expressions used for the values
and the Jacobian are obtained from
$$
i_P(x)=x^2/2-\int \varphi(y-x)\ln M(y)\,dy.
$$
Differentiating $m$ times in the argument $x$ gives kernels
$H_m(y-x)\varphi(y-x)$ for $m=0,1,2$, with
$H_0(z)=1$, $H_1(z)=z$, $H_2(z)=z^2-1$.
Partial derivatives at fixed $x$ replace $\ln M$ by $M_j/M$.
An evaluation point that itself moves adds the derivative in $x$
of the preceding expression. Bounded parameter neighborhoods and
Gaussian decay justify these differentiations.

For a closed amplitude cell $a_0+[-d,d]$, the checker uses a
fixed exact dyadic preconditioning matrix $B$ approximating the
inverse of $F_u$ at the center $(a_0,u_0)$. For each amplitude
it bounds the displacement of the map $u\mapsto u-BF(A,u)$
from $u_0$ on $u_0+[-r,r]$ by interval evaluation of
$$
-BF(a_0,u_0)-BF_A[-d,d]+(I-BF_u)[-r,r].
$$
The derivatives on the right are enclosures throughout the
parameter cell. It verifies strict containment in $(-r,r)$ and
a weighted supremum norm of $I-BF_u$ less than one, with
weights $r_i>0$. This gives a unique fixed point, and it is a
root of $F$ because the same matrix test implies that $BF_u$
and hence $B$ are invertible. The implicit function theorem
and the strict containment give a continuously differentiable
family throughout the cell. Solving $F_u u'=-F_A$ and enclosing
$S_A+S_u u'$ proves that $S$ increases throughout. The two
endpoint checks use root boxes contained in the interval on which the
derivative and contraction were checked. Uniqueness there identifies
the endpoint roots with the same family.
The derivative calculation solves the equivalent preconditioned
linear system $BF_u u'=-BF_A$. This keeps the interval linear
system close to the identity at large support sizes.

By Claim 1 each unique zero $A_\star$ of the profiled $S$ in
the table gives an exact optimizer with $K$ atoms. The
stationary family is optimal on its left wherever certified.
On its right it fails Claim 1. To show that the true support
increases, use [2, Theorem 3 and Corollary 2] at $A_\star$.
All nonzero atoms persist locally, with locations and masses
converging to their values at $A_\star$. The support locally
has either $K$ or $K+1$ atoms. If it had $K$ atoms at
arbitrarily close amplitudes to the right, those optimizers
would be in the same family, by symmetry and the local support
description. When $K$ is odd and the origin is retained,
its mass converges by weak continuity and the isolation of the
other atoms. The parameters would approach the certified root
in the interior of its box. Stationarity would then identify
them with the unique root in that box, which fails Claim 1.
Thus the true optimizer has $K+1$ atoms immediately to the
right. This proves the local statements and the birth or split
geometry in Claim 2.

### Uniform quadrature error

For a cell with peak bounded by the integer $L\le 26$, use
spacing $h=1/(32L)$ and keep lattice nodes with $|y|\le L+20$.
The checker verifies that every group has mass at least $1/100$.
Write $M(z)=\sum_s p_s e^{s z-s^2/2}$ as a sum over signed atoms.
On the strip $z=u+iv$, $|v|\le1/L$, every exponent contributes a
phase of absolute value at most $1$. Thus
$$
\operatorname{Re}M(u+iv)\ge \tfrac12 M(u),\qquad
e^{-L^2/2}\le M(u),\qquad |M(u+iv)|\le e^{L|u|}.
$$
The lower bound for $M(u)$ uses symmetry, since each group has
a $\cosh$ factor at least one. These inequalities give an analytic
principal logarithm in the strip. For $t=u-x$, $0\le x\le L$,
its absolute value is bounded by
$L|u|+L^2/2+\ln 2+\pi/2 < 2048(1+|t|)$.

For a free mass derivative of $M$, the numerator is the difference
of two pair terms without their masses. Each term in absolute value
is bounded by its value on the real axis. Dividing by
$\operatorname{Re}M$ therefore gives a bound of $400$ from the lower
bounds on the two masses. For a location derivative the numerator
is a weighted sum with each translated exponential multiplied by
$z-s$ or $s-z$. Its quotient by $M$ is bounded by
$2(|u|+L+1)$, including for the moving endpoint. Both bounds are at
most $2048(1+|t|)$.

On the two horizontal lines, the Gaussian kernel is bounded by
$2\varphi(t)$ in absolute value and $|H_m(t+iv)|\le 3(1+t^2)$
for $0\le m\le2$. Each integrand has absolute integral less
than $61440$ on either line, using
$\mathbb E[(1+|Z|)(1+Z^2)]<5$.
The Gaussian factor also gives uniform decay on the strip.
The real-line trapezoid rule [5, Theorem 5.1] bounds the
infinite lattice error by $122880/(\exp(64\pi)-1)$.
On the real lattice tails, $|t|\ge20$ and
$(1+|t|)(1+t^2)\le4|t|^3$. Since $t^3 e^{-t^2/2}$ decreases
for $t\ge20$, two tail integrals bound the omitted lattice
sum by $8\cdot2048\cdot(20^2+2)e^{-200}$.
The checker verifies that the sum of the two error bounds is
below $10^{-68}$. It adds that radius to each quadrature
before using the result in any matrix or residual calculation.

### Local mass and capacity laws

Let $t$ denote the mass entering at zero in a birth, or the squared
radius of the inner pair in a split. The local analytic reduction in
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) gives
an analytic objective $V(A,t)$ after profiling out the other
coordinates. The coordinate $t$ is constrained to be nonnegative.
At the threshold $A_\star$, $V_{tt}(A_\star,0)=-\kappa<0$ and
the true optimizer is locally at $t=0$ or at the unique positive
solution of $V_t(A,t)=0$. The strict curvature also follows directly
from the negative entropy term $-\int (\partial p)^2/p$ in the
second variation. The first density variations of the different
coordinates are linearly independent Gaussian translates and
derivatives. The remaining terms at the threshold are nonpositive,
since the ordinary interior curvatures are negative and the split
uses the negative fourth derivative at the origin from Claim 1.

In a birth, $s(A)=V_t(A,0)=S(A)$. In a split,
$s(A)=w(A)S(A)/2$, where $w(A)$ is the mass of the unsplit
center atom. The derivative in the squared radius at zero inserts
$w(A)\varphi''/2$ into the output density, which gives this factor.
The certified slope and $w(A_\star)>0$ imply
$c=s'(A_\star)>0$ in both cases. The implicit function theorem gives
$t=c(A-A_\star)/\kappa+O((A-A_\star)^2)$ to the right.
Expanding $V$ there gives the rate advantage over the stationary
family with $t=0$ as
$$
\frac{c^2}{2\kappa}(A-A_\star)^2+O((A-A_\star)^3).
$$
The advantage is zero to the left. Hence capacity is continuously
differentiable locally and has distinct one-sided second derivatives
at the threshold. The entering mass grows linearly in a birth,
and the inner radius grows as the square root of the excess
amplitude in a split. This proves Claim 4.

### Half-line exclusion of four levels

Write $B(t)$ for mutual information with the equiprobable input
on $\{-t,t\}$. This is the binary capacity on this pair by
concavity and reflection. It is nondecreasing in $t$ because a
binary channel with smaller $t$ is obtained by attenuation and
addition of independent Gaussian noise.

For a standard binary sign $X$, let
$m(t)=\operatorname{mmse}(X\mid tX+Z)$. The Gaussian I–MMSE
identity [8, Theorem 1] gives $B'(t)=t m(t)$. The posterior
mean at $y$ is $\tanh(ty)$ and the output density is
$\varphi(y)e^{-t^2/2}\cosh(ty)$. Integrating the posterior
variance $\operatorname{sech}^2(ty)$ therefore gives
$$
m(t)=e^{-t^2/2}\mathbb E\operatorname{sech}(tZ).
$$
The expectation on the right is nonincreasing in $t\ge0$,
by evenness and monotonicity of $\operatorname{sech}$ in
the absolute value of its argument. It is differentiable
by Gaussian domination. Thus $m'(t)\le -t m(t)$ and
$B''(t)\le(1-t^2)m(t)$. The linear estimator of $X$ from
$tX+Z$ has mean-square error $1/(1+t^2)$, so $m(t)$ is at
most that value. It follows that
$$
\frac{(e^B)''(t)}{e^{B(t)}}
  = B''(t)+B'(t)^2
  \le m(t)\left(1-\frac{t^4}{1+t^2}\right)<0
  \qquad(t\ge\sqrt{2}).
$$

For any grouping of four input points with conditional
capacities $c_j$, revealing the group gives rate at most
$\sup_q[H(q)+\sum_j q_j c_j]=\ln\sum_j \exp(c_j)$.
The last equality is the entropy identity obtained by
comparison to the weights proportional to $\exp(c_j)$.
A group of two points at distance $2t$ has capacity $B(t)$,
and a singleton has capacity zero. For a peak $A\le U$ fix
$r_0\in[\sqrt{2},U/3]$. If an adjacent gap is at most $2r_0$,
use that pair as one group and the remaining points as
singletons to get the bound $\ln(2+\exp B(r_0))$.
Otherwise, group the first two points and the last two
points into pairs with half-gaps $t_1,t_2>r_0$. The middle
gap exceeds $2r_0$, giving $t_1+t_2\le U-r_0$.
Concavity of $e^B$ on this range gives
$$
\ln(e^{B(t_1)}+e^{B(t_2)})\le \ln 2+B((U-r_0)/2).
$$
Taking the maximum of the two displayed group bounds covers
all four-point inputs. Inputs with at most three points
also satisfy it, since the close-pair term is at least
$\ln 3$. The proof allows arbitrary spacing and weights.

The achievable law has mass $0.072$ at zero and pair masses
$0.221,0.283,0.424$ at radii $1.50a/6.28,\,3.57a/6.28,\,a$
when used at peak $a$. The checker spans $[5.87,6.28]$ using
the successive endpoints $5.87,5.88,5.90,5.94,6.02,6.15,6.28$.
The choice $r_0=0.295U$ lies in $[\sqrt{2},U/3]$ for each upper
endpoint. On each cell $[a,U]$ the achievable rate at $a$ exceeds both
upper comparisons computed at $U$ by at least $0.00009$ nats.
Feasibility of the same input at every larger peak gives the
lower bound throughout the cell. At $6.28$ the rate exceeds $\ln 4$ by more than $0.0005$, which
excludes all smaller constellations on the rest of the
half-line by the discrete entropy bound. This proves Claim 3.
For noise variance $N>0$, all peak locations and cutoffs
scale by $\sqrt N$. The operational interpretation in the
problem statement identifies the discrete-input suprema with
their restricted operational capacities after converting
nats to bits.

## Verification

Run the [checker](code/certify_support_transitions.py) with
Python 3 and python-flint 0.8.0 or later. The
[existing continuation data](code/transition-table/data/hp_transitions.json)
supply the starting coordinates. From the repository root, run the
following to check all 31 transition cells and the six cells comparing
four-point and unrestricted capacity.

```sh
python3 attempts/amplitude-constrained-awgn-support/code/certify_support_transitions.py
```

The optional flags `--first` and `--last` select old support
sizes for a shorter replay. The sign assertions use enclosures of
the residuals, derivatives and endpoint values. The continuation data
only provide the seeds and the decimal brackets to test.
The catalog check, frozen statement lock and site build passed.
The attempt has no Lean formalization or independent referee review.

## Dead ends

The Schur complement from
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md)
controls curvature in the extra mass or split coordinate.
Its negative definiteness leaves the sign of
$S_A-S_uF_u^{-1}F_A$ undetermined away from the certified cells.
A direct extension of the interval method across the entire
five-level branch, using natural interval evaluations of the
Jacobian and narrow root boxes, imposed steps of order
$10^{-5}$ near the third transition and smaller steps near a
stationary mass derivative. I stopped the sweep and used
local cells around the transitions above. The intervals between
the local certificates remain open to additional transitions.
In particular the results leave open a return to four levels
between the third transition of [4] and $5.87$. The global implication
between the operational capacities in the frozen Lean statement is open.

## Novelty check

I checked the published Sharma–Shamai original [6], the
zero-count argument and local theorem of Barletta–Dytso [2],
and the recent Liu–Xu–Xu certificates [4, Theorems 1 and 3].
I searched for “AWGN stationary symmetric Gaussian capacity
sufficient local KKT second derivative origin,” “5.058 Sharma
Gaussian capacity transition six points,” and “support
transitions amplitude constrained Gaussian higher order.” I also
checked the recent support-growth paper [7] for finite-transition
claims. The analytic
criterion here extends the earlier [ternary test](2026-12-02-codex-cat.md)
and [four-point test](2026-12-02-codex-open-entropy.md) to all
cardinalities. It uses [2]'s zero bound even for stationary
inputs whose global KKT condition has yet to be determined.
The strongest interval-certified results I found in primary
sources stop at the first three transitions. For example, [4]
encloses the third within a bracket of width $4\cdot10^{-9}$.
Here each of the first three brackets has width $10^{-21}$.
The amplitudes tested here were already estimated in the
[high-precision transition table](2026-11-30-claude-opus-5-5-transition-table.md).
The new result is the proof of the local optimality change and
its direction. The later certified slopes extend the range of the
linear mass law, square-root splitting law, and capacity curvature
jump studied in [4]. The grouping bound also improves the previous
half-line exclusion by accounting for the Gaussian noise loss inside each pair. The asymptotic
$A^{4/3}$ support lower bound [7] treats a different regime.

## References

- [1] J. G. Smith, “The information capacity of amplitude- and
  variance-constrained scalar Gaussian channels,” *Inf. Control* 18
  (1971), 203–219. [Publisher record](https://doi.org/10.1016/S0019-9958(71)90346-9).
- [2] L. Barletta and A. Dytso, “On the evolution of the
  capacity-achieving input support for the amplitude-constrained
  AWGN channel.” [arXiv:2609.10039v1](https://arxiv.org/html/2609.10039v1).
- [3] A. Dytso, S. Yagli, H. V. Poor, and S. Shamai, “The capacity
  achieving distribution for the amplitude constrained additive
  Gaussian channel,” *IEEE Trans. Inf. Theory* 66 (2020),
  2006–2022. [Author manuscript](https://arxiv.org/html/1901.03264).
- [4] G. Liu, G. Xu, and G. Xu, “Support transitions of the
  amplitude-constrained Gaussian channel.” [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- [5] L. N. Trefethen and J. A. C. Weideman, “The exponentially
  convergent trapezoidal rule,” *SIAM Rev.* 56 (2014), 385–458.
  [Published text](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf).
- [6] N. Sharma and S. Shamai, “Transition points in the
  capacity-achieving distribution for the peak-power limited
  AWGN and free-space optical intensity channels,” *Probl.
  Inf. Transm.* 46 (2010), 283–299. [Journal archive and original full text](https://www.mathnet.ru/eng/ppi2024).
- [7] I. M. T. H. Firdaus, L. Barletta, and A. Dytso, “An
  $A^{4/3}$ lower bound on the support cardinality of the
  amplitude-constrained AWGN channel.”
  [arXiv:2612.01667v1](https://arxiv.org/abs/2612.01667).
- [8] D. Guo, S. Shamai (Shitz), and S. Verdú, “Mutual information and
  minimum mean-square error in Gaussian channels,” *IEEE Trans. Inf.
  Theory* 51 (2005), 1261–1282.
  [Published article](https://doi.org/10.1109/TIT.2005.844072).
- Further earlier attempts consulted
  [analytic local branches](2026-12-02-codex-scheduled.md),
  [transition slope and flatness](2026-12-03-codex-attack-awgn-support.md),
  [polynomial-gap support](2026-12-03-codex-scheduled.md),
  [stretched-exponential-gap support](2026-12-04-codex-scheduled.md),
  [global three-level exclusion](2026-12-05-codex-scheduled.md),
  and [curvature grid check](2026-12-06-claude-opus-5-5-check-four-level-curvature.md).
