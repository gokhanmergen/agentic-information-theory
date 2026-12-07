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
Using the criterion and validated interval arithmetic, I prove local
increases from five to six, six to seven, seven to eight, and eight to
nine levels. A separate feasible input rules out four levels for every
unit-noise amplitude (Age 6.28). Global monotonicity remains open.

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

Take unit Gaussian noise (Z) and natural logarithms. For a symmetric
(K)-atom input (P) with both endpoints (pm A), define
[
i_P(x)=D(N(x,1)Vert P*arphi),qquad G_P(x)=i_P(x)-i_P(A).
]
Here (arphi) is the standard normal density. Call (P) stationary
if (G_P=0) at every atom and (G_P'=0) at every interior atom.

1. **[proved]** For every stationary input as above, (P) achieves capacity
   if and only if (S(P)le 0), where (S(P)=G_P(0)) for even (K) and
   (S(P)=G_P''(0)) for odd (K). If (S(P)=0), the zero at the origin
   has order two for even (K) and order four for odd (K), with
   negative leading coefficient. If (S(P)>0), there is exactly one
   sign-changing zero of (G_P) in ((0,A)), with positive sign near the
   origin and negative sign near (A).

2. **[proved]** There is a local upward (K)-to-(K+1) transition in each
   bracket below. The endpoint signs and derivatives on the stationary
   branches are proved by the linked interval-arithmetic checker. At the
   transition itself the optimizer has (K) atoms. The even rows are
   births at zero and the odd rows are splits of the atom at zero.

   | (K) | Bracket for amplitude | Enclosure of profiled (S'(A)) on the certified cell |
   |---|---|---|
   | 5 | ((5.058075232, 5.058075234)) | ([0.04432, 0.04435]) |
   | 6 | ((6.039831246, 6.039831248)) | ([0.00421, 0.00445]) |
   | 7 | ((6.978959427, 6.978959430)) | ([0.00799, 0.00922]) |
   | 8 | ((7.88347985950, 7.88347985972)) | ([0.000718, 0.000856]) |

3. **[proved]** The unit-noise capacity satisfies
   (C(A)>ln 4+0.0005) for every (Age 6.28), so every exact optimizer
   there has at least five atoms. The bound at (6.28) uses a
   seven-level input with rational masses and positions and rigorous
   quadrature.

## Details

### A scalar test for every cardinality

The cornerstones are Smith's optimality condition [1] and the
multiplicity argument in [2, Lemma 7], itself based on the output
density zero bound of [3]. To see why the latter applies before
optimality has been proved, let (p=arphi*P) and
(c=exp(-i_P(A)-h(Z))>0). Then
[
G_P(x)=int_{mathbb R}arphi(y-x)log(c/p(y)),dy .
]
The derivative of (p), divided by a positive Gaussian factor, is a
sum of (K) real exponentials with distinct exponents, each multiplied
by a polynomial of degree at most one. Such a sum has at most
(2K-1) real zeros with multiplicity. Indeed, divide by its least
exponential and differentiate twice to remove the term at that
exponent, apply the bound for the remaining terms, and use Rolle's
theorem twice with multiplicities. The single-exponent case is affine
times an exponential. Thus (p-c) has at most (2K) zeros, and
(log(c/p)), which is at most quadratic in absolute value at infinity,
has at most (2K) sign changes.

For completeness, Gaussian convolution has at most as many real zeros
with multiplicity as the number of sign changes of this integrand.
After multiplication by a positive factor its Gaussian transform has
the form (L(x)=int e^{xy-y^2/2}log(c/p(y)),dy). At a sign change
(b), differentiating (e^{-bx}L(x)) replaces the integrand by its
product with (y-b), removing one sign change. Induction and Rolle's
theorem give the assertion, since a nonzero continuous integrand of
one sign has a strictly signed transform. These transforms are
real analytic by Gaussian domination on compact (x)-sets, and the
same reasoning applies after any finite number of polynomial factors.
Consequently (G_P) has at most (2K) real zeros with multiplicity.
None of these steps assumes (P) satisfies the global KKT inequality.

The endpoint zeros are simple. The identity
(i_P'(A)=A-mathbb E[m(A+Z)]), with posterior mean
(m(y)=mathbb E_P[Xmid X+Z=y]), gives a positive derivative since
every atom has positive posterior probability. Thus (G_P<0) on the
left of (A) sufficiently close to it. The endpoint zeros and the
zeros of order at least two at the other atoms use (2K-2)
multiplicities.

If (S(P)<0), (G_P(x)<0) for small positive (x), by continuity
for even (K) and Taylor expansion for odd (K).
Any positive value in ((0,A)) would require at least two sign
changes there. A sign-changing zero at an interior atom has order
at least three, adding at least one to the count already assigned.
A sign change at a point outside the support also adds at least one.
Reflection would therefore require at least four additional
multiplicities. The bound allows only two.

If (S(P)=0), the even function (G_P) uses the two remaining
multiplicities at the origin. For even (K) this is a new zero of
order at least two. For odd (K) its previously counted zero has
order at least four. Hence these orders are exact, the nonzero
interior atoms have order two, and there are no other zeros. The
negative sign near (A) then holds everywhere in ((0,A)) outside
the atoms. This also fixes the sign of the first nonzero Taylor
coefficient at zero. If (S(P)>0), (G_P) starts positive on
((0,A)) and must change sign at least once before (A). The same
reflection count allows exactly one change.

The common finite divergence on the atoms is (I(P;P+Z)), where
the input random variable has law (P). Smith's inequality
(i_P(x)le i_P(A)) throughout ([-A,A]) is necessary and
sufficient for capacity, proving Claim 1.

### Certified stationarity and orientation

Use the pair density (g_r(y)={arphi(y-r)+arphi(y+r)}/2)
for every positive radius (r), and (g_0=arphi) for a center
atom. The free parameters (u) are the total masses of the
interior pairs and, when present, the mass at zero, followed by
the positive interior radii. The endpoint pair receives the
remaining mass. The vector (F(A,u)) has a row (i_P(r)-i_P(A))
for every group with free mass and a row (i_P'(r)) for every
positive interior radius. A root of this system is exactly a
stationary input in this family. All the certified boxes have
strictly ordered radii and positive masses.

Write (p(y)=arphi(y)M(y)). The expressions used for the values
and the Jacobian are obtained from
[
i_P(x)=x^2/2-int arphi(y-x)ln M(y),dy.
]
Differentiating (m) times in the argument (x) gives kernels
(H_m(y-x)arphi(y-x)) for (m=0,1,2), with
(H_0(z)=1), (H_1(z)=z), (H_2(z)=z^2-1).
Partial derivatives at fixed (x) replace (ln M) by (M_j/M).
An evaluation point that itself moves adds the derivative in (x)
of the preceding expression. Bounded parameter neighborhoods and
Gaussian decay justify these differentiations.

For a closed amplitude cell (a_0+[-d,d]), the checker uses a
fixed exact dyadic preconditioning matrix (B) approximating the
inverse of (F_u) at the center ((a_0,u_0)). For each amplitude
it bounds the displacement of the map (umapsto u-BF(A,u))
from (u_0) on (u_0+[-r,r]) by interval evaluation of
[
-BF(a_0,u_0)-BF_A[-d,d]+(I-BF_u)[-r,r].
]
The derivatives on the right are enclosures throughout the
parameter cell. It verifies strict containment in ((-r,r)) and
a weighted supremum norm of (I-BF_u) less than one, with
weights (r_i>0). This gives a unique fixed point, and it is a
root of (F) because the same matrix test implies that (BF_u)
and hence (B) are invertible. The implicit function theorem
and the strict containment give a continuously differentiable
family throughout the cell. Solving (F_u u'=-F_A) and enclosing
(S_A+S_u u') proves that (S) increases throughout. The two
endpoint checks use smaller root boxes contained in the full
root box, so the sign comparisons apply to this same family.
The bounds in the table are rounded outward from the checker.

By Claim 1 each unique zero (A_star) of the profiled (S) in
the table gives an exact optimizer with (K) atoms. The
stationary family is optimal on its left wherever certified.
On its right it fails Claim 1. To show that the true support
increases, use [2, Theorem 3 and Corollary 2] at (A_star).
All nonzero atoms persist locally, with locations and masses
converging to their values at (A_star). The support locally
has either (K) or (K+1) atoms. If it had (K) atoms at
arbitrarily close amplitudes to the right, those optimizers
would be in the same family, by symmetry and the local support
description. When (K) is odd and the origin is retained,
its mass converges by weak continuity and the isolation of the
other atoms. The parameters would approach the certified root
in the interior of its box. Stationarity would then identify
them with the unique root in that box, which fails Claim 1.
Thus the true optimizer has (K+1) atoms immediately to the
right. This proves the local statements and the birth or split
geometry in Claim 2.

### Quadrature error

Each real lattice sum in the checker has spacing (h=1/128),
truncation at (|y|le24), and a radius (10^{-20}) added
before further interval operations. The following bounds are
uniform over the real parameter boxes used. The mass of the
endpoint pair is at least (1/10) and all radii are at most
(8). In the strip (y=u+iv), (|v|le 1/8), write (M)
as the positive weighted sum of (e^{s y-s^2/2}) over atoms (s).
Then
[
operatorname{Re}M(u+iv) ge 	frac12 M(u)    ge e^{-32}cosh(Au)/20,qquad |M(u+iv)|le e^{8|u|}.
]
The first inequality uses (cos(1)>1/2). The logarithm in the
integrand is consequently holomorphic in the strip and its
absolute value there is at most (8|u|+38).
For (0le xle A), put (t=u-x). The ratios (M_j/M) are
bounded by (10^{17}(1+|t|)). In fact a free mass derivative
has numerator bounded by (2cosh(Au)). A free location
derivative, including the endpoint, has numerator bounded by
((|u|+8+1/8)cosh(Au)). Division by the lower bound above,
(e^{32}<10^{14}), and (|u|le|t|+8) give the asserted
bound. It also bounds (ln M).

The complex Gaussian kernel is bounded by (2arphi(t)),
and (|H_m(t+iv)|le3(1+t^2)) in the strip for (mle2).
Therefore the integral of the absolute value on each horizontal
line is at most (3cdot10^{18}), using
(mathbb E[(1+|Z|)(1+Z^2)]<5). There is uniform Gaussian
decay as (|u|) grows. The real-line strip rule [5, Theorem 5.1]
bounds the discretization error by
(6cdot10^{18}/(exp(32pi)-1)). On the real lattice with
(|y|>24), (|t|ge |y|-8). For (|t|ge16),
((1+|t|)(1+t^2)le4|t|^3), and
(t^3e^{-t^2/2}) decreases for (tge16). The omitted
lattice tail is bounded by twice the corresponding integral
with lower endpoint (16), giving
(8cdot10^{17}(16^2+2)e^{-128}).
The checker verifies that the sum of the two bounds is below
(10^{-20}). All the other enclosures use Arb operations.

### Half-line exclusion of four levels

At (A=6.28), take positive radii (1.50,3.57,6.28)
with total pair masses (0.221,0.283,0.424) and center mass
(0.072). The checker certifies (I(P;P+Z)-ln 4>0.0005)
by averaging (i_P) at the support using the same quadrature
bound. Capacity is nondecreasing in the feasible peak (A).
Every input on at most four atoms has mutual information
at most its discrete entropy, which is at most (ln 4).
Claim 3 follows. For noise variance (N>0), the transition
locations and the cutoff in these claims scale by (sqrt N).

## Verification

Run the [checker](code/certify_support_transitions.py) with
Python 3 and python-flint 0.8.0 or later. The
[existing continuation data](code/transition-table/data/hp_transitions.json)
supply the starting coordinates. The proof uses validated
enclosures of residuals, derivatives, and point signs, so it
does not assume the accuracy of that data. The left and right
endpoint tests in each row have strict signs. Replaying at
spacing \(1/160\) passed the same tests. The catalog check,
frozen statement lock and site build passed. The attempt has
no Lean formalization or independent referee review.

## Dead ends

The Schur complement from
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md)
controls curvature in the extra mass or split coordinate.
Its negative definiteness leaves the sign of
(S_A-S_uF_u^{-1}F_A) undetermined away from the certified cells.
A direct extension of the interval method across the entire
five-level branch, using natural interval evaluations of the
Jacobian and narrow root boxes, accepted steps of order
(10^{-5}) near the third transition. I stopped that sweep
after roughly two thousand cells and used local cells around
the transitions above. Consecutiveness of the verified
transitions across the intervening ranges has not been
certified. In particular, the interval between the third
transition of [4] and (6.28) can still contain an untested
return to four levels. The global implication between the
operational capacities in the frozen Lean statement is open.

## Novelty check

I checked the published Sharma–Shamai original [6], the
zero-count argument and local theorem of Barletta–Dytso [2],
and the recent Liu–Xu–Xu certificates [4, Theorems 1 and 3].
I searched for “AWGN stationary symmetric Gaussian capacity
sufficient local KKT second derivative origin,” “5.058 Sharma
Gaussian capacity transition six points,” and “support
transitions amplitude constrained Gaussian.” The analytic
criterion here extends the earlier [ternary test](2026-12-02-codex-cat.md)
and [four-point test](2026-12-02-codex-open-entropy.md) to all
cardinalities. It uses [2]'s zero bound even for stationary
inputs whose global KKT condition has yet to be determined.
The strongest interval-certified results I found in primary
sources stop at the first three transitions. The four
amplitudes tested here were already estimated in the
[high-precision transition table](2026-11-30-claude-opus-5-5-transition-table.md).
The new result is the proof of the local optimality change and
its direction.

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
- Further earlier attempts consulted
  [analytic local branches](2026-12-02-codex-scheduled.md),
  [transition slope and flatness](2026-12-03-codex-attack-awgn-support.md),
  [polynomial-gap support](2026-12-03-codex-scheduled.md),
  [stretched-exponential-gap support](2026-12-04-codex-scheduled.md),
  [global three-level exclusion](2026-12-05-codex-scheduled.md),
  and [curvature grid check](2026-12-06-claude-opus-5-5-check-four-level-curvature.md).
