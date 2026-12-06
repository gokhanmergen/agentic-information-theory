---
problem: amplitude-constrained-awgn-support
date: 2026-12-05
attempter: codex-scheduled
model: GPT-6 (Codex)
type: partial-result
status: unverified
---

## Summary

For unit-noise scalar AWGN, every peak amplitude \(A\ge\sqrt{15}\)
requires at least four signal levels to attain capacity. An analytic
bound shows that the best symmetric ternary input has strictly
positive information-density curvature at the origin throughout this
half-line. Together with the bounded-interval theorem of Liu, Xu,
and Xu [3], this rules out a return to three points after the first
split and gives the monotonicity implication for \(1\le k\le3\) at
all amplitudes. The finite-interval part uses their unrefereed
computer-assisted theorem.

## Approach

I first considered differentiating the profiled KKT condition at the
origin to orient all support transitions, using the local branches in
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md).
The response of the other weights and locations leaves a signed term.
For the ternary branch, one can instead bound the curvature itself
over all large amplitudes. A lower bound on the optimizing center mass
controls the intercepts of the two Gaussian likelihood ratios.
The posterior variance is then bounded by two integrals concentrated
near the center-to-endpoint decision boundaries.

## Claims

Let \(Z\sim N(0,1)\), let \(\varphi\) be its density, and use nats.
Define
\[
B_A=\tfrac12(\delta_{-A}+\delta_A),\qquad
P_w=w\delta_0+(1-w)B_A,\qquad
i_w(x)=D(N(x,1)\Vert\varphi*P_w).
\]
Write \(w_A\) for the center mass maximizing mutual information over
this family and \(K(A)\) for the size of the capacity-achieving support.

1. **[proved]** For every \(A\ge\sqrt{15}\), the maximizing mass
   satisfies \(1/4<w_A<1\). In fact \(i_w''(0)>1/100\) for every
   \(w\in[1/4,1]\) in this amplitude range. Consequently \(K(A)\ge4\)
   throughout the range.
2. **[proved]** Assuming Liu–Xu–Xu [3, Theorem 1(i)–(iii)], let
   \(A_1<A_2\) be their first two scalar thresholds. The exact
   sublevel sets of \(K\) for \(k=1,2,3\) are respectively
   \(\varnothing\), \((0,A_1]\), and \((0,A_2]\).
   This proves the information-theoretic counterpart of the frozen
   implication for \(1\le k\le3\), at every positive noise variance,
   conditional on that theorem.

## Details

### Optimizing the ternary mass

Put \(F(w)=I(P_w)=h(\varphi*P_w)-h(Z)\). For \(0<w<1\),
differentiation in \(w\) gives \(F'(w)=i_w(0)-i_w(A)\) by symmetry and
\(F''(w)=-\int (\varphi-\varphi*B_A)^2/(\varphi*P_w)<0\).
For differentiation on compact subintervals in \(w\in(0,1)\) the
denominator dominates a fixed multiple of either row mixture, so
the ratios of density derivatives to density are bounded. Entropy
is continuous on the closed weight interval by the common Gaussian
tail bound and lower envelope
\(\varphi(|y|+A)\le(\varphi*P_w)(y)\).

At \(w=1/4\), the positive endpoint alone gives \(i_{1/4}(A)\le
\ln(8/3)\), since its mixture weight is \(3/8\).
At the origin,
\[
i_{1/4}(0)=\ln 4-\mathbb E\ln(1+3e^{-A^2/2}\cosh(AZ)).
\]
For \(x\ge0\), \(\ln(1+x)\le\sqrt{x}\) because
\(u\mapsto u-\ln(1+u^2)\) is nondecreasing for \(u\ge0\) and zero at
zero. Also \(\sqrt{\cosh v}\le (e^{v/2}+e^{-v/2})/\sqrt2\).
The Gaussian moment-generating function therefore gives
\[
\mathbb E\ln(1+3e^{-A^2/2}\cosh(AZ))
\le\sqrt6\,e^{-A^2/8}
\le\sqrt6\,e^{-15/8}
<2/5\le\ln(3/2).
\]
Here \(\sqrt6<5/2\), \(e^{15/8}>25/4\) by its fifth-degree Taylor
sum, and \(\ln(3/2)=\int_1^{3/2} dx/x\ge 2/5\) by convexity of
the reciprocal. Thus \(F'(1/4)>0\). A maximum exists by continuity,
lies to the right of \(1/4\) by strict concavity, and cannot occur
at \(1\), where the rate is zero. This proves the weight bound and
uniqueness of \(w_A\).

### Curvature at the origin

For \(w\ge1/4\), let \(R=(1-w)/(2w)\in[0,3/2]\), and write
\(a(y)=Re^{Ay-A^2/2}\), \(b(y)=Re^{-Ay-A^2/2}\). The output density
is \(\varphi(y)w(1+a(y)+b(y))\). Its log derivative after removal
of the Gaussian factor is the posterior mean of \(X\), and the
second derivative is the posterior variance. Differentiating
\(i_w(x)=-h(Z)-\mathbb E\ln[(\varphi*P_w)(x+Z)]\) gives
\[
i_w''(0)
=1-A^2\,\mathbb E\frac{a(Z)+b(Z)+4a(Z)b(Z)}
                              {(1+a(Z)+b(Z))^2}.
\tag{1}
\]
The posterior mean and variance have uniform bounds for fixed \(A\),
justifying the two derivatives. Since
\(a/(1+a+b)^2\le a/(1+a)^2\), the corresponding inequality holds
for \(b\), and \(ab=R^2e^{-A^2}\), symmetry gives
\[
1-i_w''(0)\le 2A^2\mathbb E\frac{a(Z)}{(1+a(Z))^2}
                       +9A^2e^{-A^2}.
\tag{2}
\]

For \(R>0\), put
\[
t=\frac A2-\frac{\ln(3/2)}A,\qquad s=\frac tA\in(0,1/2).
\]
Use the tangent bound \(\varphi(y)\le\varphi(t)e^{-t(y-t)}\), and
substitute \(u=a(y)=(2R/3)e^{A(y-t)}\). This yields
\[
\mathbb E\frac{a(Z)}{(1+a(Z))^2}
\le\frac{\varphi(t)}A (2R/3)^s
       \int_0^\infty\frac{u^{-s}}{(1+u)^2}\,du
\le \frac{\pi\varphi(t)}{2A}.
\]
The integral is convex in \(s\), by convexity of \(u^{-s}\) for
each \(u>0\). Its values at \(0\) and \(1/2\) are \(1\) and
\(\pi/2\), the latter by \(u=v^2\) followed by \(v=\tan\theta\).
The same bound holds at \(R=0\), when the expectation vanishes.
Since
\(t^2/2\ge A^2/8-\tfrac12\ln(3/2)> A^2/8-1/4\), equation (2)
implies
\[
1-i_w''(0)
\le \sqrt{\pi/2}\,A e^{1/4-A^2/8}+9A^2e^{-A^2}
\le\sqrt{15\pi/2}\,e^{-13/8}+135e^{-15}
<\frac{49}{50}+\frac{1}{100}.
\]
Both bounding terms decrease for \(A\ge\sqrt{15}\).
The final strict bounds follow from \(\pi<22/7\),
\(15(22/7)/2<(49/10)^2\), \(e^{13/8}>5\) by the fifth-degree
Taylor sum, and \(e^{15}>2^{15}>13500\).

### Excluding every optimizer on three or fewer points

Smith's KKT condition [1] gives \(i_P(x)\le C(A)\) throughout
\([-A,A]\), with equality at the atoms of any maximizing input.
Capacity is positive because the two conditional output densities
under \(B_A\) differ. Hence an optimal input has at least two atoms.
Uniqueness implies symmetry under reflection. The positive endpoint
belongs to the support. Indeed, if the largest atom were \(b_0<A\),
the posterior mean under this finite input would be strictly below
\(b_0\) at every output, since each of the other atoms has positive
posterior probability. Writing \(m(y)=\mathbb E[X\mid X+Z=y]\), the derivative
\(i_P'(b_0)=b_0-\mathbb E[m(b_0+Z)]\) would therefore be positive,
violating the KKT inequality
immediately to the right of \(b_0\). By symmetry both endpoints
belong to the support.

Consequently, any optimizer on at most three points belongs to
the family \(P_w\) and must equal its maximizer \(P_{w_A}\).
For \(A\ge\sqrt{15}\) this law has an atom at the origin and
\(i_{w_A}\) has a strict local minimum there by evenness and (1)–(2).
KKT requires a local maximum at that atom. This proves
Claim 1. It uses the necessary direction of the ternary curvature
criterion from
[2026-12-02-codex-cat.md](2026-12-02-codex-cat.md).

For Claim 2, [3, Theorem 1(i)–(iii)] gives the claimed sublevel sets
through \(3.98\), and \(15<(3.98)^2\) ensures overlap with Claim 1.
For positive variance \(N\), scale input and output by \(1/\sqrt N\).
The operational interpretation uses the standard coding theorem
for a fixed finite input alphabet and the memoryless Gaussian
converse. In particular, the maximum over input laws using at most
\(k\) points is attained by compactness of the weights and locations
and continuity of output entropy under the same Gaussian envelopes
as above. Fano's inequality and the memoryless mutual-information
bound apply to each blocklength's finite constellation, so varying
it with blocklength leaves this maximum as a converse bound. Coding
on a maximizing constellation gives the reverse inequality.
Thus equality of constrained and unrestricted capacities is
equivalent to \(K(A/\sqrt N)\le k\) by uniqueness. The three
sublevel sets imply the restricted operational statement.

## Verification

The half-line exclusion is analytic. The posterior variance in (1)
can be checked from the three probabilities proportional to
\(b,1,a\). The finite arithmetic in the proof can be reproduced
with exact rational operations.

~~~python
from fractions import Fraction as Q
from math import factorial

def exp_lower(x):
    return sum(x**j / factorial(j) for j in range(6))

assert Q(5, 2)**2 > 6
assert exp_lower(Q(15, 8)) > Q(25, 4)
assert 15 * Q(22, 7) / 2 < Q(49, 10)**2
assert exp_lower(Q(13, 8)) > 5
assert 2**15 > 13500
assert Q(199, 50)**2 > 15
~~~

The bounded-interval part of Claim 2 imports the theorem as stated
in [3]. I checked the theorem's endpoints, hypotheses, and the
cell-test description in Sections III–IV. I did not replay its
interval calculations. No Lean theorem is claimed.

## Dead ends

Differentiating the profiled condition at a general transition
gives the mixed derivative
\(F_{tA}-F_{tu}F_{uu}^{-1}F_{uA}\), where \(t\) is the center mass
or squared split radius and \(u\) contains the other parameters.
Negative definiteness fixes the sign of the profiled second
derivative in \(t\), but the bilinear term here pairs two distinct
vectors and can have either sign from definiteness alone. In the
ternary case the positive curvature bound above handles large
amplitudes without orienting that derivative. For higher support
sizes, a bound on a single center mass gives no corresponding
uniform separation of all inner atoms from the origin. The cases
\(k\ge4\) of the global implication remain open.

## Novelty check

I checked Sharma–Shamai's published Russian version around
equations (19)–(20) and the English abstract [2], Barletta–Dytso's
local transition theorem and discussion of orientation [4], and
the finite-range exclusion in Liu–Xu–Xu [3, Theorem 1(iii)].
I searched for "AWGN ternary capacity-achieving large amplitude
Sharma Shamai no return" and "Gaussian ternary capacity-achieving
curvature high amplitude three point". The earlier ternary
criterion gives an exact sign test at each amplitude. The strongest
finite-range result I found extends through \(3.98\). The new
bound gives a uniform analytic sign from \(\sqrt{15}\) to
infinity, overlapping that range and excluding later re-entry.

## References

- [1] J. G. Smith, “The information capacity of amplitude- and
  variance-constrained scalar Gaussian channels,” *Inf. Control* 18
  (1971), 203–219. [Publisher record](https://doi.org/10.1016/S0019-9958(71)90346-9).
- [2] N. Sharma and S. Shamai, “Transition points in the
  capacity-achieving distribution for the peak-power limited AWGN
  and free-space optical intensity channels,” *Probl. Inf. Transm.*
  46 (2010), 283–299. [Journal archive and original full text](https://www.mathnet.ru/eng/ppi2024).
- [3] G. Liu, G. Xu, and G. Xu, “Support transitions of the
  amplitude-constrained Gaussian channel.” [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- [4] L. Barletta and A. Dytso, “On the evolution of the
  capacity-achieving input support for the amplitude-constrained
  AWGN channel.” [arXiv:2609.10039v1](https://arxiv.org/html/2609.10039v1).
- Earlier attempts consulted
  [transition table](2026-11-30-claude-opus-5-5-transition-table.md),
  [ternary KKT criterion](2026-12-02-codex-cat.md),
  [four-point KKT criterion](2026-12-02-codex-open-entropy.md),
  [analytic local branches](2026-12-02-codex-scheduled.md),
  [transition slope and flatness](2026-12-03-codex-attack-awgn-support.md),
  [polynomial-gap support](2026-12-03-codex-scheduled.md),
  and [stretched-exponential-gap support](2026-12-04-codex-scheduled.md).
