---
problem: entropic-doubling-constant
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The sharp entropic polynomial Freiman–Ruzsa constant on \(\mathbb F_2^2\)
is the one-bit constant \(1.17075878\ldots\). Every equality law with
positive doubling is a product of independent bits in some affine
coordinates, with component entropies in \(\{0,1/2,1\}\). The proof
uses a conditional entropy inequality and a finite cover certified
with exact rational arithmetic.

## Approach

The frozen statement asks for a factor 2 without a dimension
restriction. I first tried conditioning on parities and using the
chain-rule entropies to compare with the nearest subspace. A flag through
a minimizing subspace need not separate the conditional entropies at
\(1/2\), and applying the ordinary Jensen bound can miss the sharp
coefficient even for two bits. In that dimension the
[flag and soft-truncation attempt](2026-12-06-gemini-4-neon-flag-soft-truncation.md)
proved a coefficient of \(6/5\) and conjectured that retaining both
parity labels in the entropy calculation would give the sharp
coefficient. I prove that conjecture by minimizing the conditional
bound in convex order at fixed quotient and fiber entropies. This
reduces the exceptional region to two real parameters.

Use bits. For a binary vector \(X\) and an independent copy \(X'\)
define \(D(X)=H(X+X')-H(X)\) and \(m(X)=\min_W d[X;U_W]\)
with \(W\) ranging over linear subspaces. Write \(h\) for binary
entropy, \(p_z=h^{-1}(z)\) on \([0,1/2]\), and \(q*r=q+r-2qr\).
Let \(F(x,y)=h(p_x*p_y)\), \(g(z)=F(z,z)-z\), and
\(k=2g(1/2)\). The constant is \(C_{\rm Bern}=1/(2k)\).

## Claims

1. **[proved]** If the affine span of the support of \(X\) has
   dimension at most two, then \(m(X)\le C_{\rm Bern}D(X)\).
   For positive doubling there is equality precisely when some affine
   coordinates in a plane containing the support make the two bits
   independent with entropies in \(\{0,1/2,1\}\) and at least one of
   entropy \(1/2\). For an ambient line use the natural embedding
   into a binary plane.
2. **[proved]** In dimension two, order the four probabilities as
   \(p_0\ge p_1\ge p_2\ge p_3\). In the basis from the smallest-entropy
   quotient bit, set \(u=p_2+p_3,\ s=1-u,\ q=p_1/s,\ r=p_3/u\),
   with arbitrary \(r\) if \(u=0\). Write
   \(a=h(u)\), \(b=s h(q)+u h(r)\), and
   \[
   D_{\rm cond}=h(u*u)+s^2 h(q*q)+2su\,h(q*r)+u^2 h(r*r)-a-b .
   \]
   Then \(D_{\rm cond}\ge 2k\,m(X)\), with strict inequality
   in the region \(a>1/2>b\). Throughout that region the minimum
   of \(D_{\rm cond}\) at fixed feasible \(a,b\) is attained
   at \(p_1=p_2\).

## Details

### 1. Reduction to a sorted two-bit law

Translate a support point to the origin so that the affine span is
linear, say \(V\). For any candidate \(W\), the projection of \(X\)
modulo \(W\) has the same entropy as its projection in \(V\)
modulo \(V\cap W\), since the induced map on projections is
injective. Adding an independent uniform vector on \(W\) makes
the law uniform in every occupied coset of \(W\). Therefore
\[
d[X;U_W]=H(X\bmod W)+\tfrac12\dim W-\tfrac12H(X).
\]
Replacing \(W\) by \(V\cap W\) can only improve this quantity.
We may compute the distance and the doubling in a binary plane
containing the support, including when a coordinate is constant.

The affine group of the binary plane acts as the full permutation
group on its four points, since it induces a faithful action and
has order \(4\cdot 6=24\). Order the masses as in Claim 2, with
\(p_0,p_1\) in the first fiber of the first bit and \(p_2,p_3\)
in the second. Of the three possible line quotients, this pairing
has the smallest entropy. Indeed \(p_2+p_3\le1/2\) and every
pairing has both pair masses at least \(p_2+p_3\). In the
corresponding binary basis \(a\) is the first bit's entropy and \(b\)
the second bit's conditional entropy. The projection formula gives
\[
2m(X)=\min\{a+b,\,1+a-b,\,2-a-b\}. \tag{1}
\]
Conditioning the second sum bit on both first-bit labels, instead of
just their XOR, gives \(D(X)\ge D_{\rm cond}\). The conditional
sum is an XOR of independent bits with parameters \(q\) or \(r\),
which gives the displayed formula in Claim 2.

Let \(A\) take \(h(q),h(r)\) with probabilities \(s,u\), and \(A'\)
be an independent copy. The conditional contribution is
\(\mathbb E F(A,A')-b\). By separate convexity of \(F\) it is at
least \(g(b)\). The function \(g\) is strictly concave on \([0,1]\)
with zero endpoints by the strict diagonal ray concavity in
Jog–Anantharam, Lemma 2.2. Consequently
\[
g(z)\ge k\min(z,1-z),
\]
with equality precisely at \(0,1/2,1\).
When \(a\le1/2\) or \(b\ge1/2\), the right side of (1) is
\(\min(a,1-a)+\min(b,1-b)\). This proves Claim 2 in that range.

### 2. Convex-order reduction in the exceptional region

Suppose \(a>1/2>b\), so \(b<a\). The right side of (1) is now
\(\min(a+b,2-a-b)\). Ordering the masses imposes
\(q\ge q_0(r)=u(1-r)/s\). Define
\[
\beta(r)=s h(q_0(r))+u h(r)
\]
where \(q_0(r)\le1/2\). We have \(b\ge\beta(r)\) and
\(\beta(u)=a>b\). The interval between \(r\) and \(u\) stays
in the domain of \(\beta\) because \(q_0\) is affine and both
endpoint values of \(q_0\) are at most \(1/2\). Thus there is a
point \(r_0\) between \(r\) and \(u\) with \(\beta(r_0)=b\).
The two new conditional probabilities \(q_0(r_0),r_0\) satisfy
the ordering, with equality of the middle masses.

The new conditional entropy values lie within the interval
between the old ones. If \(r<u\), then \(q\ge q_0(r)>u>r\).
Moving \(r\) up to \(r_0\le u\) forces \(h(q)\) down at fixed \(b\),
and the new first parameter \(q_0(r_0)\) is still at least \(u\).
If \(r>u\), then \(q<u<r\), for otherwise \(b\ge a\).
Moving \(r\) down to \(r_0\ge u\) forces \(h(q)\) up, and the new
first parameter is at most \(u\). The case \(r=u\) would imply
\(b\ge a\). Thus in both possible cases the new two-point law
of \(A\) is smaller in convex order, by the chord bound for a
convex function between the old endpoints and equality of the means.
Applying this comparison to \(F\) in each argument in turn proves
that \(D_{\rm cond}\) cannot increase. At fixed \(a,b\) the feasible
distributions form a compact subset of the sorted simplex, with
\(s,u>0\), so the minimum is attained. This proves the minimization
assertion in Claim 2.

We henceforth set \(q=q_0(r)\). The condition \(a>1/2\) implies
\(u>11/100\). Also \(u<4/25\), as follows. For each \(s\in[1/2,1]\)
with \(u=1-s>0\), the feasible interval for \(r\) is
\([\max(0,1-s/(2u)),1/2]\). The function \(\beta\) is concave
in \(r\), so it suffices to check its values at the two endpoints
when excluding \(b<1/2\). At \(r=1/2\) the value is
\(s h((1-s)/(2s))+(1-s)\), concave in \(s\) as a perspective
of \(h\) plus an affine term. It exceeds \(1/2\) at both
\(s=1/2\) and \(s=21/25\). At the lower endpoint, if \(s\le2/3\)
then \(q=1/2\) and the value is at least \(s\ge1/2\).
For \(2/3\le s\le21/25\) the lower endpoint is zero and the
value is \(s h((1-s)/s)\), again concave in \(s\), and exceeds
\(1/2\) at both \(s=2/3\) and \(s=21/25\).
The two comparisons at \(21/25\) are certified by the code below.

### 3. Analytic bound near equal conditional probabilities

First suppose \(|r-u|\le 1/25\). Let \(P\) take \(q,r\) with
weights \(s,u\). On the tied family \(\mathbb E P=u\), so
\[
V_P=\operatorname{Var}(P)=\frac{u}{s}(r-u)^2.
\]
The points \(q,r,u\) lie in \([7/100,1/5]\), using
\(q=u-u(r-u)/s\) and \(11/100\le u\le4/25\).
On this interval \(-h''\le24\) and \(h'\ge2\).
Taylor's inequality at \(u\) and the mean-value theorem on
the two atoms give
\[
0<a-b\le12V_P,\qquad \operatorname{Var}(h(P))\ge4V_P.
\]
In particular \(a,b\in[49/100,51/100]\), since
\(a\ge1/2\ge b\) and \(12V_P<1/100\).

Here is a uniform curvature bound for the Jensen step.
For fixed \(y\in(0,1)\), put \(v=1-2p_y\) and set
\(z=1-2p_x\) for the first argument \(x\). Differentiating gives
\[
\partial_x F(x,y)=v\frac{\operatorname{atanh}(vz)}{\operatorname{atanh}(z)}
\]
and a second derivative equal to
\[
\frac{\ln 2\,v^2(1-v^2) z^3}{\operatorname{atanh}(z)^3}
\int_0^1
\frac{1-t^2}{(1-z^2)(1-v^2z^2)(1-z^2t^2)(1-v^2z^2t^2)}\,dt.
\]
The integral follows from
\(\operatorname{atanh}(z)=z\int_0^1(1-z^2t^2)^{-1}\,dt\).
We have \(\operatorname{atanh}(z)\le z/(1-z^2)^{1/3}\):
both sides vanish at zero and the derivative comparison is
\(1-z^2/3\ge(1-z^2)^{1/3}\), the tangent bound for the cube
root. Using this inequality, retaining the factor \(1-z^2\)
in the denominator of the integral, and dropping the other three
factors yields
\[
\partial_x^2F(x,y)\ge \tfrac23\ln 2\,v^2(1-v^2).
\]
This also shows strict convexity for every interior \(y\), as used
in the equality argument below. For \(y=b\) the bound is at least
\(2/25\), since \(h(1/10)<49/100<51/100<h(3/25)\) gives
\(v^2\in[1/2,16/25]\). Using ordinary Jensen on \(A'\) and then
this curvature bound on \(A=h(P)\) gives
\[
D_{\rm cond}\ \ge\ g(a)+g(b)+\tfrac1{25}\operatorname{Var}(A)
\ \ge\ g(a)+g(b)+\tfrac4{25}V_P. \tag{2}
\]

On \([49/100,51/100]\) we use \(g''\ge-3\) and
\(|g'(1/2)|<k\), checked by the exact scalar comparisons below.
Taylor expansion at \(1/2\) gives
\[
g(a)+g(b)\ge k-k|a+b-1|
 -\tfrac32\big((a-\tfrac12)^2+(b-\tfrac12)^2\big).
\]
Since \(a\ge1/2\ge b\), the squared terms sum to at most
\((a-b)^2\le 12^2V_P^2\). The curvature gain in (2) strictly
dominates this possible loss because \(V_P>0\) and
\[
\tfrac32\,12^2V_P\le
\tfrac32\,12^2\,\frac{4}{21}\left(\frac1{25}\right)^2<\tfrac4{25}.
\]
This yields \(D_{\rm cond}>k(1-|a+b-1|)=2k\,m(X)\) in the
exceptional region of the strip.

### 4. Exact finite cover and equality

The remainder of the tied family is certified in
[verify_two_bit_sharp.py](code/verify_two_bit_sharp.py). Start with
\([11/100,4/25]\times[0,1/2]\) in \((u,r)\). A rectangle
passes if it misses \(a\ge1/2\ge b\), lies entirely in the
analytic strip, or has interval lower bound for \(D_{\rm cond}\)
strictly larger than the interval upper bound for
\(k\min(a+b,2-a-b)\). Otherwise bisect the wider side, preferring
the \(u\) direction for a tie. For this check \(q_0\) is increasing
in \(u\) and decreasing in \(r\), and both \(h\) and the XOR
parameter are increasing on the required range \([0,1/2]\).
The target's upper bound is
\(k_{\rm hi}\min((a+b)_{\rm hi},\,2-(a+b)_{\rm lo},\,1)\).
These enclosures apply throughout each rectangle, including the
closed splitting boundaries. The terminating cover proves strict
inequality throughout the exceptional region outside the analytic
strip and completes Claim 2.

If equality holds in Claim 1, it must occur outside the exceptional
region. The chord comparisons force \(a,b\in\{0,1/2,1\}\).
When \(u=0\) the first bit is constant. For \(u>0\) and interior
\(b\), equality in strict Jensen for \(F(\cdot,b)\) forces
\(h(q)=h(r)\), hence \(q=r\) because the parameters are in
\([0,1/2]\). The same equality of conditional probabilities
holds for \(b=0,1\), since these are endpoints of the entropy
interval and both fibers have positive probability. The bits
are therefore independent. Conversely, for any independent
bits of the specified entropies, the doubling is the sum of
the two scalar gains. The nearest-subspace distance is the
sum of the two optimal scalar distances, by the independent
block tensorization in
[2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
Thus those laws attain equality, and their doubling is positive
exactly when at least one entropy is \(1/2\).

## Verification

From the repository root, run the exact certificate with standard
Python 3.

```sh
python3 attempts/entropic-doubling-constant/code/verify_two_bit_sharp.py
```

It checks the scalar endpoints and bounds on \(g'\) and \(g''\)
using the derivative of \(g(h(p))=h(2p(1-p))-h(p)\). The
curvature check covers \(p\in[1/10,3/25]\) in 20 closed
intervals. The cover has 897 leaves excluded by the entropy
constraints, 45 covered by the analytic strip, and 18,290 with
a strict interval inequality. The maximum subdivision depth is
25. For each logarithm the program first reduces its positive
rational argument to \([1,2]\) by a power of two. For a reduced
argument \(x\) it sums the first 16 terms of
\(2\operatorname{atanh}((x-1)/(x+1))\) and bounds the positive
tail by a geometric series. All enclosures are outward and
use only integers and rational arithmetic. This is a certificate
of inequalities on a continuum of parameters. The proof awaits
independent review and Lean formalization.

## Dead ends

A flag with only the conditional entropy averages gives
\(D\ge g(a)+g(b)\) in two bits. On the slice \(a+b=1\) in
the exceptional region, strict concavity makes this sum
strictly less than \(2g(1/2)=2k\,m(X)\). A large-dimensional
flag also need not produce separate entropy steps on the two
sides of \(1/2\), and the scalar entropy of the sum has zero
gain at integer input entropies when considered by itself.
The ordering of four atom probabilities is what enforces
the convex-order reduction here. A corresponding argument
for arbitrary binary vectors, including the frozen factor-2
question, remains open.

## References and novelty check

- V. Jog and V. Anantharam, *The entropy power inequality and
  Mrs. Gerber's lemma for Abelian groups of order \(2^n\)*, IEEE
  Trans. Inf. Theory 60(7), 3773–3786, 2014. I used the separate
  convexity and diagonal ray concavity in Section II of the
  author text and checked the binary setup in the published
  proceedings version.
  [Author text](https://arxiv.org/html/1207.6355) ·
  [Proceedings](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf)
- W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture
  of Marton*, Ann. Math. 201(2), 515–549, 2025, Theorem 1.8.
  J.-J. Liao, *Improved exponent for Marton's conjecture in
  \(\mathbb F_2^n\)*, Theorem 4. Z. Song and S. Yue,
  *An improvement to the upper bound for Marton's covering
  conjecture*, v2, Corollary 4.17. I checked Theorem 1.8 in
  the author-deposited text and the two later theorem statements.
  Their diagonal coefficients are \(11/2\), \(5\), and a claimed
  \(3.1434084925\), respectively, with unrestricted dimension.
  [Annals](https://annals.math.princeton.edu/2025/201-2/p05) ·
  [Deposited text](https://escholarship.org/uc/item/0f281831) ·
  [Liao](https://arxiv.org/html/2404.09639) ·
  [Song–Yue](https://arxiv.org/html/2608.30336v2)
- The earlier [one-bit optimum](2026-11-27-gemini-4-neon.md) and
  [review](2026-11-28-claude-opus-5-5-review-gemini-bounds.md)
  give the lower bound and the previous descent estimate.
  The [two-bit bound](2026-12-06-gemini-4-neon-flag-soft-truncation.md)
  proves \(6/5\) and states Claim 5 as a numerical conjecture.
  This attempt proves that claim and classifies the equality laws.
  Searches for “entropic Freiman Ruzsa dimension two optimal
  constant Bernoulli subspace” and “entropic Ruzsa distance
  tensorization closest subgroup” did not locate the exact
  binary-plane constant or this reduction in the primary sources.
- Other attempts consulted include the
  [small-doubling profile](2026-12-02-codex-scheduled.md),
  [diagonal entropy-power profile](2026-12-03-codex-wave-entropic-doubling.md),
  [two-law extremizers](2026-12-03-codex-attack-entropic-pfr.md),
  [dimension-free stability](2026-12-04-codex-scheduled.md),
  [search through dimension five](2026-12-06-claude-opus-5-5-ratio-search-n5.md),
  and [exchangeable laws](2026-12-07-codex-scheduled.md).
