---
problem: entropic-doubling-constant
date: 2026-12-03
attempter: codex-wave-entropic-doubling
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The entropic doubling at prescribed distance to the nearest uniform subspace
has an exact dimension-free profile through distance \(1/4\) bit. All
minimizers are biased mixtures of two parallel uniform cosets. The argument
also classifies the diagonal equality cases of the Jog–Anantharam sum-entropy
inequality on binary vector spaces, and proves the conjectured factor 2
whenever the nearest-subspace distance is at most \(11/32\) bit.

## Approach

For the unrestricted statement I compared the entropy of the sum in the
quotient by a candidate subspace and within the cosets of that subspace.
The earlier [small-doubling attempt](2026-12-02-codex-scheduled.md) uses
total variation to control the conditional entropy deficit. The exact
discrete entropy power inequality instead controls both parts using one
binary profile. The conditional step uses separate convexity of the sharp
sum-entropy function and the independence of the two copies. This yields a
bound at any subspace, but it becomes weak when the two entropy terms cross
integer bands. The strict concavity within a band provides the sharp
profile and the equality cases below.

## Claims

All entropies are in bits. For \(X\) on \(G=\mathbb F_2^n\) and an
independent copy \(X'\), put
\[
D=H(X+X')-H(X),\qquad m=\min_{V\le G}d[X;U_V],\qquad t=2m.
\]
Write \(h\) for binary entropy, \(p_z=h^{-1}(z)\in[0,1/2]\),
\(g(z)=h(2p_z(1-p_z))-z\) for \(z\in[0,1]\), and
\(J(t)=\min\{g(t),g(1-t)\}\) for \(0\le t\le1\).

1. **[proved]** For any \(V\le G\), let \(s=H(X\bmod V)\) and
   \(\delta=\dim V-H(X\mid X\bmod V)\). With \(\{x\}=x-\lfloor x\rfloor\),
   \[
   D\ge g(\{s\})+g(\{\dim V-\delta\}).
   \]
   The bound is attainable at every fixed admissible \((s,\delta)\) for a
   fixed \(V\). In particular \(D\ge J(t)\) when \(t\le1\). If there is a
   minimizing \(V\) with \(s,\delta\le1/2\), then
   \(m\le C_{\rm Bern}D\), where \(C_{\rm Bern}=1/(4g(1/2))\)
   is the sharp one-dimensional constant from the earlier attempt.
   In particular this sharp bound holds whenever \(t\le1/2\).
2. **[proved]** For every \(n\ge1\) and \(t\in[0,1/2]\), the minimum
   doubling at prescribed \(2m=t\) is exactly \(J(t)\). When \(t>0\),
   all equality laws are
   \[
   X\stackrel{\rm d}=a+U_K+Bv,\qquad v\notin K,
   \]
   where \(B\) is independent of \(U_K\) and its entropy \(z\) satisfies
   \(z\in\{t,1-t\}\), \(g(z)=J(t)\). When \(t=0\), the laws are uniform
   on affine subspaces.
3. **[proved]** The diagonal Jog–Anantharam bound
   \(H(X+X')\ge k+h(2p_z(1-p_z))\) for \(H(X)=k+z\),
   \(0<z<1\), attains equality exactly on the displayed
   two-coset laws with \(\dim K=k\) and \(H(B)=z\).
   At integer entropy, equality in \(H(X+X')\ge H(X)\) is exactly
   the affine-uniform case.
4. **[proved]** The factor \(m\le2D\) holds for every \(t\le11/16\).
   For every \(n\ge1\) and \(0<d\le7/88\), the largest value of \(m\)
   at prescribed \(D=d\) is \(u/2\), where \(u\) is the unique solution
   of \(J(u)=d\) on \([0,1/2]\). Its maximizers have the equality laws
   in Claim 2 with \(t=u\). In particular \(m\le2D\) also holds
   whenever \(D\le7/88\).

## Details

### 1. Fixed-subspace bound and binary concavity

For a finite binary vector space \(A\), let \(F_A(x,y)\) be the minimum
entropy of the sum of two independent \(A\)-valued laws of entropies
\(x,y\). I use two facts of Jog–Anantharam, their Theorem 5.1 and
Corollary 4.1 in the long author version, corresponding to Theorem IV.1
and its following corollary in the published ISIT text. The sharp
function depends only on \(|A|=2^{\dim A}\) and is separately convex
in its entropy arguments. On the diagonal it satisfies
\[
F_A(x,x)=x+g(\{x\}),\qquad 0\le x\le\dim A.
\]
When \(x\) is an integer the formula gives \(F_A(x,x)=x\), including
both endpoints, as is seen by a uniform law on an \(x\)-dimensional
subspace. For the trivial group the function is zero on its singleton
domain. These results concern arbitrary finite probability laws, including
zeros, on the stated groups. No assumption about their affine span or
the equality cases of the sum-entropy inequality is used.

Choose a linear complement to \(V\) and write \(X=(Q,Z)\) with
\(Q=X\bmod V\). Then \(X+U_V\) has entropy \(s+\dim V\), so
\(2d[X;U_V]=s+\delta\). Write \(b_a=H(Z\mid Q=a)\), defined at the
positive-probability atoms. Independence of the two copies gives independent
conditional laws \(Z\mid Q=a\) and \(Z'\mid Q'=b\) under \((Q,Q')=(a,b)\).
Conditioning on \(Q,Q'\) rather than their sum yields
\[
\begin{aligned}
H(X+X')
&=H(Q+Q')+H(Z+Z'\mid Q+Q')\\
&\ge F_{G/V}(s,s)+\mathbb E_{Q,Q'}F_V(b_Q,b_{Q'})\\
&\ge F_{G/V}(s,s)+F_V(\mathbb E b_Q,\mathbb E b_Q).
\end{aligned}
\]
The last step uses separate Jensen twice under the product law of \(Q,Q'\).
This is the fixed-fiber inequality in Jog–Anantharam's Lemma 5.1
before minimization. Subtracting \(H(X)=s+\dim V-\delta\) gives
the claimed bound. Equality at fixed \((s,\delta)\) is realized by
taking \(Q,Z\) independent and using entropy-power extremizers at
entropies \(s,\dim V-\delta\) on the respective factors. Such a law
can be made from independent uniform bits, one biased bit if the
entropy has a fractional part, and enough zero bits to fill the space.

The function \(g\) is strictly concave on \([0,1]\), as also follows from
Jog–Anantharam's Lemma 2.2. Here is a separate scalar check of the strictness
used below. Set \(f(r)=1-h((1-r)/2)\) for \(r\in[0,1]\). Define
\(K\) by \(K(f(r))=f(r^2)\). Then \(g(z)=1-z-K(1-z)\), and
\[
K'(f(r))=2r\frac{\operatorname{atanh}(r^2)}{\operatorname{atanh}(r)}
\qquad(0<r<1).
\]
The ratio is strictly increasing. The identity
\[
\operatorname{atanh}(r)-\operatorname{atanh}(r^2)
=\operatorname{atanh}\!\left(\frac{r}{1+r+r^2}\right)
\]
shows that its complement is strictly decreasing. For fixed
\(0<a<1\), \(\operatorname{atanh}(ar)/\operatorname{atanh}(r)\)
decreases in \(r\): it is the weighted average of the decreasing
sequence \(a^{2j+1}\) under weights proportional to \(r^{2j+1}/(2j+1)\).
Increasing \(r\) tilts these weights strictly toward larger indices.
This can also be seen by differentiating the average, which gives
the covariance of \(a^{2j+1}\) and \(2j+1\), divided by \(r\).
Since \(a=1/(1+r+r^2)\) also decreases with \(r\), the complement
ratio decreases strictly at this choice. It follows that \(K\) is
strictly convex and \(g\) strictly concave, with endpoints \(g(0)=g(1)=0\).

For a minimizing \(V\) we have \(s+\delta=t\). At \(t\le1\),
both terms are in \([0,1]\), and the bound is
\(D\ge g(s)+g(1-\delta)\), because \(g(0)=g(1)\) handles integer
endpoints. The right-hand side is a strictly concave function of
\(s\in[0,t]\) when \(t>0\), so its minimum is \(J(t)\), attained
only at an endpoint. If \(s,\delta\le1/2\), the chords from \(0\)
to \(1/2\) and from \(1/2\) to \(1\) instead give
\(g(s)\ge2g(1/2)s\) and \(g(1-\delta)\ge2g(1/2)\delta\).
These imply \(m\le D/(4g(1/2))\).

### 2. Equality in the diagonal entropy-power bound

First suppose \(H(X)=k+z\) with \(0<z<1\) and \(D=g(z)\).
For each nonzero linear functional \(\ell:G\to\mathbb F_2\) put
\(c=H(\ell(X))\in[0,1]\). Apply the fixed-subspace bound to
\(V=\ker\ell\), using conditional entropy \(k+z-c\).
If \(0<c<z\), it gives \(D\ge g(c)+g(z-c)>g(z)\):
the sum is strictly concave on \(c\in[0,z]\) with both endpoint
values \(g(z)\). If \(z<c<1\) (which entails \(k\ge1\)), it gives
\(D\ge g(c)+g(1+z-c)>g(z)\), by the same argument on \(c\in[z,1]\).
Thus every such parity has entropy \(0,z\), or \(1\).

Some parity must have entropy \(z\). Otherwise translate \(X\) by a point
of its support. The deterministic parities then all vanish on the support
and form a linear subspace of the dual, denoted \(L\). In the \(\{\pm1\}\)
character convention, all Fourier coefficients on \(L\) are 1 and all
coefficients off \(L\) are zero because the other parities are fair.
These are exactly the coefficients of \(U_{L^\perp}\), so inversion would
give an integer entropy, contrary to \(z\in(0,1)\).

Choose a parity of entropy \(z\) and write \(X=(B,Z)\) in the associated
splitting. Both values of \(B\) have positive probability and
\(H(Z\mid B)=k\). From the claimed equality and \(H(B+B')=z+g(z)\),
\[
H(Z+Z'\mid B+B')=k.
\]
If \(Z_i\) denotes the conditional law at \(B=i\), then for every pair
\(i,j\), the law of the sum in that fiber is the sum of independent
\(Z_i,Z_j'\). Its entropy is at least
\(\max\{H(Z_i),H(Z_j')\}\). The average of the maxima is at
least the average of the two entropies, namely \(k\). On the other
hand, the average sum entropy is at most \(H(Z+Z'\mid B+B')=k\),
by conditioning. Equality throughout forces
\(H(Z_0)=H(Z_1)=k\) (otherwise the two positive cross terms would make
the expected maximum larger), and \(H(Z_i+Z_j')=k\) for all pairs
(since each is at least \(k\)).

For any finite law \(P\), \(H(Y+Y')=H(Y)\) for independent
identically distributed \(Y,Y'\) implies that the translates of \(P\)
by points in its support coincide, by strict concavity of Shannon entropy.
So \(P\) is invariant under the span of its support differences and is
supported on one coset of that span. It is therefore uniform there.
Applying this to \(Z_0,Z_1\) gives two uniform cosets of
\(k\)-dimensional subspaces. A sum of independent uniform cosets is
uniform on a coset of the sum subspace. Their cross sum has entropy
\(k\), so the two subspaces coincide. This proves the necessity in Claim 3.
Conversely, independent copies of a two-coset law add to the same common
uniform law with the Bernoulli bit replaced by the XOR of two copies,
which attains the diagonal bound. The same strict-concavity characterization
of \(H(Y+Y')=H(Y)\) handles integer entropy.

### 3. Exact profile and all minimizers

For \(0<t\le1/2\), choose a Bernoulli law of entropy \(z=t\) or
\(z=1-t\) so that \(g(z)=J(t)\), and put it on a line in \(G\).
Its doubling is \(g(z)\). In the expression
\[
d[X;U_W]=\tfrac12\dim W+H(X\bmod W)-\tfrac12 H(X),
\]
if \(W\) contains the line the quotient entropy vanishes, so the
best distance for such \(W\) is \((1-z)/2\). Otherwise the quotient
retains the entropy \(z\), and the best distance is \(z/2\) at
\(W=0\). Thus \(2m=\min(z,1-z)=t\), and the bound is sharp in
every dimension \(n\ge1\).

For any other equality law with a minimizing \(V\), strict concavity
from Section 1 forces \(s=t,\delta=0\) or \(s=0,\delta=t\).
In the first case each conditional law on a coset of \(V\) is uniform,
and the quotient attains the diagonal entropy-power bound at entropy
\(t\). Claim 3 gives a two-atom quotient. In the second case \(X\)
lives in a coset of \(V\) and its conditional law there attains the
diagonal bound at entropy \(\dim V-1+(1-t)\). Claim 3 again gives
two parallel uniform cosets, now with Bernoulli entropy \(1-t\).
The corresponding endpoint must achieve \(J(t)\).
If \(t=0\), the identity \(t=s+\delta\) forces a constant quotient and
a uniform conditional law. Conversely, adding an independent uniform
factor \(U_K\) leaves the nearest-subspace distance of a one-bit law
unchanged. Indeed with \(X=a+U_K+Bv\),
\(Y=Bv\bmod K\) and \(J_W=(W+K)/K\),
\[
d[X;U_W]=d[Y;U_{J_W}]+\tfrac12(\dim K-\dim(W\cap K)).
\]
This follows by summing the independent uniforms on \(K,W\), and a lift
of any minimizing quotient subspace containing \(K\) makes the second
term zero. Its doubling is also unchanged by the uniform factor.
This proves the converse equality assertion for every law in Claim 2.

### 4. Explicit ranges

The minimum of the two concave functions \(g(t),g(1-t)\) is concave,
with \(J(0)=0\); its ratio \(J(t)/t\) is therefore nonincreasing for
positive \(t\). To prove \(J(11/16)>11/64\), use
\(h(1/18)<5/16\), \(h(17/162)>31/64\),
\(h(9/50)<11/16\), and \(h(369/1250)>55/64\).
The second and fourth arguments are the XOR probabilities for the
first and third arguments. Monotonicity of \(h(p)\) and of \(2p(1-p)\)
on \(0\le p\le1/2\) gives \(g(5/16)>11/64\) and
\(g(11/16)>11/64\). Thus \(D\ge J(t)\ge t/4\) throughout
\(0\le t\le11/16\).

The published Gowers–Green–Manners–Tao theorem, applied with the same
input in both arguments, gives \(t\le11D\). Hence \(D\le7/88\) implies
\(t\le7/8\). The scalar checks below also give \(J(7/8)>7/88\)
and \(J(1/2)>1/8\): use the XOR probability pairs
\((1/60,59/1800)\), \((2/7,20/49)\), and \((1/10,9/50)\).
Concavity gives \(J(t)>7/88\) throughout \([1/2,7/8]\),
so \(D\ge J(t)\) forces \(t<1/2\). For any
\(0<d\le7/88\), continuity and \(J(0)=0<d<J(1/2)\) give a
solution \(u\in(0,1/2)\) of \(J(u)=d\). If \(v>u\) and \(v\le1/2\),
the chord from \(u\) to \(1/2\) gives \(J(v)>d\); this proves
uniqueness and shows that \(D=d\) implies \(t\le u\).
Claim 2 constructs a law with \(t=u\) and \(D=d\) and identifies
all such laws.

## Verification

The equalities and strictness arguments above use Shannon identities and
the cited discrete entropy-power theorem. I checked the orientations of
both conditional inequalities, the integer endpoints of the entropy
bands, and the nontrivial existence of a parity with entropy \(z\).
The exact rational entropy comparisons are reproducible with Python 3.
For \(0<a<b\), \(b h(a/b)=\log_2[b^b/(a^a(b-a)^{b-a})]\),
so these tests use integer powers alone.

~~~python
def cmp_entropy(a, b, c, d):
    """Compare binary entropy h(a/b) with c/d."""
    left = b ** (b * d)
    right = 2 ** (b * c) * (a**a * (b-a)**(b-a)) ** d
    return (left > right) - (left < right)

assert cmp_entropy(1, 18, 5, 16) < 0
assert cmp_entropy(17, 162, 31, 64) > 0
assert cmp_entropy(9, 50, 11, 16) < 0
assert cmp_entropy(369, 1250, 55, 64) > 0
assert cmp_entropy(1, 60, 1, 8) < 0
assert cmp_entropy(59, 1800, 9, 44) > 0
assert cmp_entropy(2, 7, 7, 8) < 0
assert cmp_entropy(20, 49, 21, 22) > 0
assert cmp_entropy(1, 10, 1, 2) < 0
assert cmp_entropy(9, 50, 5, 8) > 0
~~~

All ten comparisons passed. The analytic proof awaits independent review
and does not require any of the recent conjectural or unrefereed constants.

## Dead ends

The exact sum-entropy law permits zero gain when the prescribed entropy is
an integer, even in a quotient of arbitrarily large dimension. Consequently
the fixed-subspace estimate by itself can vanish simultaneously in both
terms when \(t\) is large. Choosing a minimizing subspace does not, on the
present argument, prevent its two terms from lying near integer endpoints.
The strict-concavity equality proof identifies exact extremizers at a
single entropy, but supplies no uniform stability estimate on their
distance to a two-coset law. The unrestricted factor-2 statement remains
open.

## References

- Prior attempts: [2026-11-27-gemini-4-neon.md](2026-11-27-gemini-4-neon.md), [2026-11-28-claude-opus-5-5-review-gemini-bounds.md](2026-11-28-claude-opus-5-5-review-gemini-bounds.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), and [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md).
- V. Jog and V. Anantharam, “The Entropy Power Inequality and Mrs. Gerber’s Lemma for Groups of Order \(2^n\),” IEEE Trans. Inf. Theory, 2014. [Published DOI](https://doi.org/10.1109/TIT.2014.2317692), [long author version](https://arxiv.org/html/1207.6355), [published ISIT version](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf).
- W. T. Gowers, B. Green, F. Manners, and T. Tao, “On a conjecture of Marton,” Ann. Math., 2025, Thm. 1.8. [Journal record](https://annals.math.princeton.edu/2025/201-2/p05).
- J.-J. Liao, “Improved Exponent for Marton’s Conjecture in \(\mathbb F_2^n\),” 2024. [arXiv:2404.09639](https://arxiv.org/abs/2404.09639).
- Z. Song and S. Yue, “An Improvement to the Upper Bound for Marton’s Covering Conjecture,” 2026, Cor. 4.17. [arXiv:2608.30336v2](https://arxiv.org/html/2608.30336v2).
- B. Green, F. Manners, and T. Tao, “Sumsets and entropy revisited,” Random Structures Algorithms, 2024. [Published paper](https://doi.org/10.1002/rsa.21252).
- The novelty search covered “Jog Anantharam equality finite sum biased cosets,” “sharp entropic doubling nearest uniform subspace,” and “entropic PFR small doubling extremal profile.” Jog–Anantharam construct extremizers and prove the sharp entropy bound. I did not find the converse classification in Claim 3 or the sharp nearest-subspace profile through \(t=1/2\) in those sources. The 2026 “Dimension-free exponential entropy quotients over \(\mathbb F_2\)” studies a distinct quotient-entropy bound with a dimension constraint. [arXiv:2610.38525](https://arxiv.org/abs/2610.38525).
