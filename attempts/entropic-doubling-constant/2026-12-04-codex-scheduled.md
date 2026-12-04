---
problem: entropic-doubling-constant
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The sharp Jog–Anantharam sum-entropy bound on binary vector spaces is
dimension-independently stable when both input entropies lie in the same
integer band and their fractional parts stay away from 0 and 1. A pair
with excess \(\Delta\) is within \(O(\sqrt{\Delta})\) in total variation of
two biased coset mixtures with a common uniform subspace and a common
biased direction. The exponent is optimal already on \(\mathbb F_2^2\).
In the diagonal case the same argument proves the conjectured entropic
doubling factor 2 throughout a dimension-independent neighborhood of
the sharp sum-entropy curve in these bands.

## Approach

The original factor-2 question asks for a subspace at every doubling
distance. I first applied the sharp sum-entropy inequality after projecting
onto a parity. The lower bound can lose all its strength near integer
entropy bands. Moreover, even away from band endpoints, the equality
classification only guarantees a biased parity at exact equality.
The [earlier two-law attempt](2026-12-03-codex-attack-entropic-pfr.md)
has a stability argument conditional on an intermediate-entropy parity.
I establish that such a parity must occur near equality. If it did
not, the two laws would have the same low-entropy parity subspace. A
bounded entropy deficit and Fourier contraction control the entropy
of the sum within its annihilator.

All entropies are in bits. Let \(G=\mathbb F_2^n\), let \(h\) be binary
entropy, and write \(p_z=h^{-1}(z)\) using the branch on \([0,1/2]\).
Set \(f(x,y)=h(p_x+p_y-2p_xp_y)\) and \(g(z)=f(z,z)-z\).
Write \(d[X;Y]=H(X+Y)-(H(X)+H(Y))/2\) with independent laws in the sum.

## Claims

1. **[proved]** Let \(0<\eta<1/2\), \(H(X)=k+x\), \(H(Y)=k+y\), with \(k\)
   an integer and \(x,y\in[\eta,1-\eta]\). For independent \(X,Y\), define
   \(\Delta=H(X+Y)-k-f(x,y)\). If \(\Delta\) is sufficiently small depending
   only on \(\eta\), there is a parity \(\ell\) with
   \[
   |H(\ell(X))-x|+|H(\ell(Y))-y|=O_\eta(\Delta).
   \]
   There are translations \(a,b\), a \(k\)-dimensional subspace \(K\),
   and \(v\notin K\), such that the laws of \(X,Y\) are within
   \(O_\eta(\sqrt{\Delta})\) total variation of \(a+U_K+B_xv\) and
   \(b+U_K+B_yv\), respectively. Here \(B_z\) is Bernoulli with
   parameter \(p_z\), independent of \(U_K\).
2. **[proved]** In the same range,
   \[
   \min_V \big(d[X;U_V]+d[Y;U_V]\big)
   \le \tfrac12\min(x+y,2-x-y)+O_\eta(\Delta).
   \]
   Consequently, for \(X=Y\) in law (with independent copies in the sum),
   the bound in the frozen statement holds if \(H(X)=k+x\) with
   \(x\in[\eta,1-\eta]\) and \(\Delta\) is sufficiently small depending
   only on \(\eta\). The coefficient on this class can be taken to be
   \(C_{\mathrm{Bern}}+O_\eta(\Delta)\), where
   \(C_{\mathrm{Bern}}=1/(4g(1/2))\).
3. **[proved]** The total variation exponent \(1/2\) in Claim 1 cannot
   be increased, even on the diagonal and for \(n=2,\ k=1,\ x=y=1/2\).

## Details

### A. The scalar parity gap

Write \(F_j(s,t)\) for the sharp minimum sum entropy in a binary vector
space of dimension \(j\). Jog–Anantharam prove that \(F_j\) is separately
convex and equals \(m+f(s-m,t-m)\) in a common band \([m,m+1]\), and
\(\max(s,t)\) when the entropies are in different bands. At a parity with
entropies \(u=H(\ell(X))\), \(v=H(\ell(Y))\), conditioning on both parity
bits then applying separate Jensen gives
\[
H(X+Y)\ge f(u,v)+ F_{n-1}(k+x-u,k+y-v). \tag{1}
\]
The fiber indices are independent, which permits the two Jensen steps.
Thus \(\Delta\) bounds the difference between the right side of (1)
and \(k+f(x,y)\).

For completeness the zero set of this scalar difference is
\((0,0),(x,y),(1,1)\), intersected with the feasible domain.
In the rectangle \(u\le x,\ v\le y\) the two terms containing \(f\)
have arguments \((u,v)\) and \((x-u,y-v)\). In the rectangle \(u\ge x,\
v\ge y\) they have arguments \((u,v)\) and \((1+x-u,1+y-v)\),
with a constant correction of \(-1\). In either interior, injectivity
of the gradient of \(f\) forces any stationary point to be the midpoint.
Strict concavity of \(f\) on the positive ray through that midpoint
excludes a minimum there by perturbing the two arguments oppositely
along that ray. On the lower rectangle edge \(v=0\), the derivative in
\(u\) is \(1-\partial_1 f(x-u,y)>0\) in the open edge. On the upper
rectangle edge \(v=1\), the first term is constant and the second is
strictly decreasing in \(u\). Exchanging axes and interchanging the
two terms covers all edges. In the crossed rectangle \(u\le x,\ v\ge y\),
the scalar expression before subtracting \(f(x,y)\) is \(x-u+f(u,v)\).
It is bounded below by \(f(x,v)\), strictly if \(u<x\), because
\(\partial_1 f<1\) for positive second argument. Also \(f(x,v)>f(x,y)\)
if \(v>y\). The other crossed rectangle is symmetric. These facts about
\(f\) are the strict interior derivative bound, gradient injectivity,
and ray concavity in Jog–Anantharam, together with its defining formula.
For \(k=0\) feasibility forces the lower rectangle. If other boundaries
restrict feasibility, the same scalar gap applies by restricting the
rectangles.

After subtracting \(k\), these expressions are continuous on fixed
rectangles independent of dimension and agree on shared boundaries.
For \((x,y)\in[\eta,1-\eta]^2\), compactness therefore gives uniform
localization near the three zeros when \(\Delta\) is small. Near \((x,y)\),
the scalar gap is bounded below by
\(c_\eta(|u-x|+|v-y|)\) for a positive \(c_\eta\). In the crossed
rectangles this follows from \(0<\partial_i f<1\) on compact subsets of
the open square. In the lower rectangle use
\(f(s,t)=s+t-o(s+t)\) as \(s,t\to0\). For Bernoulli probabilities \(p,q\),
the information lost on retaining only XOR is at most \(h(pq)+p+q\).
Indeed, given XOR zero, the entropy of the pair is bounded by the
unconditional entropy of the indicator of two ones after weighting by
the probability of XOR zero, and given XOR one the entropy is at most
one bit. Since \(pq\le(p+q)^2/4\) and \(h(p)+h(q)\ge h(p+q)\) for
small \(p+q\), the loss is \(o(h(p)+h(q))\) uniformly. In the upper
rectangle use \(1-f(1-s,1-t)=O(st)\), by the quadratic expansion of
\(1-h((1-r)/2)\) at \(r=0\) and multiplication of biases under XOR.
These bounds, together with the interior derivative bounds at \((x,y)\),
give the claimed linear gap. This scalar argument follows the earlier
two-law attempt.

### B. Entropy of the sum when the parities are nearly deterministic or nearly fair

Use the convention \(\widehat P(\ell)=\mathbb E_P(-1)^{\ell(X)}\).
Fix \(B\ge1\). Suppose each law \(T\in\{X,Y\}\) has a subspace \(V\)
(possibly different for each law) with \(2d[T;U_V]\le B\).
Suppose also that the two laws have the same set \(L\) of parities with
absolute bias at least \(1-\epsilon\), and all other parities have absolute
bias at most \(\epsilon\). Take
\(0<\epsilon\le1/16\) with \(\epsilon^2\le2^{-B-1}\).
We show that for \(W=L^\perp\),
\[
H(X+Y)\ \ge\ \dim W+H(X\bmod W)+H(Y\bmod W)-R_B(\epsilon), \tag{2}
\]
where, with \(C=2B+1\), a valid remainder is
\[
R_B(\epsilon)=2h(\epsilon)+4C\epsilon+\frac{9\epsilon}{\ln2}
       +\frac{2C(2C+1)}{\log_2(1/\epsilon)}.
\]
In particular \(R_B(\epsilon)\to0\) with \(B\) fixed.

For either input, two high-bias parities agree with their more
probable values except on a set of probability at most \(\epsilon\)
by the union bound. Their sum has absolute bias at least
\(1-2\epsilon>\epsilon\). Thus \(L\) is a subspace, and the more
probable values define a linear functional on \(L\). Translate each
input separately so that these values are all zero. This preserves
the entropies in (2). Averaging its coefficients over \(L\) gives
\(\mathbb P(T\in W)\ge1-\epsilon\).

For a subspace \(A\), set \(s_A=H(T\bmod A)\) and
\(\delta_A=\dim A-H(T\mid T\bmod A)\). Both are nonnegative, and
\(s_A+\delta_A=2d[T;U_A]\). Let \(r=\dim V-\dim(V\cap W)\).
Choose \(r\) parities from \(L\) whose restrictions to \(V\) are
independent. Given \(T\bmod V\), these parities determine \(T\bmod W\).
Their conditional joint entropy is between \(r-\delta_V\) and
\(r h(\epsilon/2)\). The lower bound follows because the common
kernel in \(V\) has dimension \(\dim V-r\), and the upper bound
is subadditivity together with the individual parity entropies.
Consequently \(r(1-h(\epsilon/2))\le \delta_V\) and
\(s_W\le s_V+r h(\epsilon/2)\le 2B\), since
\(h(\epsilon/2)\le h(1/32)\le 7/32<1/2\).

To bound the possible increase in the subspace dimension, choose a
complement of \(L\cap V^\perp\) inside \(V^\perp\). Its dimension is
\(r'=\dim W-\dim(V\cap W)\). Evaluating its basis parities on \(T\)
gives a projection of \(T\bmod V\), so its entropy is at most \(s_V\).
Every nontrivial coefficient of that projection has absolute
value at most \(\epsilon\). Its collision probability is at least
\(2^{-s_V}\), by Jensen, and at most \(2^{-r'}+\epsilon^2\), by
Parseval. Hence \(r'\le B+1\). Using
\[
\delta_W=\delta_V+r'-r+s_W-s_V
   \le B+r'-r(1-h(\epsilon/2))
   \le 2B+1
\]
bounds both \(s_W,\delta_W\) by \(C\) for both laws.

We use the following truncation estimate on a finite binary vector
space with uniform law \(U\). Suppose \(P,Q\) are laws, every
nontrivial Fourier coefficient of \(Q\) has absolute value at most
\(\rho\), and \(M>1\). With relative entropy denoted by \(D_2\),
\[
D_2(P*Q\|U)\le
  \frac{\rho^2 M}{\ln 2}
  +D_2(Q\|U)\frac{D_2(P\|U)+1}{\log_2 M}. \tag{3}
\]
Indeed the mass \(\tau\) of \(P\) above density \(M\) relative to \(U\)
is at most \((D_2(P\|U)+1)/\log_2 M\), since \(z\log_2 z\ge-1\)
for \(z\ge0\). The normalized portion below the cutoff has squared
\(L^2(U)\) norm at most \(M/(1-\tau)\). Parseval contracts its
chi-squared divergence from uniform by a factor at most \(\rho^2\)
under convolution with \(Q\). Use \(D_2\le\chi^2/\ln 2\) on this
portion. On the remaining portion the deficit after convolution is
at most \(D_2(Q\|U)\) because the sum is a mixture of translates of
\(Q\). Convexity of divergence gives (3), with any zero-mass term omitted.

Split \(G\) linearly over \(W\) and denote the quotient variables by
\(Q_X,Q_Y\). Write \(p,q\) for their probabilities of being nonzero,
and let \(P_0,Q_0\) be the two conditional laws inside the zero coset
of \(W\). A nontrivial parity on \(W\) extends to one outside \(L\),
so its absolute bias under either zero-coset law is at most
\((\epsilon+\max(p,q))/(1-\max(p,q))\). The deficits there are at
most \(C/(1-\max(p,q))\le2C\). Conditional deficits after convolution
are bounded above by their average given the two quotient variables
rather than just their sum. On pairs with \(Q_X\ne0\), bound the
conditional deficit by that of the \(Y\) fiber, contributing at most
\(p\delta_W(Y)\). On pairs with \(Q_X=0,\ Q_Y\ne0\), use the
deficit of \(P_0\), contributing at most \(q\delta_W(X)\).
On the zero-zero pair use (3) with \(M=1/\epsilon\) and
\(\rho=3\epsilon\), valid since \(p,q\le\epsilon\le1/16\).

For the quotient entropy, conditioning on the zero/nonzero indicators
of both inputs shows that its sum has entropy at least
\[
p(1-q)H(Q_X\mid Q_X\ne 0)+q(1-p)H(Q_Y\mid Q_Y\ne 0).
\]
A term with a zero weight is interpreted as zero. The loss relative
to \(s_W(X)+s_W(Y)\) is thus at most \(h(p)+h(q)+
q s_W(X)+p s_W(Y)\). Adding the two bounds for the loss yields (2)
with the remainder in (2).

### C. Existence of the parity and passage to coset mixtures

The Ruzsa triangle inequality gives \(d[X;X],d[Y;Y]\le2d[X;Y]\).
If \(\Delta\le1/2\), \(d[X;Y]\le3/2\) by the entropy band assumption
and \(f\le1\). The diagonal application of Gowers–Green–Manners–Tao,
Theorem 1.8, therefore supplies the two witnesses for (2) with \(B=33\).

Define
\[
\gamma_\eta=\min_{x,y\in[\eta,1-\eta]}\big(\min(x+y,1)-f(x,y)\big)>0.
\]
The strict gap follows because the XOR of two nondegenerate biased
bits has positive bias and loses strictly positive entropy from the
joint pair. The minimum is positive by compactness. Choose \(\epsilon\)
small enough to meet the conditions of (2) and have
\(R_B(\epsilon)<\gamma_\eta/2\). Then use the scalar localization of
Section A. For sufficiently small \(\Delta\), every parity has both
entropies so close to 0 that both absolute biases are at least
\(1-\epsilon\), has both so close to 1 that both are at most
\(\epsilon\), or has its projected entropies near \((x,y)\).
These neighborhoods can be taken disjoint uniformly for the prescribed
\(\eta\).

If there were no parity in the third neighborhood, (2) would apply.
Write \(j=\dim W\). Its quotient entropy for \(X\) is at least
\((k+x-j)_+\), and likewise for \(Y\), since the conditional entropies
are at most \(j\). As \(j\) is an integer,
\[
j+(k+x-j)_++(k+y-j)_+\ge k+\min(x+y,1).
\]
For \(j\le k\) the left side is at least \(k+x+y\), and for
\(j\ge k+1\) it is at least \(k+1\). Equation (2) would give
\(\Delta\ge\gamma_\eta-R_B(\epsilon)>\gamma_\eta/2\), a contradiction.
For the resulting parity in the third neighborhood the linear bound
in Section A gives the claimed \(O_\eta(\Delta)\) control.

Choose a splitting of \(G\) into the parity kernel and a direction of
parity one. Let \(Z_i,T_i\) be the conditional laws inside that kernel at
parity \(i=0,1\) for \(X,Y\), respectively. Each fiber probability is
bounded below in terms of \(\eta\). The average of the four nonnegative
distances \(d[Z_i;T_j]\) over the two independent parity indices is at
most \(O_\eta(\Delta)\). Indeed the sum of the conditional entropy gains
and the conditional mutual information lost on replacing both indices
by their XOR is exactly
\[
H(X+Y)-f(u,v)-\tfrac12\big(H(X)+H(Y)-u-v\big)=O_\eta(\Delta).
\tag{4}
\]
Thus each cross distance is \(O_\eta(\Delta)\).
Apply the two-law Gowers–Green–Manners–Tao theorem to \(Z_0,T_0\),
and the triangle inequality with \(Z_1,T_0\) and \(Z_0,T_1\).
This gives a common subspace \(K\) in the parity kernel such that each
of the four distances to \(U_K\) is \(O_\eta(\Delta)\). If the kernel
is trivial the conclusion holds with \(K=\{0\}\).

For any of these fibers \(F\), both \(H(F\bmod K)\) and
\(\dim K-H(F\mid F\bmod K)\) are \(O_\eta(\Delta)\) because they sum
to \(2d[F;U_K]\). The first quantity gives a most likely coset of mass
at least \(2^{-H(F\bmod K)}\). The second, via Pinsker and averaging
over cosets, gives total variation \(O_\eta(\sqrt{\Delta})\) from
the uniform law on that most likely coset. The estimates also give
\(\lvert H(F)-\dim K\rvert\le2d[F;U_K]\). Averaging over the fibers
and using \(H(X\mid\ell(X))=k+O_\eta(\Delta)\) forces \(\dim K=k\)
by integrality for small enough \(\Delta\).

The differences between the two most likely coset offsets for each
law coincide modulo \(K\). If they differed, on the event of parity
sum zero the coset of the sum modulo \(K\) would distinguish the
fiber pairs \((0,0)\) and \((1,1)\) with error \(O_\eta(\Delta)\).
Indeed each input fiber lies in its indicated coset except with
probability \(O_\eta(\Delta)\). The two pairs have probabilities
bounded below on that event, so the resulting conditional mutual
information would be bounded below by a fixed positive constant by
binary Fano. This contradicts (4), which bounds that information
by \(O_\eta(\Delta)\). The common difference defines the asserted
direction up to \(K\), and has parity one. Independently translate
the laws so that the more probable parity is zero. Changing the
Bernoulli probabilities from \(p_u,p_v\) to \(p_x,p_y\) adds
\(O_\eta(\Delta)\) in variation, since \(h^{-1}\) has bounded derivative
on the chosen interior entropy interval. This proves Claim 1,
including \(\Delta=0\).

### D. Distance bound and sharpness

For \(V=K\) the two quotient entropies are \(x+O_\eta(\Delta)\) and
\(y+O_\eta(\Delta)\) by the entropy bounds on the fiber quotients.
For \(V=K+\langle v\rangle\), the projected most likely cosets from
the two fibers of each law coincide. Its quotient entropy for each
law is \(O_\eta(\Delta)\), as follows. Translate the common coset to
zero. The two conditional quotient laws have entropies \(O_\eta(\Delta)\)
and probabilities \(s_i=O_\eta(\Delta)\) of being nonzero. If their
weights are \(w_i\) and \(s=\sum_i w_i s_i\), the mixture entropy
is at most the average conditional entropy plus
\[
h(s)-\sum_i w_i h(s_i)+s \le s\big(3+\log_2(1/\min_i w_i)\big).
\]
The first bound uses the chain rule for the nonzero indicator and
at most one additional bit on its nonzero event. The second uses
\(h(s)\le s\log_2(1/s)+2s\) and
\(h(s_i)\ge s_i\log_2(1/s_i)\), with \(s_i\le s/w_i\).
The bound is also valid at \(s=0\). Substituting in
\(2d[X;U_V]=\dim V+2H(X\bmod V)-H(X)\), and the same expression
for \(Y\), gives Claim 2. On the diagonal \(d[X;X]=g(x)+\Delta\),
\(g\) is bounded below positively on the compact band, and
\(\min(x,1-x)/(2g(x))\le C_{\mathrm{Bern}}\) by concavity of \(g\)
and \(g(0)=g(1)=0\). Since \(C_{\mathrm{Bern}}<2\), this gives the
claimed range for the frozen bound.

For Claim 3 take independent bits with biases \(\epsilon\) and
\(1-2p_{1/2+\delta}\), where \(\delta=1-h((1-\epsilon)/2)\), so the
total entropy is \(3/2\). The self-sum deficit relative to the
sharp bound is
\[
\Delta=f(1/2+\delta,1/2+\delta)-f(1/2,1/2)
          +f(1-\delta,1-\delta)-1
       =\big(2\partial_1 f(1/2,1/2)+o(1)\big)\delta .
\]
The coefficient is positive, the last term \(f(1-\delta,1-\delta)-1\)
is \(O(\delta^2)\), and \(\delta\sim \epsilon^2/(2\ln 2)\).
Every exact extremizer at entropy \(3/2\) has all absolute Fourier
coefficients in \(\{0,1-2p_{1/2},1\}\), by the exact equality
classification or Claim 1 at \(\Delta=0\). Comparing the first
coordinate parity gives variation distance at least \(\epsilon/2\)
from every extremizer for sufficiently small \(\epsilon\), since a
\(\{\pm1\}\)-valued test changes expectation by at most twice total
variation. This proves sharpness of the exponent.

## Verification

The argument is analytic. The result is a partial theorem for the
frozen problem, with ordinary mathematical proofs and no Lean
formalization of these claims. The following standard-library Python checks the explicit entropy
comparison \(g(1/2)>1/8\) in exact arithmetic. It also checks (3)
on a finite suite with several density cutoffs, including a
near-uniform law with a spike and point masses. The latter checks
and the sharpness example use floating point with the indicated
tolerance and parameters. Both exact comparisons and all 2,165
floating-point checks passed.

```python
from math import log, log2
from random import Random

def entropy(law):
    return -sum(p * log2(p) for p in law if p)

def h(p):
    return entropy((p, 1 - p))

def deficit(law):
    return log2(len(law)) - entropy(law)

def convolve(first, second):
    size = len(first)
    return [sum(first[x] * second[x ^ y] for x in range(size))
            for y in range(size)]

def compare_entropy(a, b, c, d):
    # Compare h(a/b) with c/d by exponentiating b*d times both sides.
    left = b ** (b * d)
    right = 2 ** (b * c) * (a**a * (b-a)**(b-a)) ** d
    return (left > right) - (left < right)

assert compare_entropy(1, 10, 1, 2) < 0
assert compare_entropy(9, 50, 5, 8) > 0

rng = Random(20261204)
checks = 0
for n in range(1, 7):
    size = 2**n
    for sample in range(30):
        counts = [rng.randrange(20) for _ in range(size)]
        if not sum(counts):
            counts[0] = 1
        first = [c / sum(counts) for c in counts]
        weight = (sample % 10) / 20
        spike = rng.randrange(size)
        second = [(1 - weight) / size + weight * (x == spike)
                  for x in range(size)]
        # Every nontrivial coefficient of this mixture has magnitude weight.
        for source in (first, second, [1.] + [0.] * (size - 1)):
            observed = deficit(convolve(source, second))
            for cutoff in (1.01, 2., 8., 32.):
                upper = (weight**2 * cutoff / log(2)
                         + deficit(second) * (deficit(source) + 1) / log2(cutoff))
                assert observed <= upper + 1e-12
                checks += 1

def inverse_h(z):
    lo, hi = 0., .5
    for _ in range(60):
        mid = (lo + hi) / 2
        if h(mid) < z:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

initial = inverse_h(.5)
for epsilon in (.001, .002, .004, .008, .016):
    first = (1 - epsilon) / 2
    second = inverse_h(1.5 - h(first))
    assert abs(h(first) + h(second) - 1.5) < 1e-12
    gap = (h(2 * first * (1 - first)) + h(2 * second * (1 - second))
           - 1 - h(2 * initial * (1 - initial)))
    assert .3 < gap / epsilon**2 < 1
    checks += 1

print(f"2 exact comparisons and {checks} floating-point checks passed")
```

## Dead Ends

The sum-entropy bound on doubling can vanish when both parity and
conditional entropies are integers. It gives no control of the
unrestricted distance when \(\Delta\) is large. At near equality,
Fourier inversion alone would also fail to control entropy in growing
dimension. For example, on \(\mathbb F_2^n\) a mixture of \(U_G\)
with mass \(1/n\) on a point has nontrivial coefficients \(1/n\)
and entropy deficit tending to one bit. The truncation estimate
controls the deficit after convolution, which is the quantity needed
in (2). The proof leaves the factor-2 question for all laws open.

## References and novelty check

- V. Jog and V. Anantharam, “The Entropy Power Inequality and Mrs.
  Gerber’s Lemma for Abelian Groups of Order \(2^n\),” *IEEE Trans.
  Inf. Theory*, 60(7), 3773–3786, 2014. [Journal DOI](https://doi.org/10.1109/TIT.2014.2317692)
  and [long author version](https://arxiv.org/html/1207.6355),
  Lemmas 2.2, 2.3 and 5.1, Claim 3.1, and Theorem 5.1.
  The [published ISIT version](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf)
  gives the sum formula in Theorem IV.1. These give the sharp
  entropy bound and scalar facts used here.
- W. T. Gowers, B. Green, F. Manners, and T. Tao, “On a conjecture of
  Marton,” *Ann. Math.*, 201(2), 515–549, 2025, Theorem 1.8.
  [Journal record](https://annals.math.princeton.edu/2025/201-2/p05)
  and [author-deposited text](https://escholarship.org/content/qt0f281831/qt0f281831_noSplash_ff62c20602828ef697e005144ff13c2a.pdf).
  J.-J. Liao, [Improved Exponent for Marton’s Conjecture](https://arxiv.org/html/2404.09639),
  Theorem 4. Z. Song and S. Yue,
  [An Improvement to the Upper Bound for Marton’s Covering Conjecture](https://arxiv.org/html/2608.30336v2),
  Corollaries 4.17 and A.5. Those are uniform bounds at unrestricted
  doubling. The only inverse bound used here is the Annals theorem.
- B. Green, F. Manners, and T. Tao, [Sumsets and entropy revisited](https://doi.org/10.1002/rsa.21252),
  Section 5, treats small distance via entropy in and across cosets.
  [Entropy power inequalities in compact groups](https://arxiv.org/html/2608.22534),
  Theorem 1.2 and Lemma 3.3, treats stability for the zero-growth bound
  on groups without proper nontrivial open subgroups and uses a related
  Fourier contraction. The result here concerns stability at a strictly
  positive, prescribed sum-entropy bound on arbitrary binary vector spaces.
- Prior attempts read: `2026-11-27-gemini-4-neon.md`,
  `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`,
  `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`,
  `2026-12-03-codex-wave-entropic-doubling.md` and
  `2026-12-03-codex-attack-entropic-pfr.md`. The last supplies the
  scalar parity argument and stability conditional on an intermediate
  parity. The new step is the dimension-independent existence of that
  parity, with the resulting unconditional same-band stability,
  the near-extremizer Ruzsa bound, and the optimality example.
- Literature searches included “stability Jog Anantharam binary group
  entropy power extremizer Fourier parity,” “stability sharp discrete
  entropy power inequality near extremizers,” and “additive random walk
  bounded relative entropy small Fourier coefficient entropy
  convolution truncation.” I found no unconditional stability result
  for these same-band extremizers in the checked primary sources.
