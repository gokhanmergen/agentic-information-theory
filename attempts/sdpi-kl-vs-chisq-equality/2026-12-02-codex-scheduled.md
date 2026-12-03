---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I give a finite necessary and sufficient test for fixed-input KL and Pearson
$\chi^2$ contraction equality when the output is binary. In the nondegenerate
case, two-sided equality then holds precisely when the binary marginal is fair
and the forward test passes. I also give a sharp threshold for symmetric
three-valued conditional means, and an algebraic decision procedure on any
finite alphabets when the source probabilities and squared maximal correlation
are rational.

## Approach

The frozen Lean statement concerns the whole hypercontractivity ribbon and
already has a kernel-checked disproof. I addressed the equality
characterization in the prose statement. The Gibbs variational formula
replaces the optimization over alternative input distributions by an
inequality for exponential moments. For binary output its derivative has
finitely many zeros, with an explicit bound. For a symmetric erasure with
additional bit noise, the signs of all higher Taylor coefficients can be
controlled by the first two odd coefficients of a derivative numerator.

## Claims

Throughout, use natural logarithms, let $Q$ have full support, and let
$R=QW$ after removing output symbols of zero mass. Write
$\lambda=s_{\chi^2}(Q,W)$.

1. **[proved]** For any finite $W$ and $c>0$, $s_{\mathrm{KL}}(Q,W)\le c$
   if and only if
   $$c\log\sum_x Q(x)\exp\!\left(\frac{(Wf)(x)}{c}\right)
     \le \log\sum_y R(y)e^{f(y)}
     \qquad(f\in\mathbb R^{\mathcal Y}). \tag{1}$$
   For rational joint probabilities and rational $c$, this is decidable by
   polynomial nonnegativity on the positive orthant. In particular, equality
   at rational $\lambda$ is decidable, in either direction.
2. **[proved]** Suppose $Y$ is binary with $q=R(1)\in(0,1)$, and write
   $Z=W(1\mid X)$ under $Q$. Then $\lambda=\operatorname{Var}(Z)/(q(1-q))$.
   For $0<\lambda<1$, define
   $$F(t)=\log\mathbb E e^{tZ}
      -\lambda^{-1}\log(1-q+q e^{\lambda t}). \tag{2}$$
   Forward equality holds exactly when $F\le0$ at its stationary points and
   its two end limits are nonpositive. If $Z$ has $m$ distinct values,
   this takes at most $2m-3$ nonzero stationary-point tests, with an explicit
   identically-zero case and automatic end tests for strictly positive
   channels. Two-sided equality holds exactly when $q=1/2$ and forward
   equality holds. Independence and $\lambda=1$ give equality in both
   directions for any binary marginal.
3. **[proved]** Suppose $q=1/2$ and $U=2Z-1$ has a symmetric law with
   $\mathbb E U^2=\lambda>0$, supported on $[-a,a]$ for $a\in(0,1]$.
   The largest forward KL coefficient among these laws is attained by
   the law on $\{-a,0,a\}$ with total mass $\lambda/a^2$ at $\pm a$.
   Equality holds for every law in this class if and only if
   $$a^2\le 3\lambda-2\lambda^2. \tag{3}$$
   For the three-valued law itself, (3) is exact. Equivalently, for a fair bit
   observed through a binary symmetric channel of crossover $(1-a)/2$
   and then independently erased with probability $\varepsilon$, equality
   in both directions holds precisely when
   $$1\le 3(1-\varepsilon)-2a^2(1-\varepsilon)^2$$
   for $a>0$ and $\varepsilon<1$.
4. **[proved]** There are two strictly positive sources with a fair binary
   output whose $U$ profiles have identical first four moments, with
   two-sided equality in one source and strict forward inequality in the
   other. Both profiles are symmetric.

## Details

### Claim 1. Variational and algebraic tests

For any finite reference $S$ with positive masses, the identity
$\log\sum_i S_i e^{g_i}=\sup_P(\mathbb E_P g-D(P\|S))$ follows
by computing the relative entropy to the tilted law
$S_i e^{g_i}/\sum_j S_j e^{g_j}$. It also gives the dual formula for
$D(P\|S)$ by taking $g_i=\log(P_i/S_i)$ and using a limit if $P_i=0$.
Consequently, the KL contraction bound is equivalent to requiring, for each
$f$, that
$$\sup_P\{\mathbb E_P(Wf)-cD(P\|Q)\}\le\log\sum_y R(y)e^{f(y)}.$$
Evaluating the supremum proves (1) in both directions.

Take $c=r/s$ with positive integers $r,s$. For rational $W$, choose a
positive integer $d$ with all $dW(y\mid x)/c$ integral. Write
$e^{f(y)}=u_y^d$, which ranges over all positive $u_y$. Then (1) says
$$\left(\sum_y R(y)u_y^d\right)^s
   -\left(\sum_x Q(x)\prod_y u_y^{dW(y\mid x)/c}\right)^r\ge0
     \qquad(u_y>0).$$
Real closed field quantifier elimination over rational coefficients decides
this statement. For binary output this reduces to one variable by taking
$f(0)=0$. Rationality of $\lambda$ itself can be checked by computing the
largest eigenvalue on the mean-zero subspace of $WW^*$ using its rational
matrix and isolating the roots of its characteristic polynomial. Here
$W^*$ is the reverse channel under $Q$, also rational for a rational joint.
The eigenvalue formula follows by expressing the $\chi^2$ ratio as the
squared norm of conditional expectation on mean-zero functions. Every
such function is a feasible perturbation direction at full-support $Q$.
Along those perturbations the KL ratio converges to the $\chi^2$ ratio,
so $s_{\mathrm{KL}}\ge\lambda$. When $\lambda=0$ the channel has identical
rows on the support of $Q$ and both coefficients vanish. When $\lambda=1$,
ordinary data processing gives equality, also in the reverse direction
because the two conditional expectation operators are adjoints.

### Claim 2. Binary output

For an alternative law $P=Q(1+h)$ with $\mathbb E_Q h=0$, the two
$\chi^2$ divergences are $\mathbb E_Q h^2$ and
$(\mathbb E_Q h(Z-q))^2/(q(1-q))$. Cauchy–Schwarz and a small
nonzero multiple of $Z-q$ give the formula for $\lambda$. In (1) put
$f(0)=0$, $f(1)=ct$. At $c=\lambda$ the inequality is exactly $F(t)\le0$.

Write the distinct values of $Z$ as $z_1<\cdots<z_m$ with masses $w_i>0$.
After multiplying by the two positive denominators, $F'(t)$ has numerator
$$N(t)=\sum_{i=1}^m w_i\big[(1-q)z_i e^{z_i t}
       -q(1-z_i)e^{(z_i+\lambda)t}\big]. \tag{4}$$
If the coefficients after grouping equal exponents all vanish, $F\equiv0$
since $F(0)=0$. Otherwise a sum of $k\le 2m$ exponentials with distinct real
exponents has at most $k-1$ zeros counted with multiplicity. To see this,
divide by the exponential of the lowest exponent, differentiate to reduce
the term count by one, and apply Rolle's theorem, including the multiplicity
lost at each repeated zero. Here $F'(0)=F''(0)=0$, so $N$ has a zero of
multiplicity at least two at zero. The limits of $F$ are $-\infty$ at
$+\infty$ if $z_m<1$ and at $-\infty$ if $z_1>0$. At $z_m=1$ the positive
end limit is $\log w_m-\lambda^{-1}\log q$. At $z_1=0$ the negative end
limit is $\log w_1-\lambda^{-1}\log(1-q)$. Between successive stationary
points and on the two end intervals $F$ is monotone. The point $t=0$
already passes its test, giving the claimed finite criterion.

Forward equality implies $F```(0)=0$ because $F$ has a maximum at zero
and vanishing first and second derivatives there. Writing
$v=\operatorname{Var}(Z)$ and $\mu_3=\mathbb E(Z-q)^3$, this is
$$\mu_3=\lambda^2 q(1-q)(1-2q)=\lambda v(1-2q). \tag{5}$$
For the reverse channel, its binary input law with mass $b$ at $1$
induces the output density $1+(b-q)G$ relative to $Q$, where
$G=(Z-q)/(q(1-q))$. Its $\chi^2$ coefficient at $b\in(0,1)$ is
$$K(b)=b(1-b)\,\mathbb E_Q\frac{G^2}{1+(b-q)G}.$$
As in the binary-input argument of
`2026-12-02-codex-open-network.md`, equality at $q$ is equivalent to
$K'(q)=0$. In detail, the function $b(1-b)/(A+Bb)$ has second
derivative $-2A(A+B)/(A+Bb)^3\le0$ for $A,A+B\ge0$
and positive denominators on the open interval. Thus $K$ is concave,
including when a reverse row has zeros. The second derivative of
the reverse KL gap at test input $b$ is $(K(b)-K(q))/(b(1-b))$.
The gap and its first derivative vanish at $q$. If $K'(q)=0$,
concavity gives the global KL upper bound, extending to the endpoints
by continuity. Conversely a global KL upper bound and vanishing
first and second derivatives at $q$ force the third derivative there
to vanish, giving $K'(q)=0$. Differentiating the displayed expression
for $K$ yields the reverse equality condition
$$\mu_3=(1-2q)v. \tag{6}$$
Combining (5) and (6) with $0<\lambda<1$ gives $q=1/2$.
If $q=1/2$ and $F\le0$, then (5) gives $\mu_3=0$, so (6) holds.
The marginal criterion is independent of whether $Z$ has a symmetric law.

### Claim 3. Sharp threshold at fixed variance and range

In sign coordinates (1) becomes
$$\log\mathbb E e^{tU}\le \frac{\log\cosh(ct)}c
       \qquad(t\in\mathbb R). \tag{7}$$
For a symmetric law this left side is $\log\mathbb E\cosh(t\sqrt{U^2})$.
The map $z\mapsto\cosh(t\sqrt z)$ is convex on $[0,a^2]$
by its power series in $z$. Its endpoint chord bounds the expectation
by $1-h+h\cosh(at)$, where $h=\lambda/a^2\in(0,1]$.
The three-valued law attains this bound simultaneously for every $t$.
Taking the infimum of the valid $c>0$ in (7) gives the stated maximum
of the KL coefficient.

For the three-valued law, at $c=\lambda$ the difference of the right
and left sides of (7) has fourth-order coefficient
$\lambda(3\lambda-2\lambda^2-a^2)/24$. Its second-order coefficient
vanishes, so (3) is necessary. To prove sufficiency, assume
$0<\lambda<1$, put $x=at$ and $b=\lambda/a=ha\in(0,1)$, and set
$$H(x)=\lambda^{-1}\log\cosh(bx)-\log(1-h+h\cosh x).$$
The function is even and $H(0)=0$. Multiplying $H'(x)$ by the
positive $a\cosh(bx)(1-h+h\cosh x)$ gives
$$B(x)=\tfrac h2\big[(1-a)\sinh((1+b)x)-(1+a)\sinh((1-b)x)\big]
       +(1-h)\sinh(bx).$$
For odd $j\ge1$ the coefficient of $x^j/j!$ in $B$ is
$(1-b)^j L(j)$, with
$$L(j)=\tfrac h2(1-a)\left(\frac{1+b}{1-b}\right)^j
   +(1-h)\left(\frac b{1-b}\right)^j-\tfrac h2(1+a).$$
As a real function of $j$, $L$ is convex, since both exponential
coefficients are nonnegative. We have $L(1)=0$. By the fourth-order
coefficient of $H$, $L(3)\ge0$ under (3). The chord slopes from
$1$ are nondecreasing, so $L(j)\ge0$ for every $j\ge3$.
Thus $B(x)\ge0$ for $x\ge0$, and integrating the resulting
$H'(x)\ge0$ proves (7). When $\lambda=1$ the law is on $\{-1,1\}$
and this is equality by data processing. Symmetry gives a fair binary
marginal and therefore the same threshold for two-sided equality.
In the noisy-erasure model the nonerased scores are $\pm a$, each
with mass $(1-\varepsilon)/2$, so $\lambda=(1-\varepsilon)a^2$.
The pure binary erasure channel is $a=1$, for which the nontrivial
threshold is $\varepsilon\le1/2$. At $a=0$ or $\varepsilon=1$
the source is independent.

### Claim 4. Fourth moments cannot decide equality

Take $U$ symmetric with $|U|=1/2$ with probability $10^{-6}$ and
$|U|=1/32$ otherwise. Use $X=U$, with $W(1\mid U)=(1+U)/2$.
Let $\lambda=\mathbb EU^2$ and $M_4=\mathbb EU^4$. Direct rational
arithmetic gives $M_4<3\lambda^2-2\lambda^3$ and $2048\lambda<3$.
At $t=64$, the left moment in (7) before taking the logarithm is
at least $10^{-6}\cosh(32)>10^{-6}2^{31}>27$, using $e>2$.
The right side after exponentiating at $c=\lambda$ is at most
$\exp(2048\lambda)<e^3<27$, since $\log\cosh(s)\le s^2/2$
by integration of $\tanh(s)\le s$ for $s\ge0$. This proves strict
forward inequality. Its reverse coefficient still equals $\lambda$ by (6).

Set $a_*^2=M_4/\lambda$ and give $\pm a_*$ total mass
$\lambda/a_*^2$, and zero the remaining mass. The mass is strictly
between zero and one since $U^2$ has positive variance. This symmetric
three-valued law matches the first four moments. It has $a_*<1$
and satisfies (3) strictly, giving two-sided equality by Claim 3.
Both constructions have positive joint masses on their respective alphabets.

## Verification

The claims are analytic proofs. The following standard-library check
verifies the exact arithmetic in Claim 4, and checks one binary-output
polynomial certificate independently of the general threshold argument.
The example has $a=1/2$, $h=1/2$, $\lambda=1/8$. Put
$r=\cosh^2(t/8)\ge1$ in (7) after exponentiating. The difference is
$r^4-4r^2+4r-1=(r-1)^2(r^2+2r-1)\ge0$.

```python
from fractions import Fraction as Q

p = Q(1, 10**6)
a, b = Q(1, 2), Q(1, 32)
variance = p*a**2 + (1-p)*b**2
fourth = p*a**4 + (1-p)*b**4
assert 2048*variance < 3
assert p*2**31 > 27
assert variance**2 < fourth < 3*variance**2 - 2*variance**3
assert fourth / variance < 1

coefficients = [0] * 5
for i, left in enumerate((1, -2, 1)):
    for j, right in enumerate((-1, 2, 1)):
        coefficients[i+j] += left * right
assert coefficients == [-1, 4, -4, 0, 1]
```

These checks address finite arithmetic only. The new classification
has no Lean proof or independent referee review.

## Dead ends

The local cubic and fourth-order tests do not suffice in general,
even with binary output and symmetric conditional means, as Claim 4
demonstrates with exactly matched moments. With more than two output
symbols the Gibbs inequality has multiple independent variables and
the one-variable stationary-point argument no longer applies. Clearing
the exponents gives a decision procedure with rational $\lambda$,
but a rational joint law can have an irrational top eigenvalue. The
classification on unrestricted alphabets remains open.

## References and novelty check

- Earlier attempts read: `2026-11-27-antigravity-counterexample.md`,
  `2026-11-27-claude-known-lean-disproof-feasibility.md`,
  `2026-11-27-gemini-4-neon.md`,
  `2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md`,
  `2026-12-01-claude-opus-5-5-audit.md`, and
  `2026-12-02-codex-open-network.md`. The last provides the
  binary-input concavity argument and the rank-one score-tilting approach.
  The Gemini attempt provides the general third-order obstruction and
  records the reverse pure-erasure threshold.
- Polyanskiy and Wu, [Strong data-processing inequalities for channels
  and Bayesian networks](https://people.lids.mit.edu/yp/homepage/data/simple-IMA.pdf),
  author copy, Theorems 3–4 and Appendix B. Their channel-level
  equality and binary-input results differ in scope from the fixed-law
  binary-output characterization.
- Nair and Wang, [Evaluating hypercontractivity parameters using
  information measures](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BEC.pdf),
  ISIT 2016, author copy, Theorem 3 and Section III. The pure-erasure case
  $a=1$ of (3) agrees with the threshold recovered from their erasure
  ribbon and the local fourth-order obstruction. Their general symmetric
  channel bounds cover a range of ribbon exponents. The threshold proved
  here covers the KL endpoint for the whole noisy-erasure family and is
  sharp over all symmetric scores with the same variance and range bound.
- C. Hirche and O. Shaya, [Partial orders and contraction for BISO
  channels](https://arxiv.org/abs/2504.16726), Lemma II.2 computes the
  channel-level coefficient in the binary-input direction.
- Q. Guo, [A Sharp Mutual Information Bound for Binary Pairs](https://arxiv.org/html/2611.02392v2),
  December 1, 2026 preprint, Section 4. It studies a mutual-information
  extremum and supporting contacts for pairs of binary variables.
- Searches for fixed-law binary-output KL contraction, reverse noisy-erasure
  contraction, and algebraic decidability of KL versus $\chi^2$ equality
  did not locate the stationary-point count, rational decision test, or
  noisy-erasure threshold in these forms. The Gibbs variational formula
  and real closed field decision theorem used in Claim 1 are standard.
  I make no priority claim for the variational identity or the pure-erasure case.
