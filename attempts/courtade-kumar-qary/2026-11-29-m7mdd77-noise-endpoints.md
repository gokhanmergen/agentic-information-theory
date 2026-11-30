---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claims

1. **[proved]** Fix the alphabet size $q\ge2$ and block length $n\ge1$.
   Write $\rho=1-\frac{q}{q-1}\alpha$, $N=q^n$, and $B=n(q-1)$.
   If
   $$
   0<\rho\le \frac{1}{224 N B^3},
   $$
   the only maximizers are $f(x)=\pi(x_i)$ for a coordinate $i$ and a permutation
   $\pi$. For every other function the mutual information in bits is at least
   $\rho^2/(16N\ln 2)$ below the dictator value
   $\log_2 q-h(\alpha)-\alpha\log_2(q-1)$.
2. **[proved]** Dictators are also the unique maximizers in the low-noise interval
   $0<\alpha\le(2qn)^{-32q^n}$.
3. **[proved]** Exact enumeration of the quadratic coefficient gives a minimum
   positive gap of $1/4$ for $(q,n)=(2,3)$ and $1/3$ for $(q,n)=(3,2)$.
   These are gaps in the coefficient $A_f$ defined below, before multiplying by
   $\rho^2/2$. For balanced nondictators, the minimum positive gaps in
   the single-symbol boundary coefficient $\Lambda(f)-1$ are $1/2$ and $2/9$,
   respectively.

4. **[proved]** The high-noise uniqueness interval extends to
   $0<\rho\le 1/[N(q-1)(n+q-1)]$ by a variance estimate for the noise
   operator. On the first half of this interval the gap is at least
   $\rho^2/(8N\ln 2)$ bits for every nondictator.
5. **[proved]** For any nonuniform output law, with $b=N/q$, the
   entropy deficit from the uniform law is at least $1/(Nb)$ nats.
   In particular, at $q=5$, $n=3$, all unequal output-size patterns
   are strictly suboptimal for $0<\alpha\le1/40960$.

## Proof of claim 1

Use natural logarithms throughout the proof. Let $I_f(\rho)$ denote the resulting
mutual information in nats. At the end, divide by $\ln 2$ to obtain bits.

The channel kernel is $W_\rho(y_i\mid x_i)=(1+\rho k(x_i,y_i))/q$,
where $k(v,w)=q\mathbf 1_{\{v=w\}}-1$. This is the page's $q$-ary symmetric
channel after substitution for $\rho$. Its rows and columns each sum to one, so
$Y$ is uniform. For each used label $a$, let $F_a=\mathbf 1_{\{f=a\}}$,
$p_a=\mathbb E F_a(X)>0$, and $U_a(\rho,y)=\Pr(f(X)=a\mid Y=y)$. Bayes' rule gives
$$
U_a(\rho,y)=\frac{1}{N}\sum_{x:f(x)=a}\prod_{i=1}^n(1+\rho k(x_i,y_i)).
$$
In particular $U_a(0,y)=p_a$ and
$$
G_a(y):=\partial_\rho U_a(0,y)=\sum_i
   \bigl(\mathbb E[F_a(X)\mid X_i=y_i]-p_a\bigr).
$$
All expectations over $x$ or $y$ in what follows use the uniform product law.

### A gap in the quadratic coefficient

Write $R_a=F_a-p_a-G_a$, treating $G_a$ as a function on the same product.
The terms of $G_a$ from different coordinates are orthogonal since the coordinates
are independent and each term has mean zero. For each coordinate $i$, conditioning
on $X_i$ gives $\mathbb E[R_a(X)\mid X_i]=0$. Thus $R_a$ is orthogonal to each
term in $G_a$, which gives
$$
\mathbb E G_a^2+\mathbb E R_a^2=p_a(1-p_a).
$$
If $L$ is the number of used labels, define
$$
A_f=\sum_{a:p_a>0}\frac{\mathbb E G_a^2}{p_a}
    =L-1-\sum_{a:p_a>0}\frac{\mathbb E R_a^2}{p_a}.
$$
For a dictator, every fiber indicator is additive in the coordinates, $R_a=0$,
and $L=q$. Therefore $A_{\mathrm{dict}}=q-1$.
If $L<q$, the gap $A_{\mathrm{dict}}-A_f$ is at least one.

Suppose $L=q$. A $0,1$-valued function that is a constant plus a sum of
univariate coordinate functions has at most one nonconstant summand. Otherwise
one can choose a strict increase in each of two coordinates, take the first
increase, and then take the second. The function would take three strictly
increasing values along the resulting three words. Hence an additive nonconstant
indicator depends on a single coordinate. Indicators of two disjoint nonempty
fibers cannot depend on different coordinates, since their two nonempty
coordinate conditions can hold on the same word. If all the indicators are
additive, $f$ therefore depends on one common coordinate. Surjectivity between
alphabets of the same size makes the coordinate map a permutation.

If $f$ is not a dictator, at least one $F_a$ is consequently nonadditive.
A function with zero alternating difference on every two-coordinate rectangle is
additive. To see this, start at a fixed base word. The increment obtained by
changing any coordinate from its base value to its target value is unaffected
by changing any other coordinate, by the rectangle identity. Change the coordinates
one at a time and sum these increments. Their independence of the other coordinates
gives the additive representation.

Thus some two-coordinate rectangle has a nonzero alternating sum of values of
$F_a$. The four words are distinct because a repeated row or column would make
the sum zero. The alternating sum has absolute value at least one, since the
four values are integers. The additive function $p_a+G_a$ cancels in that sum,
so the same is true for the four values of $R_a$. Cauchy–Schwarz then gives a
sum of squares at least $1/4$ on the four words and $\mathbb E R_a^2\ge 1/(4N)$.
Using $p_a\le1$ in the coefficient identity shows that every nondictator has
$$
A_{\mathrm{dict}}-A_f\ge \frac{1}{4N}.
$$

### A uniform remainder bound

Fix $y,a$, and abbreviate $U=U_a(\rho,y)$, $p=p_a$, and $G=G_a(y)$.
For $0\le\rho\le(4B)^{-1}$, the factors in the posterior product above are
positive, and
$$
(1-\rho)^n\ge 1-n\rho\ge 3/4,\qquad
(1+(q-1)\rho)^n\le e^{1/4}<2.
$$
The lower bound implies $U\ge p/2$. Differentiating the finite product and
using $|k|\le q-1$ gives $|\partial_\rho U|\le 2pB$ and
$|\partial_\rho^2 U|\le 2pB^2$ throughout the interval, as well as
$|G|\le pB$ at zero. The first derivative has at most $n$ terms, and the
second has at most $n(n-1)$ terms and is zero for $n=1$.
It follows that
$$
|U-p|\le 2pB\rho,\qquad |U-p-\rho G|\le pB^2\rho^2.
$$
For $\phi_p(t)=t\ln(t/p)-t+p$, the value and first derivative at $p$ are zero,
$\phi_p''(p)=1/p$, and $|\phi_p'''(t)|\le 4/p^2$ between $p$ and $U$. Taylor's
theorem and the difference of two squares give
$$
\begin{aligned}
\left|\phi_p(U)-\frac{\rho^2G^2}{2p}\right|
&\le \frac{4}{6p^2}|U-p|^3
   + \frac{|U-p-\rho G|\,(|U-p|+|\rho G|)}{2p}\\
&\le (16/3+3/2)\,pB^3\rho^3
 \le 7pB^3\rho^3.
\end{aligned}
$$
Summing over labels and averaging over $y$ gives
$$
\left|I_f(\rho)-\frac{\rho^2 A_f}{2}\right|\le 7B^3\rho^3,
$$
because the correction $-U+p$ sums to zero for each $y$.
This estimate also holds for the dictator. Since $B\ge1$ and $N\ge2$,
the claimed cutoff is within $[0,(4B)^{-1}]$. The coefficient gap now gives
$$
I_{\mathrm{dict}}(\rho)-I_f(\rho)
\ge \frac{\rho^2}{8N}-14B^3\rho^3
\ge \frac{\rho^2}{16N}>0
$$
for every nondictator in the stated interval. A dictator has the one-coordinate
mutual information because an output permutation is invertible and the other
output coordinates are independent of $(X_i,Y_i)$. The channel row has entropy
$h(\alpha)+\alpha\log_2(q-1)$ in bits and $Y_i$ is uniform, giving the formula.

## Proof of claim 2

Let $N=q^n$ as above. Suppose $0<\alpha\le (2qn)^{-32N}$, and set
$\ell=\ln(1/\alpha)$ and $\delta=1/(4N)$. The cutoff gives
$$
\ell\ge 16N(1+\ln n+\ln q), \qquad
\alpha\le\frac{1}{10Nn}, \qquad \alpha\le\frac{1}{64qN^4}.
$$
For the first inequality use $\ln 2\ge1/2$. For the other two, use
$2^{32N}\ge 1+32N$ and
$2^{32N}=(2^{8N})^4\ge (1+8N)^4\ge 64N^4$.

### Uniform output law for $f(X)$

Suppose $f(X)$ is uniform on the $q$ labels. Let $\Lambda(f)$ be the sum, over
coordinates $i$, of the probability that $f(X)$ changes when $X_i$ is replaced
by a uniformly chosen *different* symbol. If the replacement is instead chosen
uniformly from all $q$ symbols, the probability is multiplied by $(q-1)/q$.
Conditional on $X_{-i}$, the original and fully resampled outputs are independent
with the same law. The conditional probability that they differ is
$\sum_a\operatorname{Var}(F_a\mid X_{-i})$. Therefore
$$
\Lambda(f)=\frac{q}{q-1}\sum_a\sum_i\mathbb E\operatorname{Var}(F_a\mid X_{-i}).
$$

For any real function $F$ on the product, the coordinate-averaging operators
$E_i$ are commuting orthogonal projections in $L^2$ of the uniform law. Expand
$\prod_i(E_i+(1-E_i))F=\sum_{S\subseteq[n]}F_S$, with $1-E_i$ used on coordinates
in $S$. The summands are orthogonal because two distinct sets use complementary
projections on at least one coordinate. For $F=F_a$, the constant and one-coordinate
summands are $p_a$ and the terms of $G_a$, so $R_a$ is the sum over $|S|\ge2$.
Also $\mathbb E\operatorname{Var}(F\mid X_{-i})=\|(1-E_i)F\|_2^2$.
Summing this identity counts $\|F_S\|_2^2$ exactly $|S|$ times, which shows
$$
\sum_i\mathbb E\operatorname{Var}(F_a\mid X_{-i})
 \ge \operatorname{Var}(F_a)+\mathbb E R_a^2.
$$
Uniform output gives $\sum_a\operatorname{Var}(F_a)=(q-1)/q$.
For a nondictator the rectangle argument above gives some
$\mathbb E R_a^2\ge 1/(4N)$. Consequently $\Lambda(f)\ge 1+\delta$.

Because the channel is symmetric and the input uniform, the conditional law of
$X$ given $Y=y$ is the same product channel applied to $y$. For
$S_y=\Pr(f(X)\ne f(y)\mid Y=y)$, the event requires at least one coordinate
error, so $S_y\le n\alpha$. The probability of exactly one coordinate error
that changes $f$, averaged over $y$, is
$\alpha(1-\alpha)^{n-1}\Lambda(f)$. Each label other than $f(y)$ has conditional
probability at most $n\alpha$. Those labels alone contribute at least
$S_y\ln(1/(n\alpha))$ to the conditional entropy, with the zero-probability term
defined by continuity. Hence the conditional entropy in nats satisfies
$$
H(f(X)\mid Y)
 \ge \alpha (1-\alpha)^{n-1}\Lambda(f)(\ell-\ln n)
 \ge \alpha (1+\delta/2)(\ell-\ln n).
$$
The last step uses Bernoulli's inequality,
$n\alpha\le1/(10N)$, and $1+\delta\le5/4$, which give
$(1-\alpha)^{n-1}(1+\delta)\ge1+\delta/2$. The factor $\ell-\ln n$
is positive by the cutoff.

The conditional entropy of a dictator is at most
$\alpha(\ell+1+\ln(q-1))$. This follows from
$-(1-\alpha)\ln(1-\alpha)\le\alpha$. The nondictator bound is strictly larger
because
$$
\frac{\delta}{2}\ell \ge 2(1+\ln n+\ln q)
 > (1+\delta/2)\ln n+1+\ln(q-1).
$$
Thus among functions with uniform output, only dictators maximize mutual information.

### Nonuniform output law for $f(X)$

If the label law $p$ is nonuniform, at least two entries differ from $1/q$.
Their differences have magnitude at least $1/N$ because the probabilities
are multiples of $1/N$. The function $t\ln t$ has second derivative
$1/t\ge1$ on $(0,1]$, so its sum over labels lies above its tangent plane
at the uniform law by at least $\frac12\sum_a(p_a-1/q)^2$. The conclusion
extends to zero entries by continuity. The linear terms sum to zero, so
$H(f(X))\le\ln q-1/N^2$.

The dictator loses at most
$$
\alpha\bigl(\ell+1+\ln(q-1)\bigr)
\le 2\sqrt{\alpha}+q\alpha
 < 1/N^2
$$
from $\ln q$. For the first inequality use $\ln t\le t-1$ at
$t=1/\sqrt\alpha$, and $1+\ln(q-1)\le q$. The strict inequality uses
$\alpha\le1/(64qN^4)$. Since mutual information is at most the output entropy
of $f$, every nonuniform-output function is also strictly below the dictator.

## Proof of claim 4

Put $a=q-1$, and retain the notation $G_j,R_j$ and $A_f$ of claim 1,
using $j$ for output labels. If all $q$ labels are used and $f$ is
not a coordinate permutation, there is a two-coordinate rectangle
on which some fiber indicator has a nonzero alternating difference.
The differences over all label indicators sum to zero. At least
two different labels $j,k$ therefore have nonzero, integral
differences on that rectangle. The corresponding residuals $R_j,R_k$
have squared norms at least $1/(4N)$ each by the same four-point
Cauchy–Schwarz inequality as in claim 1. Their total contribution to
the normalized gap is at least
$$
\frac{1}{4N}\left(\frac{1}{p_j}+\frac{1}{p_k}\right)\ge\frac1N
$$
since $p_j+p_k\le1$. When fewer labels are used, the gap is at least
one by the formula for $A_f$. In either case $a-A_f\ge\delta=1/N$.

On each coordinate the posterior averaging operator acts as the
identity on constants and as multiplication by $\rho$ on
mean-zero functions. Its product acts on the component that is
mean-zero in exactly the coordinates of a set $S$ and constant
elsewhere by $\rho^{|S|}$. These components form an orthogonal
direct sum, by taking the tensor product of the two decompositions
in each coordinate. $G_j$ has only degree one, and $R_j$ has
degrees at least two. Thus
$$
\sum_j\frac{\mathbb E(U_j-p_j)^2}{p_j}
\le\rho^2 A_f+\rho^4(L-1-A_f)
\le\rho^2[a-\delta(1-\rho^2)]
$$
where $L$ is the number of used labels.

For each used label, $U_j/p_j\ge(1-\rho)^n\ge1-n\rho$ by the
channel product formula. Taylor's theorem with
$\phi_{p_j}''(u)=1/u$ bounds $I_f$ above by the preceding normalized
variance divided by $2(1-n\rho)$ in nats. For the coordinate
projection, $U_j/p_j\le1+a\rho$ and the normalized variance is
exactly $a\rho^2$. The same argument bounds its information below
by $a\rho^2/[2(1+a\rho)]$. The difference is at least
$$
\frac{\rho^2}{2(1-n\rho)(1+a\rho)}
\left[\delta(1+a\rho)(1-\rho^2)-a(n+a)\rho\right].
$$
At $0<\rho\le1/[Na(n+a)]$, we have $n\rho<1$ and $\rho\le1/2$.
In this range $(1+a\rho)(1-\rho^2)>1$, because
$a(1-\rho^2)-\rho>0$. This makes the bracket strictly positive.
In the first half of the interval the bracket is at least
$\delta/2$ and the denominator is at most $4$. Convert the
resulting gap to bits by dividing by $\ln 2$.

## Proof of claim 5

Pad the output-size vector with zeros to length $q$, and write
$b=N/q$. In a nonuniform vector there are counts $s\le b-1$ and
$t\ge b+1$. Moving one unit from $t$ to $s$ strictly increases
the entropy by strict convexity of $x\ln x$, with $0\ln0=0$.
Repeating reaches the uniform vector, since $\sum_j(k_j-b)^2$
decreases at each step. The last nonuniform vector has one
count $b-1$, one count $b+1$, and the rest $b$. Consequently the
entropy deficit for every nonuniform vector is at least
$$
\frac{(b+1)\ln(b+1)+(b-1)\ln(b-1)-2b\ln b}{N}\ge \frac1{Nb}.
$$
For the inequality, use the even function
$(b+x)\ln(b+x)+(b-x)\ln(b-x)-2b\ln b$ on $-b<x<b$.
Its value and derivative vanish at zero and its second derivative
is $1/(b+x)+1/(b-x)\ge2/b$. Evaluate at $x=1$, taking the limit
when $b=1$.

For $q=5$, $n=3$, the entropy deficit is at least $1/3125$.
The loss of the coordinate projection from $\ln 5$ is at most
$\alpha[1+\ln(4/\alpha)]$, which is increasing on
$(0,1/40960]$. At the right endpoint,
$\ln(4/\alpha)=17\ln 2+\ln(5/4)$, with
$\ln2<25/36$ by the positive series for $2\operatorname{atanh}(1/3)$
and $\ln(5/4)\le1/4$. Thus the loss is below
$131/(10\cdot40960)<1/3125$. The entropy bound
$I_f\le H(f(X))$ gives the strict comparison on the full
stated interval.

## Verification and scope

[QaryNoiseEndpoints.lean](code/QaryNoiseEndpoints.lean) certifies the one-use and block retention kernels and the
column normalization of the frozen channel. It also certifies the rectangle-to-additivity
implication, the rigidity of Boolean-valued additive functions, the dictatorship
conclusion for surjective maps with additive fibers, the rectangle squared-residual
bound, and the final comparison of the quadratic gap and cubic remainders. It also checks the final strict entropy
comparison in the balanced low-noise case. It
compiled on Lean 4.36.0 with pinned Mathlib and the axiom audits reported only
the standard Lean axioms. The posterior derivation, orthogonality identity,
and uniform Taylor estimate are proved above.
The improved cutoff and the entropy-deficit estimate in claims 4 and 5
are analytic supplements to those Lean lemmas.

[check_endpoint_coefficients.py](code/check_endpoint_coefficients.py) independently checks the
quadratic coefficient identity, balanced boundary coefficient, and equality cases using exact fractions across all 256
binary maps on eight inputs and all 19,683 ternary maps on nine inputs. It
finds 6 and 12 dictators, respectively. Run it with Python 3 from the repository
root.

Both radii decrease with $n$. The middle noise range and dimension-independent
endpoint bounds remain open. At $\rho=0$, $Y$ is
independent of $X$ and all functions have zero mutual information.

## References

- T. A. Courtade and G. R. Kumar, [Which Boolean Functions Maximize Mutual Information on Noisy Inputs?](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf),
  IEEE Transactions on Information Theory, 2014. The original statement and the
  two variants in Section IV are binary. Their Appendix B derives the low-noise
entropy expansion from the hypercube edge boundary.
- H. Yang and R. D. Wesel, [On the Most Informative Boolean Functions of the Very Noisy Channel](https://arxiv.org/abs/1807.11289),
  a dimension-dependent second-derivative argument for the binary case.
- A. Samorodnitsky, [On the entropy of a noisy function](https://arxiv.org/abs/1510.08656),
  a dimension-independent high-noise theorem for the binary case.
- A. Javanmard and D. P. Woodruff, [Progress on the Courtade–Kumar Conjecture](https://arxiv.org/abs/2601.09679),
  high-noise entropy estimates on the binary cube.

I searched for the q-ary symmetric-channel version and checked the papers above for
the relevant alphabet and dimensional assumptions. The argument here uses the
binary high-noise strategy of comparing second-order coefficients and gives a
direct quantitative extension to this catalog's q-ary setting. The low-noise proof
uses the single-symbol boundary and the same rigidity lemma.

