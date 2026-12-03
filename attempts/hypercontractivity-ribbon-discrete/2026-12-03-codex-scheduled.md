---
problem: hypercontractivity-ribbon-discrete
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At a fixed input law and a fixed rank-two conditional-expectation Gram
operator, two explicit binary-output sources give the sharp worst-case
hypercontractive norm for every pair of exponents. For uniform binary
inputs, the two sources are relabelings of the same Z-channel. In this
class the sharp universal thresholds on **squared** maximal correlation
are $\sqrt{\sqrt 5-2}$ at $(2,3)$ and the positive root of
$v^3+v^2+3v-1=0$ at $(2,4)$. For fixed input exponent $p>1$, the
threshold is asymptotic to $2^{-q/p}$ as the output exponent grows.

## Approach

I tried to make the general ribbon test tractable by preserving the
conditional-expectation Gram operator while reducing the output alphabet.
In arbitrary rank a linear program removes outputs from a worst-case
test. At rank two the constraints become scalar moment constraints.
Quadratic Hermite interpolation then solves the output optimization
exactly, and at output exponent three the test for each individual source
reduces to a strictly convex scalar minimization.

## Claims

1. **[proved]** Let $T f=\mathbb E[f(X)\mid Y]$ for a finite source with
   positive marginal masses. If $\operatorname{rank}T=r$, then for each
   $1<p\le q<\infty$ there is a finite source with the same input law,
   the same $T^*T$, at most $r(r+1)/2$ outputs, and $p\to q$ norm at least
   $\|T\|_{p\to q}$. Its posterior laws can be chosen from the original
   posterior laws.
2. **[proved]** Suppose $T$ has rank two. Write its joint density with
   respect to the product of its marginals as $1+F(x)U(y)$, where
   $\mathbb E F=\mathbb E U=0$ and $\mathbb E F^2=1$. Put
   $m=\min F<0<M=\max F$, $a=1/M$, $b=-1/m$, and
   $v=\mathbb E U^2=\rho_m(X;Y)^2$. At fixed input law and $T^*T$,
   the maximal $p\to q$ norm over all finite output laws is the larger
   of the norms for the centered two-point laws of $U$ on
   $\{-v/b,b\}$ and $\{-a,v/a\}$. The same two sources work for every
   $1<p\le q<\infty$.
3. **[proved]** For an individual rank-two source in Claim 2, set
   $\gamma=|\mathbb E U^3|$ and choose $B=b$ when
   $\mathbb E U^3\ge0$, $B=a$ otherwise. Its $(2,3)$ ribbon test is
   $$
   3v\le h(t_*)-\gamma t_*,\qquad
   h(t)=\sqrt{1+t^2}+\frac{1}{1+\sqrt{1+t^2}},
   $$
   where $t_*=B$ if $\gamma\ge h'(B)$, and otherwise $t_*$ is the
   unique root of $h'(t)=\gamma$ on $[0,B)$.
4. **[proved]** For uniform binary $X$, every finite-output source at
   squared maximal correlation $v$ satisfies the $(2,3)$ ribbon
   inequality if and only if $v\le\sqrt{\sqrt 5-2}\approx0.4858683$.
   The corresponding sharp universal threshold at $(2,4)$ is the
   unique root in $[0,1]$ of $v^3+v^2+3v-1=0$, approximately
   $0.2955977$. Both upper obstructions are realized by the
   Z-channel of Claim 2.
5. **[proved]** Let $v_p(q)$ be the largest squared maximal correlation
   at which every finite-output source with uniform binary input is
   $(p,q)$-hypercontractive. For each fixed $1<p<\infty$,
   $v_p(q)=(1+o(1))2^{-q/p}$ as $q\to\infty$. The relative error
   is exponentially small in $q$ for each fixed $p$.

## Details

### 1. Preserving the Gram operator

Use the $L^2(P_X)$ inner product $\langle\cdot,\cdot\rangle$. Set
$k_y(x)=P_{X\mid Y=y}(x)/P_X(x)$, so that
$(Tf)(y)=\langle k_y,f\rangle$ and
$T^*T=\sum_y P_Y(y) k_y\otimes k_y$, with
$(k\otimes k)f=k\langle k,f\rangle$. All $k_y$ lie in
$\operatorname{range}(T^*)$, of dimension $r$. For every $y$,
$\langle k_y,1\rangle=1$.

Choose $f\ge0$ attaining the $p\to q$ norm on the $L^p$ unit sphere.
Existence follows from compactness and positivity of $T$, since
$|Tf|\le T|f|$. Vary the output weights $w_y\ge0$ subject to
$\sum_y w_y k_y\otimes k_y=T^*T$. Evaluating the constraint between
two copies of $1$ gives $\sum_y w_y=1$. Applying the operator
constraint to $1$ gives $\sum_y w_y k_y=1$ because $T1=1$ and
$T^*1=1$. Thus all feasible weights give the prescribed input law and
Gram operator. The original weights are feasible.

Maximize $\sum_y w_y\langle k_y,f\rangle^q$ subject to these
constraints. In the space of symmetric operators on an
$r$-dimensional space, there are at most $r(r+1)/2$ independent
constraints. If an optimal solution with minimal support had more
active weights, a linear dependence among its active $k_y\otimes k_y$
would allow a perturbation in either direction. The objective is
linear, so the perturbation has zero objective derivative at an
optimum. Its coefficients sum to zero, hence moving in one direction
until a weight vanishes gives another optimum with fewer active
weights. This proves the support bound. The norm of the resulting
source is at least its ratio for the chosen $f$, which is at least
the original optimum.

### 2. The sharp rank-two envelope

The functions $k_y-1$ span a line in the mean-zero subspace of
$L^2(P_X)$. Choose a unit vector $F$ on the line and write
$k_y=1+F U(y)$. Nonnegativity of $k_y$ puts $U(y)$ in $[-a,b]$.
The mixture identity $\mathbb E k_Y=1$ gives $\mathbb E U=0$ and
$T^*T=1\otimes1+vF\otimes F$. Maximizing
$\|Tf\|_2^2$ over mean-zero unit $f$ shows that $v$ is squared
maximal correlation. Taking the expectation of
$(U+a)(b-U)\ge0$ gives $v\le ab$.

Conversely, any finitely supported centered law of $U$ on this
interval with variance $v$ gives valid posterior laws
$P_X(x)(1+F(x)u)$ and the same Gram operator. The reflected choice
of $F$ interchanges the two moment extremizers in the claim.

For a random variable $V$ on $[-a,b]$ with mean zero and
variance $v$, the centered laws from the bounded-interval third-order
moment comparison of Denuit–Lefèvre–Shaked (Theorem 5.2)
$$
\mathcal L(V_+)=\frac{b^2}{b^2+v}\delta_{-v/b}
               +\frac{v}{b^2+v}\delta_b,
\qquad
\mathcal L(V_-)=\frac{v}{a^2+v}\delta_{-a}
               +\frac{a^2}{a^2+v}\delta_{v/a}
$$
have the same first two moments. A quadratic interpolation proof of
their stochastic order is as follows. For any $C^3$ function $g$ with
$g'''\ge0$ on the interval, they satisfy
$$
\mathbb E g(V_-)\le \mathbb E g(V)\le \mathbb E g(V_+).
$$
Indeed, the quadratic interpolating $g$ and $g'$ at $-v/b$ and $g$
at $b$ majorizes $g$. The Hermite remainder has the sign of
$(u+v/b)^2(u-b)g'''(\xi)$, by Rolle's theorem with the repeated
node. The quadratic interpolating $g$ and $g'$ at $v/a$ and $g$
at $-a$ minorizes $g$ by the same argument. The expectation of
each quadratic is fixed by the moments and agrees with that of $g$
on the corresponding two-point law. For $g'''\le0$ the inequalities
reverse by applying the argument to $-g$.

For $f\ge0$ with $\mathbb E f=1$, we have $Tf=1+tU$ where
$t=\langle F,f\rangle\in[m,M]$. The sign of the third derivative
of $u\mapsto(1+tu)^q$ on the positive interior is the sign of
$(q-2)t^3$. If an endpoint has zero base, use
$(1+\epsilon+tu)^q$ and let $\epsilon\downarrow0$.
Consequently for each $f$ the numerator of its norm ratio is
bounded by the larger numerator of the two moment extremizers.
The denominator is the same. Taking a supremum over $f$ gives
the upper bound in Claim 2, and the moment extremizers themselves
realize it. At $v=ab$ their laws coincide. At $q=2$ the numerator
depends only on the first two moments. The independent case $v=0$
gives norm one by Jensen.

### 3. Exact $(2,3)$ test

At $p=2$, a nonnegative maximizing input belongs to
$\operatorname{span}\{1,F\}$. Its $L^2$ orthogonal projection onto
this span has the same image under $T$ and would strictly reduce
the denominator if the maximizer lay outside the span. Here the
projected input can be compared in the norm on all real inputs,
which equals the norm on nonnegative inputs by positivity of $T$.
The maximum is at least one, so the numerator is positive.
After normalization the test inputs are $1+tF$ with
$t\in[-a,b]$. Their squared input norm is $1+t^2$, and
$(Tf)(y)=1+t U(y)\ge0$. The difference between the cubed output
and input norms is
$$
1+3vt^2+(\mathbb E U^3)t^3-(1+t^2)^{3/2}.
$$
For $t\ne0$, dividing by $t^2$ gives precisely the condition
$3v+(\mathbb E U^3)t\le h(t)$. The value at zero is included by
continuity. On the side where the cubic term is nonpositive,
the condition at zero suffices because $h$ is even and increasing
on $[0,\infty)$. The other side requires
$3v\le\min_{0\le t\le B}(h(t)-\gamma t)$.
Writing $s=\sqrt{1+t^2}$, differentiation gives
$$
h'(t)=\frac{t(s+2)}{(s+1)^2},\qquad
h''(t)=\frac{3}{s(s+1)^2}>0.
$$
The derivative is zero at the origin, and strict convexity gives
the stated endpoint or unique interior test, including $t_*=0$
when $\gamma=0$.

### 4. Sharp thresholds for uniform binary inputs

Now $F(X)=X\in\{-1,1\}$, so $a=b=1$. The two moment
extremizers are reflections and have the same norm by swapping
the input labels. For $V_+$ the output indicating $U=1$ occurs
with conditional probability $2v/(1+v)$ given $X=1$ and
zero given $X=-1$. For this Z-channel,
$\mathbb E U^3=v(1-v)$ and $\mathbb E U^4=v(1-v+v^2)$.

At $(2,3)$ the criterion is
$$
3v\le\min_{0\le t\le1}\big(h(t)-v(1-v)t\big).
$$
The maximum of $3v+v(1-v)t-h(t)$ over this interval is continuous
and strictly increasing in $v$, since for each $t$ its derivative
in $v$ is at least $2$. It is negative at $v=0$ and positive
at $v=1/2$, where the derivative in $t$ at zero is positive and
the value there is zero. At its unique zero the maximizing $t$
is interior. In fact $0<v(1-v)\le 1/4 < h'(1)$ and $h'(0)=0$.
Set $s=\sqrt{1+t^2}$. The first-order condition and the zero
value give
$$
v(1-v)=h'(t),\qquad
3v=h(t)-th'(t)=\frac{3}{s+1}.
$$
Substitution gives $t=(1-v)/(1+v)$ and
$t^2=(1-2v)/v^2$. Equating yields $v^4+4v^2-1=0$, which
has the stated positive solution.

At $(2,4)$ the same inputs give, after canceling $t^2$ and
taking the more restrictive sign of $t$, the test
$$
6v-2+4v(1-v)t-(1-v)(1+v^2)t^2\le 0
\quad(0\le t\le1).
$$
For $0\le v<1$ the maximum is attained at
$t=2v/(1+v^2)\in[0,1]$. The maximum equals
$2(v^3+v^2+3v-1)/(1+v^2)$. At $v=1$ the left side is
identically $4$, so the same criterion holds. The polynomial
is strictly increasing on $[0,1]$ and has opposite signs at the
endpoints. Claim 2 transfers both thresholds to every
finite-output channel with uniform binary input.

### 5. Large output exponents

For the uniform input, the extremal Z-channel becomes less
informative as $v$ decreases. Its output signaling $U=1$ can
be independently changed to the other output with the
probability needed to reduce $2v/(1+v)$ to any smaller value.
Conditional Jensen then makes the norm nondecreasing in $v$.
The maximum over $t\in[-1,1]$ is continuous in $v$, by compactness
and the two-point formula. Independence at $v=0$ passes.
Thus $v_p(q)$ is well defined.

For $q>2$, the moment order in Claim 2 gives a larger output
norm for $t\ge0$ than for $-t$, since $V_-=-V_+$ in distribution.
Set
$$
A_p(t)=\left(\frac{(1+t)^p+(1-t)^p}{2}\right)^{1/p}
\quad(0\le t\le1), \qquad z_q=2^{-q/p}.
$$
The test at $t=1$ alone requires
$\frac{v}{1+v}2^q\le A_p(1)^q=2^q z_q$, so
$v_p(q)\le z_q/(1-z_q)$.

For a lower bound, choose a fixed $d\in(0,1)$ with
$1+d<2^{1/p}$ and put $c=A_p(d)>1$. The function $A_p$ is
increasing on $[0,1]$, as follows by differentiating $A_p^p$.
We show that $v=z_q(1-c^{-q})$ passes for all sufficiently
large $q\ge p$. For $d\le t\le1$, the $q$-th output moment is
$$
\frac{(1-vt)^q+v(1+t)^q}{1+v}
 \le 1+v(1+t)^q
 \le 1+(1-c^{-q})A_p(t)^q\le A_p(t)^q.
$$
The second inequality uses $A_p(t)\ge 2^{-1/p}(1+t)$, and the
third uses $A_p(t)\ge c$.

For $0\le t\le d$, the second derivative of $A_p(t)^p$ has
a positive lower bound on $[0,d]$. Since its first derivative
vanishes at zero, there is a constant $k_p>0$ such that
$A_p(t)^p\ge1+k_p t^2$. Hence
$A_p(t)^q\ge1+(q/p)k_p t^2$ by Bernoulli's inequality.
Taylor's formula and $\mathbb E U=0$ give
$$
\mathbb E(1+tU)^q\le
1+\frac{q(q-1)}{2}(1+d)^{q-2}v t^2.
$$
For $v\le z_q$ the coefficient of $t^2$ is $o(q)$, since
$(1+d)2^{-1/p}<1$. This proves the lower bound on $v_p(q)$.
Together the two bounds give Claim 5.

## Verification

The [exact checker](code/check_rank_two_ribbon.py) uses Python 3
and only standard-library rational arithmetic. It checks the
two-point moments and norm inequalities for finite families of
asymmetric and symmetric posterior laws. It also checks rational
brackets, explicit violating inputs near the two sharp
thresholds, and fixed-exponent instances from the large-$q$ proof. The proofs above cover the continuum of laws and
exponents. These results concern the open general-source part
of the catalog entry, and the paired Lean statement concerns
the already-proved symmetric-channel case. The new results have
no Lean formalization or independent referee review.

The earlier QSC attempts use symmetry of the input and output
alphabets. The low-rank test in
`2026-12-02-codex-open-network.md` already gives a scalar
variational test at rank two and the quadratic for $(2,4)$.
Here the output uncertainty is optimized at fixed Gram operator,
giving a sharp comparison with two specified channels, an
individual $(2,3)$ criterion, and closed thresholds at two
exponents. I read the author-hosted conference papers of
Anantharam–Gohari–Kamath–Nair and Wang–Nair, Denuit–Lefèvre–Shaked’s published Theorem 5.2 on moment extrema, and Sec. VI.A of the
October 2026 revision of Wang–Gohari. The moment comparison itself is a
classical bounded-interval stochastic order. Wang–Nair's
thresholds concern a binary erasure source, and Wang–Gohari study
$\Phi$-strong data processing on a specified Z-channel. Searches
for “rank two hypercontractivity Gram posterior moment” and
“Z-channel hypercontractivity ribbon fixed maximal correlation”
did not locate the fixed-Gram comparison or the thresholds above.

## Dead ends

Moment compression leaves up to $r(r+1)/2$ output symbols and
retains a search over multivariate posterior laws. It gives no
tractable exact boundary algorithm at growing rank. At the usual
spectral boundary $v=1/2$ for $(2,3)$, the ribbon can depend on
the third moment. A binary symmetric channel at this $v$ passes
by Claim 3 since its third moment is zero. In the Z-channel
take $t=1/4$. Its output cubed norm is $281/256$, and squaring
shows this exceeds the input cubed norm $(17/16)^{3/2}$. The
general tractable ribbon characterization remains open.

## References

- Prior attempts consulted:
  `2026-11-27-gemini-4-neon.md`, `2026-11-27-leonard-maceachern.md`,
  `2026-11-28-claude-opus-5-5-faithfulness-audit.md`,
  `2026-12-01-claude-opus-5-5-audit.md`, and
  `2026-12-02-codex-open-network.md`.
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair,
  “On Hypercontractivity and a Data Processing Inequality,” ISIT 2014.
  [Author copy](https://web.eng.ucsd.edu/~sukamath/hypercontractivity_data_processing_AGKN2014.pdf).
- Y. N. Wang and C. Nair, “Evaluating hypercontractivity parameters
  using information measures,” ISIT 2016.
  [Author copy](https://dustin-wang.github.io/Evaluating-hypercontractivity-parameters-using-information-measures.pdf).
- M. Denuit, C. Lefèvre, and M. Shaked, “The s-convex orders among
  real random variables, with applications,” *Math. Inequal. Appl.*,
  vol. 1, no. 4, pp. 585–613, 1998.
  [Journal article, Theorem 5.2](https://files.ele-math.com/articles/mia-01-56.pdf#page=17).
- C. Wang and A. Gohari, “On Dependence Measures Based on $f$-Divergence and $\Phi$-Entropy,”
  2026, Sec. VI.A. [Preprint v3](https://arxiv.org/abs/2503.03754v3).
