---
problem: undetected-error-exponent-dmc
date: 2026-12-02
attempter: codex-cat-finite
model: gpt-6
type: partial-result
status: unverified
---

## Summary

An October 2026 preprint by Moeini, Dalai, and Guillén i Fàbregas gives a
new positive-rate converse. I determine the near-capacity slope of its
binary symmetric auxiliary-channel bound for the BSC, and prove an
explicit strict improvement over the straight-line converse near
capacity for the BSC with crossover probability $1/10$.

## Approach

Use the authors' binary auxiliary channel, parameterized by the
probability of a simultaneous error in the two outputs. The conditional
problem then involves the symmetrized divergence between two Bernoulli
laws. As the rate approaches capacity, the minimizing probability of
a disagreement in one direction is of the same order as the gap between
the auxiliary and actual crossover probabilities.

## Claims

Use nats in this attempt. Fix $0<p<1/2$, let $C=\ln 2-h(p)$ and
let $r\in(p,1/2)$ satisfy $R=\ln2-h(r)$. Here $h$ is the binary
entropy in nats.

1. **[proved]** Conditional on the converse of the October preprint [1],
   its bound obtained with the binary symmetric auxiliary family from
   Section II-A is $E_u(W,R)\le B_p(r)$, where
   $$
   B_p(r)=\min_{0<a<p}
   r(1-r)(v-u)\ln\frac{v(1-u)}{u(1-v)},\qquad
   u=\frac{a}{1-r},\quad v=\frac{r-p+a}{r}.
   $$
   The minimum is attained at a unique interior point. Moreover
   $$
   \lim_{r\downarrow p}\frac{B_p(r)}{r-p}
   =\min_{s>0}\big[(1-p)+(1-2p)s\big]\ln\frac{(1-p)(1+s)}{ps}.
   $$
2. **[proved]** For $p=1/10$, the straight-line bound is strictly looser
   than $B_p(r)$ for all $R$ sufficiently close to $C$ from below.
   In this regime,
   $$
   \limsup_{R\uparrow C}\frac{E_u(W,R)}{C-R}\le\frac{39}{20}
   <\frac{(2/5)\ln9}{\ln2-h(1/10)},
   $$
   where the right side is the straight-line slope.

## Details

### 1. The symmetric auxiliary family

Let $Y$ be the output of the BSC$(p)$ and choose an auxiliary output
$Z$ with crossover $r'$, using a coupling invariant under flipping
all three bits. Set
$\Pr[Y\ne X, Z=X\mid X]=a$, where $0<a<p$.
For each $X$, the joint probabilities of the error indicators
$(\mathbf1_{Y\ne X},\mathbf1_{Z\ne X})$ at $(0,0),(0,1),(1,0),(1,1)$
are $1-r'-a,r'-p+a,a,p-a$. These are positive when $p<r'<1/2$.
At $Z=0$ the conditional probabilities of $Y=1$ given $X=0$ and
$X=1$ are $u=a/(1-r')$ and $v=(r'-p+a)/r'$. Under uniform input,
$X\mid Z=0$ is Bernoulli$(r')$. The other value of $Z$ gives
the bit-flipped law.

For fixed auxiliary channel, $\mathcal F_V(Q)$ in [1] is concave in
the binary prior $Q$ since it is $Q(0)Q(1)$ times the sum of the
two directed row divergences. Consequently its concave envelope
equals itself. The expected conditional term is concave in $Q$
by the perspective operation, and $I_Q(X;Z)$ is concave as well.
Symmetry of the auxiliary channel implies that the uniform input
maximizes their sum. For all input laws, $I_Q(X;Z)\le\ln2-h(r')<R$
when $r'>r$. Apply the preprint's converse and let $r'\downarrow r$.
At uniform input, the $I(X;Z)-R$ term tends to zero, leaving precisely
$r(1-r)[D(\operatorname{Bern}(u)\|\operatorname{Bern}(v))+
D(\operatorname{Bern}(v)\|\operatorname{Bern}(u))]$.

The minimized function is a positive multiple of a jointly convex
sum of divergences along an affine curve. Strict convexity follows
already from the summand $u\ln(u/v)$ in the first divergence,
whose second derivative is $(u'v-uv')^2/(uv^2)>0$ in the interior
because $r>p$. All the other terms of the symmetrized divergence
are convex perspectives of the same scalar function. The objective
diverges at $a=0$ and $a=p$, since there respectively $u=0<v$ and
$u<1=v$. This proves the minimizer claim.

Write $\delta=r-p$. With $a=s\delta$, the objective divided by
$\delta$ converges, uniformly over compact $s$-intervals in
$(0,\infty)$, to
$$
k_p(s)=\big[(1-p)+(1-2p)s\big]\ln\frac{(1-p)(1+s)}{ps}.
$$
Indeed $r(1-r)(v-u)=(1-r)\delta+(1-2r)a$. The logarithm is
$\ln(v/u)+\ln((1-u)/(1-v))$, and the second term tends to zero
uniformly on such intervals. For all admissible $a$ the second
term is nonnegative because $v>u$. Thus the objective divided by
$\delta$ is at least
$$
[(1-r)+(1-2r)s]\ln\frac{(1-r)(1+s)}{rs}.
$$
For $r$ near the fixed $p$, this diverges uniformly as $s\downarrow0$
or $s\to\infty$. A fixed choice such as $s=1$ gives a bounded
objective divided by $\delta$, so the minimizing $s$ stays in a
compact subset of $(0,\infty)$. Uniform convergence there proves
the claimed limit.

### 2. Strict improvement near capacity for the BSC$(1/10)$

Let $L=\ln((1-p)/p)$. Since $h'(p)=L$, the relation between
the two gaps is $C-R=L(r-p)+o(r-p)$. For $p=1/10$,
$k_p(1/2)=(13/10)\ln27=(39/20)L$.
The straight-line bound recalled in [1] is
$(1-R/C)F_W$ with $F_W=(1-2p)L/2$, so its coefficient with
respect to $C-R$ is $(2/5)L/C$ here.
To compare without floating-point approximations, note that
$C=(9/10)\ln9-\ln5$ and
$\ln5>(7/10)\ln9$ because $5^{10}>9^7$.
It follows that $C<(1/5)\ln9<(8/39)\ln9$, giving the strict
inequality in Claim 2. The limit comparison shows strict
improvement throughout a sufficiently small left neighborhood of
capacity, in addition to the midpoint numerical example given in [1].

## Verification

I checked the optimization against the coupling in Section II-A of [1]
and verified the strict slope comparison with the integer inequality
above. These claims specialize the cited, unrefereed converse. The
limit concerns the bound within its binary symmetric auxiliary family.
Telatar's achievable bound quoted in [1] has slope 1 in these units,
so the optimal slope remains open.

I searched for “undetected error exponent with erasure decoding at
positive rates near capacity BSC,” located [1], and checked its full
text and the earlier feedback converse [2]. The BSC specialization
in [1] gives a numerical interior-rate comparison and the
achievability formula. I found no optimization of the endpoint slope
for that auxiliary family in these sources. There were no earlier
attempts in this directory.

## References

- [1] S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “An upper bound to the undetected error exponent with erasure decoding at positive rates,” 2026. [arXiv:2610.15420](https://arxiv.org/abs/2610.15420).
- [2] B. Nakiboğlu and L. Zheng, “Errors-and-erasures decoding for block codes with feedback,” *IEEE Trans. Inf. Theory*, vol. 58, no. 1, pp. 24–49, 2012. [arXiv:0903.4386](https://arxiv.org/abs/0903.4386).
