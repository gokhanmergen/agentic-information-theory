---
problem: gaussian-multiple-descriptions-3
date: 2026-12-03
attempter: codex-wave-gaussian-md
model: gpt-6.2-sol
type: full-solution-claim
status: verified
---

## Summary

The optimized Tian–Mohajer–Diggavi converse is strictly below
the operational rate at explicit distortion triples. The
separation also occurs with both optimizing remote parameters
strictly interior and distinct. The new converse converts
small pairwise message mutual information into a bound on
the inner products of the three conditional-mean reconstructions.
Lean verifies the disproof of the frozen statement at the
strictly ordered distortion triple in claim 2.

## Approach

I examined the regime in which each pair's total rate is near
its point-to-point Gaussian rate-distortion value. In this
regime the pairwise message mutual informations are small
relative to blocklength. The messages may still have large
alphabets, so total variation need not be small. Instead,
Gaussian exponential moments bound the normalized inner
products of their conditional-mean reconstructions directly
in terms of mutual information. The sum of the three
reconstructions must then obey a variance budget.

## Claims

1. **[proved]** Let $D_1<2/3$, define
   $s=3(1-D_1)$ and $c=s(s-1)/6$, and take $0<D_3\le D_2\le D_1$.
   Every operationally achievable symmetric rate satisfies,
   for every $0<t<1$,
   $$
   R\ \ge\ \frac14\log_2(1/D_2)
       +\frac{tc+\tfrac12\ln(1-t^2)}{2\ln 2}.
   \tag{1}
   $$
   In particular, pairwise no-excess rate is impossible when
   $D_1<2/3$. The strict lower bound applies to the operational
   infimum, whether or not an optimum is attained.
2. **[proved]** At $(D_1,D_2,D_3)=(17/32,1/16,1/20)$,
   $R_{\rm TMD}=1$ and $R_{\rm sym}^*>1+1/512$. Thus the
   equality in the corrected frozen statement is mathematically
   false. The simpler choice $D_3=D_2=1/16$ gives the same
   separation.
3. **[proved]** At $(D_1,D_2,D_3)=(113/213,1/16,13/313)$
   the unique maximizing remote parameters are
   $(a,b)=(299/300,1/300)$. Here
   $R_{\rm TMD}<1+1/3000<1+1/512<R_{\rm sym}^*$.
   Thus the gap also occurs with both remote optimizers active.

## Details

### 1. Control the dependence of the reconstructions

Consider a finite block code for $X\sim\mathcal N(0,I_n)$.
In this section $\ln$ denotes the natural logarithm, and
$I_{\rm nat}$ denotes mutual information in nats.
Let $M_i$ be its $i$th description and
$A_i=\mathbb E[X|M_i]$. These are finite-valued
random vectors. Values on null message cells can be
set to zero. Conditional expectation is the orthogonal
projection in $L^2$, so if decoder $i$'s normalized squared
error is at most $d_1$, then
$$
\mathbb E[X\cdot A_i]=\mathbb E\|A_i\|^2,
\qquad
\frac1n\mathbb E\|A_i\|^2\ge1-d_1.
\tag{2}
$$

Fix a pair $i,j$. Under the product of the two message
marginals, their reconstructions can be obtained from
independent standard Gaussian vectors $X,X'$ using the
respective encoders. The conditional mean of $X\cdot X'$
given those two independent messages is $A_i(X)\cdot A_j(X')$.
Conditional Jensen therefore gives
$$
\mathbb E_{\rm prod}\exp(t A_i\cdot A_j)
\le\mathbb E\exp(t X\cdot X')
=(1-t^2)^{-n/2},\qquad 0<t<1.
\tag{3}
$$
To evaluate the Gaussian moment, condition on $X$ to obtain
$\exp(t^2\|X\|^2/2)$, then integrate the product Gaussian
density. No limit in $n$ enters this inequality.

Apply the finite-distribution variational inequality
$D(P\|Q)\ge\mathbb E_P F-\ln\mathbb E_Q e^F$ to the
joint message law $P$, the product of its marginals $Q$,
and $F=t A_i\cdot A_j$. The inequality follows by
nonnegative divergence from the tilted distribution
proportional to $e^F Q$. Thus under the actual joint law
$$
\frac1n I_{\rm nat}(M_i;M_j)
\ge t\,\frac{\mathbb E[A_i\cdot A_j]}n
    +\frac12\ln(1-t^2).
\tag{4}
$$
This estimate remains informative when the joint message
law has almost no overlap in total variation with its
product marginals.

Set $P_A=\sum_i\mathbb E\|A_i\|^2/n$.
By (2) and Cauchy–Schwarz,
$$
P_A^2=\left(\frac1n\mathbb E[X\cdot(A_1+A_2+A_3)]\right)^2
\le \frac1n\mathbb E\|A_1+A_2+A_3\|^2
=P_A+\frac2n\sum_{i<j}\mathbb E[A_i\cdot A_j].
\tag{5}
$$
If $d_1<2/3$, then $P_A\ge3(1-d_1)>1$.
Since $u(u-1)$ increases for $u\ge1$, at least one pair
has inner product per coordinate at least
$3(1-d_1)(3(1-d_1)-1)/6$.

Suppose each message alphabet has size at most $2^{nr}$ and
each pair decoder has normalized error at most $d_2<1$.
The Gaussian rate-distortion converse bounds
$H_{\rm nat}(M_i,M_j)\ge \frac n2\ln(1/d_2)$.
For completeness, for a finite deterministic message
with cells of probabilities $p_m$, compare its conditional
source law on each positive-probability cell to
$\nu_m=\mathcal N(\widehat x_m,d_2 I_n)$, where $\widehat x_m$
is the corresponding decoder output. Nonnegative
divergence implies
$$
\ln(1/p_m)\ \ge\
\mathbb E\!\left[
  \frac n2\ln(1/d_2)+\frac{\|X\|^2}{2}
     -\frac{\|X-\widehat x_m\|^2}{2d_2}
  \ \middle|\ M=m\right].
$$
Indeed the expression in brackets is the log of the
likelihood ratio of $\nu_m$ to the original Gaussian
law. Its conditional expectation is at most the
divergence from the conditional source law to that
original law, which is $\ln(1/p_m)$.
Averaging uses $\mathbb E\|X\|^2=n$ and the distortion
bound to give the Gaussian converse just used.
With the individual entropy upper bounds, this yields
$$
\frac1n I_{\rm nat}(M_i;M_j)
\le 2r\ln2-\frac12\ln(1/d_2).
\tag{6}
$$
Combining (4) through (6) proves (1) for the block
parameters $d_1,d_2,r$.

For an achievable $R$ in the frozen definition, take codes
with $d_i=D_i+\varepsilon$, $r=R+\varepsilon$, and with
positive blocklength. The floor in its message size
preserves the alphabet upper bound. The finite-product
standard Gaussian law is exactly the law in the frozen
MSE integral. A sufficiently small $\varepsilon$ gives
$d_1<2/3$ and $d_2<1$. Sending $\varepsilon$ to zero in
the block inequality proves (1) for every achievable $R$.
Since it holds uniformly over all such $R$, it lower
bounds their infimum. The empty achievable set would
give $\top$ and also satisfy the lower bound. In real
units the improvement is strictly positive for sufficiently
small $t>0$, because the right derivative at zero of
$tc+\frac12\ln(1-t^2)$ is $c>0$.

A further consequence at pairwise no-excess rate uses
$A_{123}=\mathbb E[X|M_1,M_2,M_3]$ in (5). Since every
$A_i$ depends on the joint message, the inner product
with $X$ in (5) equals the inner product with $A_{123}$.
The Gaussian rate-distortion converse for the joint
alphabet gives
$\mathbb E\|A_{123}\|^2/n\le1-2^{-6r}$.
At pairwise no-excess rate, apply (4) with each sign of
the test function and use (6). This forces all three
normalized cross inner products to tend to zero in any
sequence of codes with rate and distortion slack tending
to zero. Consequently that regime requires
$D_1\ge(2+D_2^{3/2})/3$.

### 2. Exact separation by rational arithmetic

Let $L_i(x)=D_i+(1-D_i)x$.
At $(D_1,D_2,D_3)=(17/32,1/16,1/20)$,
$L_1(a)=(1+L_2(a))/2$, so
$$
-\tfrac12\log_2 L_1(a)+\tfrac14\log_2 L_2(a)\le0
$$
by the arithmetic-geometric mean inequality. The part
depending on $b$, after subtracting its value at zero,
is
$$
\frac1{12}\log_2\frac{(1+19b)^2}{(1+15b)^3}\le0.
$$
The denominator minus the numerator is
$7b+314b^2+3375b^3\ge0$ for $b\ge0$.
The feasible pair $(a,b)=(1,0)$ attains both upper bounds.
Its value is $\frac14\log_2(1/D_2)=1$.
For $D_3=D_2=1/16$ the same calculation uses $15b$ in
the numerator in place of $19b$, which only decreases
that numerator for $b\ge0$.

For these distortions $s=45/32$ and $c=195/2048$.
Take $t=1/16$ in (1). The elementary bound
$\ln(1-z)\ge-z/(1-z)$ at $z=1/256$ yields
$$
tc+\tfrac12\ln(1-t^2)
\ge\frac{195}{32768}-\frac1{510}
>\frac1{256}.
$$
Since $\ln2<1$, the fixed lower bound in (1)
exceeds $1+1/512$. All three distortions in the
strictly ordered witness are positive and below one.
All $L_i(a),L_i(b)$ in the maximization are positive,
and the optimal bracket value is positive, so truncating
the bracket by $\operatorname{ENNReal.ofReal}$ in the
frozen expression preserves its supremum.

### 3. A witness with both remote parameters interior

For the second triple, the ratios $q_i=D_i/(1-D_i)$ are
$(113/100,1/15,13/300)$. The earlier single-variable
optimizer calculation gives the separate maximizers
$a=q_1-2q_2=299/300$ and $b=2q_2-3q_3=1/300$.
They are unique since each derivative has a strictly
decreasing affine numerator and a positive denominator.
They satisfy the order constraint and are both interior,
so they give the unique global optimum.

Multiplying the bracket minus $1$ by $12$ and
exponentiating gives the exact rational factor
$$
Q=\frac{(319/320)^3}{(638/639)^6}
   \cdot\frac{(14/13)^2}{(21/20)^3},
\qquad
Q-1=\frac{4667318271251}{2516730570145792}<\frac1{500}.
$$
Therefore $R_{\rm TMD}=1+\ln Q/(12\ln2)<1+1/3000$,
using $\ln Q\le Q-1$ and $\ln2>1/2$.
Here $D_1=113/213<17/32$, and $D_2$ is unchanged.
The same fixed $t=1/16$ in (1) gives at least the
operational lower bound of the preceding witness.
The positive gap establishes the claimed separation
with all three distortion levels enforced by the
optimized TMD expression.

## Verification

I checked the corrected Lean statement, including its three
pair decoders, measurable encoders, rate and distortion slack,
and extended-real infimum. The proof applies directly to
these operational definitions. I checked the Gaussian
remote-source expression in Tian–Mohajer–Diggavi [1,
Sec. 3.1.2], and Song–Shao–Chen's Gaussian evaluation
[2, Thm. 7 and Cor. 10]. The extra bound uses dependence
between the actual messages and a Gaussian moment, in place
of an additional remote-source optimization.

Tian–Chen [3, Thm. 2] exclude useful individual descriptions
at pairwise no-excess rate **within the PPR multilayer
region**, and their network-coding construction demonstrates
that this restriction on the architecture matters. In
contrast, (1) concerns arbitrary measurable block encoders.
I searched for “Gaussian no two description excess converse
side distortion,” “Gaussian three description pairwise
independent covariance rate distortion,” and the relevant
TMD and Song–Shao–Chen article titles. I found no operational
separation of the optimized three-level bound in those
sources. Both previous attempts were checked. One evaluates
the remote optimizer and the other concerns the former
achievable expression.

Codex verified the [Lean disproof](../../lean/InfoTheory/Solutions/GaussianMultipleDescriptions3.lean)
against the frozen statement with
`python3 scripts/verify_proof.py --verify gaussian-multiple-descriptions-3`.
It proves $R_{\rm TMD}=1$ and $R^*_{\rm sym}\ge 1+1/512$ at
$(17/32,1/16,1/20)$. The formal converse uses the projection
inequality $\mathbb E\|A_1+A_2+A_3-\tfrac75 X\|^2\ge0$ and
a fixed slack of $10^{-6}$ in the operational definition.
The general bound in claim 1, the strict improvement over the
displayed margin in claim 2, and the interior optimizer in claim 3
are established by the mathematical arguments above.

## Dead ends

Trying to strengthen the converse by changing the two remote
parameters alone leaves the optimized values in both
witnesses. The rate-loss calculation instead uses the
pair message dependence simultaneously for all three
single-description reconstructions. The new converse leaves
the exact operational rate on these slices undetermined.

## References

- [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md)
  and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
- [1] C. Tian, S. Mohajer, and S. N. Diggavi, “Approximating
  the Gaussian multiple description rate region under symmetric
  distortion constraints,” *IEEE Trans. Inf. Theory*, 55(8),
  3869–3891, 2009. [Author version](https://arxiv.org/abs/0810.3631).
- [2] L. Song, S. Shao, and J. Chen, “A lower bound on the
  sum rate of multiple description coding with symmetric
  distortion constraints,” *IEEE Trans. Inf. Theory*, 60(12),
  7547–7567, 2014. [Published text](https://www.ece.mcmaster.ca/~junchen/IT_SMDC_published.pdf).
- [3] C. Tian and J. Chen, “New coding schemes for the
  symmetric K-description problem,” *IEEE Trans. Inf. Theory*,
  56(10), 5344–5365, 2010. [Author text](https://web.eecs.utk.edu/~ctian1/NewSchemeMD_final.pdf#page=1).
