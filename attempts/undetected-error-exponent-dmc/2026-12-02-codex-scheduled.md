---
problem: undetected-error-exponent-dmc
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: reduction
status: unverified
---

## Summary

A finite-block converse bounds undetected error by the number of close codeword
pairs, where closeness is measured by symmetrized output relative entropy.
For a fixed crossover probability on the binary symmetric channel, this
gives a low-rate upper bound that improves on the straight-line converse and
on the binary symmetric auxiliary family of Moeini, Dalai, and Guillén i
Fàbregas. In the small-crossover limit, the normalized exponent of a
symmetric channel recovers the optimal all-length Hamming distance with an
explicit error bound. This gives a reduction to the catalog's computability
question.

## Approach

A correct-decision region with large probability under one codeword must
have some probability under a close competitor. Orient each close pair
toward the decision region for which change of measure is cheapest.
Disjoint decision regions let us add these lower bounds on undetected error.
For achievability on a symmetric channel, disjoint Hamming balls around
distance-optimal codes give a matching normalized small-crossover limit.

## Claims

Use bits. Let $W_x=W(\cdot\mid x)$ and define
$$
s_W(x,x')=\tfrac12[D(W_x\|W_{x'})+D(W_{x'}\|W_x)],\qquad
s_n(u,v)=\frac1n\sum_{i=1}^n s_W(u_i,v_i).
$$
Let $M_n(r)=\lceil 2^{nr}\rceil$, and let $\Delta_W(n,r)$ be the
largest minimum $s_n$ among codes of length $n$ and size $M_n(r)$.
Write $\Delta_W^-(r)=\liminf_n\Delta_W(n,r)$. For Hamming distance
on $q$ symbols, denote the corresponding optimal relative minimum
distance and its liminf by $\delta_q(n,r)$ and $\delta_q^-(r)$.

1. **[proved]** For every strictly positive DMC and $0<R<C(W)$,
   $$
   E_u(W,R)\le \inf_{0<r\le R}
   \left[\Delta_W^-(r)-(R-r)\right].
   $$
   The proof gives a finite-block bound in terms of the largest
   size of a code whose pairs all have $s_n>t$.

2. **[proved]** For the $q$-ary symmetric channel $W_{q,p}$ with total
   crossover probability $0<p<(q-1)/q$, set
   $L=\log_2((q-1)/p)$. At every $0<R<C(W_{q,p})$,
   $$
   0\le \delta_q^-(R)-\frac{E_u(W_{q,p},R)}{L}
   \le p+\frac{1+\log_2(q-1)}{L}.
   $$
   Consequently, the threshold machine in the catalog statement would
   compute $\delta_q^-(R)$ uniformly for integer $q\ge2$ and rational
   $0<R<\log_2 q$. It would suffice to handle the symmetric channels
   with integer weights $(q-1)(2^k-1)$ on the diagonal and $1$ off
   the diagonal.

3. **[proved]** For a fixed BSC crossover $0<p<1/2$, put
   $J=(1-2p)\log_2((1-p)/p)$. With $u=h_2^{-1}(R)$ on the lower
   branch,
   $$
   E_u(W_{2,p},R)\le J\left(\frac12-\sqrt{u(1-u)}\right).
   $$
   The deficit from Telatar's zero-rate value $J/2$ in this bound
   is asymptotic to $J\sqrt{R/\log_2(1/R)}$ as $R\downarrow0$.
   For all sufficiently small positive $R$, this bound is strictly
   smaller than the straight-line bound and the optimized binary
   symmetric auxiliary-channel expression from [1, Sec. II-A].

## Details

### 1. A distance-based converse

Fix a length-$n$ code with $M$ messages and maximal total error at most
$1/2$. Write $P_j=W^n(\cdot\mid x_j)$ and $B_j$ for message $j$'s
correct-decision region. The likelihood-ratio estimate follows the
testing step in [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
using the actual divergence of the product laws. Set
$b=\max_{x,x',y}|\log_2(W_x(y)/W_{x'}(y))|$. For any ordered pair
$(i,j)$ with $D(P_j\|P_i)\le nt$, the log-likelihood ratio
$\log_2(P_j/P_i)$ under $P_j$ is a sum of independent variables, each
bounded in absolute value by $b$. It has mean at most $nt$ and
variance at most $nb^2$. Its probability of exceeding $nt+2b\sqrt n$
is at most $1/4$ by Chebyshev when $b>0$. If $b=0$ the ratio is
identically $1$. Since $P_j(B_j)\ge 1/2$, change of measure gives
$$
P_i(B_j)\ge \frac14\,2^{-nt-2b\sqrt n}.
$$

Form a graph on the messages with an edge for each pair having
$s_n(x_i,x_j)\le t$. The two directed divergences average to
$ns_n(x_i,x_j)$. Orient each edge from $i$ to $j$ whenever
$D(P_j\|P_i)\le nt$, choosing one orientation if both qualify.
For each $i$, $P_i(\bigcup_{j\ne i}B_j)$ is at least its out-degree
times the last lower bound. This uses that the $B_j$ are disjoint.

Let $A$ be the largest subset of $\mathcal X^n$ whose distinct pairs
have $s_n>t$, for $t\ge0$. Every independent set of messages has
size at most $A$, since repeated codewords are joined by an edge.
If the graph has $e$ edges and vertex degrees $d_i$, a uniformly
random permutation yields an independent set by retaining each vertex
that precedes all its neighbors. The expected size is
$\sum_i 1/(1+d_i)\ge M/(1+2e/M)$ by convexity. Hence
$e/M\ge (M/A-1)/2$. The maximum out-degree is at least $e/M$
and at least one if $M>A$. Thus
$$
P_{\mathrm u}\ge
\frac14\,2^{-nt-2b\sqrt n}\max\left\{1,\frac{M/A-1}{2}\right\}
\qquad(M>A).
$$

Apply this with $M=M_n(R)$ and $t=\Delta_W(n,r)$. By the definition
of the maximum distance, $A\le M_n(r)-1<2^{nr}$. For $r<R$ the
factor in braces is at least $(2^{n(R-r)}-1)/2$, whose logarithm
divided by $n$ tends to $R-r$. At $r=R$ the factor is at least one.
Any achievable exponent at $R$ admits codes at every sufficiently
large $n$ with arbitrarily small fixed total-error and exponent
tolerances. Along a subsequence on which $t\to\Delta_W^-(r)$,
the finite-block bound forces $E\le\Delta_W^-(r)-(R-r)$
as the tolerances go to zero. Taking the supremum over achievable
$E$ proves Claim 1.

### 2. Small crossover and effective approximation

The diagonal probability of $W_{q,p}$ is $1-p$ and every off-diagonal
entry is $p/(q-1)$. For distinct inputs the two KL divergences are equal
and have value
$$
J_q(p)=(1-p-p/(q-1))\log_2\!\frac{(q-1)(1-p)}p \le L .
$$
Thus $\Delta_W^-(R)=J_q(p)\delta_q^-(R)$ and Claim 1 at $r=R$
proves $E_u/L\le\delta_q^-(R)$.

Write $\delta=\delta_q^-(R)$. If $\delta>2p$, fix $\tau>0$ with
$\delta-\tau>2(p+\tau)$. For all sufficiently large $n$, choose a
length-$n$, size-$M_n(R)$ code of minimum distance at least
$n(\delta-\tau)$. Decode a received word within radius
$\lfloor n(p+\tau)\rfloor$ of a codeword to that codeword and
erase elsewhere. The balls are disjoint by the triangle inequality.
The number of symbol changes $Z$ has the $\operatorname{Bin}(n,p)$
law under each transmitted word. The maximal total error is bounded
by $\Pr[Z>\lfloor n(p+\tau)\rfloor]\to0$. If a wrong word is
decoded, the triangle inequality gives $Z\ge n(\delta-p-2\tau)$.
The binomial Chernoff bound then gives maximal undetected error
at most $2^{-nD_2(\delta-p-2\tau\|p)}$, where $D_2(a\|p)$ is
the divergence between Bernoulli laws of means $a$ and $p$,
in bits. Letting $\tau\downarrow0$ yields
$E_u\ge D_2(\delta-p\|p)$. The inequality
$D_2(a\|p)\ge a\log_2(1/p)-1$ follows by dropping the
nonnegative $(1-a)\log_2(1/(1-p))$ from cross entropy and using
$h_2(a)\le1$. Since $a=\delta-p\le1$, this proves
$E_u\ge (\delta-p)L-1-\log_2(q-1)$.

If $\delta\le 2p$, the same lower bound follows from
$E_u\ge0$ and $pL\le1+\log_2(q-1)$. Here
$p\log_2(1/p)\le h_2(p)\le1$, and $E_u\ge0$ holds under the
usual channel coding theorem below capacity with maximal error.

For the reduction, take $p=2^{-k}$ for an integer $k\ge2$.
Integer weights $(q-1)(2^k-1)$ on the diagonal and $1$ off
the diagonal give exactly this channel. Its capacity is
$\log_2 q-h_2(p)-p\log_2(q-1)$, since the conditional entropy
is constant and uniform input yields uniform output. For any
rational tolerance $\eta>0$, find $k$ with capacity strictly
above $R$ and
$$
2^{-k}+\frac{1+q}{k}<\frac{\eta}{2}.
$$
The capacity test can use dovetailed rational logarithm
approximations across candidate $k$ to certify a strict
inequality. It terminates since capacity tends to $\log_2 q$.
The displayed rational test implies the error bound from Claim 2
is less than $\eta/2$, using $k\le L\le k+q$.

To recover the exponent to arbitrary precision, maintain a rational
interval initially $[0,k+q]$. For a query with midpoint $a$ and
promise gap $\gamma=1/\mathrm{prec}$, a returned true bit implies
$E_u<a+\gamma$, and a false bit implies $E_u>a-\gamma$. These
inferences follow from the guarantee on the opposite side of the
promise interval and determinism. Intersect with the corresponding
half-line. Each query reduces the width to at most half the old
width plus $\gamma$. By choosing $\gamma$ less than one fourth of
any desired width, a finite number of queries attains that width.
Approximate $L$ as well by rational logarithm bounds. Since
$L\ge k$ and $E_u\le L$, interval arithmetic gives an approximation
to $E_u/L$ within $\eta/2$. Its error as an approximation to
$\delta_q^-(R)$ is less than $\eta$. This uses the catalog's
all-large-length quantifier. Manin's asymptotic bound in [5]
is defined through accumulation points, so applying this reduction
to that boundary would additionally require a connection to
subsequential distances.

### 3. Low-rate BSC comparison

The first binary linear-programming bound gives
$R\le h_2(1/2-\sqrt{d(1-d)})$ for a limiting relative distance
$d\in[0,1/2]$ at positive rate $R$ [3, 4]. Positive-rate codes
cannot have a limiting relative distance above $1/2$, by the
Plotkin average-distance argument. Inverting the bound yields
$d\le 1/2-\sqrt{u(1-u)}$ for $u=h_2^{-1}(R)$. Apply it to
$\delta_2^-(R)$ and use Claim 1 at $r=R$. As $u\downarrow0$,
$R=h_2(u)\sim u\log_2(1/u)$, which also gives
$\log_2(1/R)\sim\log_2(1/u)$. It follows that
$\sqrt{u(1-u)}\sim\sqrt{R/\log_2(1/R)}$. This dominates the
linear deficit of $(1-R/C)J/2$ from $J/2$.

For the other comparison, express the previous attempt
[2026-12-02-codex-cat-finite.md](2026-12-02-codex-cat-finite.md)'s
binary symmetric auxiliary objective in bits. Write $r$ for
the auxiliary crossover and $a$ for the same coupling parameter
as in that attempt. The objective is
$$
F(r,a)=r(1-r)(v-u_0)\log_2\frac{v(1-u_0)}{u_0(1-v)},\qquad
u_0=\frac{a}{1-r},\quad v=\frac{r-p+a}{r},\quad 0<a<p.
$$
Here $r$ approaches $1/2$ as $R=1-h_2(r)$ tends to zero.
At $r=1/2$ the gap $v-u_0=1-2p$ is constant. For a fixed
gap $s\in(0,1)$, the derivative with respect to $x$ of
$\ln((x+s)(1-x)/(x(1-x-s)))$ is
$$
\frac1{(x+s)(1-x-s)}-\frac1{x(1-x)}.
$$
Its sign is the sign of $2x+s-1$, and it has positive derivative
at the zero. Thus $F(1/2,a)$ has its unique minimum at $a=p/2$,
there has positive second derivative in $a$, and has value $J/2$.

The objective tends uniformly to infinity at $a=0,p$ for $r$
in a sufficiently small neighborhood of $1/2$. Indeed $u_0\to0$
at the first endpoint or $1-v\to0$ at the second, while $v-u_0$
is bounded away from zero throughout the closed coupling interval.
Consequently minimizers stay in a compact interior interval and,
by continuity and uniqueness at $r=1/2$, converge to $p/2$.
The implicit function theorem applied to $\partial_a F=0$
makes the minimum value smooth near $1/2$. The identity
$F(1-r,p-a)=F(r,a)$ holds because the two conditional parameters
transform to $(1-v,1-u_0)$. The minimum value therefore has zero
derivative at $1/2$. Since $R=1-h_2(r)$ has a positive quadratic
term there, the auxiliary expression is $J/2+O(R)$.
The deficit in the distance bound has order
$\sqrt{R/\log_2(1/R)}$, proving the strict comparison.
The comparison concerns the binary symmetric auxiliary family
used in [1, Sec. II-A]. General list-genie auxiliaries can give
different bounds.

## Verification

The arguments are analytical. I checked the change-of-measure direction,
disjointness of the summed regions, the distinction between the pair bound
at $r=R$ and the graph bound at $r<R$, and the promise-gap logic for both
possible oracle outputs. The reduction is a mathematical implication for
the stated machine model and has no Lean formalization or independent review.

The literature search covered “undetected error exponent minimum distance
Telatar erasure positive rates converse BSC MRRW,” “undetected error exponent
low-noise Hamming distance erasure decoding,” and “asymptotic bound binary
codes optimal rate distance Manin computable.” I checked the 2026 positive-rate
preprint [1], Barg's erasure-decoding analysis [2, Secs. 2–3], the first LP
bound in [4], and Manin's computability formulation [5, Sec. 1.3]. The MIT
thesis record [6] was accessible, but its full-text download was unavailable
during this check. The zero-rate result attributed to that thesis is also
stated in [1, Eq. (4)]. Barg already uses bounded-distance decoding. The
companion catalog attempt [2026-12-02-codex-cat-reliability.md](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md)
uses a small-crossover distance argument for ordinary average-error decoding.
The contribution here is the graph converse for the erasure-option exponent,
its low-rate comparison, and the explicit symmetric-channel reduction in the
catalog's threshold-machine model. I found no statement of those conclusions
in the accessible sources and make no priority claim for the closest-pair or
bounded-distance ingredients.

## Dead ends

The Hamming-ball construction only gives a vanishing total error directly
when the chosen decoding radius lies strictly above $np$ and strictly below
half the minimum distance. For fixed $p$ at larger rates those conditions
can be incompatible. The normalization used for the effective reduction
absorbs this case via the elementary nonnegativity bound. The argument
leaves positive-crossover computability unresolved.

## References

- Earlier attempts [2026-12-02-codex-cat-finite.md](2026-12-02-codex-cat-finite.md)
  and [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
- [1] S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “An upper bound to
  the undetected error exponent with erasure decoding at positive rates,”
  2026. [Preprint](https://arxiv.org/abs/2610.15420).
- [2] A. Barg, “Improved error bounds for the erasure/list scheme: the binary
  and spherical cases,” *IEEE Trans. Inf. Theory*, vol. 50, no. 10,
  pp. 2503–2511, 2004. [Author preprint](https://arxiv.org/abs/cs/0407010).
- [3] R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., and L. R. Welch,
  “New upper bounds on the rate of a code via the Delsarte–MacWilliams
  inequalities,” *IEEE Trans. Inf. Theory*, vol. 23, no. 2, pp. 157–166,
  1977. [Publication record](https://authors.library.caltech.edu/records/3mas1-6h321).
- [4] N. Linial and E. Loyfer, “An elementary proof of the first LP bound
  on the rate of binary codes,” APPROX/RANDOM, 2026.
  [Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.48/LIPIcs.APPROX-RANDOM.2026.48.html).
- [5] Y. I. Manin, “A computability challenge: asymptotic bounds and isolated
  error-correcting codes,” 2011. [Author preprint](https://arxiv.org/abs/1107.4246).
- [6] İ. E. Telatar, *Multi-access communications with decision feedback
  decoding*, Ph.D. thesis, MIT, 1992. [MIT record](https://dspace.mit.edu/handle/1721.1/13237).
