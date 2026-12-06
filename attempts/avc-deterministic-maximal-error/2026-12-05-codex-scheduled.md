---
problem: avc-deterministic-maximal-error
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Parallel arbitrarily varying channels (AVCs) whose row-hull graphs are disjoint
unions of cliques have a single-letter deterministic maximal-error capacity at
every ratio of channel uses. A scalar minimization characterizes when the
capacity is additive. One fully supported rational AVC of capacity zero
transmits one bit per use in parallel with an arbitrarily weak binary symmetric
channel. For every zero-capacity AVC and every rate strictly inside the
limiting parallel capacity, the required blocklength grows as the inverse
square of the auxiliary channel's signal amplitude.

## Approach

The exact-weight question in the frozen Lean statement requires both lower
and upper capacity approximations. The lower approximation in [1] and the
0–1 AVC reduction in [4, 6] leave the graph-capacity upper approximation as
an obstruction. I tried to tensorize the two constraints in the
constant-composition bounds of [5]. For clique components the combinatorial
constraint is the entropy of the component label, and both constraints
separate under independent inputs. For the blocklength result, the base
channel supplies a bounded list and the auxiliary channel distinguishes
its members.

## Claims

Use bits for rates, entropies and mutual information. For an AVC $W$, let
$K_x$ be the convex hull of its state rows at input $x$, and let $G_W$
join distinct inputs whose hulls intersect. Define
$$
J_W(P)=\min_{T(\cdot\mid x)\in K_x\ \forall x} I(P,T),
\qquad U(W)=\max_P J_W(P).
$$
When $G_W$ is a disjoint union of cliques, write $\pi_W$ for the
component map and $B_W(P)=H_P(\pi_W(X))$.

Let $C_r(W,V)$ be the maximum-error capacity of a common deterministic
encoder and decoder using $W$ $n$ times and $V$ $\lfloor rn\rfloor$ times,
in bits per use of $W$. The two state sequences range over the Cartesian
product of their respective sets, and outputs are conditionally independent
across all uses. Achievability uses the frozen all-large-blocklength and
$\lfloor 2^{nR}\rfloor$ conventions. Write $C(W)$ for unassisted capacity.

1. **[proved]** Suppose $G_W,G_V$ are disjoint unions of cliques. For every
   $r\ge0$,
   $$
   C_r(W,V)=\max_{P,Q}\min\{J_W(P)+rJ_V(Q),B_W(P)+rB_V(Q)\}.
   \tag{1}
   $$
   This capacity is uniformly computable on this class from exact rational
   channels and a rational use ratio.
2. **[proved]** Under the assumptions of Claim 1, define
   $F_W(\lambda)=\max_P[\lambda J_W(P)+(1-\lambda)B_W(P)]$, and similarly
   for $V$. Then
   $$
   C_r(W,V)=\min_{\lambda\in[0,1]}[F_W(\lambda)+rF_V(\lambda)].
   \tag{2}
   $$
   For $r>0$, $C_r(W,V)=C(W)+rC(V)$ exactly when $F_W,F_V$ have a common
   minimizer.
3. **[proved]** Suppose $C(W)=0$ and $V$ is an ordinary DMC with $q$ distinct
   rows and a capacity-achieving input law uniform on one representative of
   each distinct row. Then
   $$
   C_r(W,V)=\min\{U(W)+rC(V),r\log_2 q\}.
   \tag{3}
   $$
   For any fixed such $V$, any $r\ge0$ and $m\ge2$, the supremum of
   $C_r(W,V)-rC(V)$ over zero-capacity $m$-input AVCs $W$ is
   $\min\{\log_2(m/2),r(\log_2 q-C(V))\}$. The same supremum holds over
   fully supported rational $W$. There is one fully supported rational
   five-input $W$ with $C(W)=0$ and $C_1(W,\operatorname{BSC}((1-t)/2))=1$
   for every $0<t<1$. The capacity at $t=0$ is zero.
4. **[proved]** Let $C(W)=0$, $q\ge2$, $r>0$ and
   $V_t(b\mid a)=(1-t)/q+t\mathbf 1_{\{a=b\}}$ for $0\le t<1$. Fix
   $0<R<\min\{U(W),r\log_2 q\}$ and $0<\varepsilon<1/2$. The minimum $n$
   for a code of actual rate at least $R$ and maximal error at most
   $\varepsilon$ over $W^n$ and $V_t^{\lfloor rn\rfloor}$ is
   $\Theta(t^{-2})$ as $t\downarrow0$.

## Details

### 1. Parallel capacity

For a single AVC with a clique-component graph, Csiszár and Körner's
fixed-composition theorem [5, Theorem 1 and Eqs. (1.3), (1.5)] gives rates
strictly below $\min\{J_W(P),D_W(P)\}$, where $D_W(P)$ is the minimum of
$I(X;X')$ over pairs with both marginals $P$ that are equal or adjacent
almost surely. For this graph equality or adjacency means that the
component labels agree. Hence $I(X;X')\ge H_P(\pi_W(X))$ by data processing,
with equality when the symbols are drawn conditionally independently
given the component. Thus $D_W(P)=B_W(P)$. The minimum over rows is
continuous in $P$ by uniform continuity of mutual information on finite
simplices. One can approximate $P$ by types along all blocklengths with
fixed strict rate slack and discard surplus messages to meet the floor
convention.

For a finite product, the row hull at an input tuple is the convex hull
of tensors of the individual state rows. Two such hulls intersect exactly
when their hulls intersect in each component. In one direction take
marginals. In the other take the tensor of common marginal rows, induced by
independent state mixtures. The product graph has clique components labeled
by tuples of the component labels. The product AVC allows row mixtures
producing correlated outputs. For independent inputs $X_i$, every such
mixture satisfies
$$
I(X_1,\ldots,X_d;Y_1,\ldots,Y_d)
\ge \sum_{i=1}^d I(X_i;Y_i)
\ge \sum_{i=1}^d J_i(P_i).
$$
The first inequality uses independence of the inputs and
$H(X_1,\ldots,X_d\mid Y_1,\ldots,Y_d)\le\sum_i H(X_i\mid Y_i)$.
For the second, averaging the output marginal rows over the other inputs
keeps each marginal row in its original convex hull. The lower bound is
attained by a product of minimizing row channels. The component-label
entropy also sums under independent inputs.

Apply the single-channel achievability argument to $b$ copies of $W$ and
$a$ copies of $V$ as one channel use. This attains the right side of (1)
for rational $r=a/b$, since at general length $n$ one may send
$\lfloor n/b\rfloor$ full blocks and pad unused positions. Strict rate
slack absorbs the bounded length loss. For real $r>0$ take rational
ratios increasing to it. Excess $V$ positions may be ignored and the
right side of (1) is continuous in $r$ by boundedness of $J_V,B_V$.

For the converse let $k=\lfloor rn\rfloor$. Extract a subcode of fixed
marginal types $P,Q$ on the $n$ and $k$ positions at a loss of at most
$(n+1)^{|\mathcal X_W|}(k+1)^{|\mathcal X_V|}$ in message count.
If two messages have the same component-label word pair, separate
product state mixtures give the same output law. Disjoint decoding
sets then cannot both have probability greater than $1/2$. For a code
of error less than $1/2$ all label word pairs are therefore distinct.
Their induced types give $\log_2 M_{\mathrm{sub}}\le nB_W(P)+kB_V(Q)$.
Each message also has error at most $\varepsilon$ on the product of
the two DMCs attaining $J_W(P)$ and $J_V(Q)$, by independent mixtures
of states for its input symbols. Fano's inequality, subadditivity of
output entropy and concavity of mutual information in the input law
give
$$
(1-\varepsilon)\log_2 M_{\mathrm{sub}}
\le 1+nJ_W(P)+kJ_V(Q).
$$
The time-averaged input laws are the fixed marginal types. Divide by
$n$, use vanishing error and the logarithmic subcode cost, and take
$n\to\infty$. For $k=0$ omit the second type and its contributions.

Rational linear feasibility decides each hull intersection, after which
one checks whether the components are cliques. The optimization in (1)
uses finite products of input and state simplices. The effective uniform
modulus of finite-alphabet entropy gives rational-grid approximations
with certified error tending to zero, including at zero probabilities.
On this class the frozen promise test follows by approximating capacity
to absolute error strictly below $1/\mathrm{prec}$ and comparing with
$p/q$.

### 2. Additivity test

The minimum of two reals is the minimum of their affine interpolation
over $\lambda\in[0,1]$. Each $J$ is concave as a pointwise minimum of
concave functions of the input law and each $B$ is concave by entropy
concavity. The continuous interpolated objective is concave in
$(P,Q)$ and affine in $\lambda$. The finite-dimensional minimax theorem
exchanges maximum and minimum in (1), and maximization then separates.
For one factor this gives $C(W)=\min_\lambda F_W(\lambda)$ and
$C(V)=\min_\lambda F_V(\lambda)$. A common minimizer attains the sum of
the minima in (2). Conversely, the combined minimum is attained by
compactness. If it equals the sum of the minima and $r>0$, both
nonnegative individual gaps at that minimizer vanish.

### 3. Sharp gain with a zero-capacity factor

The graph of a zero-capacity AVC is complete. If two hulls were
disjoint, restrict to those two inputs. The uniform law gives positive
minimum mutual information by compactness, since zero would require
equal selected rows. The single-channel achievability in Claim 1 gives
positive capacity on that restriction. Conversely, the common-output
argument shows completeness implies zero capacity.

The graph of a DMC partitions inputs by identical rows. The law on
representatives in Claim 3 simultaneously maximizes $J_V(Q)$ and
$B_V(Q)$. Since $B_W=0$, (1) gives (3). This includes $q=1$.

To bound $U(W)$, choose a common output law for each pair of distinct
inputs of $W$. Consider the DMC that outputs a uniformly chosen pair
containing the input, and postprocess each pair by its common law.
The resulting row channel belongs to the hulls. Before postprocessing,
the conditional entropy of the pair is $\log_2(m-1)$, and its entropy
is at most $\log_2\binom{m}{2}$. Data processing gives
$U(W)\le\log_2(m/2)$. For attainment, use the deterministic AVC in
which the state chooses one incident pair for each input. The hull
graph is complete. Under uniform input every row selection has a
posterior supported on a pair at each possible output, yielding
$U(W)\ge\log_2 m-1$. Replacing a deterministic row $\delta_e$ by
$(1-\rho)\delta_e+\rho\,\operatorname{Unif}(\mathcal Y)$ for rational
$0<\rho<1$ keeps every pair intersection and gives full support.
As $\rho\downarrow0$, $U$ converges to its original value by joint
uniform continuity of mutual information in the input law and the
rows, parameterized by the same state mixtures. The supremum now
follows from (3).

For the five-input example take $\rho=1/256$. Under the uniform
input, for every admissible row selection the observed pair omits
the input with probability at most $\rho$. Revealing that indicator
gives
$$
H(X\mid Y)\le 1+h_2(\rho)+\rho\log_2 5.
$$
Use $\log_2 5>9/4$, $\log_2 5<3$ and
$h_2(1/256)\le(8+1/\ln 2)/256<10/256$ to get $U(W)>1$.
The BSC at $0<t<1$ has distinct rows and is optimized by a fair input.
Apply (3) at $r=1$. At $t=0$ the rows coincide and (3) gives zero.

### 4. Blocklength with a weak auxiliary channel

Any code at positive actual rate has two distinct messages. At each
base position a common row exists, including when the two words
have the same symbol. Separate product state mixtures give the same
base output law. The full output divergence is then the divergence
between the auxiliary product laws. For $0<t\le1/2$ every auxiliary
entry is at least $1/(2q)$. Distinct rows differ in exactly two entries,
each by magnitude $t$. Bounding divergence in nats by chi-squared
divergence gives total divergence at most $4qkt^2$. By Pinsker the
total variation is at most $\sqrt{2qk}\,t$, whereas the two decoding
sets require total variation at least $1-2\varepsilon$. Thus
$$
n\ge\frac{(1-2\varepsilon)^2}{2qr\,t^2}.
\tag{4}
$$

For achievability choose $R<R'<\min\{U(W),r\log_2 q\}$ and
$M=\lceil 2^{nR'}\rceil$. The base channel admits $M$ indexed words
with bounded-size output lists and exponentially small omission
probability uniformly over messages and state sequences. To see this,
take $P$ with $J_W(P)>R'$, types $P_n\to P$, and draw the indexed words
independently and uniformly from the type class. List an index if
its joint type with the output is within $\eta$ in $\ell_1$ distance
of a law $P_nT$ with $T(\cdot\mid x)\in K_x$. Under any fixed state
sequence the expected joint type is such a law, using the state
frequencies within each input symbol. Hoeffding for the
$d=|\mathcal X_W||\mathcal Y_W|$ entries and a union bound give
omission probability at most $2d\exp(-2n(\eta/d)^2)$.

Take $\eta>0$ small enough that every compatible joint type has
mutual information at least $R'+\gamma$ for some $\gamma>0$ and
all large $n$. This follows from uniform entropy continuity and
$J_W(P_n)\to J_W(P)$. For any fixed output, one such joint type
accounts for a fraction at most
$(n+1)^{|\mathcal X_W|}2^{-n(R'+\gamma)}$ of the input type class,
by the conditional type upper bound and the input type lower bound.
Sum over at most $(n+1)^d$ types to get a listing probability at most
$2^{-n(R'+\gamma/2)}$ per draw for all large $n$. Union over
$|\mathcal Y_W|^n$ outputs and sets of $L+1$ indices. If
$(L+1)\gamma/2>\log_2|\mathcal Y_W|$, the probability of a list
exceeding $L$ tends to zero. Fix an indexed code with no such list.
Repeated base words are allowed.

Choose $M$ distinct auxiliary words of length $k=\lfloor rn\rfloor$
with minimum Hamming distance at least $\delta k$. Greedy
Hamming-ball packing gives this for all large $n$ by taking
$0<\delta<1/2$ small enough that
$r[\log_2 q-h_2(\delta)-\delta\log_2(q-1)]>R'$.
Index the two codes together. Given the base list, maximize the
auxiliary likelihood over its indices with a fixed tie rule and a
default on an empty list. Under each message and state sequence the
auxiliary output is independent of the base list. Conditional on a
list containing the true index, the probability that a particular
competitor's likelihood equals or exceeds its likelihood is at most
the product of the per-position affinities, by applying Markov to
the square root of the likelihood ratio. By Cauchy–Schwarz the
affinity is at most $\sqrt{1-\operatorname{TV}(p,p')^2}\le e^{-t^2/2}$
for distinct rows of $V_t$. The maximal error is bounded by
$$
2d\exp(-2n(\eta/d)^2)+(L-1)\exp(-\delta k t^2/2).
\tag{5}
$$
This is at most $\varepsilon$ for all sufficiently large $n$ above
a constant times $t^{-2}$. The constant depends on the fixed
channel, rate, use ratio and error. Together with (4) this gives
the stated order.

## Verification

The claims have analytical proofs and have not been kernel-checked
in Lean. For the five-input example and the auxiliary symmetric
family, the following regression checks use exact rational
arithmetic. They cover normalization, full support, pair intersections,
the entropy slack comparison and the chi-squared constant. The script passed
159 checks. The site build, catalog check and 169-file statement lock also
passed.

```python
from fractions import Fraction as Q
from itertools import combinations

edges = tuple(combinations(range(5), 2))
rho = Q(1, 256)
rows = {
    edge: tuple((1 - rho if out == edge else 0) + rho / len(edges)
                for out in edges)
    for edge in edges
}
incident = [{edge for edge in edges if x in edge} for x in range(5)]
checks = 0
for row in rows.values():
    assert sum(row) == 1 and min(row) > 0
    checks += 1
for x, y in edges:
    common, = incident[x] & incident[y]
    assert common == (x, y)
    for vertex in (x, y):
        row = rows[common]
        assert sum(p for out, p in zip(edges, row) if vertex not in out) <= rho
        checks += 1
assert 5**4 > 2**9 and 5 < 2**3 and 13 * rho < Q(1, 4)
checks += 3
for q in range(2, 9):
    for power in range(1, 7):
        t = Q(1, 2**power)
        p = [(1 - t) / q + (t if i == 0 else 0) for i in range(q)]
        other = [(1 - t) / q + (t if i == 1 else 0) for i in range(q)]
        assert sum(p) == sum(other) == 1
        assert sum(abs(a - b) for a, b in zip(p, other)) == 2 * t
        assert sum((a - b)**2 / b for a, b in zip(p, other)) <= 4 * q * t**2
        checks += 3
print(f"{checks} exact checks passed")
```

## Dead ends and novelty check

For arbitrary row-hull graphs the achievability quantity $D_W(P)$
from [5] and the constant-composition graph capacity $A(P)$ in
[5, Eqs. (3.2)–(3.3)] can differ. For the five-cycle with uniform
$P$, $D_W(P)=\log_2(5/3)$, since conditional entropy is maximized at
$\log_2 3$ by the uniform symmetric coupling on the diagonal and cycle
edges. The five words $(i,2i\bmod 5)$ are independent in the strong
square. Concatenating them in all orders with equal multiplicities gives
uniform-type independent sets with rate tending to
$\tfrac12\log_2 5>D_W(P)$. Thus a direct replacement of $A(P)$ by $D_W(P)$
loses the fixed-type graph bound. The general exact-weight upper
approximation and the frozen Lean Turing-machine existence question
remain unresolved.

I read [5, Sections 1 and 3–4] and [6, Section 4], and compared the
weak auxiliary perturbation of [3], the weak parallel DMC in the
correlation-assisted construction of [7, author version, Corollary 6],
and the parallel list-capacity result of [8, Sections II–III]. The latter
uses average error for its deterministic list codes. I searched
“arbitrarily varying channel maximum error
product auxiliary noiseless channel,” “arbitrarily varying maximal
error parallel product superadditivity,” and “arbitrarily varying
deterministic maximal error weak binary side channel capacity.”
The single-channel coding theorem and the row-mixture converse come
from [5], and the clique case for a single channel was already used
in [2]. The additions are the separated formula for parallel use at
arbitrary ratios, its additivity criterion, the sharp gain for a fixed
auxiliary channel, and the inverse-square blocklength result for all
zero-capacity base AVCs. The bounded-list construction uses the type
counting method of [5, Lemma 1]. Here the common encoder controls the
auxiliary input separately. In [3] the appended output distribution
is fixed by the base input.

## References

- [1] `2026-12-02-codex-cat-finite.md`, finite-code lower certificates and row-hull converse.
- [2] `2026-12-03-codex-attack-avc-maximal.md`, fixed-alphabet perturbations and the single-channel clique formula.
- [3] `2026-12-03-codex-scheduled.md`, receiver-bit perturbation and edge-label construction.
- [4] R. Ahlswede, “A note on the existence of the weak capacity for channels with arbitrarily varying channel probability functions and its relation to Shannon's zero error capacity,” *Ann. Math. Statist.*, vol. 41, no. 3, pp. 1027–1033, 1970. [Author archive](https://noah.nrw/ubbihs/download/pdf/5110944).
- [5] I. Csiszár and J. Körner, “On the capacity of the arbitrarily varying channel for maximum probability of error,” *Z. Wahrscheinlichkeitstheorie verw. Gebiete*, vol. 57, pp. 87–101, 1981. [Published article](https://doi.org/10.1007/BF00533715).
- [6] H. Boche and C. Deppe, “Computability of the zero-error capacity of noisy channels,” *Information*, vol. 16, no. 7, art. 571, 2025. [Published article](https://doi.org/10.3390/info16070571).
- [7] H. Boche, M. Cai, and N. Cai, “Message transmission over classical quantum channels with a jammer with side information: Correlation as resource, common randomness generation,” *J. Math. Phys.*, vol. 61, no. 6, art. 062201, 2020. [Published article](https://doi.org/10.1063/1.5092179), [author version](https://arxiv.org/abs/1902.01764v2).
- [8] H. Boche, R. F. Schaefer, and H. V. Poor, “Characterization of super-additivity and discontinuity behavior of the capacity of arbitrarily varying channels under list decoding,” in *Proc. IEEE ISIT*, pp. 2820–2824, 2017. [Proceedings paper](https://par.nsf.gov/servlets/purl/10042446), [expanded journal article](https://doi.org/10.1134/S0032946018030018).
