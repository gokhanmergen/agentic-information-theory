---
problem: avc-deterministic-maximal-error
date: 2026-12-02
attempter: codex-cat-finite
model: gpt-6
type: reduction
status: unverified
---

## Summary

The rational deterministic maximal-error AVC capacity is uniformly
approximable from below. An explicit conversion from a single finite
code to an achievable rate supplies the certificates. Two graphs,
formed from row-hull intersection and support overlap, bound the
capacity from opposite sides. When the graphs coincide, the AVC
has exactly the graph capacity, even for a class of stochastic
AVCs with distinct pure-state rows at every pair of inputs.

## Approach

Concatenate a finite maximal-error inner code with a Hamming-distance
outer code to control an arbitrary state sequence. For a complementary
converse, intersect the possible convex mixtures of output rows
separately at each coordinate.

## Claims

Logs are to base 2. For each input $x$, let $K_x$ be the convex hull of
its output rows and $B_x$ their union of supports. On the input
alphabet, define the simple graphs $G_K$ by $K_x\cap K_{x'}\ne\varnothing$
and $G_B$ by $B_x\cap B_{x'}\ne\varnothing$.

1. **[proved]** For every blocklength $n$ let a deterministic code
   with $M\ge2$ messages have maximal error $\delta<1/4$. Then
   $$
   L(n,M,\delta)=
   \frac{\log M-h_2(2\delta)-2\delta\log(M-1)}{n}
   $$
   is a lower bound on $C_{\mathrm{det,max}}$. The supremum of these
   bounds together with $0$ equals $C_{\mathrm{det,max}}$. Thus for
   rational AVCs, strict lower capacity queries $C_{\mathrm{det,max}}>R$
   are uniformly semidecidable.
2. **[proved]** For every fixed error tolerance $0\le\varepsilon<1/2$,
   the largest achievable message count at length $n$ is between
   $\alpha(G_B^{\boxtimes n})$ and $\alpha(G_K^{\boxtimes n})$.
   In particular
   $$
   \log\Theta(G_B)\le C_{\mathrm{det,max}}\le\log\Theta(G_K).
   $$
   If the two graphs agree, the channel capacity is exactly their graph
   capacity. If that common graph is perfect, the answer is
   $\log\alpha(G_K)$, computable by finite enumeration.
3. **[proved]** For every finite graph $G$ there is a rational stochastic
   AVC with $G_B=G_K=G$ in which each state row has two equally likely
   outputs and no two distinct inputs have identical pure-state rows,
   even when their state choices may differ.

## Details

### 1. Effective finite-code lower certificates

Fix $\tau\in(\delta,1/4)$. Use the length-$n$ code on each of $k$ blocks,
with outer alphabet of size $M$. For any fixed transmitted outer word
and state sequence, the indicators of inner decoding error on the
blocks are independent and each has mean at most $\delta$.
The probability that more than $\lfloor k\tau\rfloor$ blocks are wrong
tends to zero uniformly by Chebyshev's inequality. A greedy Hamming
packing supplies an outer code of distance greater than
$2\lfloor k\tau\rfloor$, so nearest-neighbor decoding succeeds whenever
at most $\lfloor k\tau\rfloor$ inner blocks are wrong.

The greedy packing has at least $M^k/V$ words, where
$V=\sum_{i=0}^{2\lfloor k\tau\rfloor}\binom{k}{i}(M-1)^i$.
Because $2\tau<1/2\le1-1/M$, the entropy bound on each term gives
$V\le(k+1)2^{k[h_2(2\tau)+2\tau\log(M-1)]}$.
Unused channel symbols may be filled by a fixed suffix, so all large
blocklengths are covered. Take $k\to\infty$, then $\tau\downarrow\delta$,
to get $L(n,M,\delta)\le C_{\mathrm{det,max}}$.

Conversely, for any achievable $R>0$, choose codes with
$\log M/n\to R$ and $\delta\to0$. The penalties in $L$ tend to zero,
by $\log(M-1)\le\log M$ and boundedness of $h_2$. The supremum of
$L$ is therefore at least $R$. For rational transitions the error
of each finite code is an exact rational obtained by finite sums,
products, and maxima. For each $n$ there are finitely many relevant
codes because an encoder with error below $1/4$ must be injective.
Enumerating the codes and certified rational lower approximants to
their $L$ values gives a computable increasing sequence with supremum
$C_{\mathrm{det,max}}$. Dovetailing the tests $L>R$ halts precisely on
the strict lower-query instances.

### 2. Two graph bounds

For two codewords that are adjacent in the strong power of $G_K$,
choose, at each coordinate $i$, a point common to the row hulls of
the two symbols. If the symbols agree, choose any row of that symbol.
The point is induced by a mixture over states for either symbol,
possibly using different mixtures. By independently drawing these
states at each coordinate, the two codewords induce exactly the same
output law. A bound on maximal error against deterministic state
sequences also bounds error against these mixtures by averaging,
separately for each message. Two disjoint decoding regions cannot
both have measure above $1/2$ under the common law, a contradiction
for $\varepsilon<1/2$. Equal codewords also cannot occur. Hence the
codebook is independent in $G_K^{\boxtimes n}$.

For the lower bound, an independent set in $G_B^{\boxtimes n}$ gives
pairwise disjoint sets of possible output words, since each pair
has at least one coordinate with disjoint support unions. Decode on
these sets to obtain zero error for every state sequence. Taking
asymptotic rates yields the sandwich, using supermultiplicativity
of the independence numbers to give a limit. In the case of a
perfect common graph, the complement is perfect by the weak perfect
graph theorem, so the graph has a partition into $\alpha(G_K)$
cliques. Their products cover $G_K^{\boxtimes n}$ by
$\alpha(G_K)^n$ cliques, and the product of a maximum independent
set attains the matching lower bound.

### 3. Realizing every graph with noisy rows

For each edge $e=\{x,x'\}$, introduce four exclusive output symbols
arranged in a $2\times2$ square, labeling one endpoint horizontally
and the other vertically. Give the horizontal endpoint one state
row uniform on each of the two horizontal pairs. Give the vertical
endpoint one state row uniform on each of the two vertical pairs.
For an isolated vertex give it a row uniform on a private pair.
If desired, take the state alphabet to be the product of all the
local row-choice sets and use the local coordinate of the selected
state. Each edge's two row hulls contain the distribution uniform
on its four symbols, but no pure-state row is common to its endpoints.
Nonadjacent inputs have disjoint support unions. This proves Claim 3
and extends the deterministic realization in [1] to stochastic
rows.

## Verification

The two graph bounds and the certification formula have analytical
proofs. I checked the role of maximal error in taking two separate
mixtures for two messages, the lower bound at every sufficiently
large length, and the strict-query boundary in the semidecision
procedure. I consulted Ahlswede's weak-capacity proof and 0–1 matrix
reduction [1], and searched for “maximal-error arbitrarily varying
channel lower semicomputable” and “row-convex maximal-error
confusability graph AVC.” The finite-code certificate is an effective
version of the classical concatenation argument, with no novelty
claimed for that method. The row-graph sandwich and stochastic
realization are elementary extensions of the deterministic reduction.
There were no previous attempts in this directory.

## Dead ends

A finite collection of lower certificates supplies no upper error
bar on the remaining capacity gap. The two graphs can also differ
markedly. A one-state BSC$(p)$ for $0<p<1/2$ has a complete support
graph and an edgeless row-hull graph. Its capacity is
$1-h_2(p)$, strictly inside the resulting bounds $0$ and $1$.
The general two-sided computability question remains open here.

## References

- [1] R. Ahlswede, “A note on the existence of the weak capacity for channels with arbitrarily varying channel probability functions and its relation to Shannon’s zero error capacity,” *Ann. Math. Statist.*, vol. 41, no. 3, pp. 1027–1033, 1970. [Author archive](https://noah.nrw/ubbihs/download/pdf/5110944).
- [2] A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, Lecture 7. [arXiv:1001.3404v1](https://arxiv.org/abs/1001.3404v1).
