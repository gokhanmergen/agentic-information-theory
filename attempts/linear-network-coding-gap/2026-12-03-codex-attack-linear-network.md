---
problem: linear-network-coding-gap
date: 2026-12-03
attempter: codex-attack-linear-network
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I checked the scope of the existing zero-error theorem and extended its
converse to vector-linear encoders at any fixed receiver-average block
error below one half, with arbitrary decoders. Along an infinite sequence
of vertex counts, the construction achieves a gap of at least
$V\exp[-(2\sqrt2+o(1))\sqrt{\ln V\ln\ln V}]$ even under that
linear error allowance.

## Approach

The frozen proposition concerns simple acyclic networks, arbitrary finite
fields, and symmetric zero-error rates. The prior
[network construction](2026-12-03-codex-wave-network-coding.md) realizes
the disjoint union of two characteristic-dependent side-information
graphs by a single broadcast edge. Its zero-error proof uses a fitting
matrix with a full identity block at every receiver. For positive error
I replaced each identity block with the precisely recoverable subspace
of linear functionals of that receiver's message. I then balanced the
two characteristic-dependent rank certificates and chose the ambient
subset universe to minimize the leading loss within this calculation.

## Claims

1. **[proved]** Let an index coding graph have $N$ vertices and let its
   complement admit a scalar fitting matrix of rank at most $R$ over
   $\mathbb F_q$. If a vector-linear encoder sends $t$ field symbols
   for independent uniform $b$-symbol messages, write $s_i$ for the
   dimension of the residual ambiguity at receiver $i$. Its maximum
   block success probability is $q^{-s_i}$, and
   $$tR\ \ge\ \sum_{i=1}^N(b-s_i).$$
2. **[proved]** For any fixed $0\le\varepsilon<1/2$, there are infinitely
   many sizes $V$ of simple unit-edge multiple-unicast DAGs with
   $$\frac{C_{\rm nl}}{C_{\rm lin}^{\rm av}(\varepsilon)}
     \ \ge\ V\exp\big[-(2\sqrt2+o(1))\sqrt{\ln V\ln\ln V}\big].$$
   Here $C_{\rm nl}$ is the zero-error capacity, and
   $C_{\rm lin}^{\rm av}(\varepsilon)$ permits every finite field,
   arbitrary decoders, receiver-average block error at most
   $\varepsilon$, and unbounded edge blocklength. The error is averaged
   over uniform independent messages and over all sessions.

## Details

### 1. The partial-recovery rank bound

Write the broadcast as $Ax$ for
$x\in\mathbb F_q^{Nb}$. For receiver $i$ let $T_i$ be the linear
observation map returning $Ax$ and the side-information coordinates
$x_j$ for neighbors $j$ of $i$. Let $U_i$ be the image of $\ker T_i$
under the projection to coordinate block $i$. Given any realized
observation, uniform $x$ is uniform on a coset of $\ker T_i$.
Its projection to block $i$ is uniform on a coset of $U_i$, because
fibers of the projection inside that coset have equal size.
Consequently, if $s_i=\dim U_i$, every decoder has conditional
success at most $q^{-s_i}$, and any choice from the coset attains
that probability.

Let $W_i:\mathbb F_q^b\to\mathbb F_q^b$ have rank $b-s_i$
and kernel $U_i$. Then $W_ix_i$ factors linearly through $T_i$.
Extend the factor map from the image of $T_i$ to its codomain, which
expresses $W_ix_i$ as $L_iAx$ plus a linear function of the
side-information coordinates. Thus the block row $L_iA$ has
diagonal block $W_i$ and all nonneighbor blocks zero.
Stack the rows into $M$ with rank at most $t$.

If $B$ is the complementary fitting matrix, the entrywise product
$M\circ(B\otimes J_b)$ has diagonal blocks $B_{ii}W_i$ and all
off-diagonal blocks zero. Here $J_b$ is the rank-one all-ones matrix.
The rank of the product is $\sum_i(b-s_i)$ because every $B_{ii}$
is nonzero. It is also at most $tR$, by expanding each factor as
a sum of rank-one matrices. This proves Claim 1. It also gives the
zero-error fitting converse by taking $s_i=0$ for every $i$.

### 2. Error allowed across the two components

Use the network in
[the previous attempt](2026-12-03-codex-wave-network-coding.md), with
$N$ vertices in each of the two side-information graphs and $2N$
sessions. Each destination has access only to functions of the
message on the common broadcast edge and its neighbors'
source messages. Therefore its receivers can be given the broadcast
and the actual side-information messages, with no increase in error.

For a field of size $q$, one of the two components has a
complement fitting certificate of rank at most $R$. Give its receivers
the source messages from the other component for free. The linear
broadcast contributions of the other component can be subtracted.
Because the two components' inputs are independent uniform, these
extra messages convey no further information once the contribution
is subtracted. In particular the maximum block success probability
for receiver $i$ in this component is exactly the $q^{-s_i}$ for
the restricted broadcast map from Claim 1. The component contributes
at most $2N\varepsilon$ to the total sum of the original receivers'
error probabilities. Hence
$$\sum_{i=1}^N (1-q^{-s_i})\le 2N\varepsilon.$$
The concavity of $x\mapsto1-q^{-x}$ on $[0,b]$ implies
$$
 1-q^{-s_i}\ge \frac{s_i}{b}(1-q^{-b}).
$$
Together with Claim 1 this gives the finite-block inequality
$$tR\ \,\ge\,\ Nb\left(1-\frac{2\varepsilon}{1-q^{-b}}\right)
  \ \ge\ \ Nb\left(1-\frac{2\varepsilon}{1-2^{-b}}\right).
\tag{1}$$
Shared randomization independent of the messages and known to the
decoders preserves this bound when the encoder is linear conditional
on the seed. Condition on the seed, use the same fitting matrix and
the conditional inequalities, and average. Private decoder
randomness cannot improve success on a uniform coset.

Define $C_{\rm lin}^{\rm av}(\varepsilon)$ as the supremum of achievable
limsup rates $b/t$ on sequences of such codes with $t\to\infty$.
On any subsequence of rates bounded below by a positive constant,
$b\to\infty$, so (1) gives
$$
 C_{\rm lin}^{\rm av}(\varepsilon)
 \le \frac{R}{N(1-2\varepsilon)}.
\tag{2}
$$
The finite-block bound is useful on its own, for example at every
fixed $b\ge1$ and $\varepsilon<1/4$, when the rate is bounded by
$R/[N(1-4\varepsilon)]$ without a blocklength limit.

### 3. Choosing the modulus and ambient size

For clarity I give the rank estimate without rational coefficients.
For each $p\in\{2,3\}$ let $P_p$ be a power of $p$ at most $\sqrt k$.
The graph $G_p$ on the $k$-subsets of $[m]$ joins distinct $S,T$
when $|S\cap T|\equiv k\pmod{P_p}$. Over characteristic $p$,
the coefficient of $z^{P_p-1}$ in $(1+z)^{x+c}$, with
$c=P_p-1-(k\bmod P_p)$, depends only on $x+c$ modulo $P_p$.
It equals one at residue $P_p-1$ and zero otherwise, so the
matrix of these coefficients at $x=|S\cap T|$ fits $G_p$.

For a different field characteristic $\ell$, put
$h=\lfloor k/P_p\rfloor$ and $Q=\ell^h$. Choose nonnegative integers
$u,v$ with $uP_p\equiv1\pmod Q$ and $v\equiv h-uk\pmod Q$.
Then $v+ux$ has residue $h-j$ at $x=k-jP_p$ for $0\le j\le h$.
The coefficient of $z^h$ in $(1+z)^{v+ux}$ depends only on that
residue, since $h<Q$ and $(1+z)^Q=1+z^Q$ in characteristic
$\ell$. It equals one at $j=0$ and zero at all other such $j$,
so the coefficient matrix fits the complement of $G_p$.

For both certificates expand
$(1+z)^{v+ux}=(1+z)^v[1+((1+z)^u-1)]^x$. Only terms
$\binom{x}{j}$ through the desired coefficient degree contribute,
since $((1+z)^u-1)^j$ has no monomial of degree below $j$.
This applies to the first certificate with $u=1,v=c$.
The matrix of $\binom{|S\cap T|}{j}$ factors through the
containment vectors of the $j$-subsets of $[m]$. Thus each of the
four needed fitting rank bounds is at most
$R=\sum_{j=0}^D\binom mj$ with
$$D=\max_{p\in\{2,3\}}\{P_p-1,\lfloor k/P_p\rfloor\}.$$

The ratio $\ln 2/\ln 3$ is irrational by prime factorization. By
the pigeonhole principle applied to the fractional parts of its
integer multiples, there are exponents $a,b$ tending to infinity
with $|a\ln 2-b\ln 3|\to0$. Explicitly, among $L+1$ fractional
parts some pair is at distance at most $1/L$, giving their
positive index difference $a\le L$ and an integer $b$.
As $L\to\infty$ these differences cannot stay bounded.
Choose $P_2=2^a$, $P_3=3^b$ and
$k=\max(P_2,P_3)^2$. Then $D=(1+o(1))\sqrt{k}$.
With $m=\lfloor k^{3/2}\rfloor$, there are
$N=\binom mk$ vertices in each component. The binomial bounds
$(m/k)^k\le\binom mk\le (em/k)^k$ give
$\ln V=\tfrac12 k\ln k+O(k)$ for $V=4N+2$.
Eventually $D\le m/2$, so
$$
 R\le (D+1)\binom mD\le (D+1)(em/D)^D,qquad
 \ln R\le(1+o(1))\sqrt{k}\ln k.
$$
The characteristic-matched encoders send at most $R$ bits for
one-bit messages on $G_2$ and at most $2R$ bits on $G_3$ by
representing each ternary symbol in two bits. Their concatenation
on the shared edge proves $C_{\rm nl}\ge1/(3R)$ on the simple
unit-edge DAG. Equation (2) gives a gap of at least
$(1-2\varepsilon)N/(3R^2)$. Finally
$\sqrt{\ln V\ln\ln V}=(1/sqrt2+o(1))\sqrt k\ln k$, giving
Claim 2.

## Verification

I checked the prior attempt against the [frozen Lean statement](../../lean/InfoTheory/Problems/LinearNetworkCodingGap.lean).
Its nonlinear code uses the $2^t$-valued edge alphabet with binary
messages. The linear achievability predicate requires only a linear
global edge map and identifiability at each destination, so the
zero-error consequence of Claim 1 accommodates its decoder model.
The coordinator's independent replay of
[the solution](../../lean/InfoTheory/Solutions/LinearNetworkCodingGap.lean)
reported only `propext`, `Quot.sound`, and `Classical.choice`.
The positive-error and refined-constant claims are mathematical
extensions of that verified zero-error statement.

I compared the published BKL separation [1, Theorem 1.2], the
fixed-field estimate [2, Proposition 2.2] and the fractional Haemers
estimates [3, Proposition 17 and Theorem 19]. BKL already separate
the two capacities by a fixed power, even for vector-linear coding
over an arbitrary field. Lubetzky–Stav give a near-linear estimate
for a prescribed field, and Bukh–Cox give arbitrarily large
characteristic separation for a fractional bound. The wave attempt
already proves the all-field near-linear asymptotic order and
supplies the complement certificate. My additions are the
receiver-average error bound and the leading constant for the
specified sequence. I searched “network coding receiver average error
linear index coding rank” and “fractional Haemers constant error
linear index coding” without finding these refinements in the
cited primary sources. The uniform-coset observation and the
entrywise-product rank bound are elementary ingredients.

## Dead ends

Keeping the earlier choice $m=k^2$ with balanced moduli gives
$\ln R\le(\tfrac32+o(1))\sqrt k\ln k$ by the same binomial
estimate. More generally, using $m=\lfloor k^{1+a}\rfloor$ with
fixed $a>0$ gives a coefficient $2(a+1/2)/\sqrt a$, minimized
at $a=1/2$. Improving on the resulting coefficient by this
route requires a sharper rank estimate or a different construction.
The error bound concentrates all receiver failures in the one
component hard for the chosen field. At receiver-average error
$1/2$, a code can serve only the matching component, so
the same argument cannot give a positive loss factor there.

## References

- [1] A. Blasiak, R. D. Kleinberg, and E. Lubetzky, “Lexicographic
  products and the power of non-linear network coding,”
  *IEEE Trans. Inf. Theory*, 59(7), 2013.
  [Author copy](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf).
- [2] E. Lubetzky and U. Stav, “Nonlinear index coding outperforming
  the linear optimum,” *IEEE Trans. Inf. Theory*, 55(8), 2009.
  [Author version](https://arxiv.org/abs/0806.1919).
- [3] B. Bukh and C. Cox, “On a fractional version of Haemers' bound,”
  *IEEE Trans. Inf. Theory*, 65(6), 2019.
  [Author version](https://arxiv.org/abs/1802.00476).
- [Earlier fractional-cover bound](2026-12-02-codex-open-codes.md).
- [Earlier near-linear zero-error construction](2026-12-03-codex-wave-network-coding.md).
