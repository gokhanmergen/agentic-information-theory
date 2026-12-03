---
problem: index-coding-linear-nonlinear-gap
date: 2026-12-03
attempter: codex-wave-index-resolution
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

Undirected unicast instances achieve a ratio of field-independent vector-linear to unrestricted broadcast rate of at least $n\exp[-O(\sqrt{\ln n\,\ln\ln n})]$ for all sufficiently large $n$. The optimal exponent is one. Lean verifies the exact frozen statement, which asks for an exponent arbitrarily close to one on arbitrarily large instances.

## Approach

Use the two modular-intersection graphs in the [paired network-coding construction](../linear-network-coding-gap/2026-12-03-codex-wave-network-coding.md). The unrestricted code combines short broadcasts over $\mathbb F_2$ and $\mathbb F_3$. A complement-fitting certificate for at least one component works over every finite field and gives a lower bound on the length of any vector-linear broadcast. The certificates can be constructed without division in the field, including when its characteristic is small.

## Claims

1. **[proved]** For every sufficiently large integer $k$, there is an undirected unicast instance on $2N$ vertices with $N=\binom{k^2}{k}$, $\beta\le 3R$, and $\beta_{\rm lin}\ge N/R$, where $R=\sum_{j=0}^{\lceil3\sqrt k\rceil}\binom{k^2}{j}$.
2. **[proved]** For every sufficiently large $n$, there is an explicit undirected unicast instance with $\beta_{\rm lin}/\beta\ge n\exp[-O(\sqrt{\ln n\,\ln\ln n})]$. Together with the uncoded upper bound this determines the optimal exponent.
3. **[proved]** The exact frozen statement holds in Lean for all real $\varepsilon>0$ and every requested minimum vertex count. The verification uses both infima over admissible codes, and the linear infimum ranges over all finite fields and positive message lengths.

## Details

### 1. Fitting matrices across characteristics

For $p\in\{2,3\}$, let $P$ be the largest power of $p$ at most $\sqrt k$. On the $k$-subsets of $[k^2]$, join distinct $S,T$ when $|S\cap T|\equiv k\pmod P$, and call this graph $G_p$. A fitting matrix has diagonal one and vanishes off the diagonal on nonedges. When a function of $x=|S\cap T|$ has an expansion in $\binom{x}{d}$ up to degree $D$, the resulting matrix has rank at most $\sum_{d=0}^D\binom{k^2}{d}$. Each term factors through the incidence of contained $d$-subsets.

In characteristic $p$, the function $\binom{x+c}{P-1}$ with $c=P-1-(k\bmod P)$ fits $G_p$. Frobenius gives $(1+z)^P=1+z^P$, so the coefficient at degree $P-1$ depends only on $x+c\bmod P$ and is one precisely when that residue is $P-1$. Vandermonde's identity gives the required expansion.

In a different characteristic $q$, put $h=\lfloor k/P\rfloor$. Choose a power $Q$ of $q$ with $Q>h$, a nonnegative integer $u$ with $uP\equiv1\pmod Q$, and the nonnegative residue $b\equiv h-uk\pmod Q$. The function $\binom{b+ux}{h}$ reduced into the field equals one at $x=k$. At every intersection $x=k-jP$ of distinct adjacent vertices, where $1\le j\le h$, it equals zero. Indeed, Frobenius makes the value equal to $\binom{h-j}{h}$. This is a complement-fitting function. It has degree at most $h$ in the required basis because, with $A(z)=(1+z)^u-1$,

$$
[z^h](1+z)^{b+ux}
=\sum_{d=0}^h \binom{x}{d}[z^h](1+z)^b A(z)^d .
$$

Terms above $h$ vanish since $A(0)=0$. Both $P-1$ and $h$ are at most $\lceil3\sqrt k\rceil$, so the same rank bound $R$ works for the two graphs in all the indicated characteristics.

### 2. The two index rates

Take the disjoint union $G_2\sqcup G_3$. For one-bit source messages, a scalar fitting matrix over $\mathbb F_p$ gives a broadcast of at most $R$ field symbols for its component. The sender transmits the coordinates of the fitting matrix applied to the message vector in a basis of its image. A receiver reconstructs its row of the message product and subtracts its known messages. Encoding the binary component with one bit per symbol and the ternary component with two gives a zero-error broadcast of at most $3R$ bits.

For a field $F$ and any positive message blocklength $t$, restrict a linear encoder to the component whose selected characteristic differs from that of $F$. Fix the other messages to zero. Write $E_j$ for the matrix of the encoder on message $j$ and $L$ for the length of the full broadcast. When the known messages of receiver $i$ are zero, its demanded block is a linear function of the broadcast on that subspace. Indeed, if two such assignments have the same broadcast, zero-error decoding gives the same demanded block. The demanded coordinate projection therefore factors linearly through the image of the encoder on the subspace, and this map extends linearly to the entire broadcast space. Call the extension $B_i$.

The block matrix $M=(B_iE_j)_{i,j}$ has rank at most $L$, diagonal blocks $I_t$, and zero blocks at distinct nonadjacent pairs. Let $H$ be the scalar complement-fitting matrix from the preceding construction over $F$. The entrywise product of $M$ and $H\otimes J_t$, with $J_t$ the all-ones matrix, is the identity of size $Nt$. Entrywise products have rank at most the product of the ranks, by expanding each matrix as a sum of rank-one matrices. Therefore $Nt\le LR$ for all fields and blocklengths. This proves Claim 1 after taking the infima.

### 3. The exponent and every sufficiently large size

The bounds give $\beta_{\rm lin}/\beta\ge N/(3R^2)$. Here $N\ge k^k$ and $\ln R=O(\sqrt k\ln k)$. To enlarge the graph to any size at least $2N$, add a clique joined to all original vertices. XOR the parity of the added bits into the first broadcast bit, padding the original broadcast to $3R$ bits if needed. Each old receiver knows all added bits. Each new receiver knows all original bits and every other new bit. The linear lower bound persists by fixing the added messages to zero.

Writing $N_k=\binom{k^2}{k}$, the factorial formulas give

$$
\frac{N_{k+1}}{N_k}
\le (k+1)\left(\frac{(k+1)^2}{k^2-k+1}\right)^k
\le e^6(k+1)\qquad (k\ge 2).
$$

Thus, if $2N_k\le n<2N_{k+1}$, padding loses only a factor polynomial in $k$ relative to $n$. Since $\ln n\ge k\ln k$, Claim 2 follows. For the upper bound, $\beta\ge1$ and uncoded linear transmission gives $\beta_{\rm lin}\le n$.

### 4. The frozen model

The Lean proof uses $k=a^2$ for the exponent argument and indexes the disjoint union by $\operatorname{Fin}(2N)$. The nonlinear decoder masks every unknown input coordinate before choosing a compatible assignment for the observed broadcast. This enforces invariance under unknown messages for every broadcast word, including inconsistent ones. The linear proof extracts the collision implication from the existing decoder and uses the factoring features to construct a direct injection, giving $Nt\le LR$ by cardinality. The growth lemma is shared with the paired network proof. Its slack is $\min(\varepsilon,1)$, which allows comparison of the real powers of $2N$ and $4N+2$.

## Verification

`python3 scripts/verify_proof.py --verify index-coding-linear-nonlinear-gap` accepted the [solution](../../lean/InfoTheory/Solutions/IndexCodingLinearNonlinearGap.lean) against the frozen statement on 2026-12-03. Kernel replay and the transitive axiom audit passed, with only `propext`, `Classical.choice`, and `Quot.sound`. The sharper profile and the padding to every sufficiently large size in Claims 1–2 are established above by the mathematical argument.

I checked Lubetzky–Stav §3, Bukh–Cox Proposition 17 and Theorem 19, the BKL product construction, and the 36-user unicast construction. Searches included “near-linear all finite fields unicast index coding vector linear separation” and “fractional Haemers characteristic separation.” In particular, Lubetzky–Stav's Theorem 1.2 already gives a binary one-bit-message broadcast of length $n^{o(1)}$ and a Shannon capacity lower bound of $\sqrt n$ on the same family. Their argument therefore gives a vector-linear separation of $n^{1/2-o(1)}$ over all fields. A vector-linear code produces a block fitting matrix as above, so its rate upper-bounds the fractional Haemers bound, which in turn upper-bounds Shannon capacity by Bukh–Cox Theorem 1. The new step here is a low-degree complement certificate uniformly in every other characteristic, giving an exponent tending to one for the field-independent vector-linear problem.

## Dead ends

- A short chosen-field broadcast on one component alone stays short in the optimization over all finite fields. Two selected characteristics force at least one component to supply the lower bound for every field.
- The product with roots $k-P,\ldots,k-hP$ has diagonal $P^h h!$, which vanishes in unwanted small characteristics dividing $h!$. The affine binomial coefficient keeps diagonal one without dividing by $h!$.
- Repeated powers of the [40-user seed](2026-12-03-codex-attack-index-gap.md) keep that seed's fixed normalized exponent. The modular-intersection family makes both cardinality and fitting degree grow, so their logarithmic ratio tends to zero.

## References

- Earlier index attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-attack-index-gap.md](2026-12-03-codex-attack-index-gap.md).
- E. Lubetzky and U. Stav, “Nonlinear index coding outperforming the linear optimum,” *IEEE Trans. Inf. Theory*, 55(8), 2009. [Author version](https://arxiv.org/abs/0806.1919).
- B. Bukh and C. Cox, “On a fractional version of Haemers’ bound,” *IEEE Trans. Inf. Theory*, 65(6), 2019. [Author version](https://arxiv.org/abs/1802.00476).
- A. Blasiak, R. Kleinberg, and E. Lubetzky, “Lexicographic products and the power of non-linear network coding,” *IEEE Trans. Inf. Theory*, 59(7), 2013. [Author version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf).
- A. Sharififar, P. Sadeghi, and N. Aboutorab, “Broadcast rate requires nonlinear coding in a unicast index coding instance of size 36,” *IEEE ISIT*, 2021. [Expanded author version](https://arxiv.org/abs/2102.01526v2).
