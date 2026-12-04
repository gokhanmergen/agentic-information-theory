---
problem: explicit-list-decodable-binary
date: 2026-12-03
attempter: codex-attack-explicit-list
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I tried to decode capacity-achieving binary concatenations by sending several different lists of inner candidates to the same outer list-recovery decoder. This gives an exact combinatorial radius limit for that architecture when the outer symbols have linear-order independence. A fixed schedule of block noise rates yields the converse, and random linear outer codes attain the limit with subexponential candidate lists. The limit is strictly below binary list-decoding capacity. The converse also covers the exact Koetter–Vardy score certificate when the multiplicities are computed block by block.

## Approach

The previous [fixed-inner analysis](2026-12-03-codex-wave-explicit-list.md) allows binary concatenation at capacity combinatorially but leaves a search problem over total binary distance. Each ordinary outer list-recovery pass instead uses a bound on the number of candidates per inner block and a minimum number of blocks on which the true symbol must appear. On blocks with a high enough noise rate, the binary channel converse makes the true symbol unlikely to be in such a list. Different list sizes have different critical noise rates. A single adversarial distribution of block noise rates can defeat them all.

## Claims

1. **[proved]** Define $c(t)=1-h_2(t)$ for $0\le t\le1/2$ and let $u(x)=h_2^{-1}(1-x)$ for $0\le x\le1$. For binary rate $0<R<1$, set
   $$
   P(R)=\int_0^{u(R)}\left(1-\frac{R}{c(t)}\right)\,dt.
   $$
   Consider concatenations with $N\to\infty$ outer positions, inner length $m\to\infty$, binary rate tending to $R$, and outer alphabet size $q\le 2^m$. The uniform outer codeword has mutually independent uniform symbols on every subset of at most $\lfloor\lambda N\rfloor$ positions for a fixed $\lambda>0$. Inner encoders are arbitrary injective maps into $m$ bits and may vary by block. Then a family of $2^{o(mN)}$ ordinary list-recovery passes on that outer code, as defined below, can cover every transmitted word and every received word at binary radius $p$ only if $p\le P(R)$. The candidate lists of each pass may have subexponential size in $mN$ and the inner lists may have arbitrary size up to $q$.

2. **[proved]** If $p<P(R)$, then there are concatenations satisfying the independence hypothesis of Claim 1 and a constant number of ordinary list-recovery passes covering every transmitted word and every received word at radius $p$. The inner encoders are identities under a binary field representation, the outer codes are linear over their growing alphabets, and each outer candidate list has size $2^{o(mN)}$. The construction and outer recovery are combinatorial. This establishes the supremal radius of the stated architecture, with $P(R)<u(R)$ for $0<R<1$.

3. **[proved]** For a single pass with effective inner rate $x=(\log_2 q-\log_2\ell)/m\to x_\infty>0$, where $\ell$ is its inner list bound, the upper radius improves to $u(x_\infty)(1-R/x_\infty)$ whenever $0<R\le x_\infty$. If $R>x_\infty$ the pass cannot meet its outer list bound at any agreement threshold. Optimizing the single-pass bound gives the usual list Zyablov tradeoff.

4. **[proved]** The upper bound in Claim 1 holds if one adds blockwise Koetter–Vardy passes to the family, with the ordinary Reed–Solomon outer code and the exact weighted-monomial score certificate. A family consisting only of these soft passes has the stronger upper radius $u(r_\infty)(1-R/r_\infty)$ when the inner rate $r=(\log_2 q)/m$ tends to $r_\infty$. The conclusion concerns the certificate for inclusion. The factorization step can sometimes return an uncertified word.

## Details

A pass fixes integers $1\le\ell\le q$ and $0\le g\le N$. At coordinate $i$ it takes only the $i$th received binary block as input and returns a list of at most $\ell$ alphabet symbols. One can allow arbitrary maps for this step. The outer oracle returns all outer words that match those lists in at least $g$ positions. It has a worst-case output bound $L_N$ for **every** sequence of $N$ input lists of size at most $\ell$, with $\log_2 L_N=o(mN)$ uniformly over passes. A pair of transmitted and received words is covered if one pass's outer oracle includes the transmitted word. One may choose a pass using the entire received word, since coverage already permits using all the passes. All passes use the same outer code and no partial outer decoding is provided to their block maps.

Write $R_N=(\log_2|C|)/(mN)$ for the binary rate, where $C$ is the outer code. All logarithms are base two unless written $\ln$.

### Claim 1

**Outer bound.** Choose independent uniform $\ell$-element subsets of the alphabet as the input lists. A fixed outer word matches at least the first $g$ lists with probability $(\ell/q)^g$. Averaging over these lists gives
$$
L_N \ge |C|(\ell/q)^g,\qquad xg/N\ge R_N-\frac{\log_2 L_N}{mN},\qquad
x=\frac{\log_2(q/\ell)}m.
\tag{1}
$$
In particular, any admissible pass has $x\ge R-o(1)$, since $g\le N$.

**Inner bound.** Suppose a uniform symbol $X$ is encoded by an arbitrary injective map to $m$ bits, then corrupted by $\operatorname{BSC}(\tau)$ to produce $Y$. Fix a number $\eta>0$ and take $\tau$ in a compact subset of $(0,1/2)$. A list rule with cap $\ell$ and $x\ge c(\tau)+\eta$ contains $X$ with probability at most $2^{-a m}$ for some $a>0$ uniform in the encoder and rule and in $\tau$ in that compact set, for all large $m$. Indeed, Hoeffding's inequality bounds the probability that the error proportion differs from $\tau$ by more than a small constant. On the complementary event each atom of the conditional channel has probability at most $2^{-m(h_2(\tau)-\eta/2)}$. This follows since its negative log probability per bit differs from $h_2(\tau)$ by the signed deviation of the error fraction times $\log_2((1-\tau)/\tau)$. There are $2^m$ received blocks, and for each one the rule includes at most $\ell$ possible transmitted symbols. Multiplying by their prior mass $1/q$ bounds the contribution by $2^{-m(x-c(\tau)-\eta/2)}$. This proves the assertion.

**One noise schedule.** Suppose $p>P(R)$. Choose a fixed $R'\in(0,R)$ close enough to $R$ that $P(R')<p$. The integral is continuous in $R$ on $(0,1)$, for example by writing the integrand as $(1-R/c(t))_+$ over $0\le t<1/2$ and using dominated convergence. Let $T$ have distribution function
$$
F(t)=\min\{1,R'/c(t)\}\quad(0\le t<1/2).
$$
It has an atom $R'$ at zero and is supported on $[0,u(R')]$. The tail-integral formula gives $\mathbb E T=P(R')$. Fix $\xi>0$ so small that $P(R')+\xi<p$ and $u(R')+\xi<1/2$. Choose deterministic quantiles $T_1,\ldots,T_N$ of $F$ at ranks $i/(N+1)$ and set $\tau_i=T_i+\xi$. The quantile counts below any $t$ differ from $NF(t)$ by at most one. Integrating the empirical tails also gives $N^{-1}\sum_i T_i\to \mathbb E T$. Draw a uniform outer codeword and corrupt each bit independently with the crossover probability $\tau_i$ of its block. The weight of the noise exceeds $\lfloor pmN\rfloor$ with probability $\exp(-\Omega(mN))$ by Hoeffding's inequality.

For a pass with effective rate $x$, call a block favorable if $T_i\le u(x)$. There are at most $NF(u(x))+1\le NR'/x+1$ such blocks for all large $N$, using $x\ge R-o(1)>R'$. On the other blocks $x-c(\tau_i)\ge c(u(x))-c(u(x)+\xi)$. The right side has a positive uniform lower bound for $R-o(1)\le x\le1$, by strict decrease of $c$ and compactness in $[0,u(R')+\xi]$. The inner bound implies that every unfavorable block contributes an agreement with probability at most $2^{-a m}$. By (1), coverage requires agreements in at least $\gamma N$ unfavorable blocks for some $\gamma>0$ independent of the pass and all sufficiently large $N$. Indeed, the required count minus the favorable count is at least $(R_N-R'-o(1))N/x-1$.

For a fixed pass, the agreements on the unfavorable blocks are indicators that are mutually independent on any set of at most $\lfloor\lambda N\rfloor$ positions, since both the uniform outer symbols and the added noises have that property as pairs. For $d=\lfloor N\min(\lambda/2,\gamma/2)\rfloor$, a union bound over subsets of $d$ positions shows that the probability of at least $\gamma N$ such agreements is at most $\binom Nd 2^{-a m d}=2^{-\Omega(mN)}$. The constant in the exponent does not depend on the pass. A union bound over all $2^{o(mN)}$ passes and over the invalid-noise event leaves a valid transmitted–received pair on which every pass fails to include the transmitted word.

### Claim 2

Choose $R_1>R$ with $P(R_1)>p$. Fix a finite mesh $0=t_0<t_1<\cdots<t_D=u(R_1)$ fine enough that
$$
\sum_{j=1}^{D}(t_j-t_{j-1})\left(1-\frac{R_1}{c(t_j)}\right)>p.
\tag{2}
$$
Take $m=\lfloor(\log_2 N)/2\rfloor$, $q=2^m$, and identify the alphabet with all $m$-bit strings. The inner list in pass $j$ consists of all strings at distance at most $\lfloor mt_j\rfloor$ from the received block. Its size $\ell_j$ is at most $2^{m h_2(t_j)}$ by the standard binomial entropy bound. The outer agreement threshold is $g_j=\lceil R_1 N/c(t_j)\rceil$. For a pair of binary words at distance at most $pmN$, let $F_N(t)$ be the fraction of blocks with relative distance at most $t$. If $F_N(t_j)\le R_1/c(t_j)$ for every $j$, the mean block distance is at least the left side of (2), by integrating the tail on each mesh interval using its right endpoint. This contradicts the radius. Thus some pass has agreement at least $g_j$.

It remains to choose one outer code on which the prescribed list queries all have subexponential output. Choose a uniform dimension-$\lfloor RN\rfloor$ subspace of $\mathbb F_q^N$. For any fixed input lists of size $\ell_j$ or less, the set of ambient words agreeing in at least $g_j$ positions has size at most $q^N2^N(\ell_j/q)^{g_j}$, by a union bound over sets of matched positions. A specified ordered $d$-tuple of independent ambient words lies in the random subspace with probability at most $q^{-d(N-\lfloor RN\rfloor)}$. This follows by taking the ratio of the counts of independent $d$-tuples in the subspace and ambient space. A list of size greater than $q^{d-1}$ contains an independent $d$-tuple. There are at most $q^{N\ell_j}$ input-list tuples to check, since smaller lists can be enlarged to size $\ell_j$. The probability of a violation is therefore at most
$$
2^{mN\ell_j+Nd-mNd(R_1-R)} .
$$
For example, choose $d=\lceil4\ell_j/(R_1-R)\rceil$ for that pass. Then $d=O(q)=O(\sqrt N)$ and the probability tends to zero, uniformly over the fixed mesh. The list bound $q^{d-1}$ is $2^{o(mN)}$.

Finally, for every fixed nonzero vector in the ambient space the probability that it is in the dual of the random outer code is at most $q^{-\lfloor RN\rfloor}$. There are at most $2^N q^{\lfloor RN/3\rfloor}$ vectors of weight at most $\lfloor RN/3\rfloor$. Thus the dual has distance greater than $\lfloor RN/3\rfloor$ with probability tending to one. This means each projection onto at most $\lfloor RN/3\rfloor$ positions is surjective. Otherwise a nonzero linear functional on those positions would annihilate its image and give a short nonzero dual word. Surjectivity of these linear maps gives the required joint uniformity. The list bounds and dual distance hold simultaneously with positive probability at all sufficiently large $N$. The strict bound $P(R)<u(R)$ follows because the integrand is strictly smaller than one everywhere in its interval of integration. In particular, at any fixed $p\in(0,1/2)$, continuity shows a strict rate gap below $c(p)$ in this architecture.

### Claim 3

For a single pass with $x\to x_\infty>0$, corrupt a fixed fraction $\alpha$ of the blocks with $\operatorname{BSC}(\tau)$, leaving the other blocks uncorrupted. Choose $\tau>u(x_\infty)$ with $\tau<1/2$ and $\alpha\tau<p$. Up to an event of vanishing probability, the word is inside the valid radius. The inner bound and Markov's inequality show that the fraction of corrupted blocks whose inner lists include the true symbols tends to zero. Thus, if $R/x_\infty>1-\alpha$, the inner pass falls below its required agreement from (1) with probability tending to one. Taking $\alpha$ arbitrarily close to $\min(1,p/\tau)$ and then $\tau$ arbitrarily close to $u(x_\infty)$ from above proves the radius bound for every positive $R\le x_\infty$. This includes $x_\infty=1$, where one takes $\tau\downarrow0$ and obtains zero radius. If $R>x_\infty$ then (1) is impossible even with $g=N$. Maximizing the allowable rate at a fixed $p$ over $x_\infty$ gives $\max_{x_\infty>0}x_\infty(1-p/u(x_\infty))_+$, with the zero endpoint value where $u(x_\infty)=0$. This is the list Zyablov expression in Guruswami–Rudra.

### Claim 4

Take an $[N,K]$ Reed–Solomon outer code, with $K\ge2$ for all large $N$ since the limiting binary rate is positive. Set $D=K-1$. A soft pass gives a nonnegative integral multiplicity $M_i(a)$ to each symbol $a$ at each coordinate $i$, using only the received block $i$. It may choose the column scale using the full received word if the normalized column is still determined by the prescribed local rule. For an outer word $X$, write its score as $S=\sum_i M_i(X_i)$ and the interpolation cost as
$$
C_M=\frac12\sum_{i,a}M_i(a)(M_i(a)+1).
$$
Let $\mathcal N_D(h)$ count pairs $(u,v)$ of nonnegative integers with $u+Dv\le h$. The exact sufficient inclusion criterion of Koetter–Vardy, Theorem 3, is $\mathcal N_D(S-1)>C_M$. In fact the interpolation weighted-degree bound is the least $h$ with $\mathcal N_D(h)>C_M$, and this bound must be strictly below the score.

At each coordinate abbreviate $w=M_i(X_i)$, $A=\sum_a M_i(a)^2$, and put $z=w^2/A$ if $A>0$ and $z=0$ otherwise. Write $C_i=\sum_a M_i(a)(M_i(a)+1)/2$. For every integer $j\ge0$,
$$
C_i\ge (j+1)w-\frac{j(j+1)}{2}z .
\tag{3}
$$
For $w=0$ this follows from $C_i\ge0$. For $w>0$ the difference between the two sides is
$$
\frac z2(w/z-j)(w/z-j-1)+\frac12\sum_{a\ne X_i}M_i(a).
$$
If the other multiplicities vanish then $z=1$ and the product is nonnegative since $w$ is an integer. If any other multiplicity is positive then the last term is at least $1/2$, whereas the product term is at least $-z/8\ge-1/8$. This proves (3).

If $S=0$, the certificate fails. If $S>0$ take $j=\lfloor(S-1)/D\rfloor$. Then $\mathcal N_D(S-1)=(j+1)S-Dj(j+1)/2$. By summing (3), $\sum_i z_i\le D$ would imply $C_M\ge\mathcal N_D(S-1)$. Thus the exact certificate requires
$$
\sum_i z_i>D .
\tag{4}
$$
This deduction uses the integer multiplicities and includes the small-score range, where replacing the exact condition by its square-root sufficient bound would only exclude that weaker certificate.

At a fixed block $i$, view $z_i$ as the function of the symbol $X_i$ and the received block $Y_i$. For fixed $Y_i$, the sum of this function over all symbols is at most one, by its definition as a squared and normalized multiplicity. Therefore the inner bound in Claim 1 applies with $\ell=1$ and $x=r$. In its typical-event calculation, sum the weights $z_i(a,Y_i)$ instead of the indicator of a list. On an unfavorable block $\mathbb E z_i\le 2^{-am}$ with the same uniform estimate. The condition (4) has normalized threshold $D/N=R_N/r-1/N$, at the effective rate $r$. For the noise schedule of Claim 1 there are at most $NR'/r+1$ favorable blocks. Thus certification requires $\sum_{i\in B}z_i\ge\gamma N$ on the unfavorable set $B$, with a fixed $\gamma>0$.

For the concentration bound, the $z_i$ are nonnegative, at most one, and mutually independent on subsets of at most $\lfloor\lambda N\rfloor$ coordinates, as they depend only on their own symbol and noise. Choose $d=\lfloor N\min(\lambda/2,\gamma/2)\rfloor$. The expected sum of products $\prod_{t=1}^d z_{i_t}$ over ordered $d$-tuples of distinct unfavorable positions is at most $(N2^{-am})^d$. If the sum of the $z_i$ on those positions is $s\ge\gamma N$, the same sum of products is at least $s(s-1)\cdots(s-d+1)\ge(\gamma N/2)^d$. To see this, build an ordered tuple one position at a time and observe that removing each previously used position decreases the weight available for the next one by at most one. Markov's inequality gives a certificate probability at most $(2^{1-am}/\gamma)^d=2^{-\Omega(mN)}$. This also holds for local normalized columns if a common or columnwise scale is selected globally, since no such scaling changes the $z_i$. The union bound in Claim 1 now includes the soft passes.

For a family of only soft passes, use the fixed-fraction corruption of Claim 3 with $x_\infty=r_\infty$ and the concentration argument just given in place of Markov on the agreement fraction. The required sum in (4) exceeds the number of uncorrupted positions by $\gamma N$ whenever $R/r_\infty>1-\alpha$, with $\alpha\tau<p$ and $\tau>u(r_\infty)$. All those inequalities can be strict when $p>u(r_\infty)(1-R/r_\infty)$. The same union bound applies.

## Verification

This attempt uses the frozen problem's binary Hamming radius and requires every close transmitted word to be included. Its upper bound is for the specified architecture and its matching construction does not supply a deterministic polynomial-time Turing machine. The list bounds in Claim 2 allow growth with blocklength. I checked the floor and ceiling in the radius and agreement guarantees, the uniformity of the inner converse over passes, and the dual-distance calculation in the outer construction.

For novelty I read Guruswami–Rudra's list Zyablov and Blokh–Zyablov arguments, their random concatenation theorem, Jeronimo–Shagrithaya's local-property construction, and the recent expander list-decoding work cited below. I searched for “multiple thresholds list recovery converse binary concatenation,” “binary list decoding generalized minimum distance converse Zyablov” and “list recovery varying inner list sizes concatenated codes.” Guruswami–Rudra's Blokh–Zyablov construction uses separate outer component codes and inner subcodes with previously decoded data. The results here concern multiple passes to a single fixed outer code. I found no single-outer converse with this integral or matching construction in the checked sources. Koetter–Vardy and later work analyze the certificate in terms of scores, interpolation costs and posterior probabilities. I checked the exact weighted-degree criterion in Theorem 3 of the published article and searched for “Koetter Vardy upper bounds number errors concatenated codes” and “Koetter Vardy posterior outer capacity binary concatenation.” The integer inequality (3) applies to every multiplicity matrix, and the block noise schedule rules out all prescribed blockwise certification rules at once.

I checked (3) in exact integer arithmetic for all four-symbol columns with multiplicities from zero through four and $0\le j\le8$. The true symbol can be taken as the first entry by relabeling. The proof of (3) covers arbitrary alphabet sizes and multiplicities.

```python
from itertools import product

checks = 0
for multipliers in product(range(5), repeat=4):
    w = multipliers[0]
    a = sum(v * v for v in multipliers)
    twice_cost = sum(v * (v + 1) for v in multipliers)
    for j in range(9):
        assert a * twice_cost >= 2 * a * (j + 1) * w - j * (j + 1) * w * w
        checks += 1
assert checks == 5625
```

## Dead ends

- The blockwise hard and soft approaches were motivated by the fact that combinatorially capacity-achieving binary concatenations exist. A single hard pass loses the fraction of blocks that are too noisy at its own effective rate. Different passes call for different blocking thresholds. Claim 1 supplies a joint obstruction by choosing one noise schedule across the blocks. It leaves open algorithms that pass the full binary costs, share information between blocks before computing candidate lists, or exploit particular lists from the inner encoders to bound the outer search.
- The AEL permutation preserves the binary concatenated code itself. Its outer decoder works in the larger alphabet after regrouping the permuted bits. This does not directly turn its radius in that alphabet into the desired binary radius.

## References

- Prior attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-wave-explicit-list.md](2026-12-03-codex-wave-explicit-list.md).
- V. Guruswami and A. Rudra, “Explicit codes achieving list decoding capacity: Error-correction with optimal redundancy,” IEEE Trans. Inf. Theory, 2008. [Published version](https://cse.buffalo.edu/faculty/atri/papers/coding/FRS-ieeeit.pdf).
- V. Guruswami and A. Rudra, “Better binary list-decodable codes via multilevel concatenation,” IEEE Trans. Inf. Theory, 2009. [Author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/BZ-ld.pdf).
- V. Guruswami and A. Rudra, “The existence of concatenated codes list-decodable up to the Hamming bound,” IEEE Trans. Inf. Theory, 2010. [Author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/concat-capacity.pdf).
- F. G. Jeronimo and N. Shagrithaya, “Probabilistic guarantees to explicit constructions: Local properties of linear codes,” STOC 2026. [Author preprint](https://arxiv.org/abs/2510.06185).
- S. Srivastava and M. Tulsiani, “List decoding expander-based codes up to capacity in near-linear time,” FOCS 2025. [Author preprint](https://arxiv.org/abs/2504.20333).
- R. Koetter and A. Vardy, “Algebraic soft-decision decoding of Reed–Solomon codes,” IEEE Trans. Inf. Theory, 2003. [Published version](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf).
