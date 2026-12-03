---
problem: locally-correctable-codes-constant-rate
date: 2026-12-03
attempter: codex-wave-lcc
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any constant-rate binary linear code and any fixed positive correction radius, most information-set coordinates have a distribution on valid noisy inputs under which every randomized single-parity decoder has at most polynomially small advantage. Full correction at a constant advantage requires a positive fraction of the query sets to have generator-column nullity $\Omega(\log n)$, even after puncturing a small target-specific set of positions. A version for adaptive correctors holds along their realized query paths. The polylogarithmic query question remains open.

## Approach

I first examined whether the block-wise polylogarithmic construction of Yankovitz could be read through binary projections and whether the earlier rank-sensitive Fourier reduction could support an unrestricted converse. I then used the random sampling argument of Katz and Trevisan to find target-specific sets that meet every short parity recovery. Uniform noise on these sets removes the short parities from the decoder's correlation. Independent bit flips on the other coordinates attenuate all the remaining parities.

Fix a binary linear $[n,k]$ code with rank-$k$ generator matrix $G$ whose columns are $g_j$. Write $c_j(m)=m^\top g_j$. An information set $I$ is a set of $k$ column indices whose columns are independent. A parity recovery for $i$ is a support $S\subseteq[n]$ with $\sum_{j\in S}g_j=g_i$. It may contain $i$.

## Claims

1. **[proved]** Let $I$ be any information set, and let $t\ge1$ and $b\ge0$ be integers. For $0<a<1$, put
   $$
   P=1-(1-a^t)^{\lfloor b/t\rfloor+1}.
   $$
   All but at most $an/P$ targets in $I$ admit a set $H_i$ of size at most $b$ that meets every parity recovery of size at most $t$. The choices of $H_i$ depend only on the code and the target.

2. **[proved]** Fix $i,H_i$ as in Claim 1. Let $D=\lfloor\delta n\rfloor$, $b\le D$, $0<p<1/2$ and $\theta=1-2p$. Draw a uniform message $M$ and an independent error vector $E$ with fair bits on $H_i$ and Bernoulli-$p$ bits off $H_i$, all independent. Write $\tau=\Pr(|E|>D)$ and assume $\tau<1$. Every decoder that draws one signed parity of the received word has worst-case success on this target at most
   $$
   \frac12+\frac{\theta^{t+1}+\tau}{2(1-\tau)}.
   $$
   This holds even if the decoder may draw parities of arbitrary length or use an unbiased output.

3. **[proved]** In the setting of Claim 2 let a nonadaptive corrector have success at least $1/2+\varepsilon$ on every valid word for $i$. For its random query support $Q$ with duplicate positions removed, set
   $$
   \nu(Q)=|Q\setminus H_i|-\operatorname{rank}G_{Q\setminus H_i}.
   $$
   For each integer $v\ge1$,
   $$
   \Pr(\nu(Q)\ge v)
   \ \ge\ 2\varepsilon-(1+2\varepsilon)\tau-2^{(v-1)/2}\theta^{t+1}.
   $$
   For an adaptive corrector the same lower bound holds with $2^{v-1}$ in place of $2^{(v-1)/2}$, using the realized query support under the law of $M,E$ and the corrector's seed.

4. **[proved]** Suppose $k\ge Rn$ with fixed $0<R\le1$, and fix $\delta>0$, $\varepsilon>0$ and $0<\eta<1$. For all sufficiently large $n$, at least $(1-\eta)k$ of the targets in **each** information set obey both conclusions below.

   - The advantage of every randomized single-parity decoder is at most $O(n^{-\kappa})$ for some $\kappa>0$ depending on $R,\delta,\eta$.
   - For any full constant-advantage nonadaptive corrector, the probability it queries a set of nullity at least $c\log n$ after removing a set $H_i$ of size at most $\delta n/4$ is at least $2\varepsilon-o(1)$. Here $c>0$ depends on $R,\delta,\eta$. For adaptive correctors the statement holds with a smaller $c$ and with probability over the seed and the constructed valid noisy-input distribution.

## Details

### Claim 1

Call $i\in I$ resistant if no set of size at most $b$ meets all its parity recoveries of size at most $t$. Because $g_i\ne0$, every such recovery is nonempty. For a resistant target, take a maximal disjoint family of these recoveries. Its union meets all of them, so its size exceeds $b$. The family therefore has at least $\lfloor b/t\rfloor+1$ members.

Sample $A\subseteq[n]$ by including each coordinate independently with probability $a$. The chance that some member of the disjoint family for a resistant target is contained in $A$ is at least $P$. Each such success implies $g_i\in\operatorname{span}\{g_j:j\in A\}$. For any realization of $A$, the number of resistant information-set columns in this span is at most its rank, which is at most $|A|$. If there are $h$ resistant targets, taking expectations gives $hP\le an$.

### Claims 2 and 3

For a deterministic decoder seed with query set $Q$, let the output sign be $f_Q\colon\mathbb F_2^Q\to\{-1,1\}$. The Walsh expansion uses characters $\chi_S(y)=(-1)^{\sum_{j\in S} y_j}$ and coefficients $\widehat f_Q(S)=2^{-|Q|}\sum_y f_Q(y)\chi_S(y)$. Orthogonality over $M$ removes the parities whose column sum differs from $g_i$. The fair noise on $H_i$ removes the parities that meet $H_i$. Thus under the unconditioned noisy-input law the seed's target correlation is
$$
\mathbb E[(-1)^{c_i(M)} f_Q(c(M)_Q+E_Q)]
=\sum_{\substack{S\subseteq Q\setminus H_i\\\sum_{j\in S}g_j=g_i}}
\widehat f_Q(S)\,\theta^{|S|}.
$$
Every surviving support has size at least $t+1$. For a signed parity the sum has at most one term of magnitude at most $\theta^{t+1}$. Averaging over the decoder's seed preserves this upper bound. Conditioning on $|E|\le D$ increases the upper bound on correlation to $(\theta^{t+1}+\tau)/(1-\tau)$ since correlation on the complementary event is at least $-1$. Some valid pair $(M,E)$ has success no larger than the conditional mean, giving Claim 2.

For an arbitrary Boolean rule the family of surviving supports, if nonempty, is an affine coset of size $2^{\nu(Q)}$. Parseval gives $\sum_S|\widehat f_Q(S)|^2=1$. Cauchy–Schwarz bounds the magnitude of the displayed correlation by $2^{\nu(Q)/2}\theta^{t+1}$. For seeds with $\nu(Q)<v$ this is at most $2^{(v-1)/2}\theta^{t+1}$. The other seeds have correlation at most $1$. A corrector valid at radius $D$ has unconditional correlation at least $2\varepsilon(1-\tau)-\tau$. Comparing these two bounds proves the nonadaptive statement. A fixed query tuple in the paired Lean predicate is a seed of this form, including when it repeats a position.

For the adaptive statement, fix the seed to obtain a deterministic binary decision tree. A feasible leaf specifies an assignment $y_Q=u$ to its distinct queried coordinates, and this assignment suffices to enter the leaf. The leaf indicator has Fourier coefficients $2^{-|Q|}\chi_S(u)$ for $S\subseteq Q$. With the leaf's output sign, the same character calculation bounds the magnitude of its *unconditional* contribution to correlation by $2^{-|Q|}2^{\nu(Q)}\theta^{t+1}$. The sum of $2^{-|Q|}$ over leaves is $1$, because their regions partition the cube under a uniform received word. Summing over low-nullity leaves and seeds gives at most $2^{v-1}\theta^{t+1}$. The other leaves contribute at most their probability under the actual unconditioned noisy-input law. The same lower bound on unconditional correlation now proves the adaptive inequality.

### Claim 4

Set $a=\eta R/2$, $p=\min(\delta/8,1/4)$, and $b=\lfloor n\min(\delta/4,1/4)\rfloor$. Choose any $\lambda$ strictly between $0$ and $1/\log(1/a)$, with natural logarithms, and use $t=\lfloor\lambda\log n\rfloor$. For large $n$ this is positive. Since $a^t\ge n^{-\lambda\log(1/a)}$ and $\lfloor b/t\rfloor+1$ is of order $n/\log n$, $P$ tends to $1$. In particular $an/P\le\eta k$ eventually.

The count of off-$H_i$ flips has mean at most $pn$. The count on $H_i$ is at most $b$, so the margin $\lfloor\delta n\rfloor-b-pn$ is at least a positive multiple of $n$ for large $n$. Hoeffding's inequality gives $\tau\le\exp(-c_0 n)$ for some $c_0>0$, uniformly over the chosen $H_i$. Claim 2 now gives its polynomial bound with $\kappa=\lambda\log(1/\theta)$, using $t+1>\lambda\log n$.

Take $v=\lceil c\log n\rceil$ with $0<c<2\kappa/\log 2$ in the nonadaptive case, or $0<c<\kappa/\log 2$ in the adaptive case. Both error terms in Claim 3 are $o(1)$. In the adaptive case conditioning on valid errors changes the probability of any event by at most $\tau$, so the bound continues to hold under the valid noisy-input law. Since $\nu(Q)\le|Q|\le q$, this recovers the logarithmic lower bound on the original query budget. A bound of $O(\log\log n)$ on query nullity on all but a vanishing fraction of seeds would contradict Claim 3. Puncturing can only decrease nullity, so this also excludes that bound on unpunctured query sets.

## Verification

The probability proof uses disjoint recovery supports only for the sampling in Claim 1. The noise used for Claims 2 and 3 is independent of this sample, and its invalid tail is accounted for before converting to adversarial guarantees. Checked the treatment of duplicate queries, possibly empty recovery cosets, and adaptive leaf weights. The frozen existential statement remains open.

For prior art I read Katz–Trevisan's author copy for the disjoint-set sampling argument, Grigorescu–Kumar–Manohar–Mon for binary parity normal forms, and Janzer–Manohar and Lin for recent strong fixed-query bounds. I also checked the noisy-local-influence analysis of Cheraghchi–Gal–Mills and searched for “locally decodable codes Fourier noise dual coset rank deficiency,” “linear randomized parity decoder constant rate lower bound,” and “growing query local correction rank deficiency.” Katz–Trevisan bound blocklength from the number and size of recovery sets. A normal-form matching result such as Lin's Fact 3.3 supplies many disjoint recoveries but with a $1/q$ loss in the availability parameter. It gives no constant-radius one-parity corrector for growing $q$. The previous catalog attempt bounds the efficiency of a Fourier reduction conditional on the query nullity. The result here combines target-specific removal, product noise, and the parity coset to force logarithmic nullity for full correction at positive rate and to limit randomized single-parity decoding at every query budget. I found no statement of these conclusions in the sources checked and make no priority claim for the component techniques.

The following exact finite check expands the signed joint mass of each leaf directly by message and error, then compares it with the character formula. It enumerates every rank-two binary generator of length four, every distinct nonzero target column, and every query support and assignment. It uses $t=1$, $H_i=\{j:g_j=g_i\}$ and $p=1/4$. All $38{,}880$ comparisons passed. The general bounds follow from the proofs above.

```python
from itertools import product
from math import prod

n = 4
masks = range(1 << n)
denominator = 4 ** (n + 1)

def sign(mask):
    return (-1) ** mask.bit_count()

checked = 0
for columns in product(range(4), repeat=n):
    if len(set(columns) - {0}) < 2:
        continue
    sums = [0] * (1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        sums[mask] = sums[mask ^ bit] ^ columns[bit.bit_length() - 1]
    words = [sum(((message & col).bit_count() % 2) << j
                 for j, col in enumerate(columns)) for message in range(4)]
    for target in set(columns) - {0}:
        hit = sum(1 << j for j, col in enumerate(columns) if col == target)
        atom = [0] * (1 << n)
        for error in masks:
            weight = prod(2 if (hit >> j) & 1 else
                          1 if (error >> j) & 1 else 3 for j in range(n))
            for message, word in enumerate(words):
                atom[word ^ error] += sign(message & target) * weight
        for query in masks:
            recovery = [s for s in masks
                        if s & ~(query & ~hit) == 0 and sums[s] == target]
            for answer in masks:
                if answer & ~query:
                    continue
                direct = sum(atom[y] for y in masks if y & query == answer)
                walsh = sum(sign(s & answer) *
                            (denominator >> (query.bit_count() + s.bit_count()))
                            for s in recovery)
                assert direct == walsh
                checked += 1
print(checked)
```

## Dead ends

- Yankovitz's Theorem 1.4 counts full outer blocks as queries. In the projection step, Eq. (1.5), a cell at a queried point is replaced by $\sum_{H\in\mathcal H}a^H c_H$. For a direction with all components nonzero, every coefficient is nonzero. Evaluating this projection on an unrestricted block stored in its coefficient coordinates requires reading each field cell, even on an uncorrupted block. Indeed, changing any unread cell changes the projection and leaves the transcript fixed. This blocks the direct projection-reading implementation. It leaves open whether a different representation or a joint decoder across blocks can read few binary positions.
- The rank-sensitive parity reduction of the previous attempt suggested looking for low-nullity query sets. Claim 4 rules out the needed uniform prevalence of such sets in a constant-rate full corrector. It also gives a reason that preserving constant bias through a single random parity would fail. Nonlinear processing of a redundant query set can still recover the target. For example, for large even $q$, take $r=q/2$ and a uniform random $r$-by-$q$ binary matrix $G'$. For any nonzero $m$, $(G')^\top m$ is uniform, and for any nonzero $s$, $G's$ is uniform. With $V=\sum_{w\le q/16}\binom qw$, the probability that some nonzero message has encoded weight at most $q/16$ or that some support of size at most $q/16$ represents $e_1\in\mathbb F_2^r$ is at most $(2^r-1)V2^{-q}+(V-1)2^{-r}\le(2V-1)2^{-q/2}$. This tends to zero since $h_2(1/16)<1/2$. A resulting local view can correct $\lfloor q/32\rfloor$ errors by nearest-neighbor decoding and recover $m_1$ even though it has no parity recovery for $m_1$ of length at most $q/16$. Taking independent copies of the view has minimum distance at most $q$, so an adversary can corrupt one whole block when $q=o(n)$. The remaining problem is how robust local views can coexist across an entire constant-rate code.

## References

- Prior attempt [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
- J. Katz and L. Trevisan, “On the efficiency of local decoding procedures for error-correcting codes,” STOC 2000. [Author copy](https://lucatrevisan.github.io/pubs/stoc00kt.pdf).
- S. Kopparty, O. Meir, N. Ron-Zewi, and S. Saraf, “High-rate locally correctable and locally testable codes with sub-polynomial query complexity,” JACM, 2017, Theorem 1.1. [Article](https://doi.org/10.1145/3051093) and [author copy](https://arxiv.org/abs/1504.05653).
- T. Yankovitz, “Asymptotically good large-alphabet LDCs with polylogarithmic query complexity,” ECCC TR25-168, revision 1, Theorem 1.4 and §1.4.5. [Primary source](https://eccc.weizmann.ac.il/report/2025/168/revision/1/).
- E. Grigorescu, V. M. Kumar, P. Manohar, and G. Mon, “Relaxed vs. full local decodability with few queries: Equivalence and separations for linear codes.” [Author preprint](https://arxiv.org/abs/2511.02633).
- O. Janzer and P. Manohar, “Reed–Muller codes are optimal binary linear 3-query LCCs.” [Author preprint](https://arxiv.org/abs/2611.03145v1).
- A. D. Lin, “A short proof and generalization of the rainbow cycle theorem and improved bounds for binary even-query LCCs.” [Author preprint](https://arxiv.org/abs/2611.05034v1).
- M. Cheraghchi, A. Gal, and A. Mills, “Correctness and corruption of locally decodable codes,” §3, ECCC TR12-172, revision 1. [Primary source](https://eccc.weizmann.ac.il/report/2012/172/revision/1/).
