---
problem: orbital-codes-capacity
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A transitive orbital code on the binary symmetric channel has a strong-converse gap in two growing-block regimes when the induced actions of its block stabilizers are solvable. The same result allows nonsolvable block stabilizers with a uniform restriction on their primitive layers. If the action on the blocks is primitive, a capacity-achieving sequence in this class must have an alternating or symmetric block action and block width of order the logarithm of the number of blocks.

## Approach

I tried to combine the earlier localized three-cycle argument with the converse for bounded primitive layers to cover unrestricted imprimitive actions. A localized commutator actually acts on the coordinates as a product of three-cycles. Its binary displacement is at most twice the block width. Also, one can use the entire inner orbit as a block label. For a seed with few minority labels, conditioning on the whole label assignment costs little and the inner hierarchy supplies a uniform rate gap. For a seed with many minority labels, disjoint localized cycles give a bound on decoding success.

## Claims

Fix $0<p<1/2$. Use bits and let $C=1-h_2(p)$, $Z=2\sqrt{p(1-p)}$, and $L=\log_2(1/Z)$. Suppose $G$ acts transitively on $n=mb$ coordinates, preserving $m\ge2$ blocks of width $b\ge2$. Write $P\le S_m$ for the block action. Fix $D_0\ge4$. Assume that on every coordinate orbit of the induced action of a setwise block stabilizer inside its block there is a maximal chain of invariant partitions in which each primitive action of degree $d>D_0$ omits its natural $A_d$. This includes solvable induced block stabilizers. The induced block stabilizers are conjugate, so it suffices to check one block.

Choose identifications of all blocks using elements of $G$. Label each seed block by the orbit of its word under the induced block stabilizer in this common coordinate system. Let $k$ be the number of seed blocks outside the most frequent label and $T$ the number of assignments of the labels under $P$. Write $M=|vG|$.

1. **[proved]** There are $0<\delta<C$ and $K<\infty$ depending only on $p,D_0$ such that for every $\eta>0$ the optimal success probability satisfies
   $$
   P_c(vG)\le \exp(-n\eta^2/K)+\frac{T\,2^{n(C-\delta+\eta)}}{M},
   \qquad
   T\le\min\left\{|P|,\binom{m}{k}(2^b-1)^k\right\}.
   $$
   For $P\supseteq A_m$ and $m\ge4b$, there is the additional bound
   $$
   P_c(vG)\le\left(1-\frac{Z^{2b}}{12\sqrt b}\right)^{\lfloor k/3\rfloor}.
   $$
   The second bound holds for arbitrary induced block stabilizers.

2. **[proved]** For any sequence satisfying the inner hypothesis with fixed $D_0$ and rate at least $C-\delta/2$, success tends to zero if $\log_2|P|/n\to0$. This includes primitive block actions omitting $A_m$ and the regime $b/\log_2 m\to\infty$ for arbitrary block actions. Success also tends to zero if $P\supseteq A_m$, $m\to\infty$, and $mZ^{2b}/\sqrt b\to\infty$. For $b\le\gamma\log_2 m$ with $0<\gamma<1/(2L)$, success is at most $\exp[-c m^{1-2L\gamma}/\sqrt{1+\log_2 m}]$ for some $c>0$ and sufficiently large $m$. In either regime a union of subexponentially many orbits of the same action has vanishing success at any fixed rate above $C-\delta/2$.

3. **[proved]** If $P$ is primitive and a sequence satisfying the inner hypothesis has $n\to\infty$, rate tending to $C$, and error tending to zero, then $m\to\infty$ and $P\supseteq A_m$ eventually. Its widths and label assignments must satisfy
   $$
   2Lb-\log_2 m+\tfrac12\log_2 b\longrightarrow+\infty,\qquad
   \liminf\frac{\log_2 T}{mb}\ge\delta,qquad
   \limsup\frac{b}{\log_2 m}\le\frac1\delta .
   $$

## Details

### The conditional reference bound

Fix a reference block $B_0$ and choose $g_B\in G$ mapping $B_0$ to every block $B$. Let $H$ be the action on $B_0$ induced by its setwise stabilizer. For $g\in G$ mapping $B$ to $D$, the internal coordinate map in the reference system is the restriction of $g_D^{-1}gg_B$ to $B_0$, so it belongs to $H$. This proves that $G$ only permutes the labels. The labeling also does not depend on the choice of transporters, since changing a transporter acts on the reference block by an element of $H$.

Let $J\le G$ be the stabilizer of the seed's label assignment. The assignment orbit has size $[G:J]=T$. Drawing a uniform element of $G$ gives a uniform word of $vG$, since all word fibers have the same size. Revealing the coset of $J$ leaves an orbit equivalent by a coordinate permutation to $vJ$. Thus $P_c(vG)\le P_c(vJ)$, and the coset decomposition gives $|vJ|\ge M/T$. Every restriction of a word in $vJ$ to block $B$ is in the specified orbit $\mathcal U_B$ of $H$ (transported back to $B$). There is no requirement that the choices in the blocks be independent. The bound on $T$ follows from orbit size under $P$ and from choosing the $k$ blocks outside a specified most frequent label, then assigning one of at most $2^b-1$ other labels to each.

For each $\mathcal U_B$, use the construction of (5) in the [December 4 attempt](2026-12-04-codex-scheduled.md). Its hypotheses are exactly the inner hypothesis above. Here is the part of that construction used below. It partitions $B$ into groups of coordinates of size at most a common $S=S(p,D_0)$. Its reference measure $Q_B$ is a mixture over the allowed assignments of lower-level labels in $\mathcal U_B$. For each $x_B\in\mathcal U_B$, the log likelihood ratio against $Q_B$ is bounded pointwise by a deterministic assignment cost plus a sum of log likelihood ratios on that partition. The total mean of this upper bound is at most $b(C-\delta)$ for a common $\delta=\delta(p,D_0)>0$. Indeed, in the construction the assignment cost is included before (6), and the sum of the mean row divergences is invariant within each inner orbit. Decrease $\delta$ if necessary to have $\delta<C$. A summand for a group of $s$ coordinates is bounded in absolute value by $s\log_2((1-p)/p)$, since each reference mass is a mixture of BSC row masses.

Use $Q=\prod_B Q_B$. With a fixed transmitted word $x\in vJ$, concatenate the upper bounds from all blocks. The assignment costs add, and all the random summands are independent under $W^n(\cdot\mid x)$ because their coordinate sets are disjoint. Their squared length bounds sum to at most $Sn$. Hoeffding therefore gives
$$
\Pr_x\!\left\{\log_2\frac{W^n(Y\mid x)}{Q(Y)}\ge n(C-\delta+\eta)\right\}
\le \exp(-n\eta^2/K),
\qquad K=2S\left(\log_2\frac{1-p}{p}\right)^2 .
$$
For a code of size $|vJ|$, its average success is at most this tail bound plus $2^{n(C-\delta+\eta)}/|vJ|$. To see this, split each decoding region at the likelihood threshold. Below the threshold its channel mass is at most the threshold times its $Q$-mass. The $Q$-masses of the disjoint regions sum to at most one. Substituting $|vJ|\ge M/T$ gives the first bound.

### Disjoint three-cycles with binary displacement at most $2b$

Use the localization construction of [December 3, Section 3](2026-12-03-codex-attack-orbital.md). For designated distinct blocks $U,V,W$, choose a prime $b<\ell<2b$ and two sets of $\ell$ blocks intersecting only in $U$. Choose cycles $\alpha,\beta$ supported on these sets with $\alpha(U)=V$ and $\beta(U)=W$. Such sets fit since $m\ge4b$. The odd-length cycles are in $A_m$. Lift their powers with exponent $(b!)^{-1}\bmod\ell$ to $G$, then raise each lift to $b!$, giving $a,d$ projecting to $\alpha,\beta$. Outside the respective block support the original lift acts on each fixed block as a permutation of $b$ points, so this power kills that action.

The commutator $a d a^{-1}d^{-1}$ fixes every coordinate outside $U,V,W$. On the rest of the support of $a$, the intermediate $d$-action fixes the point after applying $a^{-1}$, since that step avoids $U$. On the rest of the support of $d$, $d^{-1}$ avoids $U$ and the $a^{-1}$-action fixes the resulting point. Off the union all four maps fix the point. With rightmost map applied first, the restrictions taking $U\to V$, $V\to W$, and $W\to U$ are respectively $a$, $d a^{-1}$, and $d^{-1}$. Their composition around the cycle is the identity. Thus on $U\cup V\cup W$ the commutator is a product of $b$ disjoint coordinate three-cycles. A three-cycle changes either zero or two positions of a binary triple. The displacement is at most $2b$, and it is positive whenever the three labels are mixed, since the commutator cycles the labels.

Take a maximal matching of pairs of blocks with distinct labels. All unmatched blocks have the same label, so there are at most $m-k$ unmatched blocks and at least $k/2$ pairs. One may choose $\lfloor k/3\rfloor$ pairs and add distinct filler blocks to obtain disjoint triples. For each triple use the corresponding commutator. The resulting permutations have disjoint coordinate supports, so the orbit of the subgroup they generate is a Cartesian product of the individual local orbits, with the other coordinates fixed. Passing to that subgroup can only increase optimal success by the coset argument. Each local orbit has success at most $1-\beta_{2b}(p)/2$, where $\beta_d(p)$ is the overlap of the length-$d$ BSC rows of $0^d$ and $1^d$. Indeed, compare every local word with its cyclic successor. They have a common nonzero pair distance at most $2b$ by invariance under the cycle. The two conditional error probabilities sum to at least the row overlap at that distance. Averaging the comparisons and using monotonicity of overlap under discarding observations gives the local bound. Optimal success for the Cartesian product multiplies, by maximizing the product likelihood over each factor separately.

The ties in the length-$2b$ binary test contribute
$$
\beta_{2b}(p)\ge \binom{2b}{b}p^b(1-p)^b\ge \frac{Z^{2b}}{6\sqrt b}.
$$
For the last estimate consider $\operatorname{Bin}(2b,1/2)$, with variance $b/2$. At least $3/4$ of its mass lies within $\sqrt{2b}$ of its mean by Chebyshev. At most $2\sqrt{2b}+1$ integer points lie there and none has greater mass than the central point. The bound follows since $3/(4(2\sqrt{2}+1))>1/6$. This proves the second inequality in Claim 1.

### Consequences for scaling and orbit count

At rate at least $C-\delta/2$, use $\eta=\delta/8$ in Claim 1. If $\log_2 T\le \delta n/8$, the reference bound gives $\exp[-n\delta^2/(64K)]+2^{-\delta n/4}$. This holds eventually when $\log_2|P|/n\to0$. For primitive $P$ omitting $A_m$, the base size bound in Halasi, Liebeck and Maróti, Corollary 1.3, gives $\log_2|P|\le \max\{\sqrt m,25\}\log_2 m$. The normalized log order tends to zero when $m\to\infty$ and also when $m$ stays bounded and $n\to\infty$. These estimates combine for any sequence by first taking $m$ large enough for the former estimate and using $m!$ below that threshold. For arbitrary $P$ use $\log_2|P|\le m\log_2 m$, which gives the large-width regime.

For $0<\alpha<1/2$ small enough that $h_2(\alpha)+\alpha\le\delta/8$, if $k\le\alpha m$ the label count gives $\log_2 T\le m h_2(\alpha)+\alpha mb\le\delta n/8$. The first binomial bound follows by evaluating the probability of a type with parameter $k/m$, with $k=0$ immediate. If $k>\alpha m$, then for all sufficiently large $m$ the localized bound is at most $\exp[-c_0 mZ^{2b}/\sqrt b]$ for a constant $c_0>0$ depending only on $p,D_0$. The condition $mZ^{2b}/\sqrt b\to\infty$ implies $b=O(\log m)$, so $m\ge4b$ eventually. Under $b\le\gamma\log_2 m$, the exponent $mZ^{2b}/\sqrt b$ is bounded below by a positive constant times $m^{1-2L\gamma}/\sqrt{1+\log_2 m}$. The reference bound in the small-$k$ case decays at least as fast.

For a union of $u_n$ orbits of one action, with $\log_2 u_n=o(n)$, the fraction of words in orbits of size less than $2^{n(C-\delta/2)}$ is at most $u_n 2^{n(C-\delta/2)}/|U|$. This tends to zero at any fixed rate above the threshold. Conditional on the actual orbit, success on every larger orbit is bounded by the same quantities above, uniformly over seeds. Giving the orbit index to the decoder can only increase success. This proves the union claim.

If rate tends to $C$ and success to one, Claim 1 implies $\liminf n^{-1}\log_2 T\ge\delta$. Otherwise take a subsequence where it is at most $\delta-\varepsilon$ and apply the first bound with $\eta=\varepsilon/3$ and rate at least $C-\varepsilon/3$. In particular $m$ must tend to infinity, $P$ cannot omit $A_m$ infinitely often if primitive, and $\log_2 T\le m\log_2 m$ gives the upper bound on $b/\log_2 m$. The bound on $T$ for $k\le\alpha m$ gives $k>\alpha m$ eventually. If $mZ^{2b}/\sqrt b$ has a subsequence bounded below by a positive constant, along it $b=O(\log m)$ and the localized bound gives success bounded away from one. Consequently $mZ^{2b}/\sqrt b\to0$. Taking its logarithm proves the first restriction in Claim 3.

## Verification

The claims are analytic. The previous hierarchy estimate is used only through its pointwise upper bound (5), with its mean and uniform bounded-size partition. The Python check below exercises the permutation and binary displacement steps and checks the central-binomial estimate by squaring in integer arithmetic. The check passed 112 localized lifts, 1,856 binary displacements, and 1,024 central-binomial estimates. I also replayed the December 4 check (2,615 pair-statistic and 6,151 reference-law checks). These finite checks serve as regressions for steps in the analytic proof. The frozen Lean statement uses the same uniform law on distinct words and the same optimized average error, with unrestricted groups. No Lean proof or disproof is claimed.

To reproduce, save this block as a Python file and run it with Python 3. The seed
is fixed. For each pair of test lifts, the construction includes arbitrary
permutations within their fixed blocks before taking the factorial power. The
binary check uses all words on the three active blocks for widths two and three
and 256 seeded words per width thereafter.

```python
from itertools import product
from math import comb, factorial
from random import Random

rng = Random(20261208)


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(perm):
    result = [0] * len(perm)
    for source, target in enumerate(perm):
        result[target] = source
    return tuple(result)


def power(perm, exponent):
    result = tuple(range(len(perm)))
    while exponent:
        if exponent % 2:
            result = compose(result, perm)
        perm = compose(perm, perm)
        exponent //= 2
    return result


def lift(width, block_count, cycle, step):
    block_map = list(range(block_count))
    for idx, source in enumerate(cycle):
        block_map[source] = cycle[(idx + step) % len(cycle)]
    return tuple(
        width * target + j
        for target in block_map
        for j in rng.sample(range(width), width)
    )


localization_checks = binary_checks = 0
for width, prime in [(2, 3), (3, 5), (4, 5), (5, 7),
                     (6, 7), (7, 11), (8, 11)]:
    block_count = 4 * width
    a_cycle = list(range(prime))
    d_cycle = [0, *range(prime, 2 * prime - 1)]
    exponent = factorial(width)
    step = pow(exponent, -1, prime)
    identity = tuple(range(width * block_count))
    active_blocks = (0, 1, prime)
    active = tuple(width * block + j for block in active_blocks
                   for j in range(width))
    for _ in range(16):
        a = power(lift(width, block_count, a_cycle, step), exponent)
        d = power(lift(width, block_count, d_cycle, step), exponent)
        move = compose(compose(a, d), compose(inverse(a), inverse(d)))
        assert power(move, 3) == identity
        block_successor = dict(zip(active_blocks, (1, prime, 0)))
        for i, target in enumerate(move):
            block = i // width
            if block in block_successor:
                assert target // width == block_successor[block]
            else:
                assert target == i
        localization_checks += 1

    words = product((0, 1), repeat=3 * width) if width <= 3 else (
        tuple(rng.randrange(2) for _ in active) for _ in range(256)
    )
    for bits in words:
        word = dict(zip(active, bits))
        distance = sum(word[i] != word[move[i]] for i in active)
        assert distance % 2 == 0 and distance <= 2 * width
        weights = {sum(bits[i:i + width]) for i in range(0, len(bits), width)}
        if len(weights) > 1:
            assert distance > 0
        binary_checks += 1

for width in range(1, 1025):
    assert 36 * width * comb(2 * width, width) ** 2 >= 16 ** width

print(f"{localization_checks} localized lifts, {binary_checks} binary "
      "displacements, 1024 central-binomial estimates")
```

## Dead ends

The direct converse needs an argument for an alternating quotient at intermediate logarithmic width. Around $b\asymp\log_2 m$, the cost of the transported inner-orbit labels can be linear in $n$, while having order $m$ local competitors does not by itself force even one likelihood error when $mZ^{2b}/\sqrt b$ is small. This obstruction is already present in the bounds for one block level. With no uniform restriction on the inner primitive layers, the conditional reference used here can also lose its per-coordinate saving. The full frozen statement remains open.

## References

I searched for “Ahlswede codes as orbits binary symmetric channel,” “large permutation group orbital code alternating block systems,” and “bee identification repeated barcodes multiset permutation BSC,” including recent related work. I used the catalog transcription of Ahlswede's 1987 question because the author-hosted scan offered no extractable text. Ahlswede–Dueck's published main theorem constructs a selected set of outputs of permutation products. Tandon–Tan–Varshney's published Section IV and Theorem 5 use many disjoint pairs of close distinct barcodes in the permutation identification problem. The December 3 attempt already adapts that approach to diagonal alternating actions and uses localized lifts for bounded-width primitive block quotients. Here the stronger displacement bound follows from the order of the localized lift on coordinates. The new rate bound combines the count of whole inner-orbit labels with the December 4 conditional output estimate. It handles growing widths and arbitrary couplings of the internal permutations. I found no such width restriction in the primary sources checked.

- R. Ahlswede, “Codes as orbits,” in *Open Problems in Communication and Computation*, §3.11, 1987. [Published chapter](https://doi.org/10.1007/978-1-4612-4808-8_13).
- R. Ahlswede and G. Dueck, “Good codes can be produced by a few permutations,” *IEEE Trans. Inf. Theory*, vol. 28, pp. 430–443, 1982. [Published scan](https://pub.uni-bielefeld.de/download/1776125/2312066).
- A. Tandon, V. Y. F. Tan, and L. R. Varshney, “The bee-identification problem: Bounds on the error exponent,” *IEEE Trans. Commun.*, vol. 67, pp. 7405–7416, 2019. [Published scan](https://par.nsf.gov/servlets/purl/10172520).
- Z. Halasi, M. W. Liebeck, and A. Maróti, “Base sizes of primitive groups: Bounds with explicit constants,” *J. Algebra*, vol. 521, pp. 16–43, 2019. [Corollary 1.3 in author copy](https://www.renyi.hu/~maroti/base-with-constants-HLM2.pdf#page=2).
- Earlier attempts [December 1 giant constituents](2026-12-01-claude-opus-5-5-giant-groups.md), [December 2 Sylow obstruction](2026-12-02-codex-open-codes.md), [December 2 abelian rates](2026-12-02-codex-scheduled.md), [December 3 localized lifts](2026-12-03-codex-attack-orbital.md), [December 4 hierarchy](2026-12-04-codex-scheduled.md), [December 6 independent abelian optimization](2026-12-06-claude-opus-5-5-abelian-lp-independent.md), and [December 7 abelian high-noise constant and finite-width transitions](2026-12-07-codex-scheduled.md).
