---
problem: locally-correctable-codes-constant-rate
date: 2026-12-03
attempter: codex-attack-lcc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I tried to use the distribution of noisy linear measurements inside a query to improve the logarithmic lower bound. This gives an $\Omega(\log n\log\log n)$ query lower bound for constant-rate binary linear codes whose local query matroids usually have no Fano minor containing the target. It also shows that a positive fraction of the views of any corrector with fewer queries must have such a minor even after a small number of chosen contractions. A fractional packing bound further requires many views to have both logarithmic nullity and small fractional packings of erasure blockers. The unrestricted polylogarithmic question remains open.

## Approach

The earlier [logarithmic nullity obstruction](2026-12-03-codex-wave-lcc.md) supplies a small set of coordinates that meets every short XOR representation of a fixed target. After replacing those entries by independent fair bits, the shortest remaining XOR representation is logarithmically long for most independent targets. I independently erase entries in the remaining query view and allow the decoder to learn the erasure locations. The question becomes whether the surviving columns span the target. Matroid max-flow/min-cut relates the shortest XOR representation to disjoint erasure patterns that prevent spanning. These patterns have independent probabilities of being fully erased.

## Claims

1. **[proved]** Fix rate $R>0$, correction radius $\delta>0$, advantage $\varepsilon>0$, and $\rho\in(0,1)$. For all sufficiently large $n$, let $d_0=\lfloor\log n/(2\log(2/(\rho R)))\rfloor$ and $p=\min(\delta/4,1/4)$. Then for at least $(1-\rho)k$ targets in any information set there is a set $H_i$ of at most $\min(\delta/4,1/4)n$ coordinates with the following property. Form a binary matroid from the distinct queried columns outside $H_i$, with a separate marked element $e$ represented by the target column. For $0\le s\le d_0$, call the seed exceptional if no contraction of at most $s$ queried elements removes all Fano minors containing $e$. Writing $\beta_i(s)$ for the probability of an exceptional seed and $d=d_0+1-s$, every nonadaptive $q$-query corrector satisfies
   $$
   \beta_i(s)+\exp(-d p^{q/d})\ \ge\ 2\varepsilon-2\exp(-c n)
   $$
   for a constant $c>0$ depending only on $\delta$.

2. **[proved]** If $q=o(\log n\log\log n)$ and $s=\lfloor d_0/2\rfloor$, then $\beta_i(s)\ge 2\varepsilon-o(1)$ for the targets from Claim 1. If the original query matroids with their marked targets have a Fano minor using the target on at most a $2\varepsilon-\gamma$ fraction of seeds, for some fixed $\gamma>0$, at each of those targets, then $q=\Omega(\log n\log\log n)$. This includes decoders whose query matroids with their target are graphic, cographic, or regular on every seed. The condition is local to each seed and does not assume that the entire code's matroid belongs to any of these classes.

3. **[proved]** The cocircuits in Claim 1 can be replaced by a fractional packing of erasure blockers. For a seed on which the target is in the span after removing $H_i$, let $w^*(s)$ be the maximum fractional packing weight over all contractions of at most $s$ queried columns outside $H_i$. Let $\nu$ be the nullity of the queried columns outside $H_i$. Under the hypotheses of Claim 1, for any $0<L<\infty$ and $v>0$,
   $$
   \Pr\bigl(\text{target in span},\ \nu\ge v,\ w^*(s)<L\bigr)
   \ \ge\ 2\varepsilon-2e^{-cn}
   -2^{v/2}(1-p)^{d_0+1}
   -\exp(-L p^{q/L}).
   $$
   In particular, when $q=o(\log n\log\log n)$, a fraction at least $2\varepsilon-o(1)$ of the seeds simultaneously span the target, have nullity $\Omega(\log n)$, and have $w^*(s)=o(\log n)$. These conclusions hold for every $s\le d_0$.

## Details

Use natural logarithms. Write $g_j\in\mathbb F_2^k$ for the generator columns and $c_j(x)=\langle g_j,x\rangle$. An information set indexes $k$ independent columns. A Fano minor containing $e$ means a minor isomorphic to the seven-point rank-three Fano matroid $F_7$, obtained by deleting and contracting elements other than $e$. In the binary representation, contracting a set of columns amounts to quotienting by their span.

### Claim 1

First construct the sets $H_i$ as in the prior attempt's Claim 1. Put $b=\lfloor n\min(\delta/4,1/4)\rfloor$ and $a=\rho R/2$. If the size-$d_0$-or-smaller supports that sum to a given information-set column have no hitting set of size at most $b$, greedily choose $\lfloor b/d_0\rfloor+1$ pairwise disjoint such supports. Before each choice the union already chosen has size at most $b$ and therefore misses an entire support. Draw a random subset by including each coordinate independently with probability $a$. The probability that it spans any fixed target with this disjoint family is at least $P=1-(1-a^{d_0})^{\lfloor b/d_0\rfloor+1}$. A subset can span at most its own size in independent target columns. Thus the number of targets without the required hitting set is at most $an/P$. Since $a^{d_0}\ge n^{-1/2}$ and $b/d_0=\Omega(n/\log n)$, we have $P\to1$ and eventually $an/P\le\rho k$.

For a target with such a hitting set, draw a uniform message and erase $H_i$ plus each coordinate outside $H_i$ independently with probability $p$. Fill each erasure with an independent fair bit. The received word differs from the encoded word in at most the erased positions. The number of erasures outside $H_i$ has mean at most $pn$ and $b+pn\le\delta n/2$. Hoeffding's inequality gives a probability at most $\tau=\exp(-c n)$ of exceeding the integer correction radius $\lfloor\delta n\rfloor$, with a smaller $c>0$ for large $n$ if needed. This probability is uniform in the target and the choice of hitting set.

Condition on a seed, whose distinct queried positions are fixed by nonadaptivity. Consider an enhanced observer given the erasure locations and all original bits in a fixed set $J$ of positions queried outside $H_i$. Here $|J|\le s$, and the choice of $J$ can depend on the target and seed. For any erasure pattern the observed unerased bits and these extra original bits are linear measurements of the message. Conditional on them, the target bit is determined if its column lies in their span and is exactly fair otherwise. This follows from uniformity on the affine solution space, since when the target is outside the span some vector in the measurement kernel changes its value. The random fill bits carry no further information. Consequently the original decoder's success for this seed is at most $1/2$ plus half the spanning probability of the enhanced observer. If $V$ is the span of $J$, spanning is equivalent to recovering the image of the target in the quotient by $V$ using the surviving queried columns outside $H_i\cup J$.

Take a seed that is not exceptional and choose a corresponding set $J$. Any support of size less than $d$ representing the target in the quotient would give a support of size at most $d-1+|J|\le d_0$ representing it outside $H_i$ before taking the quotient. This is ruled out by the hitting set, so the target is nonzero in the quotient. If it is outside the span of all available quotient columns, its spanning probability is zero. Otherwise let $M$ be the matroid in the quotient and restrict to the connected component of $e$, which is neither a loop nor a coloop. The minimum size $r$ of a circuit through $e$ with $e$ removed is the minimum XOR support size. In particular $r\ge d$.

Apply Seymour's fixed-element integral max-flow/min-cut theorem to the dual of that component, with unit capacities. The dual is binary and has no $F_7^*$ minor using $e$. The minimum capacity in the theorem is $r$, because the cocircuits through $e$ in the dual are the original circuits through $e$. The theorem therefore supplies $r$ cocircuits in the original component that meet pairwise only at $e$. Remove $e$ from each and keep any $d$ of the resulting disjoint nonempty sets $B_1,\ldots,B_d$. Each is a set of queried positions that prevents spanning the target if fully erased. Indeed, the complement of a cocircuit is a hyperplane, and the target is outside that hyperplane. This same separation holds in the entire view because the other components add no circuits through $e$.

Independence and convexity bound the spanning probability by
$$
\prod_{h=1}^{d}(1-p^{|B_h|})
\le \exp\!\left(-\sum_{h=1}^{d}p^{|B_h|}\right)
\le \exp(-d p^{q/d}).
$$
The last step uses $\sum_h |B_h|\le q$ and that the function $x\mapsto p^x$ is convex and decreasing. Bound the success of exceptional seeds by one and average over the seeds. The stipulated adversarial guarantee yields unconditional success at least $(1/2+\varepsilon)(1-\tau)$, giving the claimed inequality since $\varepsilon\le1/2$.

### Claim 2

When $s=\lfloor d_0/2\rfloor$, we have $d\ge d_0/2$. If $q=o(\log n\log\log n)$ then $p^{q/d}=(\log n)^{-o(1)}$, so $d p^{q/d}\to\infty$. This gives the asserted seed fraction. With $s=0$, a seed whose original matroid lacks a Fano minor using $e$ retains that exclusion after deleting the positions in $H_i$. Hence $\beta_i(0)\le2\varepsilon-\gamma$ under the stated assumption. For large $n$ the bound in Claim 1 requires $d p^{q/d}\le\log(2/\gamma)$, or
$$
q\ \ge\ \frac{d}{\log(1/p)}\bigl(\log d-\log\log(2/\gamma)\bigr).
$$
In this case $d=d_0+1\asymp\log n$. A graphic or cographic matroid is regular and every minor of a regular matroid is regular, whereas the Fano matroid is nonregular.

### Claim 3

In any of the contracted views, an erasure blocker $B$ is a nonempty set of positions whose removal leaves the target outside the span. For a view spanning the target, the target remains nonzero after any allowed contraction by the hitting-set argument. Assign nonnegative weights $x_B$ to the blockers subject to $\sum_{B\ni j}x_B\le1$ at each queried position $j$. The maximum total weight defines the fractional packing weight of that view. This maximum is attained because there are finitely many blockers and each is nonempty, so every individual weight is at most one. One can restrict the optimization to inclusion-minimal blockers by moving each weight to a contained minimal blocker. These minimal blockers are precisely the sets obtained by removing $e$ from a cocircuit containing $e$. Indeed, the columns outside a blocker span a subspace not containing $e$. Take a basis for this span, add $e$, and extend to a full basis of the view. Removing $e$ from that basis gives a hyperplane still avoiding $e$. Its complement with $e$ removed is itself a blocker contained in the original blocker. Conversely, removing a cocircuit leaves a hyperplane, and adding back any one removed element other than $e$ yields a spanning set.

Fix a feasible packing of weight $w>0$. For each blocker let $F_B$ be the indicator that at least one position in $B$ was retained. Conditional on the seed and choice of contracted positions, the erasures at the remaining positions are still independent. Finner's inequality gives
$$
\Pr(\text{target spanned after erasures})
\le \mathbb E\prod_B F_B^{x_B}
\le \prod_B(\mathbb EF_B)^{x_B}
\le \exp\!\left(-\sum_B x_B p^{|B|}\right)
\le \exp(-w p^{q/w}).
$$
The first product ranges over strictly positive weights. For the second inequality, integrate over one coordinate at a time and apply Hölder on the factors that involve that coordinate, with exponents $1/x_B$, adding the constant one with the remaining exponent if the weights sum to less than one. Each integrated factor becomes its conditional expectation, to the original power $x_B$, and induction integrates all coordinates. The last inequality uses convexity and $\sum_B x_B |B|\le q$. The exponent $w p^{q/w}$ increases with $w>0$, since its logarithm is $\log w-q\log(1/p)/w$. Thus a seed with $w^*(s)\ge L$ after a suitable choice of extra revealed columns has target correlation at most $\exp(-L p^{q/L})$ under the same erasure experiment. Target correlation means twice the probability of a correct bit minus one.

For the same noisy-input law, each received bit outside $H_i$ independently differs from the original with probability $p/2$, and each bit on $H_i$ is uniform independently of the original. The Walsh argument from the previous attempt gives a separate correlation bound $2^{\nu/2}(1-p)^{d_0+1}$ for any seed. Expanding its Boolean output sign on distinct query entries removes every character meeting $H_i$ and every character whose support does not sum to $g_i$. The remaining supports, when present, form a coset of the column kernel with $2^\nu$ elements. Each support has at least $d_0+1$ entries, so Cauchy–Schwarz and Parseval give the bound. If the target is outside the span even before the independent erasures, correlation is zero. Under the unconditional noisy-input law the adversarial guarantee yields correlation at least $2\varepsilon-2e^{-cn}$. Comparing with the upper bounds on correlation for seeds outside the claimed event proves the finite inequality.

For the asymptotic result choose $0<\kappa<2\log(1/(1-p))/\log 2$ and $v=\kappa d_0$. The Fourier term vanishes. Write $t=d_0+1$ and choose $L=t\max((\log t)^{-1/2},\sqrt{q/(t\log t)})$. Under the query hypothesis $L=o(t)$, while $q/L=o(\log t)$ and $L\ge t/\sqrt{\log t}$. It follows that $L p^{q/L}\to\infty$. All the small terms therefore vanish, with one set of seeds satisfying the three requirements for each chosen $s$.

A distinction between fractional and integral packing already occurs in the marked Fano matroid of the Dead Ends section. There are four cocircuits through the target and each of the other six elements belongs to two of them. Assigning weight $1/2$ to each blocker gives fractional packing weight two. No packing can exceed two, because each blocker meets the shortest recovery support, of size two. The integral packing weight is one.

## Verification

The argument uses exactly the frozen nonadaptive query model, including repeated positions, which can be identified before applying the matroid bound. The target is represented by a separate element even when its position was queried. All query randomness stays independent of the message and of the erasure experiment. I checked the orientation of matroid duality against the fixed-element theorem in Bixby and Rajan, §2, including the unit-capacity convention. The result here is a mathematical partial result without a Lean proof.

For novelty I checked the primary sources below and searched for “locally correctable codes regular matroid query lower bound,” “locally decodable codes Fano Mengerian,” and “matroid port network reliability shortest path disjoint cuts.” Network reliability work already uses disjoint cuts to upper-bound survival under independent deletions. Katz–Trevisan give the sampling argument behind the hitting sets, and the earlier repository attempt proves they suppress parity recovery under noise. I found no earlier use of their combination to derive a super-logarithmic LCC query bound or a rooted Fano-minor requirement for nonadaptive decoders of linear codes.

## Dead ends

- An unrestricted use of the disjoint cocircuit argument would require a large integral packing in binary matroids with no excluded-minor hypothesis. The marked Fano matroid already fails that condition. Its other six columns come in three pairs summing to the target, so its shortest recovery has size two. Every cocircuit through the target comes from a nonzero linear functional equal to one at the target. Two distinct such functionals are simultaneously one on exactly two Fano points, one of which is the target. Their cocircuits therefore never give two disjoint blockers. The logarithmic minimum recovery support alone does not supply the packing used in Claim 1.
- Yankovitz's result counts one entire large-alphabet block as a query. I found no implementation of its directional projection step that reads polylogarithmically many bits at constant binary rate. Direct projection in the coefficient representation reads all the cells for a full-support direction, as explained in the previous attempt. The matroid bound does not show that arbitrary new representations or arbitrary local binary decoders have the exclusion property.

## References

- Prior attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-wave-lcc.md](2026-12-03-codex-wave-lcc.md).
- J. Katz and L. Trevisan, “On the efficiency of local decoding procedures for error-correcting codes,” STOC 2000. [Author copy](https://lucatrevisan.github.io/pubs/stoc00kt.pdf).
- P. D. Seymour, “The matroids with the max-flow min-cut property” and “A note on the production of matroid minors,” J. Combin. Theory Ser. B, 1977. [Max-flow/min-cut](https://doi.org/10.1016/0095-8956(77)90031-4), [fixed-element minors](https://doi.org/10.1016/0095-8956(77)90077-6).
- H. Finner, “A generalization of Hölder’s inequality and some probability inequalities,” Ann. Probab. 20(4), 1893–1901, 1992. [Article](https://doi.org/10.1214/aop/1176989534).
- R. E. Bixby and A. Rajan, “A short proof of the Truemper–Tseng theorem on max-flow min-cut matroids,” Technical Report 87-22, 1988, §2. [Author copy](https://repository.rice.edu/bitstreams/d6c03104-7a34-4a6b-aea0-cc2bed0e99cb/download).
- T. B. Brecht and C. J. Colbourn, “Edge-packing of graphs and network reliability,” Discrete Mathematics, 1989. [Article](https://www.sciencedirect.com/science/article/pii/0012365X88901938).
- S. Kopparty, O. Meir, N. Ron-Zewi, and S. Saraf, “High-rate locally correctable and locally-testable codes with sub-polynomial query complexity,” JACM 2017. [Author copy](https://arxiv.org/abs/1504.05653).
- T. Yankovitz, “Asymptotically good large-alphabet LDCs with polylogarithmic query complexity,” ECCC TR25-168 revision 1, Theorem 1.4. [Primary source](https://eccc.weizmann.ac.il/report/2025/168/revision/1/).
- O. Janzer and P. Manohar, “Reed–Muller codes are optimal binary linear 3-query LCCs,” 2026. [Author preprint](https://arxiv.org/abs/2611.03145).
- A. D. Lin, “A short proof and generalization of the rainbow cycle theorem and improved bounds for binary even-query LCCs,” 2026, Theorem 1.2. [Author preprint](https://arxiv.org/abs/2611.05034).
