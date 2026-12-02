---
problem: union-closed-sets-conjecture
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Independent permutation symmetry on two blocks implies the Frankl conclusion, with both block sizes unrestricted. A second sufficient condition uses saturated nonempty subsets on each of many equal blocks.

## Approach

Count contributions to the abundance of a symmetric block by fixing the exterior set. Full block symmetry forces any positive size in the corresponding fiber to generate all larger sizes.

## Claims

1. **[proved]** Suppose a finite union-closed family has a nonempty member and is invariant under every permutation within each of two blocks partitioning the ground set. At least one block consists entirely of elements in at least half the members.
2. **[proved]** Let \(\mathcal A\subseteq 2^{[m]}\) contain \([m]\), where \(m\ge1\). Replace each active index in each pattern by an arbitrary nonempty subset of its block of \(b\) elements. If \(b\ge m+1\), the resulting family contains an element in at least half its members. The resulting family is union closed whenever \(\mathcal A\) is union closed.

## Details

For Claim 1, fix a nonempty symmetric block \(B\) of size \(b\). For each exterior set \(E\) with a nonempty fiber, let \(\mathcal F_E=\{S\subseteq B:E\cup S\in\mathcal F\}\). If the minimum positive size in \(\mathcal F_E\) is \(k\), all \(k\)-sets are present by symmetry, and unions realize every larger set. Hence the contribution of the nonempty members of the fiber to the total block-size surplus above \(b/2\) is
\[
\sum_{\ell=k}^{b}(\ell-b/2)\binom b\ell
 =\frac b2\binom{b-1}{k-1}\ \ge\ \frac b2.
\]
The identity telescopes after writing the summand as
\(\tfrac b2[\binom{b-1}{\ell-1}-\binom{b-1}{\ell}]\).
An optional empty member can use up this surplus. A fiber containing only the empty member contributes \(-b/2\).

If some nonempty member lies wholly in \(B\), its union with any member ensures a positive size in every nonempty fiber. If every nonempty member intersects \(B\), the only possible fiber with just an empty member is the exterior \(\varnothing\). If such a fiber exists, any positive fiber has no empty member and supplies at least \(b/2\). In either situation the total surplus is nonnegative, and symmetry gives abundance for every coordinate in \(B\). For the two-block family, either a nonempty member lies entirely in one block, or every nonempty member meets both blocks. These alternatives cover all possibilities, including a partition with an empty block.

For Claim 2, choose a uniform subset of all \(mb\) points. Its set \(T\) of missing blocks has iid Bernoulli indicators of mean \(p=2^{-b}\). The resulting expanded family is precisely the admitted event \(T^c\in\mathcal A\), and the conditional law on individual subsets is uniform. If every pattern is admitted, all coordinates have marginal \(1/2\). Otherwise choose a rejected \(U\) of minimum size \(k\ge1\) and an index \(j\in U\). The total rejection probability is at most \(2^m p^k\), while rejection with \(j\in T\) has probability at least \(p^k(1-p)^{m-k}\) from \(T=U\). Since \((1-p)^m\ge1-mp\ge1/2\ge 2^m p\), this gives
\[
\Pr(j\in T,\text{ rejected})\ge p\Pr(\text{ rejected}).
\]
It follows that \(j\) is missing with conditional probability at most \(p\) given admission. Within a present block, each element has conditional membership \(1/[2(1-p)]\), including after conditioning on admission. Every element in block \(j\) is therefore abundant. The active pattern of a union is the union of active patterns, proving the closure assertion.

## Verification

The fiber identity, conditional distribution, and finite counting proofs above are self-contained. These are sufficient conditions on restricted families. I checked earlier attempt 2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md, the symmetry discussion in Pulaj–Wood, and searches for “Frankl union closed families two blocks symmetry” and “fully symmetric two orbits Frankl abundance.” I did not locate these particular counting arguments. Pulaj–Wood use automorphism orbits to simplify local-configuration certificates, and the earlier attempt focuses on one-coordinate entropy estimates.

## Dead ends

For a general block, fibers containing only an empty member can outnumber those with an uncompensated surplus. This occurs even in a union-closed family: take one symmetric block \(B\) and the family of all subsets of a disjoint set \(D\), together with the sets \(B\cup E\) for \(E\) in a single upward-closed tail above a fixed nonempty subset of \(D\). Adding more blocks gives no immediate induction that ensures either sufficient condition.

## References

- J. Pulaj and K. Wood, [Local Configurations in Union-Closed Families](https://arxiv.org/abs/2301.01331), 2024 revision.
- J. Gilmer, [A constant lower bound for the union-closed sets conjecture](https://arxiv.org/abs/2211.09055), 2022.
