---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A finite code can be converted to zero error by separately restricting each source when the success set is covered by few product rectangles. A sublinear deterministic communication certificate for success is sufficient. Vanishing error alone does not imply a usable product restriction, even for two sources.

## Approach

Use a large monochromatic rectangle in the success matrix to expurgate separately at each source. Test the necessity of extra structure with an independently sampled sparse error matrix.

## Claims

1. **[proved]** Suppose a length-$t$ code with $M$ symbols per source has joint error $\epsilon<1$ and its success set is the union of at most $2^b$ Cartesian products of source subsets. Then the same edge encoders restricted to suitable source alphabets give a zero-error code with at least $\lceil(1-\epsilon)M2^{-b}\rceil$ symbols per source. In particular $b=o(t)$ suffices for asymptotically no rate loss at any bounded error strictly below one.
2. **[proved]** There exist two-source codes with $M=2^t$ and error at most $2/t$ such that every zero-error restriction of the original scheme by separate source subsets has symmetric rate $O(\log t/t)$.

## Details

For Claim 1, the success set has $(1-\epsilon)M^K$ elements. One product rectangle has at least $(1-\epsilon)M^K/2^b$ elements, even if the cover overlaps. Each side of that rectangle has at least $(1-\epsilon)M/2^b$ elements, since every other side has size at most $M$. Restrict each source by relabeling that many retained symbols. All demands succeed for every tuple in the new product. A deterministic blackboard protocol where parties hold separate source inputs and decide success within $b$ communicated bits, including an output bit if needed, gives such a cover. Each accepting transcript corresponds to a product: a party's next bit is determined by its own input and the preceding transcript. The leaves of a depth-$b$ binary protocol tree give at most $2^b$ transcripts. This is a criterion on the original success predicate. Implementing the protocol during transmission is unnecessary.

For Claim 2, mark entries of an $M\times M$ binary matrix as errors independently with probability $1/t$. The expected error fraction is $1/t$, so the fraction is at most $2/t$ with probability at least $1/2$ by Markov's inequality. Put $s=\lceil 4t\ln M\rceil$. The probability that any $s\times s$ rectangle is entirely successful is at most
$$
 \binom M s^2(1-1/t)^{s^2}
 \le \exp(2s\ln M-s^2/t)=o(1).
$$
Thus both properties hold for some matrix for each sufficiently large $t$. Realize this success table on the network with two independent sources and two unit-capacity edges going straight to a common demanding sink. The source edge encoders send their messages intact. The sink returns them except on a marked entry, where it deliberately changes the first decoded message. This scheme has the stipulated error and no zero-error restriction with both side alphabets of size at least $s$. Since $s=O(t^2)$, its largest restriction rate has the required bound.

## Verification

I checked product restrictions against Langberg and Effros's co-located-source conversion, which can choose a successful tuple jointly and is not restricted to a Cartesian product. I searched for edge-removal criteria based on rectangles of successful inputs. The proof uses the standard deterministic communication rectangle property and does not claim priority for it.

## Dead ends

The construction in Claim 2 is an obstruction to expurgating a fixed scheme. The example network itself has a trivial zero-error decoder at rate one. To apply Claim 1 in general requires constructing near-optimal codes with a sublinear-size success certificate or changing the edge encoders. Small error alone cannot supply the certificate.

## References

- M. Langberg and M. Effros, “Network coding: Is zero error always possible?” [Author preprint](https://arxiv.org/abs/1102.3162).
- M. Langberg and M. Effros, “The edge-removal problem's connections to the zero-error and $\delta$-dependence problems in network coding.” [Author repository](https://authors.library.caltech.edu/records/sgq51-wvk16).
