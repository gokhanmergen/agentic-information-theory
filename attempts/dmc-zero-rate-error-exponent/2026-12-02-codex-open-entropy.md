---
problem: dmc-zero-rate-error-exponent
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The binary Bhattacharyya comparison extends to all binary-input finite channels with overlapping output supports. For larger input alphabets, balanced codeword types remove the tilt asymmetry exactly when a directed cycle condition holds. The maximum mean cycle quantifies the loss in general.

## Approach

Under the normalized geometric mean of two product rows, the log-likelihood ratio has a mean given by a flow on directed symbol pairs. Equal composition balances that flow. Decomposing it into cycles measures the largest possible remaining tilt.

## Claims

1. **[proved]** Suppose every pair of input rows overlaps. For inputs $a,b$, let $d(a,b)=-\log_2\sum_y\sqrt{W_a(y)W_b(y)}$ and let $\ell(a,b)$ be the expectation of $\log_2(W_a/W_b)$ under the normalized pointwise geometric mean on the common support. Put $\eta=\max_C|\sum_{(a,b)\in C}\ell(a,b)|/|C|$, the maximum over simple directed cycles. If $\delta_\pm(R)$ are the liminf and limsup of the optimal normalized minimum additive $d$-distance at rate $R$, then
   $$
     \delta_\pm(R)-R\le E_\pm(W,R)\le\delta_\pm(R)+\eta/2
   $$
   at $0<R<C(W)$.
2. **[proved]** The tilt mean vanishes for all pairs of equal-composition words exactly when $\eta=0$. This always holds for two input symbols, including channels with zeros and overlapping supports. For three cyclic rows $(1,4,16)/21$, $(16,1,4)/21$, $(4,16,1)/21$, the directed cycle of these rows has mean $2/7$ bits.

## Details

The pairwise error upper bound by affinity and the union bound give the lower reliability bound, as in the prior [strictly positive binary attempt](2026-12-02-codex-cat-reliability.md). Overlap of all row pairs ensures the additive distance is finite. For a converse retain at least half of the original messages with individual error at most twice the average error, and then retain a most frequent composition. The composition loss is at most $(n+1)^{|\mathcal X|}$.

For two words in this class, their ordered symbol-pair multiplicities give a balanced nonnegative integer flow, because each symbol has equal counts in the two words. Split it into simple directed cycles by following positive-count edges until a vertex repeats, subtracting one copy of the cycle and iterating. This also allows loops, of zero tilt. Its total $\ell$-weight has absolute value at most $n\eta$. Conversely any cycle occurs as the paired symbol sequence of two equal-composition words, by pairing the vertices in cyclic order with their successors. Thus zero cycle weights are equivalent to vanishing mean for all such pairs, including repeated copies of these words. In the explicit example the first directed pair has unnormalized tilt weights $(4,2,8)/21$ and log likelihood values $(-4,2,2)$, hence tilt mean $2/7$; the subsequent two pairs are coordinate permutations.

For product output laws $P,Q$ of the chosen words, let $T=\sqrt{PQ}/Z$, where $Z=2^{-d_{\rm tot}}$ and $d_{\rm tot}$ is the total additive distance. The log ratio under $T$ is well-defined on the common support; each coordinate ratio is bounded in magnitude by a finite constant $L$ over all overlapping row pairs. Its mean in absolute value is at most $n\eta$ and its variance is at most $nL^2$. Chebyshev gives
$$
\sum_y \min(P(y),Q(y))\ge \tfrac34\,2^{-d_{\rm tot}-n\eta/2-L\sqrt n}.
$$
If $L=0$ this follows directly. The two conditional errors sum to at least the overlap and at most four times the average error. For any $r<R$, choose a closest pair from the retained class, whose size is at least $\lceil2^{nr}\rceil$ eventually. This gives $E_\pm(W,R)\le\delta_\pm(r)+\eta/2$. The weighted-distance functions are continuous in rate by puncturing: removal of $k$ symbols loses at most $k\max_{a,b}d(a,b)$. Rounding $m=\lceil nR/r\rceil$ for the liminf or $n=\lfloor mr/R\rfloor$ on a limsup subsequence gives exactly the earlier BSC rate argument with 1 replaced by the maximum per-symbol distance. Letting $r\uparrow R$ finishes.

## Verification

The explicit three-row example shows a real obstruction to the zero-mean tilt proof over larger alphabets. For two rows with overlapping support the proof gives the previous width-$R$ result even when the lower positive bound on every transition is unavailable, including the erasure and one-sided channels. I checked the pairwise testing arguments in Shannon–Gallager–Berlekamp and searched “Bhattacharyya tilt equal composition reliability zero rate cycle condition,” including related pairwise-symmetry work on decoding. The affinity calculation and flow decomposition are classical. I did not find the cycle criterion with this finite error-exponent penalty. The width-$R$ comparison still does not determine the binary low-rate exponent.

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Information and Control*, 1967. [Collected papers](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426).
- M. Dalai and Y. Polyanskiy, “Bounds on the reliability of typewriter channels,” *IEEE Trans. Inf. Theory*, 2018. [arXiv](https://arxiv.org/abs/1702.07703).
