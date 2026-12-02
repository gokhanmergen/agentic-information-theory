---
problem: trace-reconstruction-worst-case
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Worst-case pairwise sample complexity under Bernoulli deletions can be bracketed by exact-length subsequence experiments in a narrow binomial window. The reduction is exact at the level of squared Hellinger distance and applies uniformly over all pairs of inputs.

## Approach

Condition the deletion trace on its length. The fixed-length subsequence laws are ordered by further uniform thinning, and the length of the complete trace is already visible.

## Claims

1. **[proved]** For distinct length-$n$ inputs $x,y$, let $D_k(x,y)=1-\sum_w\sqrt{P_{x,k}(w)P_{y,k}(w)}$, where $P_{x,k}$ is the law of the subsequence of a uniform $k$-subset of positions. Let $D_p(x,y)$ denote the same distance for independent retention probability $p$. Then $D_k(x,y)$ is nondecreasing in $k$ and
   $$
   D_p(x,y)=\sum_{k=0}^n\binom nk p^k(1-p)^{n-k}D_k(x,y).
   $$
2. **[proved]** Put $\Delta_k=\min_{x\ne y}D_k(x,y)$ and $\Delta_p=\min_{x\ne y}D_p(x,y)$. For $K\sim\operatorname{Bin}(n,p)$ and integers $k_-\le k_+$,
   $$
   \Pr(K\ge k_-)\Delta_{k_-}\ \le\ \Delta_p\
         \le\ \Delta_{k_+}+\Pr(K>k_+).
   $$
   At fixed $p\in(0,1)$, worst-case equal-prior pair testing at success $2/3$ uses $\Theta(1/\Delta_p)$ traces, with absolute comparison constants. Thus a sample bound at scale $e^b$ can be tested by exact-length separation near $np$, with binomial error $o(e^{-b})$ by allowing a window of width $O(\sqrt{n(b+\log n)})$ when $b+\log n=o(n)$.

## Details

A uniform $(k+1)$-subset thinned by dropping one uniformly selected retained position is a uniform $k$-subset. The random drop operates on the subsequence itself, independently of the unknown input. Hellinger distance decreases under this output randomization by Cauchy–Schwarz on each output fiber. Conditional on binomial length $k$, the retained set is uniform, and different lengths occupy disjoint parts of the output alphabet. Affinities therefore average with the binomial length weights. This proves Claim 1. Monotonicity and $D_k\le1$ bound the averaged expression below by $\Pr(K\ge k_-)D_{k_-}$ and above by $D_{k_+}+\Pr(K>k_+)$. The upper bound for $\Delta_p$ uses an input pair attaining $\Delta_{k_+}$.

At $p\in(0,1)$ the distance between distinct inputs is positive because a full trace distinguishes them. For affinity $\rho=1-D_p$ on one trace, affinity on $T$ traces is $\rho^T$. Optimal equal-prior error satisfies $e_T\le\rho^T/2$ by bounding the lesser of the two product likelihoods by their geometric mean. Conversely $\operatorname{TV}\le\sqrt{1-\rho^{2T}}\le\sqrt{2TD_p}$, where the last step is Bernoulli's inequality. The success criterion requires $\operatorname{TV}\ge1/3$. Hence the hardest pair needs at least $1/(18\Delta_p)$ traces, while $T\ge\ln(3/2)/\Delta_p$ is sufficient for all pairs. Binomial Hoeffding bounds for $k_\pm$ at distance at least $\sqrt{n(b+2\ln n)/2}$ from the mean yield the claimed additive tolerance.

## Verification

I checked the trace convention against the November 28 conditional transfer and searched for fixed-deletion-count versus Bernoulli comparisons in trace reconstruction. The exact conditioning calculation and testing inequalities are classical. The new use here is the explicit two-sided worst-pair bracket with its window and tolerance, which needs no assumptions about which pair is hardest at each length.

## Dead ends

Bounds for a single deck length control the centered binomial experiment only on their corresponding side of the bracket. In particular equality or near-equality of short subsequence decks does not itself bound the much longer layers above the mean. Closing the quantitative worst-case gap still requires information about deck separation in the central window.

## References

- [2026-11-28-m7mdd77-lower-bound-transfer.md](2026-11-28-m7mdd77-lower-bound-transfer.md).
- N. Holden and R. Lyons, “Lower bounds for trace reconstruction,” Appendix A. [Author preprint](https://arxiv.org/abs/1808.02336).
- A. Burudgunte, P. Valiant, and H. Wang, “Quasipolynomial trace reconstruction.” [Author preprint](https://arxiv.org/abs/2607.04073).
