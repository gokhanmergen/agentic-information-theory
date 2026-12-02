---
problem: insertion-deletion-channel
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

On every ray toward the all-deletion vertex, normalized Gallager insertion–deletion capacity has an exact Poisson waveform limit. Two-sided finite-block bounds on the limit are uniform in the mixture of unchanged symbols and random replacements. Joint convexity would force convexity of this limiting one-parameter function.

## Approach

Use the extra input-deletion stage as a genie-aided coordinate filter. For the limit, keep one marked Poisson sample per occupied grid cell and bound the information cost of forgetting extra samples.

## Claims

1. **[proved]** Write $C(\rho,u)$ for the channel that emits nothing with probability $1-\rho$, emits the input bit with probability $\rho u$, or emits a fair random pair with probability $\rho(1-u)$. Then $C(\lambda\rho,u)\le\lambda C(\rho,u)$ for $0<\lambda\le1$. In particular $L(u)=\lim_{\rho\downarrow0}C(\rho,u)/\rho=\inf_{\rho>0}C(\rho,u)/\rho$ exists.
2. **[proved]** For $t>0$, let $B_{t,u}$ be the supremum of mutual information of a finite prior on binary waveforms on $[0,t]$ when sampled at rate-one hidden Poisson times. At each sample, independently emit its waveform label with probability $u$ or a fair random pair otherwise. Let $S$ be the output length. Then
   $$
   (B_{t,u}-H(S))/t\le L(u)\le B_{t,u}/t,\qquad H(S)\le\log_2(e(2t+1)).
   $$
   The approximation of $L$ by $B_{t,u}/t$ is uniform in $u$. The limiting function is continuous, and joint convexity in the original channel parameters implies convexity of $L$.

## Details

To obtain $C(\lambda\rho,u)$, first delete inputs independently with probability $1-\lambda$, then apply $C(\rho,u)$ to the remaining ordered list. Give the first deletion mask to the receiver. Conditional on any mask with $j$ survivors, the maximum mutual information is at most the $j$-input block capacity $J_j(\rho,u)$. As $J_j/j\to C(\rho,u)$ and $0\le J_j\le j$, averaging over the binomial $j$ and dividing by original length gives at most $\lambda C(\rho,u)$ in the limit.

To prove Claim 2, partition $[0,t]$ into $n$ equal cells and generate the independent Poisson counts and uniform unordered points within each cell. Keep the first unordered point per occupied cell with its mark and random pair intact, and generate independently a spare uniform point for every empty cell. The first points are independent of the occupancy vector, whose entries have probability $\rho=1-e^{-t/n}$. Conditional on a waveform, their labels give a stochastic preprocessing to the finite block channel $J_n(\rho,u)$. When waveforms are constant on grid cells this simulates exactly any input law of that block channel. The retained output and the original ordered output coincide on the event $E^c$ of no cell collisions. The event and both output lengths are independent of the input waveform, and each output length is at most twice the original sample count $K\sim\mathrm{Pois}(t)$. Appending the event flag and conditioning on $E$ gives
$$
|B_{t,u}-J_n(\rho,u)|\le h_2(\Pr E)+2\mathbb E[K\mathbf1_E].
$$
This follows in both directions because conditional information on the collision event lies between zero and the conditional expected output length. For the bound independent of the prior, $\Pr E\le t^2/(2n)$ and $\mathbb E[K\mathbf1_E]\le(t+2)t^2/(2n)$ by summing the within-cell Poisson pair counts and their first cross moments with $K$. This is the same collision coupling as in the [pure deletion case](../deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md), now with independent one- or two-bit marks.

At fixed $n$, forgetting output boundaries between independent input blocks costs at most the sum of output-length entropies, whereas revealing them gives a product channel. Thus $J_n-H(S_n)\le n C(\rho,u)\le J_n$, where $S_n$ is its output length. At $\rho=1-e^{-t/n}$, $n C(\rho,u)\to tL(u)$ by Claim 1. The counts and marks converge in distribution to their Poisson counterparts, and the length entropies converge too. For example, $\Pr(S_n=l)\le\Pr(K_n\ge\lceil l/2\rceil)\le\sum_{j\ge\lceil l/2\rceil} t^j/j!$, where $K_n$ is the binomial occupied-cell count. This factorial bound gives a summable entropy majorant on sufficiently large $l$. The same bound applies to the limit. Finally $\mathbb E S\le2t$, so the geometric entropy upper bound gives $H(S)\le\log_2(e(2t+1))$.

For each fixed $t$, $B_{t,u}$ is a uniform limit in $u$ of the finite-channel block capacities $J_n$, by the collision estimate. These are continuous by finite alphabets and compactness of the input simplex. Thus $B_{t,u}$ is continuous, and the uniform entropy penalty makes $L$ continuous. For fixed $\rho>0$, the parameters $(p_d,p_i)=(1-\rho,\rho(1-u))$ depend affinely on $u$. If capacity is jointly convex, the normalized function on each such line is convex. Taking its pointwise limit proves the condition on $L$.

## Verification

At $u=1$ the limit agrees with the high-deletion constant and the prior waveform construction. At $u=0$ both finite and limiting channels are independent of the input. The [uniform order estimates](2026-12-02-codex-sync.md) show $L(u)$ remains between positive constant multiples of $u^2$ for $u>0$. I checked the earlier [provenance survey](2026-11-28-claude-opus-5-5-provenance-survey.md), Dalai's thinning argument, and the searches “Gallager insertion deletion normalized high deletion Poisson marked waveform” and “high deletion insertion capacity thinning.” The pure deletion and ordinary Poisson repetition limits are known. This extension uses one- or two-symbol marks with the two-symbol mark independent of the input. It does not determine convexity of $L$ or of the original capacity.

## References

- M. Dalai, “A new bound for the capacity of the deletion channel with high deletion probabilities,” 2011. [arXiv](https://arxiv.org/abs/1004.0400).
- A. Aghajan and T. M. Duman, “Lower bounds on deletion channel capacity in the high-deletion regime via channel composition,” 2026. [arXiv](https://arxiv.org/abs/2611.36585).
- B. Tegin and T. M. Duman, “Capacity approximations for insertion channels with small insertion probabilities,” 2025. [arXiv](https://arxiv.org/abs/2411.14771).
