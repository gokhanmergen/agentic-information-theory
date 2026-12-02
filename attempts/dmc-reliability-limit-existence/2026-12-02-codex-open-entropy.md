---
problem: dmc-reliability-limit-existence
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Any strictly positive DMC counterexample to reliability-limit existence persists on an open set of channels and rates of the same alphabet sizes. Consequently the problem reduces to rational transition matrices and rational rates, or to any other dense family of pairs below capacity.

## Approach

Compare the likelihoods of each error event under two nearby transition matrices before optimizing over codes. The resulting blocklength-uniform logarithmic bound combines with the earlier explicit rate modulus.

## Claims

1. **[proved]** For strictly positive DMCs $V,W$ on the same alphabets, put
   $$
   a=\min_{x,y}\log_2(V(y\mid x)/W(y\mid x)),
   \qquad b=\max_{x,y}\log_2(V(y\mid x)/W(y\mid x)).
   $$
   At any shared rate $R$, each reliability-branch difference $E_\pm(V,R)-E_\pm(W,R)$ lies in $[-b,-a]$. The reliability-gap difference lies in $[-(b-a), b-a]$.
2. **[proved]** If limit failure occurs at $(W,R)$ with $W>0$ and $0<R<C(W)$, there is a relative neighborhood of $(W,R)$ of positive channels with the same alphabets on which the gap remains at least half its value at $(W,R)$. Thus limit existence on rational positive DMCs and rational rates below their capacities suffices.

## Details

For a fixed encoder and decoder every product probability of every conditional error output changes by a factor between $2^{na}$ and $2^{nb}$. The same inequalities apply after summing and taking the average error, and then after minimizing over all codes at the same $n,M$. Taking negative normalized logarithms gives the interval, uniformly at finite blocklength. Both limits preserve the interval since their input sequences satisfy the same bounds term by term. Subtracting the reliability-branch differences gives the gap comparison. The finite-length argument also works for maximal error or for deterministic feedback rules that generate products along histories.

For nearby $V$ in the interior of the fixed row simplices, $b-a$ can be made arbitrarily small because the logarithms are continuous. Capacity is continuous there by maximizing the continuous mutual information over the compact input simplex. At nearby rates $r$, apply the continuity estimate of [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md) to $W$: the change in each exponent is at most $B|R-r|/\min(R,r)$, where $B$ is the maximum pairwise row Chernoff information. Monotonicity puts both branch changes in the same interval of length $B|R-r|/\min(R,r)$, which also bounds the absolute change in their gap. First compare at $(W,r)$ and then at $(V,r)$ using Claim 1. The sum can be made smaller than half any strictly positive gap, while preserving $0<r<C(V)$ by continuity. Rational row simplices and rational rates are dense, as required.

## Verification

I checked the exact-rate message rounding, which is identical for both channels, and the possibility of an erasure-free decoder with repeated words. Neither affects the likelihood comparison. Nasser proves continuity of finite-code and channel quantities under DMC topologies. I searched “positive DMC reliability function continuity channel likelihood ratio” and “DMC reliability limit rational transition probabilities”; the product comparison is elementary. Its application here combines the rate estimate of the preceding attempt with a uniform channel perturbation bound. It does not give a blocklength convergence modulus, and restricting to rational data leaves the main asymptotic problem open.

## References

- R. Nasser, “Continuity of channel parameters and operations under various DMC topologies,” *Entropy*, 2018. [arXiv](https://arxiv.org/abs/1701.04466).
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Information and Control*, 1967.
