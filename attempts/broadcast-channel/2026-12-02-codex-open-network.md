---
problem: broadcast-channel
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

The computability question for the general private-message broadcast capacity region can be phrased as finding a recursive blocklength bound. This bound needs to apply uniformly over channels with fixed alphabets and weight directions. Both the capacity support function and the finite lower bounds below have a common explicit continuity modulus.

## Approach

Use independent outer codes on the message indices of finite broadcast encoders. This makes the inner code a one-letter channel on super-symbols and converts per-receiver mutual information into achievable rates even when the inner code has nonvanishing error.

## Claims

1. **[proved]** For alphabets of sizes $a,b_1,b_2\ge1$, let $F_n(W,\lambda)$ be the maximum of $\sum_j\lambda_j I(M_j;Y_j^n)/n$ over deterministic length-$n$ encoders and independent uniform $M_j$ of sizes $1\le m_j\le 2 b_j^n$. Let $\lambda\ge0$ with $\sum_j\lambda_j=1$. Write $G_N=\max_{1\le n\le N}F_n$. Then the capacity support $h_W(\lambda)=\sup_N G_N(W,\lambda)$.
2. **[proved]** A uniform algorithm for approximating $h_W(\lambda)$ on rational inputs is equivalent to a recursive horizon $N(a,b_1,b_2,k)$ with $h_W(\lambda)-G_N(W,\lambda)\le 2^{-k}$ for all channels and directions of these dimensions. The horizon, without a computability assertion, exists for every $k$.

## Details

For Claim 1, repeat a given inner encoder over independent super-symbol slots. Generate the two outer codebooks independently by drawing each symbol uniformly from the respective inner message set. Receiver $j$ averages over the other symbol in the transition law and uses an ordinary point-to-point random-coding decoder. The sent other symbols, averaged over its random codebook and message, are independent uniform across super-symbol slots. They are independent of the entire codebook at receiver $j$, so its expected error equals the error in that point-to-point random-coding experiment. Rates strictly below $I(M_j;Y_j^n)$ per super-symbol simultaneously give vanishing expected union error, hence some deterministic pair of outer codebooks works at each sufficiently large blocklength. A zero mutual information uses one message; padding fewer than $n$ unused slots gives all sufficiently large lengths. Thus every $G_N$ is a lower bound.

For the converse, the probability of correct decoding for any uniform message $M_j$ and output alphabet of size $b_j^n$ is at most $b_j^n/m_j$, by summing over decoder outputs. A code with error less than $1/2$ therefore obeys the stated message bound. By Fano, $n^{-1}\log_2m_j \le n^{-1}I(M_j;Y_j^n)+n^{-1}h_2(e_j)+e_j n^{-1}\log_2m_j$, with the last logarithmic rate bounded uniformly. Apply this to a sequence achieving the desired rate and take a weighted sum.

For Claim 2, compare channels whose receiver marginals have maximum row total variation distance at most $\delta\le1/2$. In any fixed encoder, replace the channel of one output coordinate $i$ at a time. In a maximal coupling at that coordinate, the other outputs, input sequence and messages can be shared exactly, and the probability of a mismatch is at most $\delta$. The entropy difference for $H(Y_j^n)$ is thus just the difference for the $i$th symbol conditioned on the shared other outputs. Both directions of this difference are bounded by the entropy of the mismatch indicator plus $\delta\log_2 b_j$. The same bound holds for $H(Y_j^n\mid M_j)$. Consequently the normalized mutual information changes by at most $2[h_2(\delta)+\delta\log_2 b_j]$, uniformly in the length and code. Weight variation adds at most $\max_j\log_2 b_j\|\lambda-\lambda'\|_1$. These moduli pass to every $G_N$ and the supremum. The marginals can be chosen independently and realized by their product, so the parameter domain for this continuity argument is a compact product of simplices.

Choose a finite rational net with sufficiently small modulus for both $G_N$ and $h$. By pointwise increasing convergence at its finitely many points, one $N$ suffices on the whole net, and the common modulus extends the estimate off the net. If $h$ is uniformly computable, use its values with error at most $2^{-k}/16$ on a net with change at most $2^{-k}/8$ for each function. Compute each $G_N$ on that net by finite enumeration, also with error at most $2^{-k}/16$. Stop when all computed gaps are less than $2^{-k}/2$. The pointwise limits ensure termination, and the two approximation errors and both off-net variations fit within the requested gap. Conversely a recursive horizon and finite enumeration approximate $h$ with any required accuracy.

## Novelty check

I checked the [El Gamal–Kim notes](https://arxiv.org/abs/1001.3404) and the [Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869), and searched for uniform blocklength computability criteria for the general broadcast capacity region. The earlier [formal audit](2026-11-26-claude-opus-5-5-literature-and-formal-audit.md) distinguishes the informal characterization from the frozen Marton equality. This is a reduction for the former, built from ordinary random coding and finite-dimensional compactness. I make no priority claim for the underlying regularization.

## Dead Ends

A finite-code list and a common channel modulus do not give a computable stopping rule by themselves. The size of the finite net is computable, but convergence from below on the net lacks an upper test. A strict two-letter improvement on a given channel also does not imply an unbounded blocklength requirement at fixed accuracy.

## Verification

No Lean certificate. The reduction uses the no-feedback private-message average-error model.
