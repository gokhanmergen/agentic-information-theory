---
problem: awgn-reliability-low-rate
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

When power and rate both vanish, the finite-block error exponent per unit energy can depend on whether the number of messages stays bounded. A uniform comparison across the bounded and diverging message regimes gives the exact leading exponent throughout the vanishing-power expurgated rate range, including its dependence on the blocklength rounding.

## Approach

At small rates the closest-pair converse can spend the entire message-count factor, since its logarithm is negligible compared with total energy. Simplex codes attain its distance when the message count is small. Random antipodal words recover the needed leading distance above the simplex dimension.

## Claims

1. **[proved]** Let $M_n\ge2$, $T_n=nP_n\to\infty$, $\ln M_n=o(T_n)$ and $\ln M_n=o(n)$. Then
   $$
   \frac{-\ln P_e^*(n,M_n,P_n)}{T_n}
       =\frac{M_n}{4(M_n-1)}+o(1).
   $$
   The error is uniform, bounded by an absolute constant times
   $\sqrt{(\ln M_n+1)/n}+1/n+[\ln M_n+\ln(2+\sqrt{T_n})]/T_n$ for sufficiently large $n$ along any such sequence.
2. **[proved]** If $P_n\to0$ and $0<R_n\le R_x(P_n)$, the conditions on $\ln M_n$ in Claim 1 hold for $M_n=\lceil e^{nR_n}\rceil$ whenever $T_n\to\infty$. In particular the ratio tends to $1/4$ when $nR_n\to\infty$, and equals $M/[4(M-1)]+o(1)$ when $M_n$ is constantly $M$. If $T_n$ stays bounded then eventually $M_n=2$ and the exact optimal error is $Q(\sqrt{T_n})$.

## Details

For any list of $M$ codewords of energy at most $T$, sum squared distances over all unordered pairs. This equals $M\sum_i\|x_i\|^2-\|\sum_i x_i\|^2\le M^2T$. Some pair therefore has squared distance at most $2TM/(M-1)$. Binary testing gives a sum of conditional errors for this pair of at least $2Q(\sqrt{TM/[2(M-1)]})$. Thus the average error is at least $2/M$ times that Gaussian tail. This argument includes coincident codewords. Using $Q(u)\ge c e^{-u^2/2}/(1+u)$ for an absolute $c>0$ gives the desired upper bound on $-\ln P_e^*/T$.

When $M\le n+1$, the regular simplex scaled to energy $T$ attains the pairwise distance above. The Gaussian pairwise union bound gives $P_e^*\le(M-1)e^{-TM/[4(M-1)]}$. When $M>n+1$, sample $M$ independent vectors with coordinates uniformly $\pm\sqrt{T/n}$. For each pair, its Hamming distance before scaling is binomial with mean $n/2$. With $\delta=\sqrt{(\ln M+1)/n}<1/2$, Hoeffding and the pair union bound show that some realization has every pair at distance at least $n(1/2-\delta)$. Its squared Euclidean distances are at least $T(2-4\delta)$, giving $-\ln P_e^*/T\ge1/4-\delta/2-\ln(M-1)/T$. The loss versus $M/[4(M-1)]$ from the last expression is at most $1/(4n)$ beyond the displayed $\delta$ and logarithmic terms.

For Claim 2, Taylor expansion gives $R_x(P)=P^2/32+O(P^4)$. Since $\ln M_n\le nR_n+\ln 2$, both conditions follow when $T_n\to\infty$. If $T_n$ stays bounded then $nR_n\to0$ and positivity of $R_n$ forces exactly two messages for all sufficiently large $n$. An antipodal pair has squared distance $4T_n$ and attains the binary-testing lower bound. This also shows where a many-message rate-zero claim would fail without a hypothesis on message growth.

## Verification

The earlier [spherical packing attempt](2026-12-02-codex-scheduled.md) fixes a positive rate and compares the reliability slope at large power. Here the rate vanishes, with a separate estimate once the simplex has insufficient dimension. I checked Shannon's pairwise comparison and the zero-rate simplex exponents of Burnashev and Yamamoto, and searched “Gaussian reliability vanishing power fixed number messages zero rate” and “AWGN simultaneous low rate low power simplex exponent.” The fixed-message exponent is classical. This attempt supplies a uniform joint-scaling range across unbounded message counts, including beyond simplex dimension, and does not establish the fixed-positive-power conjecture.

## References

- C. E. Shannon, “Probability of error for optimal codes in a Gaussian channel,” *Bell Syst. Tech. J.*, 1959. [DOI](https://doi.org/10.1002/j.1538-7305.1959.tb03905.x).
- M. V. Burnashev and H. Yamamoto, “On the reliability function for a noisy feedback Gaussian channel: zero rate,” 2012. [arXiv](https://arxiv.org/abs/1208.2786).
