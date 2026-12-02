---
problem: essential-average-mutual-information
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The general singleton lower bound improves by an explicit positive amount when the input mutual information is bounded away from zero. This addresses Abu-Mostafa's fixed-information refinement without requiring a lower bound on individual joint probabilities.

## Approach

Average the mutual information of all quantizers that retain \(K-1\) rows individually, keeping the residual contribution of their remaining cell. Its mean is controlled below by the without-replacement variance of the signed rows of \(P_{SC}-P_SP_C\).

## Claims

1. **[proved]** For an \(N\)-valued observation and an \(M\)-valued target, \(2\le K<N\), let \(r=N-K+1\) and \(\delta=\operatorname{TV}(P_{SC},P_SP_C)\). In nats one has
   \[
   \max_{|f|\le K} I(f(S);C)
   \ \ge\ \frac{K-1}{N}I(S;C)
       +\frac{2r(K-1)}{N^2M(N-1)}\,\delta^2.
   \]
2. **[proved]** For each \(\theta>0\) with \(I(S;C)\ge\theta\) feasible, let \(b_\theta\) be the solution of \(h(b_\theta)+b_\theta\log(NM-1)=\theta\) in \([0,1-1/(NM)]\), where \(h\) is binary entropy in nats. The infimum of the quantizer ratio in this restricted class is at least
   \[
   \frac{K-1}{N}
   +\frac{2r(K-1)b_\theta^2}{N^2M(N-1)\log\min(N,M)}.
   \]

## Details

Write \(p_i=P(S=i)\), \(q=P_C\), and \(v_i=P(S=i,C=\cdot)-p_iq\), so \(\sum_i v_i=0\). For a uniform random \(r\)-subset \(R\) of \([N]\), let the quantizer merge \(R\) and leave other symbols separate. The mean contribution to \(I(f(S);C)\) from the singleton cells is exactly \((K-1)I(S;C)/N\). If \(p_R=\sum_{i\in R}p_i>0\), the residual contribution obeys
\[
p_R D(P_{C\mid S\in R}\|q)
  \ \ge\ \frac{\|\sum_{i\in R}v_i\|_1^2}{2p_R}
  \ \ge\ \tfrac12\|\sum_{i\in R}v_i\|_2^2
\]
by Pinsker. When \(p_R=0\), the contribution and its lower bound are both zero. The first and second inclusion probabilities of \(R\) are \(r/N\) and \(r(r-1)/(N(N-1))\). Expanding the norm and using \(\sum_i v_i=0\) gives
\[
\mathbb E_R \|\sum_{i\in R}v_i\|_2^2
=\frac{r(N-r)}{N(N-1)}\sum_i\|v_i\|_2^2.
\]
Finally \(\sum_i\|v_i\|_2^2\ge(2\delta)^2/(NM)\) by Cauchy–Schwarz. This proves Claim 1 since a maximum is at least the mean.

For Claim 2, a maximal coupling of \(P_{SC}\) with \(P_S P_C\) on \(NM\) letters has mismatch probability \(\delta\), so Fano's inequality gives
\(I(S;C)=H(P_SP_C)-H(P_{SC})\le h(\delta)+\delta\log(NM-1)\).
If \(\delta\le1-1/(NM)\), monotonicity gives \(\delta\ge b_\theta\); if \(\delta\) is larger, this conclusion holds directly. The bound \(I(S;C)\le\log\min(N,M)\) then gives the ratio assertion.

## Verification

I checked Bhatt et al.'s Proposition 1, the three earlier attempts in this directory, and searches for “information-distilling quantizer singleton finite alphabet fixed information total variation” and “essential average mutual information prescribed information lower bound.” The singleton bound is classical in this setting. The earlier weak-dependence calculation in 2026-12-01-claude-main.md also averages quantizers, but it uses a local quadratic approximation of KL divergence. Here exact finite laws are used, including zero marginal or conditional probabilities. At \(N=4,M=K=3\) the unrestricted bound remains \(1/2\), while the positive-information refinement gives \(1/2+b_\theta^2/(18\log3)\).

## Dead ends

Pinsker controls the residual term quadratically in total variation. This correction can vanish relative to the denominator on rare-event sequences with mutual information tending to zero, such as those in 2026-12-01-gemini-4-neon-higher-M-and-audit.md. This line of proof alone leaves the unrestricted \((4,3)\) lower bound unchanged.

## References

- Y. S. Abu-Mostafa, [Essential average mutual information](https://doi.org/10.1007/978-1-4612-4808-8_19), in Open Problems in Communication and Computation, 1987, pp. 75–76.
- A. Bhatt, B. Nazer, O. Ordentlich, and Y. Polyanskiy, [Information-Distilling Quantizers](https://arxiv.org/abs/1812.03031), IEEE Trans. Inf. Theory, 2021, Proposition 1.
