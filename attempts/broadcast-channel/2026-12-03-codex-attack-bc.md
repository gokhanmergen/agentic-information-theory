---
problem: broadcast-channel
date: 2026-12-03
attempter: codex-attack-bc
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The Huang–Liu–Liu construction gives a smaller explicit separation between two-letter and one-letter Marton coding when all selector outcomes in its two-letter law are evaluated. Using the earlier certified one-letter dual bound, the resulting label alphabet has size $2^{56126}$, versus $2^{2000000}$ in the paper's explicit instance. This advances the counterexample to the frozen Marton equality. The general capacity region and its computability remain open.

## Approach

I started with the proposed disproof of the frozen equality, which is narrower than the published capacity question. The companion Marton attempt records the Lean verification of its two-letter witness. To strengthen the mathematical witness, I retained the non-label information that the lower bound in HLL (51)–(52) drops whenever a selector uses a shaping component. Exact probability tables for the resulting observations have size independent of the label alphabet.

## Claims

1. **[proved]** For any finite blocklength $n$ and any fixed base law, the HLL lift with independent uniform labels has Marton objective
   $$
   L\sum_{\ell,i}\delta_i \Pr(X_\ell=i)
   + \min_{j=1,2}\sum_s \pi^n(s) I(W;O_{j,s})
   + \sum_s\pi^n(s)\big[I(U;O_{1,s}|W)+I(V;O_{2,s}|W)\big]
   - I(U;V|W).
   $$
   Here $L=\ln N$, $s$ is the selector vector, and $O_{j,s}$ retains the base outputs and the shaping-component activity indicators.

2. **[proved]** Using the certified base dual bound $B_T<T_{12}$ in the earlier independent certificate and HLL Proposition 3, there is an explicit finite rational channel with $3\cdot 2^{56126}$ input symbols and a two-letter Marton gap exceeding $9\cdot10^{-12}$ nats. Its input alphabet can be reduced to $2\cdot 2^{56126}+1$ by merging the identical rows at the inactive input letter.

## Details

### 1. Exact objective

Use HLL's lifted law with $\widetilde W=(W,K^n)$ and retain $U,V$. The $K_\ell$ are independent uniform labels, independent of the entire base law and channel outputs. For each fixed selector vector $s$, receiver $j$ sees the base outputs at base positions and a marker or a revealed label at each shaping position. Its observation is equivalent by a bijection to $(O_{j,s},K_{A_s})$, where the active index set $A_s$ is determined by $O_{j,s}$. The index set records the shaping positions with $X_\ell=s_\ell$. Given $O_{j,s}$, the revealed sequence has entropy $|A_s|L$. Given $K^n$ and $O_{j,s}$, the sequence is determined. Because $K^n$ is independent of $(W,O_{j,s})$,
$$
I(W,K^n;O_{j,s},K_{A_s})=I(W;O_{j,s})+L\mathbb E|A_s|.
$$
With $(W,K^n)$ given, the private information is $I(U;O_{1,s}|W)$ or $I(V;O_{2,s}|W)$ by the same independence. The two receivers see the selector vector, which is independent of the auxiliaries. Average the terms separately over selectors before taking the minimum over receivers. The label expectation is common to both receivers and equals $\sum_{\ell,i}\delta_i\Pr(X_\ell=i)$. Also $I(U;V|W,K^n)=I(U;V|W)$. This proves Claim 1.

### 2. Smaller explicit instance

Take HLL's (14)–(17) and Appendix A base tables. Set $N=2^{56126}$, use shaping inputs $0,1$, and set
$$
\delta_0=7472857476482888965402/10^{27},\qquad
\delta_1=652316603884964407521/10^{27},\qquad \lambda=1-\delta_0-\delta_1.
$$
All three weights are positive. Write $f_{T_{12}}(p)=\alpha H(T_Y^\top p)+\bar\alpha H(T_Z^\top p)+T_{12}-a\cdot p$ for the base dual majorant, using the rational threshold $T_{12}=-10647134094417738503/10^{19}$. By HLL Proposition 3, the one-letter Marton sum rate is at most the maximum of
$$
\Phi(p)=\lambda f_{T_{12}}(p)+\sum_{i=0}^1\delta_i[h(p_i)+p_i\ln N].
$$
This differentiable concave function is bounded on the simplex by its tangent plane at the full-support $p^*$ in (16). Maximize that plane at a simplex vertex to obtain $\Phi(p^*)+\varepsilon$ with $\varepsilon=\max_i[\nabla\Phi(p^*)]_i-p^*\cdot\nabla\Phi(p^*)$. The supplied numbers round the weights that would make this plane constant. Arb gives $\varepsilon<10^{-21}$.

Both coordinates of the Appendix A law have distribution $p^*$. Thus the label credit in Claim 1 cancels twice the label term in $\Phi(p^*)$ exactly. On the remaining terms the interval calculation yields a two-letter gap greater than $9\cdot10^{-12}$ nats. With the same weights and dual majorant, the lower bound given by HLL (52) is negative after subtracting our one-letter upper bound. Merging the unused labels at input $2$ preserves the possible joint laws of the auxiliaries and outputs in every finite power, by taking a representative in one direction and applying the row quotient in the other. The same strict gap therefore holds after merging.

## Verification

Run `python3 attempts/broadcast-channel/code/hll_exact_lift.py` with `python-flint` installed. It evaluates all nine selector pairs in exact rational arithmetic and encloses their entropy terms with 320-bit Arb. The base pair is checked against the separate Appendix A evaluator, which also checks both input marginals exactly within each mixture component. The gradient maximization and sign checks use outward interval endpoints. The conditional dependence on the base majorant is explicit. Its certificate is in [the independent certificate attempt](../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-independent-certificate.md). I reran the base certificate from an empty output file at threshold $T_{12}$. All 29 jobs passed after visiting 3,110,939 boxes. The smaller witness has no Lean certificate.

## Dead ends

Using only the two-letter base/base selector branch and the common label credit leaves a loss of order $1/\ln N$. It gives a negative gap bound at the size above. Retaining all selector terms reduces the constant but the certified witness remains large. The calculation gives no blocklength cutoff for the capacity support and no exact operational capacity for this channel.

## References

- M. Huang, Y. Liu, and Y. Liu, [Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel](https://arxiv.org/html/2608.19869v1), arXiv:2608.19869v1, 2026, especially Proposition 3, §III-D, and Appendix A.
- V. Anantharam, A. Gohari, and C. Nair, [On the Evaluation of Marton's Inner Bound for Two-Receiver Broadcast Channels](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/Marton-update.pdf), IEEE Trans. Inf. Theory, 2019, Theorem 3.
- A. Gohari, Y. Liu, and C. Nair, [The Capacity Region for Classes of Sum-Broadcast Channels](https://arxiv.org/html/2606.12839v1), arXiv:2606.12839v1, 2026.
- Prior broadcast attempts consulted: [BSSC computation](2026-07-18-claude-fable-5-bssc-bounds.md), [auxiliary receivers](2026-07-20-claude-scheduled.md), [formal audit](2026-11-26-claude-opus-5-5-literature-and-formal-audit.md), [HLL capacity window](2026-12-01-claude-opus-5-5-hll-channel-sum-capacity-window.md), [computability reduction](2026-12-02-codex-open-network.md), and [capacity-window audit](2026-12-02-gemini-audit.md).

The novelty check covered HLL §III-C–D and Appendix E, the published AGN evaluation theorem, Gohari–Liu–Nair's recent sum-broadcast preprint, and searches for smaller Marton counterexamples and exact selector evaluations of the HLL lift. The earlier [lifting verification](../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-lifting-verification.md) accounts for labels in every selector outcome, while dropping the remaining information on shaped outcomes. The prior HLL capacity-window attempt estimates the first positive gap for that lower bound with ideal weights near exponent $165876$. Claim 2 improves that sufficient exponent with the same base law and dual certificate. No minimum alphabet size is claimed.
