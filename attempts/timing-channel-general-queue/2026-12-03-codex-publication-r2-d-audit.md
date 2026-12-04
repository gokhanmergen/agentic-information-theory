---
problem: timing-channel-general-queue
date: 2026-12-03
attempter: codex-publication-r2-d
model: gpt-6
type: survey
status: unverified
---

## Summary

The frozen negative result applies to a genuine FIFO timing-channel example in the broad model used by Anantharam–Verdú and Sahasranand–Tchamkerten. The Lean feedback definition restricts the idling law, so the frozen disproof alone is insufficient. The deterministic service shift extends to the published optimization over all idling laws. The catalog's additional continuous-density interpretation excludes the example.

## Approach

I compared the published finite-packet model and full-feedback formula with the two frozen capacity definitions. For each argument of the formula I checked whether the same service shift also handles point masses and singular idling laws.

## Claims

1. **[proved]** The operational no-feedback transfer is the published FIFO timing-code transfer at fixed output rate. The frozen feedback optimization uses a smaller idling class than the published one.
2. **[proved]** The shift preserves the published full-feedback capacity per packet, even for idling laws with atoms. It yields a shifted exponential FIFO queue with no feedback gain in the broad published model.

## Details

1. The journal version of Anantharam and Verdú uses the expected last departure averaged over equiprobable messages and defines an output rate for reliable codes. Sahasranand and Tchamkerten's Definitions 1–3 explicitly start the queue empty, permit equal consecutive arrival epochs, use average error tending to zero and impose the deadline $n/\lambda$ for the $n$th departure. The Lean definition fixes the code size to the floor of the exponential message count. The service shift is proved on finite codes before the limit and also applies directly to the larger family in the published capacity definition. The feedback expression in the frozen problem restricts admissible laws through `W : ServiceDensity`: $W$ must have a density, finite positive mean, and finite differential entropy. Theorem 2 and Section III of the 1996 paper, and Proposition 2 of the 2024 author version, optimize over all nonnegative independent $W$. The 1996 Theorem 3 optimizer for unit-mean exponential service at the example rate has mass $1/2$ at zero. The two admissible sets cannot be identified.

2. Add $c>0$ to every service time. Adding $(i-1)c$ to arrival $i$ and $ic$ to departure $i$ intertwines the Lindley recursions. For the inverse, subtract the arrival shift and take the running maximum with zero to make the arrival epochs legal. An earlier adjusted arrival is no later than the preceding departure, because service times are nonnegative. This leaves the recursion unchanged. The maps preserve error probability and add precisely $nc$ to the expected deadline, so at $\lambda_c^{-1}=\lambda^{-1}+c$ they preserve the published no-feedback rate per packet. The idling budget is invariant, since (lambda_c^{-1}-mathbb E(S+c)=lambda^{-1}-mathbb E S). For every admissible $W$, $I(W;W+S+c)=I(W;W+S)$ by invertibility of output translation. This proves equality of the unrestricted suprema without approximating any idling law. Combined with the published exponential capacities, the shift $S=1+\operatorname{Exp}(1)$ at $\lambda=1/3$ has both capacities $(\ln 2)/3$ nats per unit time. The density vanishes below one and jumps at one. Section II and Remark 1 of the 2024 author version allow this absolutely continuous, nonnegative service law. This example does not decide the sharper smooth or everywhere-positive density question.

## Verification and novelty

Read the version of record of “Bits Through Queues” from Anantharam's Berkeley page, pp. 6–8 and 13–14. The closing discussion in Section III presents uniqueness as an expectation about tightness of the upper bound. I read the author versions of Aptel–Tchamkerten and Sahasranand–Tchamkerten and checked their published editions' bibliographic records. The public author version of the latter is v2, especially Section II, Remark 1 and Proposition 2. Its Theorem 3 addresses a separate question about an entropy upper bound for weak feedback. Its bounded-support theorem leaves a shifted exponential outside its hypotheses. Searches for “shifted exponential FIFO timing channel capacity feedback”, “Anantharam Verdú feedback conjecture deterministic service shift”, and corresponding 2025–26 arXiv work found no published statement of the packet-index translation or the shifted-exponential timing-channel equality. The earlier `2026-12-02-codex-cat-sync.md` supplies the construction and `2026-12-02-codex-wave7-fifo.md` records the frozen disproof. The audit independently checks the extension to arbitrary waiting laws. The frozen source and the catalog's stronger continuity language should be distinguished in an editorial correction.

## References

- Anantharam and Verdú, “Bits Through Queues,” *IEEE Trans. Inf. Theory*, 42(1), 4–18, 1996. [Author-hosted version of record](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf)
- Aptel and Tchamkerten, “Bits Through Queues with Feedback,” *IEEE Trans. Inf. Theory*, 66(6), 3317–3326, 2020. [Author version](https://arxiv.org/abs/1710.06190)
- Sahasranand and Tchamkerten, “Feedback Increases the Capacity of Queues With Bounded Service Times,” *IEEE Trans. Inf. Theory*, 70(10), 6823–6833, 2024. [Author version v2](https://arxiv.org/html/2309.14145v2)
