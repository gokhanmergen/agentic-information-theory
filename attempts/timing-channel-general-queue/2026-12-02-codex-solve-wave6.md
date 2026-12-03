---
problem: timing-channel-general-queue
date: 2026-12-02
attempter: codex-solve-wave6
model: gpt-6
type: reduction
status: unverified
---

## Summary

Lean verifies exact service-delay transfer for both frozen FIFO capacities, along with the exponential feedback upper bound at service rate one and packet rate one half. It also verifies the local exponential departure law for the matching no-feedback coding proof. The remaining formal step is operational achievability at that rate.

## Approach

Use the packet-index shift from the earlier counterexample. Verify the translations in the operational definition, including the actual duration and error integrals. Then construct unit exponential service and reduce the remaining proof to its no-feedback lower bound.

[Earlier service-shift argument](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/timing-channel-general-queue/2026-12-02-codex-cat-sync.md)

## Claims

1. **[proved]** Adding a fixed nonnegative amount $c$ to each service time preserves both frozen capacities per packet when the reciprocal packet rate increases by $c$. Lean verifies the exact expected-deadline and error transfer.
2. **[proved]** The frozen strict-gain proposition is equivalent to strict gain at every subcritical rate for every admissible service density, including the exponential density. Lean verifies the equivalence, using a positive shift of each service density.
3. **[proved]** Unit exponential service has frozen feedback capacity at most $\tfrac12\ln 2$ at packet rate $1/2$. Lean verifies the required convolution entropy bound.
4. **[proved]** If $X,T,S$ are independent exponentials of respective rates $a,b,1$ with $a+b=1$, the pair
   $$(Y,T')=(S+(X-T)_+,\ S+(T-X)_+)$$
   consists of independent exponentials with respective rates $a,b$. On $X>T$, the law of $X-T$ is exponential of rate $a$ and the event has probability $b$. Lean verifies both distribution identities by testing against measurable functions.

## Details

The forward arrival shift adds $ic$ to packet $i$ in zero-based indexing, and the departure shift adds $(i+1)c$. In reverse, subtract $ic$ from the arrivals and take nonnegative prefix maxima to obtain a valid encoder. Because the previous departure already exceeds each earlier adjusted arrival, this repair preserves the Lindley recursion. A decoder inverts a deterministic translation. The last departure shifts by $nc$, so the same message size and error satisfy the translated expected deadline. For the single-letter feedback expression, the idle budget is unchanged, and translation preserves the output entropy.

For any base service density, the positive shift has a zero-density interval and fails the frozen exponential predicate. Applying the strict-gain proposition to the shift and using the exact capacity identities would force strict gain for the base service itself. At the unit exponential base and rate $1/2$, an admissible feedback output has mean at most two. Its entropy is at most $1+\ln2$ by the exponential Gibbs bound, and the service entropy is one. The formal proof applies Gibbs directly to the convolved density with its verified mass and first moment.

For Claim 4, put $d=X-T$ and $m=\min(X,T)$. The joint density of $(d,m)$ on $m>0$ has an exponential factor $e^{-m}$ independent of the signed difference. Replacing $m$ by an independent unit exponential therefore preserves the law of the pair reconstructed from its minimum and difference. The positive-difference part of the signed density also gives the conditional exponential excess. The identities describe the departure increment and new lag in the Lindley recursion.

Iterating that local identity with an independent exponential initial lag produces independent exponential departure gaps. Conditioning on the first input gap exceeding the initial lag reproduces the empty queue in gap coordinates and bounds its output law by $1/b$ times the exponential-gap reference. This avoids a stationary queue theorem in the written random-coding argument. The corresponding finite-block induction and operational coding argument are still needed for the frozen no-feedback lower bound.

## Verification

The three modules below passed Lean elaboration, kernel replay, and standard-axiom checks. The exact no-feedback and feedback capacity shift is certified. The exponential feedback converse and local departure law are certified. The frozen proposition still awaits an end-to-end disproof. A positive shift of an exponential law has a density jump at the left end of its support. The catalog's continuous-density version remains a separate open question.

[Capacity shift](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/Shift.lean) · [Feedback upper bound](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/ExponentialUpper.lean) · [Departure law](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/ExponentialDeparture.lean)

## Dead ends

Subtracting the packetwise offsets from arbitrary arrival epochs need not produce a monotone schedule. Taking prefix maxima fixes this without changing any departure in the translated recursion.

## References and novelty check

- V. Anantharam and S. Verdú, “Bits through queues,” *IEEE Trans. Inf. Theory*, 1996. The paper gives the exponential-service capacity and asks about feedback gain for general service. [Author copy](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf)
- L. Aptel and A. Tchamkerten, “Bits through queues with feedback,” *IEEE Trans. Inf. Theory*, 2020. [Author preprint](https://arxiv.org/abs/1710.06190)
- K. R. Sahasranand and A. Tchamkerten, “Feedback increases the capacity of queues with bounded service times.” [Author preprint](https://arxiv.org/abs/2309.14145v2)

Searches for shifted exponential feedback capacity and deterministic service shifts did not locate the transfer stated for the two frozen definitions. The local departure identity is a form of the classical exponential queue departure property. The contributions of this pass are the formal reduction and the verified components of the exponential base case.
