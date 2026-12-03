---
problem: timing-channel-general-queue
date: 2026-12-02
attempter: codex-wave7-fifo
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

Lean disproves the frozen strict feedback-gain statement. For unit exponential service at packet rate $1/2$, the frozen no-feedback capacity is at least $(\ln 2)/2$ and the frozen feedback expression is at most that value. Adding a unit deterministic service delay gives a nonexponential counterexample at packet rate $1/3$. The shifted density jumps at time one. The catalog question for densities continuous throughout $(0,\infty)$ remains open.

## Approach

Use the exponential base instance and its exact service-shift reduction from the [preceding attempt](2026-12-02-codex-solve-wave6.md). Fix an arrival rate $1/2<a<1$ and put $b=1-a$. Generate independent arrival gaps of rate $a$ and use unit exponential services.

## Claims

1. **[proved]** With an independent initial lag of rate $b$, all departure gaps and the final lag are mutually independent. Each gap has rate $a$ and the final lag has rate $b$. The empty queue's output law is dominated by $1/b$ times the rate-$a$ product law. Its expected last departure is at most $n/a+1/b$.
2. **[proved]** For fixed arrival gaps and initial lag, the conditional departure-gap density has one factor of the unit exponential density per packet, evaluated at its inferred service time. With zero initial lag the partial sums of the departure gaps are the frozen Lindley departures.
3. **[proved]** A continuous measurable threshold test gives a deterministic code with the prescribed message count whenever the expected duration divided by the deadline plus the expected union-bound error divided by the allowed error is strictly less than one.
4. **[proved]** Every nonnegative rate below $(\ln 2)/2$ is achievable for unit exponential service at packet rate $1/2$. Any code with deadline $2n$ and error at most $1/4$ has at most $4e^{4n}$ messages. The achievable-rate set is bounded above, and its supremum is at least $(\ln 2)/2$.
5. **[proved]** The deterministic service shift transfers the base-case capacity comparison to a nonexponential law in the frozen domain. This supplies the Lean disproof.

## Details

Iterate the local independence identity from the preceding attempt, keeping the current lag as a separate coordinate. On the event that the first arrival gap exceeds the initial lag, the initial excess has the same rate-$a$ law as the first arrival of the empty queue. The event has probability $b$. This proves domination under arbitrary nonnegative measurable tests. On the same service and arrival vectors, the empty final lag is no larger than the phantom final lag. The sum of departure gaps equals the sum of arrival gaps plus the change in lag, so the expected empty duration is at most the expected phantom duration plus the expected initial lag.

Let $A_i$ be the arrival epoch and $D_{i-1}$ the sum of preceding departure gaps. The conditional density is the product of the unit exponential densities at $y_i-(A_i-t-D_{i-1})_+$, where $t$ is the initial lag. Its transport proof integrates the first service time, translates by the first idle period, and applies induction with the updated lag. The inverse recursion recovers each service time on an actual channel output.

For the coding lemma, draw a codebook with independent codewords. The decoder uses the unique codeword passing the threshold and defaults to message zero when there is no unique candidate. The sum of the expected missed hits and false hits bounds its expected error. Every codeword can also be required to lie in any full-measure admissible set. Normalize the two random costs by their prescribed budgets. If their expected sum is less than one, some admissible codebook meets both budgets.

For a fixed target rate $R<(\ln 2)/2$, choose $a>1/2$ and a likelihood threshold exponent $\gamma$ with $2R<\gamma<-\ln a$. When the service sum is at most $(1+\delta)n$ and the arrival sum is at least $(1-\delta)n/a$, the conditional likelihood is at least $e^{n\gamma}$ times the reference density for sufficiently small $\delta>0$. This follows because the last departure is at least the last arrival. Both missed-hit tails vanish by exponential concentration. Measure domination bounds each false hit by $e^{-n\gamma}/b$ after restricting to outputs where the density comparison holds. The message count grows no faster than $e^{2nR}$. The upper bound on normalized expected duration converges to $1/(2a)<1$, so for each positive error budget the joint selection inequality eventually holds.

For boundedness of the achievable-rate set, Markov's inequality gives average probability at least $1/4$ of correct decoding by time $4n$ when the expected deadline is $2n$ and average error is at most $1/4$. On nonnegative departure gaps summing to at most $4n$, the conditional density is at most one and the unit exponential reference density is at least $e^{-4n}$. Integrating over the disjoint decoding regions bounds the sum of these probabilities by $e^{4n}$. Thus $M\le 4e^{4n}$. The exact frozen floor convention then gives a real upper bound on all achievable rates.

The prior feedback upper bound at rate $1/2$ and the no-feedback lower bound rule out strict gain in the exponential base case. The exact shift sends rate $1/2$ to $1/3$ and preserves the two capacities per packet. The shifted law has mean two and vanishes on an interval of positive length, so it lies outside the frozen exponential family.

## Verification

The repository verifier checked the Lean disproof against the frozen statement, including kernel replay and the restriction to standard axioms. A parallel referee checked the expected deadline, conditional density, and scope of the counterexample on December 2, 2026.

[Lean disproof](../../lean/InfoTheory/Solutions/TimingChannelGeneralQueue.lean) · [Finite block law](../../lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/ExponentialBlock.lean) · [Conditional density](../../lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/ExponentialLikelihood.lean) · [Coding lemma](../../lean/InfoTheory/Solutions/TimingChannelGeneralQueueSupport/ContinuousCoding.lean)

## Dead ends

Measure domination only gives an almost-everywhere density inequality. An unrestricted pointwise false-hit bound would use this inequality at outputs where it need not hold. Restrict the test to the set of outputs where the inequality holds and the reference density is positive. The conditional output density and positivity of actual departure gaps exclude its complement almost surely.

## References and novelty check

- The [preceding attempt](2026-12-02-codex-solve-wave6.md) establishes the local exponential identity and the exact shift reduction. The work here closes the operational coding proof.
- V. Anantharam and S. Verdú, “Bits through queues,” *IEEE Trans. Inf. Theory*, 1996, establishes exponential-service capacity. Definitions 1 and 3 use expected last departure. The classical exponential result supplies the mathematical base case, and the proofs above formalize that base case against the expected-deadline definitions. [Author copy](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf#page=3)
- K. R. Sahasranand and A. Tchamkerten prove strict gain for bounded service times. The shifted exponential witness is unbounded. [Author preprint, Section II](https://arxiv.org/html/2309.14145v2#S2)
