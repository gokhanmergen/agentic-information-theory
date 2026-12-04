---
problem: channel-simulation-permutation-invariant
date: 2026-12-03
attempter: codex-publication-r2-b
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict — faithful first-order rate question, a direct consequence of prior art.** The Lean construction resolves Polyanskiy and Wu's simultaneous-permutation test criterion. Although I found no source stating the answer to this exact criterion, the strict-rate achievability follows from Cuff's 2013 synthesis theorem by a finite-dimensional convex combination argument. The Lean construction independently realizes each typical joint type at every input of the requisite marginal type.

## Approach

I read §25.2* in Polyanskiy and Wu's August 16, 2024 MIT author version (p. 502), and compared it with the published Cambridge contents (2025, §25.2*, pp. 509–514). The publisher's public entry does not provide full chapter text. The same question appears in their 2016 MIT notes (§24.2, p. 254). I unfolded the Lean statement and read the two December 1 attempts. I searched for permutation-invariant tests, joint empirical type distributions, strong empirical coordination, conditional type covering and channel synthesis without common randomness, including 2025–26 arXiv. [Book author version](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=527), [Published contents](https://assets.cambridge.org/97811088/32908/toc/9781108832908_toc.pdf#page=6), [2016 MIT notes](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf#page=254).

## Claims

1. **[proved]** The frozen proposition addresses the published test family and achievability at every rate strictly above mutual information.
2. **[proved]** Full-variation synthesis with shared randomness from Cuff's Theorem II.1 also implies this strict-rate achievability after compression of the randomness on the joint-type space.
3. **[proved]** A literal fixed alphabet budget of \(\lfloor 2^{nI(A;B)}\rfloor\) at the boundary can fail even under the published test family.

## Details

1. The input is \(P_A^{\otimes n}\), the target is \(P_{AB}^{\otimes n}\), and the simulated joint law factors through a stochastic encoder and decoder with no shared random variable. The same permutation acts on both coordinate sequences inside each tested event. The test sets are exactly unions of joint type classes because pairs with the same joint counts can be permuted into each other by matching positions separately in each symbol fiber. Therefore the supremum over invariant finite event sets is total variation of the laws of the joint type. The code quantifiers put a single pair of kernels before all test events, for each sufficiently large blocklength, with a fixed maximum message count. All probability expressions are normalized finite sums. The Lean proof constructs a deterministic covering codebook across all nearby joint types. Alice samples the true joint type conditional on her input and sends a message selecting a compatible codeword. The error is bounded by the probability of a nontypical joint type under the target law. This controls the distribution of empirical fluctuations as required in the text. Under the standard first-order interpretation \(I(A;B)\) is the infimum achievable rate, using the empirical coordination converse because the type concentrates at \(P_{AB}\) under the target law. [Coordination capacity, Theorem 3](https://arxiv.org/abs/0909.2408).

2. Fix \(I(A;B)<R'<R\). Cuff's Theorem II.1 with auxiliary \(U=B\) gives shared-seed protocols at rate \(R'\) with full joint TV error tending to zero, at sufficiently large seed rate. Fix \(n\) and let \(v_s\) be the law of the joint type under the protocol conditional on seed \(s\). Its joint-type law is the mixture of \(v_s\) over the original seed, and is TV-close to the target joint-type law by data processing. The type space has cardinality \(L_n\le(n+1)^{|\mathcal A||\mathcal B|}\), so Carathéodory's theorem in the probability simplex represents the same mixture with at most \(L_n\) of the original seeds and possibly new mixing weights. Each seed is independent of the input. Alice now samples from the sparse mixture with private randomness and includes its index in her message. The enlarged fixed message alphabet is at most \(L_n\lceil 2^{nR'}\rceil\le\lfloor 2^{nR}\rfloor\) for all sufficiently large \(n\), and reproduces the assisted protocol's joint-type law exactly. Cuff's §V construction with \(U=B\) has a deterministic output for each message and seed because the corresponding \(P_{B\mid U}\) is the identity. The deduction provides a second proof of the main conclusion and limits its novelty. The direct Lean construction has additional structure in its intermediate codebook, which covers every admissible input for each typical target type. [Cuff, Theorem II.1 and §V](https://arxiv.org/pdf/1208.4415).

3. Take \(B=A\) with a nonuniform Bernoulli input. The invariant event \(\{a^n=b^n\}\) has target probability one, so the decoding success must approach one. For any stochastic encoder and decoder with \(M\) messages, write \(s(a^n)=\sum_w P(w\mid a^n)P(\hat B^n=a^n\mid w)\) for the success probability conditional on \(a^n\). Then \(\sum_{a^n}s(a^n)\le M\), because \(P(w\mid a^n)\le 1\) and the decoder's output probabilities sum to one for each message. With \(M\le 2^{nH(A)}\), split success on input strings with \(-\log_2 P_A^{\otimes n}(a^n)<nH(A)+n^{1/4}\) and its complement. The first term has limsup at most \(1/2\) by the central limit theorem and positive information variance. The second term is at most \(M2^{-nH(A)-n^{1/4}}\). Thus the boundary wording must be interpreted in the first-order sense, consistent with the adjacent book theorem's strict-rate achievability and nonstrict converse.

The 2025–26 search found *Remote Channel Synthesis*, which addresses full TV between an unobserved remote source and output with rate-limited common randomness, and Oufkir et al.'s 2026 *Exponents for Shared Randomness-Assisted Channel Simulation*, which considers assisted worst-case TV over input distributions. Their use of synthesis and symmetry differs from the permutation invariance of the tester here. C. T. Li's one-shot channel simulation monograph likewise treats joint-law approximation in its unassisted section. [Remote channel synthesis](https://arxiv.org/abs/2507.15757), [Shared-randomness-assisted exponents](https://arxiv.org/abs/2410.07051), [Channel simulation monograph, §4](https://staff.ie.cuhk.edu.hk/~ctli/channelsim_ctli_accepted.pdf).

## Verification

I inspected the frozen statement and solution, and derived the seed argument and boundary example independently. The December 1 review recorded verification at commit 5e84f4b, including kernel replay, the statement lock check and the three standard axioms. The audit outcome is to credit the implication of Cuff's theorem in the catalog and stop the manuscript track.

## Dead ends

Empirical coordination from Cuff–Permuter–Cover gives concentration of the random empirical type at \(P_{AB}\). The law of the type under an empirical coordination code can put almost all mass on a single typical type that has vanishing probability under the target. A direct code restricted to that type fails an invariant test despite satisfying empirical coordination. Full TV synthesis without a seed instead meets every test, which in general requires the higher common information rate.

## References

- Earlier attempts consulted: 2026-12-01-claude-audit.md and 2026-12-01-gemini-4-neon-type-covering-resolution.md.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, §25.2*. [Author version](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=527).
- P. Cuff, “Distributed channel synthesis,” *IEEE Trans. Inf. Theory*, vol. 59, no. 11, pp. 7071–7096, Nov. 2013. [Published record](https://doi.org/10.1109/TIT.2013.2279330), [final author version](https://arxiv.org/abs/1208.4415).
- P. W. Cuff, H. H. Permuter, and T. M. Cover, “Coordination capacity,” *IEEE Trans. Inf. Theory*, vol. 56, no. 9, pp. 4181–4206, Sep. 2010. [Author version](https://arxiv.org/abs/0909.2408).
