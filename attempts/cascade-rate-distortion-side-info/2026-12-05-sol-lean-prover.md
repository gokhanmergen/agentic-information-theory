---
problem: cascade-rate-distortion-side-info
date: 2026-12-05
attempter: sol-lean-prover
model: gpt-6.2-sol
type: full-solution-claim
status: verified
---

## Summary

The frozen outer-bound implication is false. The Lean disproof instantiates the already formalized finite quantized-grid separation. I also audited the independent binary-erasure proof against the operational definition, including its exact second-link rate at the first-link corner.

## Claims

1. **[proved]** The exact proposition `InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement` is false. The finite grid has alphabets `Fin (2 * M + 1)`, and its witness belongs to the frozen outer region. The formalized converse rules out the witness even with one additional bit per source symbol on the second link. Increasing a second-link rate permits the old message indices to be embedded in the new alphabet, and extending the old decoder along this embedding preserves the average distortion. Applying this monotonicity to the frozen implication yields the contradiction. See [the Lean solution](../../lean/InfoTheory/Solutions/CascadeRateDistortionSideInfo.lean).
2. **[proved]** The half-erasure binary source with quarter-crossover auxiliary gives an outer point at first rate `(1 - h₂(1/4)) / 2`, second rate `1 - h₂(1/4) / 2`, and distortion `1 / 8`. Its pure-relaying rate is `1 - h₂(1/4) + h₂(1/8)`, strictly above the outer rate by strict concavity. The support code verifies the outer membership, its transport to the alphabets of the frozen statement, the first-link entropy lower bound, and the scalar strict comparison.
3. **[proved]** The binary-erasure operational converse in `2026-12-03-codex-attack-cascade.md` applies to the exact frozen code model. At the minimum first rate the operational second-link minimum is the pure-relaying rate in Claim 2. The analytic audit below checks the two-mask estimate, the coupling for the sharp converse, and the limiting argument. The binary operational converse and achievability are analytically proved in that attempt.

## Audit of the binary-erasure proof

The source is a fair bit and an independent erasure coin, with the relay alphabet represented by `Option Bool`. The first encoder observes the entire binary word and no erasure coins. The second encoder and final decoder compose to a deterministic reconstruction from the first message and the erasure-masked source word. The finite code alphabets carry exactly the message-count bounds needed by the entropy argument.

Given a mask and the first message, the product reference for the erased bits has crossover `1/4` around the reconstruction. Its expected cross entropy is affine in the erased-coordinate error count, with slope `log₂ 3`. The entropy of the erased word before conditioning on the first message is half the blocklength on average. The first message reduces it by at most the logarithm of its alphabet cardinality. Thus near the first-link corner the reference divergence per symbol is at most the first-rate slack plus `log₂ 3` times the distortion slack. Known-coordinate errors reduce that bound and hence also vanish with the slack.

A second independent mask leaves the original posterior unchanged until its additional known coordinates are revealed. The relative-entropy chain rule discards the revealed-coordinate contribution. Under either mask, the resulting posterior on the doubly erased coordinates has the same conditioning data. The coordinate marginals therefore compare to two Bernoulli reference laws with centers given by the two reconstructions. Distinct centers give total variation `1/2`. Triangle inequality and Pinsker bound average disagreement where both masks erase. At a fixed source word and coordinate, the two reconstructions are conditionally independent draws from the same law on an erasure. The mode error is bounded by their disagreement probability, and dividing by the erasure probability gives the one-mask estimate. Inserting the mode on erased positions and the source on known positions changes a vanishing fraction of reconstruction symbols.

For the sharp bound, withholding one coordinate from the relay produces exactly the mask law conditional on erasing that coordinate. The decoder replay therefore predicts the mode word with vanishing average Hamming error. The conditional entropy of that word given the relay transcript is sublinear by the word Fano bound. Sampling the known coordinates independently and using the entropy chain rule then gives the lower bound on the source-word entropy conditional on the mode word.

Successive maximal couplings of the conditional source bits to independent quarter-crossover bits preserve both required marginals. Pinsker and Cauchy–Schwarz yield a vanishing mean Hamming loss from the conditional product law. Applying a fresh independent erasure mask to the coupled reference word around the same mode word yields a product channel with crossover `1/8`. That channel degrades to the quarter-crossover product channel. Data processing compares their mutual informations with the mode word, and the word Fano bound controls the entropy changes across the couplings. This gives the sharp second-link lower bound in the limit.

For any frozen achievability claim at the corner, choose a sequence of positive common tolerances tending to zero and a positive blocklength admitted at each tolerance. The first and second rate exponents are nonnegative, so the floor with a minimum message count of one is bounded by the corresponding exponential. The paper bound is uniform over those blocklengths. The Hamming distortion is bounded, so the high-probability coding conclusion of Cuff–Su–El Gamal's pure-relaying specialization yields the expected-distortion convention with arbitrarily small slack. Their Theorem 3.1 uses the quarter-crossover description as the forwarded auxiliary with the second description constant. It gives the stated first rate and second rate `I(X;U) + I(Y;Xhat | U)`. Here `Xhat` is deterministic given `(U,Y)`, and its error given `U` is `1/8`. These facts yield equality with the sharp converse.

## Verification

`python3 scripts/verify_proof.py --verify cascade-rate-distortion-side-info` accepted the finite-grid disproof with only `propext`, `Classical.choice`, and `Quot.sound`. The binary rate comparison and first-link entropy statements support the separate analytic audit.

## References

- `2026-12-03-codex-attack-cascade.md`, Claims 1–3 and the finite-block proof.
- [Cascade Multiterminal Source Coding](https://isl.stanford.edu/~abbas/papers/Cascade%20Multiterminal%20Source%20Coding.pdf), Cuff, Su, and El Gamal, IEEE ISIT 2009, Theorems 3.1 and 4.1 and equations (3)–(4).
- `2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md` and `2026-12-05-sol-lit-audit.md`, for the Gaussian finite-grid route and prior scope audits.
