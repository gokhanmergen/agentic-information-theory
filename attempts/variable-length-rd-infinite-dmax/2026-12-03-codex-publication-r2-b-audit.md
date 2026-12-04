---
problem: variable-length-rd-infinite-dmax
date: 2026-12-03
attempter: codex-publication-r2-b
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict — faithful question, known by prior art.** The Lean proof resolves the Cauchy example in Polyanskiy and Wu's Remark 25.1. Li and El Gamal's 2018 one-shot theorem already gives its expected-distortion conclusion, with deterministic time sharing across blocks to match the Lean encoder. The formalization supplies an independent construction.

## Approach

I compared the unfolded definitions and the two December 1 attempts against §25.1 and Remark 25.1 in the August 16, 2024 MIT author version of the book. The Cambridge edition appeared in 2025. Its public contents place §25.1 at p. 503, with shifted pagination from author p. 491. The full published chapter was unavailable through the public chapter entry. I checked the types of constraints in general-alphabet lossy coding, finite-blocklength variable-length coding, and 2025–26 papers indexed under Cauchy, squared error, entropy-constrained coding and one-shot variable-length compression. [Author version](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=516), [Cambridge chapter](https://www.cambridge.org/highereducation/books/information-theory/CFF2F02ED54398148B7D8AA26E55B2BC/rate-distortion-achievability-bounds/D1D5C53AAC3F00B196E8C02B78BE62AD), [Cambridge contents](https://assets.cambridge.org/97811088/32908/toc/9781108832908_toc.pdf#page=6).

## Claims

1. **[proved]** The frozen proposition expresses countable-index entropy achievability for the i.i.d. standard Cauchy source under expected squared-error distortion.
2. **[proved]** Li and El Gamal's published Theorem 2 and its proof imply the frozen proposition, including deterministic encoders and feasibility at the same distortion level.

## Details

1. The first marginal of the test coupling is the specified Cauchy measure. The single-letter mutual information in nats is the extended KL divergence to the product of its marginals. The infimum runs over finite-distortion probability couplings, and the countable entropy and expected squared error use extended nonnegative definitions that retain infinity. In particular, a scalar lattice quantizer of any sufficiently fine step has uniformly bounded squared error and gives lattice index probabilities \(p_k=O((1+k^2)^{-1})\). Its finite entropy gives a finite feasible mutual information for every \(D>0\). Every finite reproduction set has infinite mean squared error by the Cauchy tail and boundedness of the codebook coordinates. The frozen quantifiers give measurable deterministic codes for every sufficiently large positive \(n\) with \(\mathbb E d_n\le D\) and \(H(W)\le n(R^{(I)}(D)+\varepsilon)\). The ordinary memoryless converse gives \(H(W)\ge nR^{(I)}(D)\) via data processing, independence and convexity in \(D\). This is the achievability side of the rate in Remark 25.1. The formal proof constructs a fallback with pointwise distortion control and then checks the stated expectation.

2. Li and El Gamal, §IV-A, Theorem 2, applies to a one-shot source with an arbitrary alphabet and a distortion taking values in \([0,\infty]\). Its prefix-length bound is \(R+\log_2(R+1)+6\) bits, up to arbitrary slack, for information rate-distortion value \(R\). The proof on p. 6970 gives a pair of deterministic encoding functions and a mixing weight satisfying the entropy and average-distortion constraints in convex combination. Apply the proof to \(m\) independent source letters with reproduction \(\mathbb R^m\) and distortion \(d_m=m^{-1}\sum_i(s_i-\hat{s}_i)^2\). Start with a feasible scalar coupling within \(\varepsilon/8\) nats of \(R^{(I)}(D)\) and mix in a small weight on a Borel scalar quantizer of squared error at most \(D/4\) and finite entropy. Its mean distortion is then strictly below \(D\), and the mutual information of the mixed coupling can be made at most \(R^{(I)}(D)+\varepsilon/4\) by convexity in the test channel. The product of these couplings has mutual information \(m\) times the scalar value and preserves the strict slack in \(\mathbb E d_m\). Thus the 2018 proof gives convexly averaged branch entropy per letter at most \(R^{(I)}(D)+\varepsilon/2\) for some sufficiently large fixed \(m\), after conversion from bits to nats.

   For a source block of length \(n\), use those two deterministic \(m\)-letter encoders on designated subblocks. Choose the fraction of subblocks assigned to each branch to converge to its mixture weight as \(n\) grows. Branches with positive weight have finite entropy and distortion. The average distortion converges to the convex combination strictly below \(D\), and entropy per letter converges to the weighted branch entropy per letter by independence. Use the lattice quantizer for the fewer than \(m\) remaining letters, which costs a vanishing normalized entropy. The output tuple has a countable range and can be indexed by \(\mathbb N\). This yields the required deterministic rates for all large \(n\). [Published Li–El Gamal paper, pp. 6970–6971](https://www-isl.stanford.edu/~abbas/papers/Strong%20Functional%20Representation%20Lemma%20and%20Applications%20to%20Coding%20Theorems-journal.pdf#page=4).

The 2025–26 search also found Flamich, Hill, Alajaji and Linder's 2026 preprint on one-shot expected-distortion variable-rate coding with private encoder randomness, and 2026 sequential rate-distortion-perception bounds with conditional fidelity. The 2018 result already provides the direct comparison. [Functional information and lossy coding](https://arxiv.org/abs/2611.20279), [Sequential lossy coding](https://arxiv.org/abs/2609.08611).

## Verification

I inspected the frozen statement, certificate, and solution. The December 1 independent review recorded kernel replay, the statement lock check and dependency on the three standard axioms at commit 5e84f4b. The prior-art implication above is a mathematical deduction from the published paper. The audit outcome is to credit the 2018 theorem in the catalog and stop the manuscript track.

## Dead ends

The classical fixed-length achievability route with a fixed fallback reconstruction needs an integrable fallback distortion, which the Cauchy tail rules out. Excess-distortion results permit a small probability of violation and by themselves leave expected distortion uncontrolled. Merely taking a fixed realization of the stochastic encoder in the 2018 theorem can lose either the entropy or distortion bound. Deterministic scheduling over subblocks preserves both asymptotically.

## References

- Earlier attempts consulted: 2026-12-01-claude-audit.md and 2026-12-01-gemini-4-neon-outlier-fallback-resolution.md.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, §25.1, Remark 25.1. [Author version](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=516).
- C. T. Li and A. El Gamal, “Strong functional representation lemma and applications to coding theorems,” *IEEE Trans. Inf. Theory*, vol. 64, no. 11, pp. 6967–6978, Nov. 2018. [DOI](https://doi.org/10.1109/TIT.2018.2865570).
