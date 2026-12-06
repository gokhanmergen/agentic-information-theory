---
problem: polar-code-scaling-exponent
date: 2026-12-05
attempter: sol-lean-polar
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

The December 3 mathematical argument matches the fixed-kernel BSC proposition. I found no mathematical obstruction in the one-step uniform contraction, tensor recursion, or rate–error conversion. Lean now checks the exact tensor likelihood, the operational rate–error reduction, and the estimates listed below. The fixed-kernel existence theorem is still unformalized.

## Approach

I audited the scheduled proof directly, rechecked the wave refinement and the smaller ensemble against it, and compared the last step with the frozen likelihood. For formalization, the fixed-depth SC bound and rate selection can be checked independently of the random-kernel existence argument.

## Claims

1. **[proved]** The scheduled argument selects one invertible binary matrix using a finite set of degradation brackets and two distance tests, and uses that matrix at every depth. In the bracket argument, the under-entropy hash deficiency transfers from the upgraded channel and the over-entropy residual from the degraded channel. The uniformity over finite-output BMS channels is needed for descent of the same matrix on the BSC's synthesized channels.
2. **[proved]** The fixed matrix's lexicographic tensor recursion uses all later bits in each likelihood. Deterministic ties at the current coordinate contribute one half after averaging any unfrozen bit, with no assumption about ties at other coordinates.
3. **[proved]** A one-step contraction by `ℓ^(-γ)` of `g(x) = (x(1-x))^α` with `γ - α > 1/(2+ε)`, together with entropy conservation, gives the rate and finite-error inequalities in the frozen proposition. The argument uses one kernel for every `m ≥ 1`.
4. **[proved]** The published lower-bound motivation from dispersion concerns a positive backoff at target error below one half. At a fixed target strictly above one half, the positive-dispersion BSC normal approximation has a positive rate correction, so it does not imply a lower bound of two for the catalog's one-sided rate inequality at that target. The frozen achievability statement quantifies over small target errors too.
5. **[proved]** The exact SC block-error union bound and entropy conservation hold for the frozen channel and encoder at every depth. An all-depth moment bound for one kernel implies the precise frozen proposition. The Lean reduction from local contraction makes the entropy-tree identification an explicit hypothesis.
6. **[proved]** For finite reliability labels, the binary surprisal has a uniform centered exponential moment and the independent block surprisal has a two-sided tail. Left and right hashing tests depend solely on retained mass. Discarded mass can be restored in the entropy estimates after choosing a kernel.

## Details

**One-step estimate.** Under the reliability-label representation, condition on the independent labels before truncating the noise distribution. For distinct noise words, the difference after multiplication by the inverse of a uniform invertible matrix is uniform on the nonzero row vectors. The prefix collision probability is therefore `(2^(ℓ-j)-1)/(2^ℓ-1) ≤ 2^-j`. Low-surprisal truncation yields a squared image-distance bound; after Cauchy–Schwarz, apply Markov only to the truncated distribution's distance. For the high-surprisal truncation, apply Markov only to collisions among listed words. The same channel-specific atypical mass is bounded for every matrix by the uniform binary-surprisal tail. A fixed `0 < β < 1/2` gives window `w = ℓ^(1-β)`, exceptional probability `exp(-Ω(w))`, and smaller-than-polynomial entropy residuals. This explains why the `exp(O(ℓ^β))` bracket count is affordable. Markov applied to the full entropy residual would not give the claimed bound.

For the brackets, put `n = ceil(ℓ^β)`. Each monotone quantile vector has `n` entries and `n+1` levels, with at most `binom(2n,n)` possibilities. The sum of the essential oscillations of an increasing quantile function on disjoint cells is at most one. Rounding both endpoints costs at most `2/n`, and oscillation costs at most `1/n`. Coupling the labels orders the BSC crossovers. Conditional sampling of the weaker label followed by the extra bit flip realizes physical degradation, even when several cells have the same rounded label. The entropy offset of either bracket is at most `3/n ≤ 3w/ℓ`. Floor, ceiling, and clipping respect the inclusive left prefix and the strict right suffix.

The low-entropy endpoint uses the later rows of `G`: comparing the two current-bit mixtures produces row `i` plus the span of the later rows. The high-entropy endpoint uses the earlier columns of `G⁻¹`: the character of a noise prefix pulls back to the corresponding combination of inverse columns. Bhattacharyya in the first case and the squared Fourier coefficients in the second give multiplicative endpoint bounds, after a union bound excluding low-weight nonzero vectors. The improved wave estimate applies the same bracketing to each offset `s ≥ B√ℓ`; its failure probability is geometric in `s`, so a union over offsets preserves the exponential bound. The field-multiplication replacement preserves each required row and column probability by a free action, since the difference of two multiplication maps is itself invertible. It needs no pairwise independence among tests.

**Exact tensor likelihood and error.** Split by the first lexicographic digit, encode each row internally by `G^(⊗(m-1))`, and then apply `G` across rows in each column. Earlier rows determine earlier symbols in every column. Each raw later row is summed over its entire alphabet, and the internal row transform bijects this alphabet with the corresponding encoded row. Interchanging these finite sums yields independent later symbols across columns, with the scaling constant common to both compared values of the current bit. Thus the recursion respects `bitChannelLik`, including later frozen bits in the sum. The list decoder used above is solely a witness for the conditional entropy bound.

At a true prefix, translate the BSC output by the encoding of the transmitted raw word. The comparison becomes that at the zero word with the two likelihoods interchanged exactly when the current transmitted bit is one. Strict-error mass is the same for both bit values, and ties add the same noise mass only for transmitted one. Averaging over uniform zero-frozen words makes the current bit uniform whenever it is in the information set. This is an equality of *per-bit* average errors. The block error takes the union of the true-prefix errors by the first-error property and is bounded by their sum. Arıkan's Proposition 2 and Sections V-B and VI confirm the first-error and translation conventions, including the role of deterministic ties.

**Final exponents.** Conservation gives `E[1-H_m] = 1-h₂(p)`. The contraction gives `E g(H_m) ≤ N^-γ g(h₂(p))`. With `t = η/N` and `N ≥ 2`, the middle interval has `g(H_m) ≥ (t/2)^α`, the high interval carries at most `t` symmetric capacity per leaf, and every chosen low-entropy bit has averaged error at most `H_m/2` by the binary entropy chord inequality. The low set has rate at least `1-h₂(p)-t-(2/η)^α N^(-γ+α)` and block error at most `Nt/2`. The fixed-depth sum and rate convention are exactly those in `Statement`.

## Dead ends

Markov's inequality on the full prefix residual carries the atypical noise mass into the kernel failure probability. At the window used here that mass decays as `exp(-Ω(ℓ^(1-2β)))`, which cannot pay for the `exp(O(ℓ^β))` degradation brackets as `β` approaches one half. The truncated hashing tests isolate the faster-decaying kernel-dependent terms before the union bound.

A pointwise bit-error symmetry under translations that flip the current bit fails on likelihood ties. Translation identifies the two likelihoods, while the frozen decoder returns zero on both sides of a tie. Averaging over the uniform information bit gives the required per-bit symmetry.

## Verification

The existing exact-arithmetic script returned `885 hash, 1512 distance, and 210 tensor/SC checks passed`. The tensor tests use the Arıkan kernel and depths through three, and the exhaustive frozen-set error tests stop at length four. These are finite regression checks.

The Lean results are in [the support modules](../../lean/InfoTheory/Solutions/PolarCodeScalingExponentSupport/).

| Step | Checked declarations |
|---|---|
| Frozen likelihood | `polarEncode_bijective`, `polarIdx_rowMajor`, `frozen_bitChannelLik_row_factor` |
| Exact SC and rate | `polarBitError_average_eq_uniform`, `polarSCBlockError_le_sum_uniformBitError`, `frozen_bitEntropy_conservation`, `statement_of_fixed_tensor_potential`, `statement_of_one_step_contraction` |
| Kernel sampling | `fieldCoordinateHash_collision_eq`, `field_distance_failure_le`, `exists_kernel_passing_finite_tests` |
| Central transition | `binary_surprisal_iid_tail_quadratic`, `truncated_hash_average_deviation_le`, `listedHashConflict_average_le`, `entropy_deficit_le_truncated_hash`, `residual_entropy_le_of_list` |
| Bracket combinatorics | `monotone_bracket_card_le`, `rounded_bracket_mean_width_le` |
| High-entropy estimate | `walsh_parseval`, `entropy_deficit_le_independent_hash`, `squared_bias_product_average`, `binary_squared_bias_le_deficit` |
| Potential comparison | `entropyPotential_child_sum_le`, `descend_mean_le_of_child_contraction` |

Completing the formal existence theorem requires building the physical degradation couplings for the quantile brackets and transferring the central prefix bounds to arbitrary synthesized channels. At the low-entropy endpoint the Bhattacharyya coset estimate remains to be formalized. At the high-entropy endpoint the squared-bias and distance results must be combined with the Hamming weight count and applied to the labeled channel. The assembled estimate then has to be applied to the normalized recursive bit-channels and identified at every depth with the frozen entropy profile. The likelihood factorization establishes the finite sum identity used in that last step.

The catalog retains the unrefereed in-repo claim. The statement-level verifier reports `NO SOLUTION FILE: expected lean/InfoTheory/Solutions/PolarCodeScalingExponent.lean`. The implications with explicit hypotheses do not furnish a closed proof of that statement.

Lake built all 24 support modules. Each passed an individual `lake env leanchecker` replay. Explicit `#print axioms` checks on 56 public theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. The 169-file statement lock, 153-problem catalog check, and site build passed.

The source comparison used the revised Guruswami–Riazanov–Ye author version, equation (79) and Sections 2 and 8, and Wang–Guruswami's author version, Theorem 1 and Sections IV and VII. The former chooses intermediate-channel-dependent kernels, and the latter supplies an upper bound on the number of kernels. The remark on totally ordered physical families does not itself show that their synthesized BMS descendants form a totally ordered family. The Fazeli–Hassani–Mondelli–Vardy revised author version concerns fixed binary kernels on the BEC. A recent search for single-kernel BMS scaling and the May 2026 Xu–Wiese–Boche preprint did not supply the missing fixed-kernel theorem.

## References

- [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md)
- [2026-12-03-codex-wave-polar.md](2026-12-03-codex-wave-polar.md)
- [2026-12-03-codex-attack-polar-scaling.md](2026-12-03-codex-attack-polar-scaling.md)
- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md)
- [2026-12-05-sol-lit-audit.md](2026-12-05-sol-lit-audit.md)
- [Arıkan, 2009 author version](https://arxiv.org/pdf/0807.3917)
- [Guruswami–Riazanov–Ye, revised author version](https://arxiv.org/pdf/1911.03858)
- [Wang–Guruswami, author version](https://arxiv.org/html/2405.16360v1)
- [Fazeli–Hassani–Mondelli–Vardy, revised author version](https://arxiv.org/pdf/1711.01339)
- [Polyanskiy–Poor–Verdú, Theorem 48 and BSC approximation (289)](https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf)
- [Xu–Wiese–Boche, May 2026 preprint](https://arxiv.org/abs/2605.03805)
