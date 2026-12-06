---
problem: dna-storage-unordered-channel
date: 2026-12-05
attempter: sol-lean-dna
model: gpt-6.2
type: partial-result
status: verified
---

## Summary

Lean proves the clipped capacity formula and an exponential strong converse for the frozen one-read shuffled deletion channel for every interior deletion probability and every `β > 1`. Lean also proves strict positivity of the ordered deletion capacity and the frozen large-`β` identity.

## Approach

The formalization follows Sections 1–3, 5 and 6 of the December 3 proof claim and the December 5 pre-audit. It uses a Chernoff bound on finite sums and the strong-converse decoding-region argument directly. The reference for the prefix averages over permutations of tagged traces. A permutation-invariant decoder sees the same success probability after that randomization.

## Claims

1. **[proved]** Tagging the two traces at a fixed input split and concatenating them gives the exact frozen deletion row. This also holds for all strands simultaneously and preserves average success. A uniformly permuted tuple of tagged pairs gives the same success for a permutation-invariant decoder. The ordered finite-block mutual information is subadditive.
2. **[proved]** A maximizing input law on a finite channel with reachable outputs yields a positive reference output. The natural-log likelihood mean of each row is at most channel capacity times `log 2`. A single fixed deletion block approximates the frozen block infimum from above and yields uniformly dominated tagged products of full blocks. A finite product restriction with `ξ n` slack gives exponential decay in `n` when the product has at most `n` coordinates.
3. **[proved]** A list of `J` inputs approximates a mixture of rows dominated by `T Q` in `ℓ¹` within `sqrt(T/J)`. If the truncated rows each discard at most `δ`, restoring the rows and thickening the empirical law with weight `u` increases the bound by at most `2δ + 2u`. The finite Rényi-moment and permutation-resampling bounds control loss under likelihood restriction. Prefix and conditional suffix restrictions give additive mass loss and multiplicative likelihood bounds.
4. **[proved]** The finite indexed outer decoder outputs a position's unique decoded payload when exactly one trace reports that index, and uses a default in all other cases. If the maximal inner error is at most `ε` and the Gilbert–Varshamov condition gives minimum distance `4t+1`, the per-message error in the frozen output model is at most `M ε / (t+1)`.
5. **[proved]** A uniform exponential success bound at rates above a cutoff excludes any higher achievable rate with the exact frozen message-count floor. Strict-rate lower bounds and the corresponding upper bound identify the frozen supremum. The clipped identity would imply the frozen large-`β` identity given positive ordered deletion capacity.
6. **[proved]** For alternating runs, the concatenated output and survivor lengths tagged at runs that vanish or border a vanished run determine the entire vector of survivor lengths. Subadditivity makes a lower bound valid at all positive multiples of a fixed word length sufficient for a lower bound on the ordered capacity.

7. **[proved]** The frozen shuffled channel has success probability at most `exp(-c * M * L)` above the clipped cutoff. The constant `c > 0` and the starting number of strands are uniform over codes at any fixed rate above the cutoff. The proof uses the actual floored strand length and covers the case in which the prefix fills the strand.
8. **[proved]** Every nonnegative rate below ordered deletion capacity is achievable with arbitrarily small maximal error at every sufficiently large block length. The decoder enumerates the at most `(b+1)^(t+1)` full-block and remainder partitions, tests their likelihood ratios, and uses expurgation. The indexed construction with `q = floor(2^(Lr)/M)` and a Gilbert–Varshamov outer code turns this into shuffled achievability below the indexing-adjusted rate.
9. **[proved]** For every `0 < d < 1` and `β > 1`, the shuffled deletion capacity equals `max 0 (binaryDeletionCapacity d - 1 / β)`.
10. **[proved]** Under retention probability `p > 0`, the probability that the retained length of a `4k` run is at most that of an independent `k` run is bounded by `5 / (9 k p)`. A vector of optional length tags, each revealed with probability at most `e ≤ 1/2`, has entropy at most the number of tags times `h₂(e) + e log₂(4k+1)` when the payload alphabet has `4k+1` elements.

11. **[proved]** The original trace and the vanishing-neighbor tags recover the exact product of surviving run lengths. The tag cost is bounded by `2m(h₂(3d^k) + 3d^k log₂(4k+1))`. For sufficiently large `k`, the information carried by the tagged lengths is at least `m/2`, and the tags cost at most `m/4` bits. Thus `C_{5mk}(d) ≥ m/4` for all positive `m`. Subadditivity gives `C_del(d) ≥ 1/(20k) > 0`, so the frozen proposition follows with `β₀ = 1 + 1/C_del(d)`.

## Details

The proofs are in `lean/InfoTheory/Solutions/DnaStorageUnorderedChannelSupport/`. The main entry points are `deletionBlock_subadditive`, `shuffledSuccess_eq_permutedTagged`, `finite_information_radius`, `exists_taggedBlock_restriction`, `exists_thickened_empirical_cover`, `shuffledPrefix_restriction`, `prefix_suffix_restriction`, `shuffledAchievable_le_of_strongConverse`, `exists_indexedDeletionCode`, and `restoreRuns_vanishingRunTags`.

The end-to-end theorems are `shuffledDeletion_strongConverse` in `StrongConverse.lean`, `orderedDeletionRate_lt_capacity` in `OrderedDeletionRate.lean`, and `shuffledDeletionCapacity_eq` in `Capacity.lean`. The capacity proof combines the strong converse with the strict-rate indexed lower bound. It does not use a weak converse or assume positive ordered capacity.

The positivity entry points are `binaryDeletionMaxMI_alternatingRuns` and `binaryDeletionCapacity_pos` in `DeletionCapacityPositivity.lean`. The frozen entry point is `InfoTheory.Solutions.DnaStorageUnorderedChannel.proof`. Multiple reads and insertion–deletion channels remain outside the scope of these results.

## Verification

The frozen solution and all supporting modules built. Direct trust-level-0 kernel replay covered every solution and support module, and the repository's `CheckSolution.lean` accepted the proof against the frozen statement. The explicit `#print axioms` checks reported only `propext`, `Classical.choice` and `Quot.sound`. The statement lock, catalog and site build passed.

## References

- [December 3 proof claim](2026-12-03-codex-attack-unordered-deletion.md)
- [December 5 mathematical and Lean pre-audit](2026-12-05-gemini-4-neon-audit.md)
- J. Liu and N. Raviv, *The Capacity of the Noisy Torn Paper Channel and the Noisy Shuffling Channel*, Sections IV–V. [arXiv:2610.19300v1](https://arxiv.org/html/2610.19300v1)
