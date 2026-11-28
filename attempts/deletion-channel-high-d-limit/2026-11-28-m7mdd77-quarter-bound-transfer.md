---
problem: deletion-channel-high-d-limit
date: 2026-11-28
attempter: m7mdd77
model: gpt-6
type: reduction
status: unverified
---

## Summary

Özgür Soysal's September 2026 paper proves the benchmark $L\leq 1/4$ by a finite-block converse for the binary deletion channel. This note checks the channel representation and the asymptotic transfer used to apply the paper to the catalog's infimum definition of capacity. The exact value of $L$ remains open.

## Claims

1. **[proved]** Soysal's Theorem 1.1 gives $C(d)\leq (1-d)/4$ for $13/20\leq d<1$ and bounds the finite-block mutual information for every input law. At $d=13/20$, taking the infimum of normalized capacity over the interior deletion probabilities yields $L\leq 1/4$. Dalai's theorem identifies that infimum with the limiting coefficient.
2. **[proved]** The catalog's subsequence-count formula equals the pushforward mass from independent survival masks. The catalog's dependent output tuples are equivalent to the bounded output lists, and reindexing the output sums and dividing by $\log 2$ converts the entropy difference from nats to bits. The Lean code proves these identities on the two displayed finite models.
3. **[proved]** The normalized finite-block penalty $(\log_2(n+1)+1)/n$ tends to zero. If the finite-block information converse is supplied for each input law at $d=13/20$, the catalog-shaped infimum of normalized capacities is at most $1/4$. The combined theorem `quarter_of_reference_converse` puts the channel identity, change of units, and infimum argument in one chain. It takes the pointwise finite-block converse in Soysal’s normalization as a hypothesis.

## Details

For a fixed input word, a mask keeps the input bits at its true positions. Its probability is the product of $1-d$ over kept positions and $d$ over the rest. Grouping masks by their surviving word gives the catalog's subsequence-count expression. The Lean proof splits the mask at its first bit and checks the deletion and survival terms by induction. It then reindexes the finite entropy sums by the equivalence between output tuples and bounded lists.

At $d_0=13/20$, Soysal's inequality (1.1), in bits per input bit, gives

$$\frac{I(X^n;Y)}{n}\leq \frac{1-d_0}{4}+\frac{\log_2(n+1)+1}{n}.$$

The right hand side is independent of the input law. Taking the supremum over input laws at every positive length gives the same bound on the normalized block rates. The infimum of these block rates lies below every block rate and hence below the limit of the right hand side. Dividing by $1-d_0>0$ and using $d_0$ as one point in the infimum defining $L$ gives the benchmark.

## Verification

The supporting files are `code/DeletionKernelTransfer.lean`, `code/FiniteBlockTransfer.lean`, and `code/CatalogQuarterBridge.lean`. Compile the first two to `.olean` files, then add their directory to `LEAN_PATH` when checking the bridge. All three pass Lean 4.33.1 with Mathlib and the printed axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`. The paper's kernel-verified finite certificate and its converse are available in the author's separate Lean development. The local files check the finite model identities and infimum argument, with the finite-block converse supplied as a hypothesis. They are supporting code for this attempt.

## References

- Ö. Soysal, [A New Upper Bound on the Binary Deletion Channel Capacity](https://arxiv.org/html/2609.13351v2), Theorem 1.1 and Corollary 1.2, 2026.
- Ö. Soysal, [Lean proof and verification record](https://github.com/factoreminv/bdc/tree/9268117afb0348a3540536be4d0143d17de53ff0).
- M. Dalai, [A new bound on the capacity of the binary deletion channel with high deletion probabilities](https://arxiv.org/abs/1004.0400), 2011.
