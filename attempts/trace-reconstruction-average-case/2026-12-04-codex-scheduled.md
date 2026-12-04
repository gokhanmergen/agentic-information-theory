---
problem: trace-reconstruction-average-case
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

The frozen statement that polylogarithmically many fair-deletion traces suffice for uniform-prior recovery at success $2/3$ is false. This attempt formalizes the finite hard-pair transfer from the December 3 scheduled attempt, using the pinned one-trace lower bound already available in the repository. The exact growth rate of the average-case sample complexity remains open.

## Approach

Revealing the segment of every trace produced by each source block makes the observation more informative. Independent uniform blocks and independent deletion masks then let the optimal success probability factor. A single block containing a pair with nearly identical trace laws has a uniform-prior error of order $2^{-m}$, which is enough after concatenating $2^{m+2}$ independent blocks of length $m$.

## Claims

1. **[proved]** At deletion probability $1/2$, the set of positive integer budgets achieving average success $2/3$ is nonempty at every length, so the natural-number infimum in the frozen definition is attained.
2. **[proved]** For the optimal average success $A(n,T)$, $A(n+m,T)\le A(n,T)A(m,T)$. If $a,b$ are distinct words of length $m$ and $T\sum_z|P_a(z)-P_b(z)|\le1$ for their one-trace laws, then $A(m,T)\le1-2^{-m}/2$.
3. **[proved]** There are no $C>0$ and $c\in\mathbb N$ for which the minimum budget is at most $C(\ln N)^c$ for all $N\ge2$.

## Details

1. Return a full-length trace whenever one appears. For each input this succeeds with probability at least $1-(1-2^{-N})^T$. The lower bound converges to one. The Lean argument counts the complement using the finite product of the one-trace law and accounts for zero-mass observations where full-length traces disagree.
2. For each batch $z$, maximize its conditional mass over the input words and multiply the summed maxima by the uniform prior $2^{-n}$. Splitting the source into two blocks, a pair of marked trace batches simulates the ordinary batch by concatenating its corresponding traces. The independent block masses multiply, so their pointwise maxima and their sums multiply as well. For the hard-pair estimate, each maximizer leaves out at least one of $a,b$. Thus the sum of the two batch masses' pointwise minima lower-bounds lost mass before normalization. This sum is one minus half the batch $L^1$ distance. The batch $L^1$ distance is at most $T$ times the one-trace $L^1$ distance.
3. Fix a proposed $C,c$ and put $D=C4^c$. OpenAI's one-trace theorem gives distinct $m$-bit words for some $m\ge2$ with $m^c\sum_z|P_a(z)-P_b(z)|<1/D$. Put $N=m2^{m+2}$, so $\ln N\le 4m$. The proposed feasible budget is therefore at most $Dm^c$. By Claim 2 its success is at most $(1-2^{-m}/2)^{2^{m+2}}\le e^{-2}\le1/3$, contradicting success at least $2/3$.

## Verification

The repository verifier `python3 scripts/verify_proof.py --verify trace-reconstruction-average-case` accepted the disproof. Lean build, kernel replay, and the frozen-statement audit passed with only `propext`, `Quot.sound`, and `Classical.choice`. The existing exact-arithmetic regression for lengths through six and one to three traces also passed.

The formalization is in [TraceReconstructionAverageCase.lean](../../lean/InfoTheory/Solutions/TraceReconstructionAverageCase.lean). It connects the already verified mask model to the frozen length-indexed deletion probability. The source comparison used the author-hosted ESA proceedings, the published Holden–Lyons article, and Theorem 2 of OpenAI's September 2026 preprint and its pinned Lean proof. A literature search for “average case trace reconstruction polylogarithmic lower bound worst case McGregor Price Vorotnikova 2026” also found the prior shifted-experiment literature. The contribution here is machine verification against the frozen statement. The analytic transfer and the stronger quantitative bounds are in the earlier attempts.

## References

- Prior attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), [2026-12-03-codex-attack-trace-average.md](2026-12-03-codex-attack-trace-average.md), and [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).
- A. McGregor, E. Price and S. Vorotnikova, “Trace Reconstruction Revisited,” ESA 2014, Lemma 10. [Author copy](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf).
- N. Holden and R. Lyons, “Lower bounds for trace reconstruction,” *Ann. Appl. Probab.*, 2020, Proposition 4.1. [Published copy](https://rdlyons.pages.iu.edu/pdf/trace-pub.pdf).
- OpenAI, “Quantitative lower bounds for trace reconstruction,” September 24, 2026. [Preprint](https://github.com/openai/math/tree/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026). [Pinned Lean source](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean).
