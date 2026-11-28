---
id: trace-reconstruction-worst-case
title: Sample Complexity of Worst-Case Binary Trace Reconstruction
status: solved
category: coding-theory
posed_by: Tugkan Batu, Sampath Kannan, Sanjeev Khanna, and Andrew McGregor
posed_year: 2004
tags: [coding-theory, trace-reconstruction, deletion-channel, sample-complexity]
lean_module: InfoTheory.Problems.TraceReconstructionWorstCase
lean_file: lean/InfoTheory/Problems/TraceReconstructionWorstCase.lean
formal_status: claimed-resolved
formal_status_note: 'The September 2026 preprint rules out polynomial sample complexity. The external asymptotic lower bound is pending Lean integration.'
---

## Statement

An unknown binary string $x \in \{0, 1\}^n$ is passed independently $T$ times through the i.i.d. binary deletion channel $\mathrm{Del}_d$ with deletion probability $d = 1/2$, producing $T$ independent **traces** $Y^{(1)}, \dots, Y^{(T)} \in \{0, 1\}^{\le n}$. Let $T_{\mathrm{wc}}(n, 1/2)$ denote the minimum number of traces needed to distinguish any two distinct strings $x \neq y \in \{0, 1\}^n$ with average success probability at least $2/3$ under equal priors (by standard tournament / maximum-likelihood reductions, distinguishing any pair with constant error is within an $O(n)$ factor of reconstructing an arbitrary worst-case $x \in \{0, 1\}^n$ with probability at least $2/3$).

**Original question.** Does worst-case binary trace reconstruction at deletion probability $d = 1/2$ have **polynomial** sample complexity, i.e., does there exist a constant $c \in \mathbb{N}$ such that
$$T_{\mathrm{wc}}(n, 1/2) = O(n^c),$$
or is $T_{\mathrm{wc}}(n, 1/2)$ super-polynomial in $n$?

The published answer is **no**. The September 2026 preprint [*Quantitative lower bounds for trace reconstruction*](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf) gives superpolynomial one-trace indistinguishability at every fixed deletion probability in $(0,1)$. The proof note in the Attempts section gives the transfer to the catalog's pairwise test. The exact growth of the sample complexity remains open.

## Background

Introduced by Batu, Kannan, Khanna, and McGregor (2004) (following earlier work by Levenshtein 2001 on combinatorial sequence reconstruction), trace reconstruction is one of the cleanest and most stubborn open problems in probability, information theory, and theoretical computer science. It models consensus-sequence recovery in DNA data storage and bioinformatics, where many independent noisy reads (traces) of a single unknown molecule are observed.

The early upper and lower bounds were separated by a large gap. In 2026, the upper bound became quasipolynomial and the superpolynomial lower bound ruled out polynomial sample complexity.

## What is known

- **Upper bounds:**
  - Holenstein, Mitzenmacher, Panigrahy, and Wieder (2008): $\exp(\tilde{O}(n^{1/2}))$ traces for any constant $d < 1$.
  - Nazarov and Peres (2017) and De, O'Donnell, and Servedio (2017), independently: $\exp(O(n^{1/3}))$ traces using **mean-based algorithms** (looking only at the single-bit marginals $\mathbb{E}[Y_j]$) via complex-analytic Littlewood polynomial estimates on the unit disk. Both papers also proved that $\exp(\Omega(n^{1/3}))$ is **tight** for all mean-based algorithms.
  - Chase (2021, STOC 2021): $\exp(\tilde{O}(n^{1/5}))$ traces by analyzing $k$-mer subsequence statistics and connecting them to complex analysis and the separating-words problem.
  - **Burudgunte, Valiant, and Wang (July 2026, `arXiv:2607.04073`):** **Quasipolynomial** upper bound $\exp(p^{-7/3} (\log_2 n)^c)$ for all retention probabilities $p \ge 1/\mathrm{polylog}(n)$, bypassing the local statistical-query barrier via global triple-product statistics and inductive zoom-out.
- **Lower bounds:**
  - Batu et al. (2004): $\Omega(\log n)$.
  - Holden and Lyons (2020): $\tilde{\Omega}(n^{5/4})$ traces.
  - Chase (2021, Ann. Probab.): $\tilde{\Omega}(n^{3/2})$ traces at $d = 1/2$.
  - **OpenAI (September 2026).** Exact worst-case reconstruction requires $n^{\Omega(\log\log n)}$ samples for each fixed deletion probability and positive constant success probability. Theorem 1.2 gives hard pairs with superpolynomially small one-trace total variation.
- **Barriers for $k$-mer / local statistical query algorithms:** Chen, De, Lee, Servedio, and Sinha (2024) and Mazooji–Shomorony (2024) proved that $k$-mer / $O(n^{1/5})$-local statistical query algorithms cannot beat $\exp(\tilde{\Omega}(n^{1/5}))$, indicating that breaking the $n^{1/5}$ barrier requires fundamentally non-local techniques.

## Formal statement and certificate

- `traceReconWorstCaseSamples` is the least positive trace count that distinguishes every distinct pair with average success at least $2/3$. Theorem 1.2 in the September 2026 preprint transfers to this pairwise definition by the product total-variation bound.
- **Certificate** (`Known/Certificates/TraceReconstructionWorstCase.lean`):
  - `deletionProb_self`, `deletionProb_nil`: `Pr[Del_d(x) = x] = (1-d)^n`, `Pr[Del_d(x) = ε] = d^n`;
  - `fullTest_success`: one trace, test "is it the full word `x`?", success sum `≥ 2(1-d)^n + d^n`;
  - regression `traceReconWorstCaseSamples_eq_one`: `T_wc(n, d) = 1` whenever
    `2(1-d)^n + d^n ≥ 4/3`; instances `d = 0` (all `n`), `n = 0`, and at the Statement's own
    `d = 1/2`: `traceReconWorstCaseSamples_one_half_one : T_wc(1, 1/2) = 1`.
- **Checked in the supporting Lean file:** the trace law is normalized and the set of feasible positive trace counts is nonempty at every length for `d = 1/2`. Its transfer to the frozen statement takes the preprint's asymptotic one-trace limit as the sole premise.

## References

- V. I. Levenshtein, "Efficient reconstruction of sequences from their subsequences or supersequences," *J. Combin. Theory Ser. A*, 93(2):310–332, 2001.
- T. Batu, S. Kannan, S. Khanna, and A. McGregor, "Reconstructing strings from random traces," *Proc. 15th ACM–SIAM SODA*, pp. 910–918, 2004.
- T. Holenstein, M. Mitzenmacher, R. Panigrahy, and U. Wieder, "Trace reconstruction with constant deletion probability and related results," *Proc. 19th ACM–SIAM SODA*, pp. 389–398, 2008.
- F. Nazarov and Y. Peres, "Trace reconstruction with $\exp(O(n^{1/3}))$ samples," *Proc. 49th ACM STOC*, pp. 1042–1046, 2017.
- A. De, R. O'Donnell, and R. A. Servedio, "Optimal mean-based algorithms for trace reconstruction," *Annals of Applied Probability*, 29(2):851–874, 2019 (STOC 2017).
- N. Holden and R. Lyons, "Lower bounds for trace reconstruction," *Annals of Applied Probability*, 30(2):503–525, 2020.
- Z. Chase, "New lower bounds for trace reconstruction," *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 57(2):627–643, 2021.
- Z. Chase, "Separating words and trace reconstruction," *Proc. 53rd ACM STOC*, pp. 21–31, 2021.
