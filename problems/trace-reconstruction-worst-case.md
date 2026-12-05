---
id: trace-reconstruction-worst-case
title: Sample Complexity of Worst-Case Binary Trace Reconstruction
summary: An unknown n-bit string is copied many times, each copy losing each bit independently with probability 1/2. A Lean-verified lower bound rules out recovery from polynomially many copies. The exact sample complexity remains open.
status: solved
category: coding-theory
posed_by: Tugkan Batu, Sampath Kannan, Sanjeev Khanna, and Andrew McGregor
posed_year: 2004
tags: [coding-theory, trace-reconstruction, deletion-channel, sample-complexity]
lean_module: InfoTheory.Problems.TraceReconstructionWorstCase
lean_file: lean/InfoTheory/Problems/TraceReconstructionWorstCase.lean
formal_status: disproved
formal_status_note: "Lean verifies the pinned upstream one-trace result and transfer to the frozen pairwise worst-case polynomial question at d=1/2 and equal-prior success ≥2/3, equivalently TV ≥1/3. The preprint already gives the stronger complete-reconstruction lower bound."
---

## Statement

An unknown binary string $x \in \{0, 1\}^n$ is passed independently $T$ times through the i.i.d. binary deletion channel $\mathrm{Del}_d$ with deletion probability $d = 1/2$, producing $T$ independent **traces** $Y^{(1)}, \dots, Y^{(T)} \in \{0, 1\}^{\le n}$. Let $T_{\mathrm{wc}}(n, 1/2)$ denote the minimum number of traces needed to distinguish any two distinct strings $x \neq y \in \{0, 1\}^n$ with average success probability at least $2/3$ under equal priors (by standard tournament / maximum-likelihood reductions, distinguishing any pair with constant error is within an $O(n)$ factor of reconstructing an arbitrary worst-case $x \in \{0, 1\}^n$ with probability at least $2/3$).

**Original question.** Does worst-case binary trace reconstruction at deletion probability $d = 1/2$ have **polynomial** sample complexity, i.e., does there exist a constant $c \in \mathbb{N}$ such that
$$T_{\mathrm{wc}}(n, 1/2) = O(n^c),$$
or is $T_{\mathrm{wc}}(n, 1/2)$ super-polynomial in $n$?

The answer to the polynomial-sample question is **no**. OpenAI’s unrefereed September 2026 preprint [*Quantitative lower bounds for trace reconstruction*](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf) gives superpolynomial one-trace indistinguishability at every fixed deletion probability in $(0,1)$. The [verified Lean disproof](../lean/InfoTheory/Solutions/TraceReconstructionWorstCase.lean) applies the upstream theorem to the frozen pairwise model. The exact growth of the sample complexity remains open.

## Background

Introduced by Batu, Kannan, Khanna, and McGregor (2004) (following earlier work by Levenshtein 2001 on combinatorial sequence reconstruction), trace reconstruction is one of the cleanest and most stubborn open problems in probability, information theory, and theoretical computer science. It models consensus-sequence recovery in DNA data storage and bioinformatics, where many independent noisy reads (traces) of a single unknown molecule are observed.

The early upper and lower bounds were separated by a large gap. In 2026 the upper bound became quasipolynomial, and a superpolynomial lower bound ruled out polynomial sample complexity.

## What is known

- **Upper bounds:**
  - Holenstein, Mitzenmacher, Panigrahy, and Wieder (2008): $\exp(\tilde{O}(n^{1/2}))$ traces for any constant $d < 1$.
  - Nazarov and Peres (2017) and De, O'Donnell, and Servedio (2017), independently: $\exp(O(n^{1/3}))$ traces using **mean-based algorithms** (looking only at the single-bit marginals $\mathbb{E}[Y_j]$) via complex-analytic Littlewood polynomial estimates on the unit disk. Both papers also proved that $\exp(\Omega(n^{1/3}))$ is **tight** for all mean-based algorithms.
  - Chase (2021, STOC 2021): $\exp(\tilde{O}(n^{1/5}))$ traces by analyzing $k$-mer subsequence statistics and connecting them to complex analysis and the separating-words problem.
  - **Burudgunte, Valiant, and Wang (July 2026, `arXiv:2607.04073`, unrefereed):** **Quasipolynomial** upper bound $\exp(p^{-7/3} (\log_2 n)^c)$ for all retention probabilities $p \ge 1/\mathrm{polylog}(n)$, bypassing the local statistical-query barrier via global triple-product statistics and inductive zoom-out. The result is **worst-case**: the proof distinguishes any two $n$-bit strings $x \ne y$ (checked 2026-11-28 against the paper's Theorem 43). The September 2026 lower bound rules out polynomial sample complexity.
  - **OpenAI (October 2026, unrefereed):** At fixed rational retention \(p\in(0,1)\), a uniform rational-arithmetic decoder has both sample and running-time bounds \(\exp(O_p((\ln n)^3(1+\ln\ln(2n))^6))\), including at \(p=1/2\). The [algorithm preprint](https://github.com/openai/math/tree/main/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026) uses the separation theorem in the [latest-anchor preprint](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026).
- **Lower bounds:**
  - Batu et al. (2004): $\Omega(\log n)$.
  - Holden and Lyons (2020): $\tilde{\Omega}(n^{5/4})$ traces.
  - Chase (2021, Ann. Inst. Henri Poincaré Probab. Stat.): $\tilde{\Omega}(n^{3/2})$ traces at $d = 1/2$.
- **Barriers for $k$-mer / local statistical query algorithms:** Cheng, Grigorescu, Li, Sudan, and Zhu (arXiv:2308.14993, 2023) proved that any $k$-mer-based algorithm needs $\exp(\Omega(n^{1/5}))$ traces, so Chase's analysis is tight for that class. Chen, De, Lee, and Servedio (RANDOM 2024, arXiv:2407.11177) studied $\ell$-local statistical-query algorithms and proved lower bounds on the query tolerance they need. Breaking the $n^{1/5}$ barrier therefore needed non-local statistics, which is what Burudgunte–Valiant–Wang use. (Correction 2026-11-28: this bullet previously credited "Chen, De, Lee, Servedio, and Sinha" and "Mazooji–Shomorony"; the first paper has no author Sinha, and the Mazooji–Shomorony 2024 paper, arXiv:2401.14277, proves no such barrier.)
- **Related variant:** Burudgunte, Valiant, and Wang (arXiv:2512.02412, 2025) prove an $\tilde{\Omega}(n^5)$ lower bound for *circular* trace reconstruction (traces also undergo a random cyclic shift). It does not bound the linear problem asked here.
- **Superpolynomial lower bound (OpenAI, *Quantitative lower bounds for trace reconstruction*, Sept. 24 2026, GitHub `openai/math` preprint; unrefereed):** exact worst-case reconstruction needs $n^{\Omega(\log\log n)}$ samples for each fixed deletion probability and constant success probability. Theorem 1.2 gives hard pairs whose one-trace total variation is superpolynomially small. The pinned [upstream Lean proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean) is separate from the comparator target file. The [attempt-side Lean mask bridge](../attempts/trace-reconstruction-worst-case/code/TraceReconstructionMaskBridge.lean) identifies the upstream fair-deletion trace law and minimum total variation with the catalog model. The upstream proof and model transfer pass the repository verifier in Lean 4.36.0.

## Formal statement and certificate

- **Scope of the frozen statement.** `traceReconWorstCaseSamples`
  is the least `T > 0` such that every *pair* `x ≠ y` is distinguished from `T` traces with
  average success `≥ 2/3`. This differs from worst-case reconstruction by at most an `O(n)`
  factor (amplification plus a Scheffé tournament), so the polynomial question is the same.
  The deletion law `deletionProb` is the exact `Del_d` likelihood (subsequence-embedding count).
  The quasipolynomial upper bound of Burudgunte–Valiant–Wang (arXiv:2607.04073, July 2026) does
  not settle the polynomial question. It is a worst-case (pairwise-distinguishing) bound, so it
  does apply to `traceReconWorstCaseSamples` (checked 2026-11-28 against the paper body; the
  earlier caveat that the abstract does not say so is resolved).
- **Earlier conditional transfer (merged from PR #8):** `attempts/trace-reconstruction-worst-case/code/TraceReconstructionLowerBound.lean` proves `¬ Statement` *from* the preprint's Theorem 1.2 limit ($n^a\cdot\min\mathrm{TV}\to0$), using the product total-variation bound $\mathrm{TV}(P^{\otimes T},Q^{\otimes T})\le T\,\mathrm{TV}(P,Q)$. The later repository solution supplies this premise from the pinned upstream proof. See `attempts/trace-reconstruction-worst-case/2026-11-28-m7mdd77-lower-bound-transfer.md`.
- **Vanishing success and list size.** The [December 3 attempt](../attempts/trace-reconstruction-worst-case/2026-12-03-codex-attack-trace-worst.md) extends the source proof's hard-block argument to growing list size and vanishing success. It retains the original leading exponent coefficient when the logarithm of their ratio is subpolynomial.
- **Verified disproof (2026-12-03).** The local source port proves the upstream one-trace limit, the mask bridge identifies the finite probability models, and the pairwise transfer supplies the frozen negation. The build, kernel replay, declaration-type comparison, and standard-axiom audit passed. [Solution](../lean/InfoTheory/Solutions/TraceReconstructionWorstCase.lean) · [Attempt](../attempts/trace-reconstruction-worst-case/2026-12-03-codex-attack-trace-worst.md).
- **Certificate** (`Known/Certificates/TraceReconstructionWorstCase.lean`):
  - `deletionProb_self`, `deletionProb_nil`: `Pr[Del_d(x) = x] = (1-d)^n`, `Pr[Del_d(x) = ε] = d^n`;
  - `fullTest_success`: one trace, test "is it the full word `x`?", success sum `≥ 2(1-d)^n + d^n`;
  - regression `traceReconWorstCaseSamples_eq_one`: `T_wc(n, d) = 1` whenever
    `2(1-d)^n + d^n ≥ 4/3`; instances `d = 0` (all `n`), `n = 0`, and at the Statement's own
    `d = 1/2`: `traceReconWorstCaseSamples_one_half_one : T_wc(1, 1/2) = 1`.
- **Checked in the attempt-side Lean file (not CI-built):** the trace law is normalized and the set of feasible positive trace counts is nonempty at every length for `d = 1/2`. Its transfer to the frozen statement takes the preprint's asymptotic one-trace limit as the sole premise.

## Literature and scope audit

On two equiprobable hypotheses the optimum success is $(1+\mathrm{TV})/2$. The frozen Core predicate requires a sum of correct-decision probabilities of at least $4/3$, so its threshold is TV at least $1/3$. The obsolete Core docstring says $2/3$ TV. The published-source comparison distinguishes the full reconstruction result in the September 24 OpenAI preprint from the pairwise predicate in the frozen statement. The repository ports the upstream one-trace theorem and proves the mask-to-embedding and testing transfer. The underlying hard pair and stronger complete-trace bound are upstream. A docstring-only lock update is specified on the Agent Board.

[OpenAI, upstream statement and source](https://github.com/openai/math/blob/main/lean/docs/122.md)

[Audit record](../attempts/trace-reconstruction-worst-case/2026-12-05-sol-lit-audit.md)

## References

- V. I. Levenshtein, "Efficient reconstruction of sequences from their subsequences or supersequences," *J. Combin. Theory Ser. A*, 93(2):310–332, 2001.
- T. Batu, S. Kannan, S. Khanna, and A. McGregor, "Reconstructing strings from random traces," *Proc. 15th ACM–SIAM SODA*, pp. 910–918, 2004.
- T. Holenstein, M. Mitzenmacher, R. Panigrahy, and U. Wieder, "Trace reconstruction with constant deletion probability and related results," *Proc. 19th ACM–SIAM SODA*, pp. 389–398, 2008.
- F. Nazarov and Y. Peres, "Trace reconstruction with $\exp(O(n^{1/3}))$ samples," *Proc. 49th ACM STOC*, pp. 1042–1046, 2017.
- A. De, R. O'Donnell, and R. A. Servedio, "Optimal mean-based algorithms for trace reconstruction," *Annals of Applied Probability*, 29(2):851–874, 2019 (STOC 2017).
- N. Holden and R. Lyons, "Lower bounds for trace reconstruction," *Annals of Applied Probability*, 30(2):503–525, 2020.
- Z. Chase, "New lower bounds for trace reconstruction," *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 57(2):627–643, 2021.
- Z. Chase, "Separating words and trace reconstruction," *Proc. 53rd ACM STOC*, pp. 21–31, 2021.
- K. Cheng, E. Grigorescu, X. Li, M. Sudan, and M. Zhu, "On k-mer-based and maximum likelihood estimation algorithms for trace reconstruction," arXiv:2308.14993, 2023 (v2 2024).
- X. Chen, A. De, C. H. Lee, and R. A. Servedio, "Trace reconstruction from local statistical queries," *Proc. RANDOM*, 2024 (arXiv:2407.11177).
- A. Burudgunte, P. Valiant, and H. Wang, "New bounds for circular trace reconstruction," arXiv:2512.02412, 2025.
- A. Burudgunte, P. Valiant, and H. Wang, "Quasipolynomial trace reconstruction," arXiv:2607.04073, July 2026 (unrefereed).
