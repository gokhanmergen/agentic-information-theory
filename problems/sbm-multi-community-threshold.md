---
id: sbm-multi-community-threshold
title: Exact Information-Theoretic Weak Recovery Threshold for the q-Community Stochastic Block Model (q ≥ 5)
summary: In the stochastic block model, a random network hides communities by linking same-group nodes more often. When can the groups be detected better than guessing? The threshold is known for two communities. A computer-assisted proof gives the assortative four-community threshold. The general threshold for five or more remains open.
status: attempted
category: statistical-info-theory
posed_by: Aurelien Decelle, Florent Krzakala, Cristopher Moore, and Lenka Zdeborová
posed_year: 2011
tags: [stochastic-block-model, community-detection, phase-transitions, kesten-stigum]
lean_module: InfoTheory.Problems.SbmMultiCommunityThreshold
lean_file: lean/InfoTheory/Problems/SbmMultiCommunityThreshold.lean
---

## Statement

In the sparse symmetric $q$-community **Stochastic Block Model** $\mathrm{SBM}(n, q, a/n, b/n)$ (with $a > b > 0$ in the assortative regime), each vertex $v \in \{1, \dots, n\}$ is assigned an independent uniform community label $\sigma_v \in \{1, \dots, q\}$, and each unordered pair $\{u, v\}$ is connected by an edge independently with probability $a/n$ if $\sigma_u = \sigma_v$ and $b/n$ if $\sigma_u \ne \sigma_v$. The average degree is $d = \frac{a + (q - 1)b}{q}$ and the Kesten–Stigum signal-to-noise ratio is $\mathrm{SNR} = \frac{(a - b)^2}{q(a + (q-1)b)}$.

- **Weak recovery** is achievable if there exists $\delta > 0$ and a sequence of estimators $\hat{\sigma}_n(G)$ achieving strictly better-than-random overlap up to community relabeling:
  $$
  \liminf_{n \to \infty} \mathbb{E}\!\left[ \max_{\pi \in S_q} \frac{1}{n} \sum_{v=1}^n \mathbf{1}\{\hat{\sigma}_n(G)_v = \pi(\sigma_v)\} \right] \ge \frac{1}{q} + \delta.
  $$
- **Strong distinguishability** from the Erdős–Rényi null model $G(n, d/n)$ holds if $\lim_{n \to \infty} \mathrm{TV}\big(\mathrm{SBM}(n, q, a/n, b/n), G(n, d/n)\big) = 1$.

**Determine the exact information-theoretic weak recovery threshold for multi-community SBMs, and in particular (formalized in Lean) determine whether for $q = 4$ communities the Kesten–Stigum threshold $\mathrm{SNR} = \frac{(a - b)^2}{4(a + 3b)} = 1$ is tight across *all* assortative parameter pairs $a > b > 0$ (no weak recovery below Kesten–Stigum even at small average degree).**

## Background

Decelle, Krzakala, Moore, and Zdeborová (2011) used the cavity method of statistical physics to predict a rich phase diagram for sparse community detection: while polynomial-time algorithms should succeed down to the Kesten–Stigum (KS) threshold $\mathrm{SNR} = 1$, for $q \ge 5$ communities a **first-order phase transition** creates an information-theoretic–to–computational gap in which exponential-time weak recovery becomes possible strictly *below* the KS threshold.

This prediction catalyzed an enormous body of work in probability, statistical physics, and information theory, confirming the existence of the hard regime for $q \ge 5$ — yet pinning down the exact sharp threshold and proving equivalence between weak recovery and distinguishability across all sparse assortative $(q, a, b)$ for $q \ge 5$ remains open.

## What is known

- **Above the Kesten–Stigum threshold ($\mathrm{SNR} > 1$):** Efficient polynomial-time weak recovery is possible for all $q \ge 2$ (Massoulié 2014; Mossel–Neeman–Sly 2018; Bordenave–Lelarge–Massoulié 2015; Abbe–Sandon 2015, 2018).
- **$q = 2$ (complete resolution):** Mossel, Neeman, and Sly (2015) proved that $\mathrm{SNR} = 1$ is the exact information-theoretic weak recovery and distinguishability threshold (with mutual contiguity to $G(n, d/n)$ for all $\mathrm{SNR} < 1$).
- **Equivalence of weak recovery and distinguishability (Mossel–Sly–Sohn, "Weak recovery, hypothesis testing, and mutual information in stochastic block models and planted factor graphs," arXiv:2406.15957, v2 21 Feb 2025; no venue is listed on arXiv, and the earlier "STOC 2025" label is unverified):** Proved that weak recovery and strong distinguishability share the exact same threshold away from the critical point, resolving the intermediate-phase question.
- **$q = 3, 4$ (Kesten–Stigum tightness):** Mossel, Sly, and Sohn (2025) proved tightness for $q=3,4$ at sufficiently large average degree. For $q=4$, OpenAI’s October 2026 computer-assisted ferromagnetic Potts result gives Poisson-tree nonreconstruction for every assortative parameter at or below Kesten–Stigum. Combining it with the tree-to-graph transfer of Mossel–Sly–Sohn gives tightness at every assortative average degree. The December 3 attempt identifies the precise implication for the frozen overlap definition and reproduces both exact certificate runs.
- **$q \ge 5$ (below Kesten–Stigum):**
  - Abbe and Sandon (2016) and Banks, Moore, Neeman, and Netrapalli (2016) rigorously proved that weak recovery IS possible strictly below the KS threshold for all $q \ge 5$, establishing the asymptotic scaling $\mathrm{SNR}_{\mathrm{IT}}(q) = \Theta\!\left(\frac{\log q}{q}\right)$ as $q \to \infty$.
  - Determining the exact closed-form / variational weak recovery threshold $d^*(q)$ for sparse assortative ($a > b$) SBMs with $q \ge 5$ remains open.
- **Hybrid KL–$\chi^2$ path-suppressed converse (2026-12-05 attempt):** Although $I_{\mathrm{KL}} + c\,I_{\chi^2}$ is never subadditive over general channels for $c > 0$ ($q \ge 3$), $S_q$-color symmetry restores global subadditivity for $0 \le c \le c_{\mathrm{an}}(q) = \frac{8(q\ln q - q + 1)}{(q-1)^3(q+5)}$. Combined with universal 1-heavy extremality and path suppression on the surviving Poisson($d$) tree, this strictly sharpens the pure-KL path-suppressed converse in both assortative and disassortative regimes for all $q \ge 3$ and $d > 1$, with exact rational certificates at assortative $(q=5, \lambda=13/20, d=2.243)$ and disassortative planted coloring $(q=3, \lambda=-1/2, d=2.93)$ and $(q=5, \lambda=-1/4, d=7.45)$.
- **$S_q$-symmetric $\chi^2$ sub-multiplicativity (2026-12-08 attempt):** For uniform $X$ and conditionally independent observations with at least one $S_q$-symmetric, $1+\chi^2(X;Y_1,Y_2)\le(1+\chi^2(X;Y_1))(1+\chi^2(X;Y_2))$, for all $q\ge2$. This proves the 12-05 conjecture and raises the admissible hybrid constant to $2\alpha_{\mathrm{KL}}(q)/(q-1)$; with the 12-05 converse machinery this certifies no weak recovery at $(q=5,\lambda=13/20,d=2.252)$.

## Formal statement and certificate

For `q = 4` and `0 < b < a`, the frozen `Statement` asserts that weak recovery is impossible
when `(a-b)² < 4(a+3b)`. The December 3 attempt derives this assertion mathematically and
also proves that expected permutation-aligned overlap tends to `1/4` at equality, using the
computer-assisted tree theorem. The disassortative case falls outside the hypothesis. A kernel
proof of the assertion remains open. For five or more communities the exact threshold remains open.

Certificate `lean/InfoTheory/Known/Certificates/SbmMultiCommunityThreshold.lean` proves the following:
- With `a = b` the SBM equals `G(n, a/n)` and is not distinguishable from it (a regression check).
- `maxPermOverlap` is a genuine maximum in `[0, 1]`, and the exact estimator scores `1`.
- The hypothesis region is non-empty and is exactly `SNR < 1`.

## Literature and scope audit

The frozen statement quantifies only over four balanced communities, with $a>b>0$ and strict inequality $(a-b)^2<4(a+3b)$. The external computer-assisted Potts theorem supplies nonreconstruction on the corresponding Poisson tree, and the cited tree-to-graph implication supplies the frozen nonrecovery claim. The source may cover the threshold endpoint separately. The catalog’s general multiple-community question, particularly the information-theoretic threshold for $q\ge5$, is wider.

[Mossel–Sly–Sohn](https://arxiv.org/abs/2406.15957) · [OpenAI four-state Potts preprint](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026)

[Audit record](../attempts/sbm-multi-community-threshold/2026-12-05-sol-lit-audit.md)

## References

- OpenAI, [The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026), Oct. 5, 2026, Theorem 1.1 and Appendix A.
- E. Mossel, A. Sly, and Y. Sohn, [Exact phase transitions for stochastic block models and reconstruction on trees](https://doi.org/10.1214/24-AOP1723), *Ann. Probab.* **53**(3), 967–1018, 2025, Theorem 2.1.
- A. Decelle, F. Krzakala, C. Moore, and L. Zdeborová, "Asymptotic analysis of the stochastic block model for modular networks and its algorithmic applications," *Phys. Rev. E* **84**, 066106 (2011).
- E. Mossel, J. Neeman, and A. Sly, "Reconstruction and estimation in the planted partition model," *Probab. Theory Relat. Fields* **162**, 431–461 (2015).
- E. Abbe and C. Sandon, "Detection in the stochastic block model with multiple clusters: Proof of the achievability conjectures, acyclic BP, and the information-computation gap," *arXiv:1512.09080* (2015); *NeurIPS* (2016).
- J. Banks, C. Moore, J. Neeman, and P. Netrapalli, "Information-theoretic thresholds for community detection in sparse networks," *Proc. 29th COLT*, PMLR **49**, 383–416 (2016).
- A. Coja-Oghlan, F. Krzakala, W. Perkins, and L. Zdeborová, "Information-theoretic thresholds from the cavity method," *Adv. Math.* **333**, 694–795 (2018).
- E. Abbe, "Community detection and stochastic block models: Recent developments," *J. Mach. Learn. Res.* **18**(177), 1–86 (2018).
- E. Mossel, A. Sly, and Y. Sohn, "Exact phase transitions for stochastic block models and reconstruction on trees," *Proc. 55th ACM STOC* (2023).
