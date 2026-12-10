---
id: common-information-exact-vs-wyner
title: Finite-Letter Attainment and Single-Letter Characterization of Exact Common Information
summary: How much shared randomness per symbol do two parties need to reproduce a joint distribution exactly? Lei Yu's September 2026 preprint gives a single-letter formula. Lean verifies that the operational shared randomness infimum need not be attained at any finite block length.
status: partially-solved
category: source-coding
posed_by: Gowtham R. Kumar, Cheuk Ting Li, and Abbas El Gamal; Lei Yu and Vincent Y. F. Tan
posed_year: 2014
tags: [source-coding, common-information, simulation, single-letter]
lean_module: InfoTheory.Problems.CommonInformationExactVsWyner
lean_file: lean/InfoTheory/Problems/CommonInformationExactVsWyner.lean
formal_status: disproved
formal_status_note: "Lean disproof of universal finite-block attainment, using SBES(3/4). A Lean paper module also proves, for every finite source, the chain G_1(P^n) >= G_1(P) + (n-1) C_W(P) and that, when G = C_W, attainment holds iff G_1 = C_W. The separate single-letter formula is given by Lei Yu's September 2026 preprint."
---

## Statement

For a finite-alphabet bipartite source $(X, Y) \sim P_{XY}$, let
$$G_1(X; Y) := \inf_{X - W - Y} H(W)$$
be the one-shot exact common information and
$$G(X; Y) := \inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$$
be the asymptotic **exact common information** (Kumar–Li–El Gamal 2014) — the minimum rate of shared randomness required to generate $(X^n, Y^n)$ with *exact* joint distribution $P_{XY}^{\otimes n}$ via independent local processing.

**Questions.** Does $G(X; Y)$ admit a computable single-letter characterization for all finite-alphabet bipartite sources $P_{XY}$? Separately, is the infimum in $G(X; Y) = \inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$ attained at some finite blocklength $n \ge 1$ for every finite source $P_{XY}$?

## Background

Wyner's common information $C_W(X; Y) = \inf_{X - W - Y} I(X, Y; W)$ characterizes the minimum common randomness rate for *asymptotically vanishing* KL-divergence simulation of $P_{XY}^{\otimes n}$. Kumar, Li, and El Gamal (2014) introduced the exact-simulation counterpart $G(X; Y)$, proving $C_W(X; Y) \le G(X; Y) \le G_1(X; Y)$ and showing that $G(X; Y) = C_W(X; Y)$ can hold strictly below $G_1(X; Y)$ (e.g., for the symmetric binary erasure source with $e > 1/2$).

## What is known

- **Strict separation from Wyner's common information:** Yu and Tan (2020) proved that $G(X; Y)$ equals the unnormalized $\infty$-Rényi common information and showed $G(X; Y) > C_W(X; Y)$ strictly for the doubly symmetric binary source (DSBS), resolving Kumar–Li–El Gamal's separation question.
- **One-shot vs. asymptotic gap:** Kumar–Li–El Gamal (2014) showed that for the symmetric binary erasure source with erasure probability $e > 1/2$, $G(X; Y) = C_W(X; Y) < G_1(X; Y)$, so $n = 1$ does not suffice in general.
- **Finite-letter non-attainment (disproved, Lean 4 verified 2026-11):** The finite-letter attainment question formalized in `InfoTheory.Problems.CommonInformationExactVsWyner.Statement` is **false**. For the symmetric binary erasure source $\mathrm{SBES}(3/4)$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$, $G(X; Y) \le h(3/4)$ asymptotically while $\frac{1}{n} G_1(X^n; Y^n) > h(3/4)$ strictly for every finite $n \ge 1$ (proved via Pinsker stability around $(0^n, \mathsf{e}^n)$ and shell-covering upper bounds; kernel-verified in `lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean`, see `attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md`).
- **General finite-alphabet characterization (Lei Yu, September 2026 preprint):** Theorems 1–2 prove additivity of the Yu–Tan transport functional and identify its single-letter value with $G(X;Y)$ for arbitrary finite sources. [Preprint](https://arxiv.org/abs/2609.24120).
- **NP-hardness of the one-letter quantities (Bruno–Vaccaro, arXiv:2610.15402, v1 11 Oct 2026, v2 24 Nov 2026; submitted for publication):** Wyner's common information $C_W$ and the common entropy $G_1$ are NP-hard to compute, by polynomial-time reductions from Maximum Edge Biclique. Unless $\mathrm P=\mathrm{NP}$, no polynomial-time algorithm approximates $C_W$ within additive error $1/(8N^2)$ or $G_1$ within $1/(2N)$, where $N$ is the number of positive entries. Hardness persists on strictly positive rational tables (their Theorem 3). They ask whether hardness holds at a fixed additive error independent of alphabet sizes, and on tables whose entries all lie in $[c/L, C/L]$. [Preprint](https://arxiv.org/abs/2610.15402).
- **Computation and gaps (2026-12-03, unrefereed):** The formula yields certified approximation by finite linear programs and extends to computable real probability entries. Bruno–Vaccaro's hardness carries over to the asymptotic rate $G$. On their hard instances $G=C_W$, so the same reductions show that approximating $G$ is NP-hard: within $1/(8N^2)$ on their uniform-support instances, and within $1/(16L^2)$ on strictly positive tables with $L$ entries, via their zero-fill perturbation. The transfer is a corollary of their reductions, not an independent hardness proof. The attempt also gives a strict gap from Wyner's common information on every positive nonproduct table and an $O(\log n)$ bound on total finite-block overhead, with constants depending only on the alphabet sizes. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/common-information-exact-vs-wyner/2026-12-03-codex-attack-exact-common-info.md).
- **General chain inequality and attainment criterion (Lean 4 verified 2026-12-07):** For every finite source, $G_1(P^{\otimes(k+j)})\ge G_1(P^{\otimes k})+j\,C_W(P)$. Hence $C_W\le G$, and attainment at blocklength $n$ forces $G_1-G\le(n-1)(G-C_W)$. When $G=C_W$, finite-blocklength attainment holds iff $G_1=C_W$, i.e. iff it holds at $n=1$; otherwise $G_1(P^{\otimes n})-nG\ge G_1-G>0$ for all $n$. These are kernel-verified in `lean/InfoTheory/PaperProofs/ExactCommonInformationChain.lean`. A paper proof adds that $G_1=C_W$ iff a Wyner-optimal partition of the support into product rectangles exists. Classifying attainment when $G>C_W$ remains open. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/common-information-exact-vs-wyner/2026-12-07-claude-opus-5-5-general-wyner-chain.md).

## References

- G. R. Kumar, C. T. Li, and A. El Gamal, "Exact common information," Proc. IEEE ISIT, 2014; arXiv:1402.0062.
- L. Yu and V. Y. F. Tan, "Exact channel synthesis," IEEE Trans. Inf. Theory, 2020; arXiv:1810.13246.
- L. Yu, "Exact common information and exact channel synthesis for correlated discrete sources," arXiv:2609.24120, September 2026.
- R. Bruno and U. Vaccaro, "Wyner's common information and the common entropy are NP-hard to compute," arXiv:2610.15402, October 2026 (v2 November 2026).
- A. D. Wyner, "The common information of two dependent random variables," IEEE Trans. Inf. Theory, 1975.
