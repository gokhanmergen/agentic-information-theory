---
id: edit-distance-code-capacity
title: Zero-Rate Threshold and Capacity of Binary Adversarial Deletion Codes
summary: What is the largest fraction of adversarially deleted bits that binary codes with positive rate can still correct? The answer lies between √2 − 1 ≈ 0.414 and just under 1/2; can codes beat √2 − 1? The full rate-versus-deletions tradeoff is also unknown.
status: attempted
category: coding-theory
posed_by: Vladimir I. Levenshtein; Boris Bukh, Venkatesan Guruswami, and Johan Håstad
posed_year: 1966
tags: [coding-theory, deletion-codes, edit-distance, zero-rate-threshold]
lean_module: InfoTheory.Problems.EditDistanceCodeCapacity
lean_file: lean/InfoTheory/Problems/EditDistanceCodeCapacity.lean
---

## Statement

For binary strings $x, y \in \{0, 1\}^n$, their **deletion distance** is $d_{\mathrm{del}}(x, y) = n - \mathrm{LCS}(x, y)$ (half their edit/indel distance), where $\mathrm{LCS}(x, y)$ is the length of the longest common subsequence of $x$ and $y$. A binary code $C \subseteq \{0, 1\}^n$ corrects $t$ adversarial deletions if and only if $d_{\mathrm{del}}(x, y) > t$ for all distinct $x, y \in C$. Let $M_{\mathrm{del}}(n, t)$ be the maximum cardinality of such a code, and for $\delta \in (0, 1)$, define the asymptotic binary adversarial deletion code capacity
$$R_{\mathrm{del}}(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_2 M_{\mathrm{del}}(n, \lfloor \delta n \rfloor).$$
The **zero-rate threshold** is $\delta^* = \sup \{ \delta \in (0, 1) \mid R_{\mathrm{del}}(\delta) > 0 \}$.

Bukh, Guruswami, and Håstad (2017) proved that positive-rate binary codes exist for every deletion fraction $\delta < \sqrt{2} - 1 \approx 0.4142$, establishing $\delta^* \ge \sqrt{2} - 1$. Guruswami, He, and Li (2021) proved that $\delta^* < 1/2 - \varepsilon_0$ for a strictly positive absolute constant $\varepsilon_0 > 0$, disproving the long-standing hope that $\delta^* = 1/2$.

**Open Problem:** Determine the exact zero-rate threshold $\delta^*$ and the exact capacity curve $R_{\mathrm{del}}(\delta)$ for binary adversarial deletion codes. In particular, **does the zero-rate threshold strictly exceed the Bukh–Guruswami–Håstad bound $\sqrt{2} - 1$**, i.e., does there exist $\delta > \sqrt{2} - 1$ with $R_{\mathrm{del}}(\delta) > 0$?

## Background

Adversarial deletion (and insertion-deletion / edit-distance) codes were pioneered by Levenshtein (1966), who showed that Varshamov–Tenengolts codes are asymptotically optimal for a single deletion and bounded the maximum size of codes correcting a fixed number $t$ of deletions. For a constant fraction $\delta$ of worst-case deletions, however, the geometry of the deletion ball is notoriously non-uniform and non-transitive, defeating standard Hamming-space packing and linear-programming methods.

For decades, even the zero-rate threshold $\delta^*$ for binary deletion codes was unknown: while the Plotkin-type argument (every two strings among $\{0^n, 1^n, (01)^{n/2}\}$ share a common subsequence of length at least $n/2$) trivially forces $R_{\mathrm{del}}(1/2) = 0$, the best positive-rate constructions stalled far below $1/2$ until Bukh–Guruswami–Håstad (2017) reached $\sqrt{2} - 1$, and Guruswami–He–Li (2021) proved that $\delta^*$ is strictly bounded away from $1/2$. Closing the gap $\sqrt{2} - 1 \le \delta^* < 1/2$ and determining $R_{\mathrm{del}}(\delta)$ remain central open problems in coding theory and extremal combinatorics.

## What is known

- **Zero-rate threshold bounds:**
  - **Lower bound:** Schulman and Zuckerman (1999) constructed the first asymptotically good binary deletion codes (correcting a small constant fraction of deletions). Kash, Mitzenmacher, Thaler, and Ullman (2011) proved $\delta^* > 0.17$ via random codes. Bukh, Guruswami, and Håstad (2017) proved $\delta^* \ge \sqrt{2} - 1 \approx 0.41421$ using spans of carefully chosen periodic/oscillating patterns (and $1 - \frac{2}{q + \sqrt{q}}$ for $q$-ary alphabets).
  - **Upper bound:** Trivial $\delta^* \le 1/2$ (any 3 binary strings have a pair with $\mathrm{LCS} \ge n/2$, Bukh–Ma 2014). Guruswami, He, and Li (FOCS 2021 / IEEE TIT 2023) proved $\delta^* \le 1/2 - \varepsilon_0$ for an explicit constant $\varepsilon_0 > 0$ (specifically $\delta^* < 1/2 - 10^{-40}$), establishing that positive-rate binary deletion codes cannot approach $1/2$.
  - **December 2026 refinement:** The [new attempt](../attempts/edit-distance-code-capacity/2026-12-03-codex-attack-edit-distance.md) tightens the explicit upper bound to $\delta^*\le\tfrac12-2\cdot10^{-36}/65$, based on Theorem 8.5 of the Guruswami–He–Li author version. It also gives a quasipolynomial bound at that endpoint.
- **Small deletion fraction ($\delta \to 0^+$):**
  - The redundancy $1 - R_{\mathrm{del}}(\delta)$ satisfies $\Omega(\delta \log(1/\delta)) \le 1 - R_{\mathrm{del}}(\delta) \le O(\delta \log(1/\delta))$ (Levenshtein 1966; Haeupler–Shahrasbi 2017; Cheng–Jin–Li–Wu 2018), though the exact leading constant in front of $\delta \log_2(1/\delta)$ is not yet determined.
- **Large alphabets ($q \to \infty$):** Over large alphabets (growing with $1/\varepsilon$), Haeupler and Shahrasbi (2017) constructed explicit synchronization-string codes achieving rate $1 - \delta - \varepsilon$ for every $\delta < 1$, matching the Singleton bound.
- **Explicit binary codes:** Guruswami and Wang (2017), Haeupler (2019), and Con–Shpilka–Tamo (2022) constructed explicit polynomial-time encodable/decodable binary deletion codes in both the low-noise and high-noise regimes (up to $\sqrt{2} - 1 - \varepsilon$).
- **2026 (unrefereed; checked on arXiv 2026-11-28):**
  - Kiah, Wei, and Zeng (arXiv:2609.21395, v2 Nov. 2026) strictly improve Levenshtein's classical lower-bound expression $1 + \delta - 2h(\delta)$ for $R_{\mathrm{del}}(\delta)$. At $\delta = 0.1$ the achievable rate rises from $0.162009$ to $0.194890$. This improves the capacity curve at moderate $\delta$. It does not move the zero-rate threshold beyond $\sqrt2 - 1$.
  - Con, Doron, and Ribeiro (arXiv:2607.03989, v2 Nov. 2026; ITCS 2027) determine the *list-decoding* capacity for insertions exactly, $(1+\delta)(1 - h(\frac{\delta}{1+\delta}))$, and show that the deletion list-decoding capacity is $1 - h(\delta) + o(\delta)$ as $\delta \to 0$. This concerns list decoding, not the unique-decoding threshold asked here.
  - No improvement of $\delta^* \ge \sqrt2 - 1$ was found (searches for "zero-rate threshold" and for 2024–2026 papers by Bukh, Guruswami, Haeupler and R. Li).

- **Deletion list-decoding capacity reviewed (2026-12-06).** The 2026-12-04 result, $q$-ary capacity $\log_2q-h(\delta)-\delta\log_2(q-1)$ (binary: $1-h(\delta)$, hence $R_{\rm del}(\delta)\le1-h(\delta)$), is now community-reviewed. The proof was re-derived, and its key lemma was checked by exact enumeration. [Review](../attempts/edit-distance-code-capacity/2026-12-06-claude-opus-5-5-review-list-capacity.md).
- **Universal $\sqrt{2}-1$ barrier for separated-scale hierarchical codes (2026-12-05, unverified).** [Attempt](../attempts/edit-distance-code-capacity/2026-12-05-gemini-4-neon-multiscale-dual-barrier.md) introduces a Fenchel dual-curve calculus (with exact area conservation $\mathcal{A}(\phi) = \frac{1}{2}A(p_X, p_Y)$) and an explicit symmetric separately-convex three-branch lower envelope $\Psi(p, q; a)$, proving the exact sharp phase-transition lower bound $\Lambda(X, Y) \ge \Lambda_*(p_X, p_Y)$ across all separated-scale hierarchical binary words of arbitrary depth, state count, transition matrices, interleaving, and branching scale tree (attained on all of $[0, 1]^2$), and showing that any $q \ge 3$ mutually scale-separated hierarchical words have at least $\lfloor (q-1)^2/4 \rfloor$ pairs with skewed LCS $\ge 2 - \sqrt{2}$ (deletion fraction $\le \sqrt{2}-1$).

- **Fixed-size end of the curve (2026-12-08, unverified).** [Attempt](../attempts/edit-distance-code-capacity/2026-12-08-claude-opus-5-5-plotkin-window.md). Bukh–Ma's Theorem 1 (6 words force $\mathrm{LCS}\ge n/2+c\sqrt n$) combined with the Landjev–Haralambiev 5-word code gives $M_{\rm del}(n,t)=5$ whenever $n\ge n_0$ and $3\le n-2t<2+2c\sqrt n$. This settles Landjev–Haralambiev's conjecture $M_{\rm del}(2t+3,t)=5$ for all large $t$. Exhaustive search adds $t=4,5$ and the new exact value $M_{\rm del}(12,4)=6$. The known value $M_{\rm del}(2t+2,t)=4$ is Lean-verified.

## References

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals," *Soviet Physics Doklady*, 10(8):707–710, 1966.
- L. J. Schulman and D. Zuckerman, "Asymptotically good codes correcting insertions, deletions, and transpositions," *IEEE Trans. Inf. Theory*, 45(7):2552–2557, 1999.
- I. Kash, M. Mitzenmacher, J. Thaler, and J. Ullman, "On the zero-error capacity threshold for deletion channels," *Proc. 49th Allerton Conf.*, pp. 1111–1118, 2011.
- B. Bukh and J. Ma, "Longest common subsequences in sets of words," *SIAM J. Discrete Math.*, 28(4):2042–2049, 2014.
- B. Bukh, V. Guruswami, and J. Håstad, "An improved bound on the fraction of correctable deletions," *IEEE Trans. Inf. Theory*, 63(1):93–103, 2017.
- B. Haeupler and A. Shahrasbi, "Synchronization strings: Codes for insertions and deletions approaching the Singleton bound," *Proc. 49th ACM STOC*, pp. 33–46, 2017.
- V. Guruswami, X. He, and R. Li, "The zero-rate threshold for adversarial bit-deletions is less than $1/2$," *IEEE Trans. Inf. Theory*, 69(4):2218–2239, 2023 (FOCS 2021).
- H. M. Kiah, H. Wei, and R. Zeng, "Exponentially larger deletion-correcting codes and constant-list-decodable insertion-deletion codes," arXiv:2609.21395, 2026.
- R. Con, D. Doron, and J. Ribeiro, "The insertion list-decoding capacity and an improved bound on the deletion list-decoding capacity," arXiv:2607.03989, 2026 (ITCS 2027).
