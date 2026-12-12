---
id: coded-caching-exact-tradeoff
title: Exact Rate–Memory Tradeoff of Centralized Coded Caching with Coded Placement
summary: A server broadcasts files to users whose caches were filled before they chose what to request. What is the minimum broadcast load for a given cache size? It is known for uncoded caching and small cases; whether coded caching beats the classic Maddah-Ali–Niesen scheme is open.
status: attempted
category: network-coding
posed_by: Mohammad Ali Maddah-Ali and Urs Niesen
posed_year: 2014
tags: [network-coding, coded-caching, rate-memory-tradeoff, broadcast]
lean_module: InfoTheory.Problems.CodedCachingExactTradeoff
lean_file: lean/InfoTheory/Problems/CodedCachingExactTradeoff.lean
---

## Statement

Consider the centralized $(N, K)$ **coded caching** network: a server holds $N$ independent files of $F$ bits each and connects via a shared noiseless broadcast link to $K$ users, each equipped with a local cache of capacity $M F$ bits ($0 \le M \le N$). In the **placement phase** (before user demands are revealed), the server populates each user's cache using an arbitrary (possibly **coded**) function of the $N$ files. In the **delivery phase**, each user $k \in \{1, \dots, K\}$ requests a single file $d_k \in \{1, \dots, N\}$, and the server broadcasts a message of at most $R F$ bits so that every user recovers its requested file with zero error from the broadcast and its local cache.

Let $R^*(N, K, M)$ denote the infimum achievable worst-case broadcast rate $R$ (over all file sizes $F \ge 1$ and arbitrary coded placement and delivery schemes). For integer $t \in \{0, 1, \dots, K\}$ and cache memory $M = t N / K$, the Maddah-Ali–Niesen (2014) uncoded-placement scheme achieves rate $R_{\mathrm{MAN}}(t N / K) = \frac{K - t}{t + 1}$ whenever $N \ge K$.

**Open Problem:** Determine the exact optimal rate–memory tradeoff $R^*(N, K, M)$ under arbitrary (coded) cache placement for all $(N, K, M)$. In particular, **when $N \ge K \ge 2$ and $M = t N / K$ for an integer $t \in \{1, \dots, K\}$, is uncoded Maddah-Ali–Niesen placement optimal**, i.e., does
$$R^*\!\left(N, K, \frac{t N}{K}\right) = \frac{K - t}{t + 1}$$
hold for all $N \ge K \ge 2$ and all $1 \le t \le K$?

## Background

Maddah-Ali and Niesen (2014) showed that carefully designing cache placement to enable coded multicast transmissions during delivery yields a global caching gain of $(1 + K M / N)^{-1}$—a multiplicative reduction in broadcast traffic scaling with the *aggregate* cache memory across all users, rather than only each user's local memory.

Yu, Maddah-Ali, and Avestimehr (2018) completely settled the exact optimal rate–memory tradeoff $R^*_{\mathrm{uncoded}}(N, K, M)$ when placement is restricted to **uncoded** prefetching (storing raw subfiles without cross-file coding), and proved that $R^*_{\mathrm{uncoded}}(N, K, M) \le 2 R^*(N, K, M)$ universally. However, coded cache placement is known to strictly outperform uncoded prefetching in the small-memory regime ($M < N/K$, e.g., Chen–Fan–Letaief 2016; Tian–Chen 2018; Gómez-Vilardebó 2018). For general $(N, K)$ and arbitrary coded placement—including whether coded placement can ever improve on the Maddah-Ali–Niesen corner points $M = t N / K$ ($t \ge 1$) when $N \ge K \ge 4$—the exact optimal rate–memory tradeoff remains open.

## What is known

- **Exact tradeoff for uncoded prefetching (Yu–Maddah-Ali–Avestimehr 2018):** Completely characterized $R^*_{\mathrm{uncoded}}(N, K, M)$ for all $(N, K, M)$, improving on the original Maddah-Ali–Niesen rate when $N < K$ or for redundant demands, and matching $\frac{K - t}{t + 1}$ at $M = t N / K$ whenever $N \ge K$.
- **Factor-2 optimality (Yu–Maddah-Ali–Avestimehr 2018):** Proved $R^*_{\mathrm{uncoded}}(N, K, M) \le 2 R^*(N, K, M)$ for all $(N, K, M)$ (improving earlier factor-12 and factor-4 bounds of Maddah-Ali–Niesen 2014 and Ghasemi–Ramamoorthy 2017).
- **Coded placement beats uncoded placement for small $M$:**
  - Chen, Fan, and Letaief (2016): achieved $(M, R) = (1/K, N(K - 1)/K)$ when $N \le K$, strictly beating uncoded prefetching.
  - Tian and Chen (2018) and Gómez-Vilardebó (2018) constructed further coded-placement schemes strictly improving on uncoded prefetching for small $M$.
- **Solved small cases with coded placement:**
  - $N = 2$: Tian (2018) gives a *partial* characterization for two files, and a complete one for $K = 2$ users (abstract of arXiv:1611.00024). Under the Statement's restriction $N \ge K$, only $(2, 2)$ is relevant, and that case is certified in Lean (see below).
  - $(N, K) = (3, 3)$: Tian (2018, Prop. 6.2 and the text after it) computes outer bounds that are tight for $M \in [0, 1/3] \cup [1, 3]$. So $R^*(3, 3, 1) = 1 = (3-1)/(1+1)$ and $R^*(3, 3, 2) = 1/3$ are exact, and both MAN corner points of the Statement hold for $(3,3)$. The tradeoff is **not** completely determined. Tian shows that the outer-bound corner point $(2/3, 4/3)$ cannot be achieved by any (vector) linear code. Ma–Tuninetti (arXiv:2310.07686; note the arXiv listing marks its v2 as withdrawn, so treat this as unconfirmed) later settled $M \le 1/(N-1)$ for $K = N \ge 3$, i.e. $M \le 1/2$ here. So for $(3,3)$ the open range is $M \in (1/2, 1)$, which contains no MAN corner point. *(Corrected 2026-11-28; the earlier text said Tian determined $R^*(3,3,M)$ completely.)*
  - Large memory $M = N(K - 1)/K$ ($t = K - 1$): $R^* = 1/K$ is exact by the cut-set bound.
  - **Linear coding (2025).** Brembilla, Ma, Belotti, Malucelli and Tuninetti (arXiv:2511.19639, Nov 2025) give a computer-aided LP framework with non-Shannon inequalities valid for representable polymatroids. It proves optimality of some tradeoff points *under linear placement and delivery*. Such results do not bound general (nonlinear) codes, so they do not settle any instance of the Statement.
- **$(5,5,1)$: non-Shannon cuts do not help (2026-12-06, numerical).** Zhang–Yeung cutting planes leave the symmetry-reduced Shannon LP bound at 1.980411. They are valid for nonlinear codes, and were tested exhaustively on singleton and pair groups and on 400,000 random groupings. Random fourth demands raise it only to 1.981252, against the MAN rate of 2. [Attempt](../attempts/coded-caching-exact-tradeoff/2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md).
- **Analytic $t = 1$ converse for all $K \ge 7$ and 41 newly certified $t = 1$ MAN corners for $K = 6..9$ (2026-12-05, unrefereed attempt).** A closed-form geometric concavity-telescope converse $G_2$ combined with the diagonal chain-rule bound proves $R + \frac{K(K - 2) + K \cdot 2^{-(K - 3)}}{2 N} M \ge K - \frac{3}{2} + 2^{-(K - 2)}$ for every $K \ge 7$ and $\lceil (K - 1)^2 / 2 \rceil \le N \le \binom{K}{2}$ (plus $(5, 4)$ and $(13, 6)$), settling $R^*(N, K, N/K) = \frac{K - 1}{2}$ for $\lfloor (K - 1)/2 \rfloor$ new corners for every $K \ge 7$ strictly below Yu–Maddah-Ali–Avestimehr (2019) Theorem 2. In addition, an $O(K^2 N)$ exact symmetry reduction yields independently checked exact rational elemental-Shannon duals settling all 41 previously open $t = 1$ corners below $\binom{K}{2}$ for $K = 6$ ($N = 10..14$, completing $N \ge 9$), $K = 7$ ($N = 12..20$), $K = 8$ ($N = 16..27$), and $K = 9$ ($N = 21..35$). [Attempt](../attempts/coded-caching-exact-tradeoff/2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md).
- **First $t = 2$ corner beyond YMA: $R^*(6, 6, 2) = 4/3$ (2026-12-07, unrefereed attempt, subsequently formalized).** An exact rational Shannon certificate shows $R + \tfrac34 M \ge \tfrac{17}{6}$ for all codes at $(N,K)=(6,6)$. It uses Tian's symmetry-reduced LP over just two demands, $(1,1,2,3,4,5)$ and $(1,1,1,3,2,6)$: 245 elemental terms, checked by the independent `fractions` checker. Together with the MAN scheme this settles the $(6,6,2)$ corner for nonlinear codes; Brembilla et al. (2025) had it only under linear coding. The same pair does not settle $(8,6,2)$ (LP $1.3113 < 4/3$). Adding YMA (2019) Lemma 5 to the single-demand orbit LP improves on YMA Theorems 2/4 at every tested open $t \ge 2$ corner but closes none. [Attempt](../attempts/coded-caching-exact-tradeoff/2026-12-07-claude-opus-5-5-t2-corner-6-6.md).
- **Six users, $t=2$ (December 11, unrefereed).** For $N=8,9$ the respective supporting lines $9045R+6483M\ge29348$ and $24906R+13353M\ge73267$ meet MAN at $M=N/3$. The [attempt](../attempts/coded-caching-exact-tradeoff/2026-12-11-codex-three.md) includes the demand search and exact certificates. The eight-file pair uses $112345,111678$ and the nine-file triple adds $116789$.
- **Grouped placement (December 11, unrefereed).** An [analytic converse](../attempts/coded-caching-exact-tradeoff/2026-12-11-codex-three-next.md) for $N\ge K$ gives MAN optimality at $t=2$ for every $K\ge3$ when a common partition into at least $K-2$ equal groups remains independent given each individual cache. With at least $K$ such groups it gives the full MAN curve within this class. For unrestricted placement the bound includes a penalty for dependence across groups.
- **Open cases (as of 2026-12-11):** $(5,5,1)$; $t = 1$ for $K = 6$, $N \in \{6,7,8\}$, and for $K \ge 7$ below the computed/analytic thresholds; $K = 6$, $t = 2$, $N \in \{11, 12, 15, 18\}$; the whole family $(N, 7, 2)$; $(9, 7, 3)$; and generally $2 \le t \lesssim K/2$ for $K \ge 7$. (The $(4,4)$, $M = 1$ case formerly listed here was settled on 2026-11-30.)

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful.** `codedCachingOptimalRate N K M` is
  the `sInf` of zero-error achievable rates (with an `ε` slack in both the cache and the broadcast
  size); the set is nonempty and bounded below, so no junk value arises. Zero-error vs.
  vanishing-error does not matter for the question: all known converses (cut-set, Tian's
  computer-aided bounds) hold for vanishing error, and MAN schemes are zero-error.
- **Certificate** (`Known/Certificates/CodedCachingExactTradeoff.lean`):
  - `0 ≤ R*(N, K, M) ≤ N` (rate `N` is achievable at every `M ≥ 0`);
  - the single-user cut-set bound `R*(N, K, M) ≥ 1 - M/N`, proved by zero-error counting; at
    `t = K - 1` it meets the MAN rate `1/K`;
  - `R*(N, K, N) = 0`: the `t = K` instances of the Statement hold;
  - regression: `R*(N, 2, N/2) = 1/2` for all `N ≥ 2` (explicit XOR scheme with `F = 2`, plus the
    cut-set bound). So the whole `K = 2` slice of the Statement is proved.
- [CachingSixCorners](../lean/InfoTheory/PaperProofs/CachingSixCorners.lean) proves the exact rate 4/3 at one-third library memory for 6, 8 and 9 files with six users, with no linearity assumption. The proof includes MAN achievability for six users at this memory fraction for any positive library size.
- **Not certified in general:** MAN achievability for `K ≥ 3`, Tian's `(3, 3)` results, the factor-2 bound.
  Every open instance has `K ≥ 3` and `1 ≤ t ≤ K - 2`.
- **Update (2026-11-30, unrefereed attempt `attempts/coded-caching-exact-tradeoff/2026-11-30-claude-opus-5-5-man-corner-lp.md`).**
  Evaluated exactly, Yu–Maddah-Ali–Avestimehr (2019) Theorems 2 and 4 already settle every MAN corner with `K ≤ 3` and
  every `K = 4` corner except `(N, K, t) = (4, 4, 1)`. Symmetry-reduced Shannon-LP converses with exact rational dual
  certificates (checked by an independent pure-Python checker) give `R*(4, 4, 1) = 3/2`, `R*(N, 5, N/5) = 2` for
  `N = 6..9`, and `R*(9, 6, 3/2) = 5/2`. So the Statement now holds for **all instances with `K ≤ 4`**, and for `K = 5`
  every corner except `(5, 5, t = 1)` is settled. Other published converses (Wang–Bidokhti–Wigger, Ghasemi–Ramamoorthy,
  Sengupta–Tandon–Clancy) were not evaluated and might already cover some of the `K ≥ 5` cases. For `(5,5,1)`, `(6,6,1)`,
  `(6,6,2)`, `(7,6,1)`, `(8,6,1)` and `(8,6,2)` the November 30 Shannon LP over the demand sets then tried stayed strictly below the MAN rate
  (e.g. `1.9804 < 2` at `(5,5,1)`): later demand sets settle both six-user cases at t = 2. A coded placement beating MAN in any open case would
  answer the Statement negatively.

## References

- M. A. Maddah-Ali and U. Niesen, "Fundamental limits of caching," *IEEE Trans. Inf. Theory*, 60(5):2856–2867, 2014.
- Z. Chen, P. Fan, and K. B. Letaief, "Fundamental limits of caching: Improved bounds for users with small buffers," *IET Communications*, 10(17):2315–2318, 2016.
- H. Ghasemi and A. Ramamoorthy, "Improved lower bounds for coded caching," *IEEE Trans. Inf. Theory*, 63(7):4388–4413, 2017.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "The exact rate-memory tradeoff for caching with uncoded prefetching," *IEEE Trans. Inf. Theory*, 64(2):1281–1296, 2018.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "Characterizing the rate-memory tradeoff in cache networks within a factor of 2," *IEEE Trans. Inf. Theory*, 65(1):647–663, 2019 (arXiv:1702.04563, 2017).
- C. Tian, "Symmetry, outer bounds, and code constructions: A computer-aided investigation on the fundamental limits of caching," *Entropy*, 20(8):603, 2018.
- C. Tian and J. Chen, "Caching and delivery via interference elimination," *IEEE Trans. Inf. Theory*, 64(3):1548–1560, 2018.
- J. Gómez-Vilardebó, "Fundamental limits of caching: Improved rate-memory tradeoff with coded prefetching," *IEEE Trans. Communications*, 66(10):4488–4497, 2018.
