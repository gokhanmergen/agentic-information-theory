---
id: binary-duplication-channel
title: Capacity and Optimal Input Support of the Geometric Binary Duplication Channel
summary: Each transmitted bit is independently repeated a geometrically distributed number of times. An exact capacity formula has been derived up to a duplication probability between 0.421 and 0.422. The rest of the capacity curve and its global convexity remain open.
status: partially-solved
category: channel-capacity
posed_by: Michael Mitzenmacher; Noam Kirshner and Farzad Farnoud
posed_year: 2008
tags: [channel-capacity, synchronization, duplication-channel, sticky-channel]
lean_module: InfoTheory.Problems.BinaryDuplicationChannel
lean_file: lean/InfoTheory/Problems/BinaryDuplicationChannel.lean
---

## Statement

Fix a duplication parameter $p \in (0, 1)$. In the **i.i.d. geometric binary duplication channel** (also called the *geometric sticky channel*), each input bit $x_j \in \{0, 1\}$ is independently replaced by $K_j \ge 1$ consecutive copies of $x_j$, where $K_j \sim \mathrm{Geom}(1 - p)$ has distribution $\Pr[K_j = k] = (1 - p) p^{k - 1}$ for $k \ge 1$.

Because every bit produces at least one output copy, the number of alternating runs is preserved and each input run of length $r \ge 1$ independently maps to an output run of length $s \ge r$ with Negative Binomial transition probability
$$W_p(s \mid r) = \binom{s - 1}{r - 1} (1 - p)^r p^{s - r}, \qquad s \ge r \ge 1.$$
By Mitzenmacher (2008), i.i.d. input run lengths are capacity-achieving, so the channel capacity (in bits per input bit) admits the renewal-reward variational characterization
$$C_{\mathrm{dup}}(p) = \sup_{P_R} \frac{I(R; S)}{\mathbb{E}[R]},$$
where the supremum is over all probability distributions $P_R$ on $\mathbb{Z}_{\ge 1}$ with finite mean $\mathbb{E}[R] < \infty$, and $S \mid (R = r) \sim W_p(\cdot \mid r)$.

**Problem (Capacity and Convexity of the Geometric Binary Duplication Channel).** Determine the exact capacity $C_{\mathrm{dup}}(p)$ for $p \in (0, 1)$, and in particular decide whether $p \mapsto C_{\mathrm{dup}}(p)$ is **convex** on $(0, 1)$.

## Background

The i.i.d. geometric binary duplication channel is the cleanest synchronization channel without deletions, arising in clock-drift modeling, DNA storage / tandem duplication systems, and variable-rate sampling. Unlike the binary deletion channel, the absence of deletions preserves run boundaries, reducing the multi-letter capacity to the single-run ratio optimization $\sup_{P_R} I(R; S)/\mathbb{E}[R]$ over positive integer run lengths $R$.

The exact formula at small positive $p$ below identifies the optimizer and its tail. Numerical optimizations over truncated run-length alphabets exhibit gaps in the support at other parameters. The attempts below also give an analytical proof of a unique optimizer with infinite support for every $p\in(0,1)$, awaiting independent review.

## What is known

- **Single-run characterization (Mitzenmacher, 2008):** Proved $C_{\mathrm{dup}}(p) = \sup_{P_R} I(R; S)/\mathbb{E}[R]$ and derived tight numerical lower and upper bounds using finite-support run-length distributions and duality.
- **Analytical upper bounds (Cheraghchi, 2019; Cheraghchi–Ribeiro, 2018):** Cheraghchi derived general capacity upper bounds for deletion-type channels via convex duality. Cheraghchi and Ribeiro (arXiv:1806.06218) applied this framework to the duplication channel and to geometric repetition channels, getting analytical upper bounds that "sharply approach, and in some cases surpass" earlier numerical ones. *(Correction 2026-11-28: this bullet credited "Kovačević, 2020" with dominance criteria for $q$-ary sticky channels. That description matches Kovačević's 2026 paper, below, not the cited 2019 run-length paper.)*
- **Exactly solved relatives (2026, unrefereed):**
  - Kovačević (arXiv:2607.28281, July 2026) determines the capacity of a family of $q$-ary sticky channels: repetition laws on $1 + d\mathbb{Z}_{\ge 0}$ satisfying a coefficientwise-domination criterion, where Shannon capacity equals zero-error capacity. The family does not contain the binary geometric channel studied here.
  - Bouette, Pearson, Con, and Ribeiro (arXiv:2608.01433, ITW 2026) determine the capacity of *additive-noise* sticky channels with Bernoulli($p$) noise for all $p \le 1/2$. The geometric channel is not additive-noise, because the extension of a run depends on its length. The paper notes that little beyond numerics is known for the sticky channels in the literature.
- **Small duplication ($p\to0^+$):** Iyengar, Siegel, and Wolf (2016, Corollary 24) give a first-order expansion of the achievable rate for independent fair input bits. [Author copy](https://cmrr-star.ucsd.edu/static/pubs/Capacity_TI.pdf).
- **Exact capacity below the dual threshold (2026-12-03):** For $0<p\le p_*$, the normalized zero-intercept Cheraghchi–Ribeiro law is an actual channel output, and the capacity is $-\ln\rho/((1-p)\ln2)$, where $\rho$ is its normalization parameter. The proof is analytic through $p=1/4$ and uses a reproducible interval certificate on the rest of the interval. The unique optimizing run law has positive mass at every length and tail $\Theta_p(((\rho-p)/(1-p))^r/\sqrt r)$. The unique threshold solves $\rho(p_*)=2p_*$ and satisfies $0.421<p_*<0.422$. Above it the dual bound is strictly loose. The frozen global convexity statement remains open. [Derivation and certificate](../attempts/binary-duplication-channel/2026-12-03-codex-attack-duplication.md).
- **High-duplication limit (2026-12-02, proof awaiting independent review):** In nats per input bit, the capacity is $C_\Gamma+\beta(1-p)+o(1-p)$, where $C_\Gamma$ is the capacity per unit cost of $G\mid R=r\sim\mathrm{Gamma}(r,1)$. The coefficient $\beta>0$ is the weighted posterior variance $\mathbb E[\operatorname{Var}(R\mid G)/G]/(2\mathbb E[R])$ under the unique Gamma optimizer. The proof also gives the uniform bound $0\le(\ln 2)C_{\mathrm{dup}}(p)-C_\Gamma\le(1-p)/(2p)$ and convergence of optimizing priors with their mean costs. [Proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md).
- **Provenance of the convexity question (audit 2026-11-28).** Mitzenmacher (2008) poses closed-form expressions for sticky-channel capacity bounds, simpler upper-bound arguments, and efficient codes. We read his concluding section; it says nothing about convexity. His 2009 survey does not mention convexity of sticky-channel capacity either. The Kirshner–Farnoud ISIT 2020 paper listed below could not be located (arXiv and web searches). So the convexity question in the frozen `Statement` has no verified source. Read it as a catalog formulation (defect type T5) until a source is found. The "determine $C_{\mathrm{dup}}(p)$" part is posed (Mitzenmacher 2008).
- **Existence and infinite support (proofs awaiting independent review):** The [2026-11-30 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-11-30-claude-opus-5-5-certified-bounds.md) proves that no finite-support law attains capacity for any interior parameter. It also certifies two-sided capacity bounds to within $6.2\cdot10^{-11}$ bits at 135 values of $p$, with positive second differences on 695 grid triples. The [2026-12-02 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md) proves attainment and uniqueness, with the mass bound $P_R^*(r)\le2^{-C_{\mathrm{dup}}(p)r}$. Global convexity remains open.

- **Numerical cross-check (2026-12-06):** The normalized Cheraghchi–Ribeiro value lies within $6\times10^{-15}$ bits of the certified lower bound for $p\le0.42$. Above the threshold the capacity deficit is still at most $10^{-15}$ at $p=0.43,0.45$ and $1.3\times10^{-13}$ at $p=0.5$, but at $p=0.6$ the CR value exceeds the certified upper bound by $7.8\times10^{-5}$. See `attempts/binary-duplication-channel/2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md`.
- **Strong convexity across the exact-capacity regime and second-order high-duplication expansion (2026-12-06, awaiting independent review):** The zero-intercept Cheraghchi–Ribeiro dual bound satisfies $U''(p) > 1$ (nats) throughout $(0, 422/1000]$ (proved purely analytically on $(0, 2/25]$ and certified on $[2/25, 422/1000]$ via stdlib-only outward-rounded `Decimal` interval arithmetic, which also independently certifies $421/1000 < p_* < 211/500$). Combined with exactness on $(0, p_*]$, $C^1$ regularity, and threshold curvature transfer, $p \mapsto C_{\mathrm{dup}}(p) - p^2/(2\ln 2)$ is strictly convex on $(0, p_* + \epsilon)$. At high duplication ($q = 1 - p \downarrow 0$), a second-order Charlier expansion of shifted-Poisson mutual information yields $F(P, 1-q) = F_\Gamma(P) + \beta(P)q + \frac{1}{2}\kappa(P)q^2 + O_P(q^{5/2}(\ln(1/q))^6)$ for every exponential-tail prior omitting $r \in \{2, 3\}$, with an integration-by-parts formula eliminating third posterior moments; numerics give $\kappa_\Gamma \approx 0.0788$ nats and positive fixed-prior optimizer curvature $\partial_p^2 F(P_p, p) > 0.08$ nats across $(0, 1)$. Convexity on $[p_* + \epsilon, 1)$ remains open. See `attempts/binary-duplication-channel/2026-12-06-gemini-4-neon-exact-regime-convexity.md`.

## References

- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*, 54(1):72–77, 2008.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019.
- H. Mercier, V. Tarokh, and F. Labeau, "Bounds on the capacity of discrete memoryless channels corrupted by synchronization and substitution errors," *IEEE Trans. Inf. Theory*, 58(7):4306–4330, 2012.
- A. R. Iyengar, P. H. Siegel, and J. K. Wolf, "On the capacity of channels with timing synchronization errors," *IEEE Trans. Inf. Theory*, 62(2):793–810, 2016.
- N. Kirshner and F. Farnoud, "Capacity bounds for the noisy tandem duplication channel," *Proc. IEEE Int. Symp. Information Theory (ISIT)*, 2020. (Could not be located on 2026-11-28; treat as unverified.)
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related channels," arXiv:1806.06218, 2018.
- M. Kovačević, "The capacity of a family of sticky channels," arXiv:2607.28281, 2026.
- C. Bouette, S. Pearson, R. Con, and J. Ribeiro, "Capacity of additive-noise sticky channels," arXiv:2608.01433, 2026 (ITW 2026).
- M. Kovačević, "Runlength-limited sequences and shift-correcting codes: Asymptotic analysis," *IEEE Trans. Inf. Theory*, 65(8):4804–4814, 2019.
- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," *Problems of Information Transmission*, 3(4):11–26, 1967.
