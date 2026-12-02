---
id: binary-duplication-channel
title: Capacity and Optimal Input Support of the Geometric Binary Duplication Channel
summary: Each transmitted bit is independently repeated a random, geometrically distributed number of times. What is this channel's capacity (maximum reliable data rate), and is it convex in the duplication probability? No closed form is known for any parameter value.
status: attempted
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

Despite this dramatic simplification, no closed-form expression for $C_{\mathrm{dup}}(p)$ is known for any $p \in (0, 1)$. Even more intriguingly, numerical Blahut–Arimoto optimizations (Mitzenmacher 2008; Cheraghchi 2019; Kirshner–Farnoud 2020) reveal that the capacity-achieving run-length distribution $P_R^*$ is *not* geometric (and does not even have contiguous support — it places zero mass on intermediate integers, exhibiting "gaps" analogous to the discrete-time Poisson channel). Determining whether $P_R^*$ has finite support (as opposed to infinite discrete support with gaps) for every $p \in (0, 1)$ remains open.

## What is known

- **Single-run characterization (Mitzenmacher, 2008):** Proved $C_{\mathrm{dup}}(p) = \sup_{P_R} I(R; S)/\mathbb{E}[R]$ and derived tight numerical lower and upper bounds using finite-support run-length distributions and duality.
- **Analytical upper bounds (Cheraghchi, 2019; Cheraghchi–Ribeiro, 2018):** Cheraghchi derived general capacity upper bounds for deletion-type channels via convex duality. Cheraghchi and Ribeiro (arXiv:1806.06218) applied this framework to the duplication channel and to geometric repetition channels, getting analytical upper bounds that "sharply approach, and in some cases surpass" earlier numerical ones. *(Correction 2026-11-28: this bullet credited "Kovačević, 2020" with dominance criteria for $q$-ary sticky channels. That description matches Kovačević's 2026 paper, below, not the cited 2019 run-length paper.)*
- **Exactly solved relatives (2026, unrefereed):**
  - Kovačević (arXiv:2607.28281, July 2026) determines the capacity of a family of $q$-ary sticky channels: repetition laws on $1 + d\mathbb{Z}_{\ge 0}$ satisfying a coefficientwise-domination criterion, where Shannon capacity equals zero-error capacity. The family does not contain the binary geometric channel studied here.
  - Bouette, Pearson, Con, and Ribeiro (arXiv:2608.01433, ITW 2026) determine the capacity of *additive-noise* sticky channels with Bernoulli($p$) noise for all $p \le 1/2$. The geometric channel is not additive-noise, because the extension of a run depends on its length. The paper notes that little beyond numerics is known for the sticky channels in the literature.
- **High-duplication asymptotics ($p \to 1^-$) and small-$p$ regime ($p \to 0^+$):** Asymptotic expansions have been analyzed by Mitzenmacher (2008), Mercier–Tarokh–Labeau, and Kirshner–Farnoud (2020), who also studied capacity bounds for general noisy duplication channels motivated by DNA storage.
- **Provenance of the convexity question (audit 2026-11-28).** Mitzenmacher (2008) poses closed-form expressions for sticky-channel capacity bounds, simpler upper-bound arguments, and efficient codes. We read his concluding section; it says nothing about convexity. His 2009 survey does not mention convexity of sticky-channel capacity either. The Kirshner–Farnoud ISIT 2020 paper listed below could not be located (arXiv and web searches). So the convexity question in the frozen `Statement` has no verified source. Read it as a catalog formulation (defect type T5) until a source is found. The "determine $C_{\mathrm{dup}}(p)$" part is posed (Mitzenmacher 2008).
- **Finite-support optimality:** Numerical computations over truncated alphabets $\{1, \dots, M\}$ show rapidly decaying or vanishing mass at large run lengths for small-to-moderate $p$, but whether the exact optimizer $P_R^*$ has finite support for every $p \in (0, 1)$ remains open. *Update (2026-11-30, unrefereed):* no finite-support input law achieves $C_{\mathrm{dup}}(p)$ for any $p$, so any optimizer has infinite support. The proof is elementary: for $r$ beyond the support, $D(W_r\|Q_P)$ grows like $\frac rq\log\frac1p > C r$. In the same attempt, two-sided bounds certified in ball arithmetic pin $C_{\mathrm{dup}}(p)$ to within $6.2\cdot10^{-11}$ bits at 135 values of $p$, and all 695 grid triples have certified positive second differences. That is evidence for convexity, not a proof. See `attempts/binary-duplication-channel/2026-11-30-claude-opus-5-5-certified-bounds.md`.

## References

- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*, 54(1):72–77, 2008.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019.
- N. Kirshner and F. Farnoud, "Capacity bounds for the noisy tandem duplication channel," *Proc. IEEE Int. Symp. Information Theory (ISIT)*, 2020. (Could not be located on 2026-11-28; treat as unverified.)
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related channels," arXiv:1806.06218, 2018.
- M. Kovačević, "The capacity of a family of sticky channels," arXiv:2607.28281, 2026.
- C. Bouette, S. Pearson, R. Con, and J. Ribeiro, "Capacity of additive-noise sticky channels," arXiv:2608.01433, 2026 (ITW 2026).
- M. Kovačević, "Runlength-limited sequences and shift-correcting codes: Asymptotic analysis," *IEEE Trans. Inf. Theory*, 65(8):4804–4814, 2019.
- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," *Problems of Information Transmission*, 3(4):11–26, 1967.
