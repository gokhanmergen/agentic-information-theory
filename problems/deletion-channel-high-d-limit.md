---
id: deletion-channel-high-d-limit
title: High-Deletion Asymptotic Limit of the Binary Deletion Channel Capacity
summary: When almost every bit is deleted (deletion probability d near 1), the binary deletion channel's capacity behaves like L·(1−d) for a constant L. What is L? An unrefereed 2026 computation reports 0.125150570101 ≤ L < 0.221766. The exact value is open.
status: attempted
formal_status: claimed-resolved
formal_status_note: "External Soysal preprint claims C(d)≤(1−d)/4 for d≥13/20, giving the frozen L≤1/4 via Dalai. The local bridge is conditional on the external Lean theorem. The exact L and optimal input law remain open."
category: channel-capacity
posed_by: Michael Mitzenmacher and Eleni Drinea; Marco Dalai
posed_year: 2006
tags: [channel-capacity, deletion-channel, asymptotics, synchronization]
lean_module: InfoTheory.Problems.DeletionChannelHighDLimit
lean_file: lean/InfoTheory/Problems/DeletionChannelHighDLimit.lean
---

## Statement

Let $C(d)$ be the Shannon capacity (in bits per channel use) of the i.i.d. binary deletion channel with deletion probability $d \in (0, 1)$. Marco Dalai (2011) proved that the normalized high-deletion limit
$$L := \lim_{d \to 1^-} \frac{C(d)}{1 - d} = \inf_{d \in (0, 1)} \frac{C(d)}{1 - d}$$
exists and is strictly positive and finite.

**Problem (High-Deletion Limit of the Binary Deletion Channel).** Determine the exact value of $L = \lim_{d \to 1^-} \frac{C(d)}{1 - d}$. In particular, decide whether $L$ is achieved by alternating-run renewal inputs (the continuous-time Poisson-repeat channel limit), and close the gap between the reported bounds $0.125150570101 \le L < 0.221766$ (Papailiopoulos, 2026, unrefereed).

The catalog’s frozen Lean statement expresses the benchmark inequality
$$\lim_{d \to 1^-} \frac{C(d)}{1 - d} \;\le\; \frac{1}{4}.$$
Özgür Soysal claims a proof of this benchmark (arXiv:2609.13351, September 2026, unrefereed; the author's Lean development has not been replayed by this catalog). The exact limit and the renewal-input question remain open.

## Background

When $d \to 1^-$, almost all transmitted bits are deleted, and only an average fraction $1 - d$ of the input bits survive. Dividing $C(d)$ by $1 - d$ measures the **number of reliable bits conveyed per surviving output bit**. Clearly $L \le 1$ (at most one bit per surviving bit), and a long-standing question posed by Mitzenmacher and Drinea (2006) was even whether $L > 0$.

Mitzenmacher and Drinea answered positivity affirmatively by proving $C(d) \ge \frac{1}{9}(1 - d)$ via Jigsaw/run-length codes, showing that reliable communication at a positive rate per surviving bit is possible even as $d \to 1^-$. Dalai (2011) showed by channel composition $C(d_1 + d_2 - d_1 d_2) \le (1 - d_1) C(d_2)$ that $C(d)/(1 - d)$ is non-increasing, proving the limit $L$ exists and equals $\inf_{d \in (0,1)} C(d)/(1 - d)$. The reported bounds on the limiting coefficient still differ by a factor of about $1.77$.

## What is known

- **Existence of $L$ (Dalai, 2011):** $L = \lim_{d \to 1^-} \frac{C(d)}{1 - d} = \inf_{d \in (0, 1)} \frac{C(d)}{1 - d}$ exists.
- **Lower bounds:**
  - Mitzenmacher–Drinea (2006): $L \ge 1/9 \approx 0.1111$.
  - Kirsch–Drinea (2010): $L \ge 0.1185$ via optimized renewal (i.i.d. run-length) input distributions.
  - Rubinstein–Con (2023): $L > 0.1221$ via refined renewal input distributions and tighter numerical mutual-information estimation.
- **Upper bounds:**
  - Fertonani–Duman (2010) and Dalai (2011): $L \le 0.4143$.
  - Rahmati–Duman (2014): $L \le 0.4143$ (extended to general $q$-ary deletion channels).
  - Cheraghchi (2019): clean analytical upper bounds via mean-limited channels.
  - Rubinstein–Con (2023): $C(d) < 0.3745 (1 - d)$ for all $d \ge 0.68$, hence $L \le 0.3745$.
- **Quarter bound (Soysal, 2026).** Theorem 1.1 of [arXiv:2609.13351v2](https://arxiv.org/html/2609.13351v2) (unrefereed) claims $C(d) \le (1-d)/4$ for every $13/20 \le d < 1$. Corollary 1.2 and Dalai’s limit theorem give $L \le 1/4$. Soysal’s [external Lean development](https://github.com/factoreminv/bdc/tree/9268117afb0348a3540536be4d0143d17de53ff0) checks the finite certificate and the converse. The catalog’s Lean entry uses its own finite-block capacity definition.
- **Sharper reported interval (Papailiopoulos, 2026 preprint).** Corollary 9.8 reports $C(d)\ge(1-d)\,0.125150570101$. The author’s upper anchor `U_anchor_230` reports $C(7/10)\le166324057/2500000000$, giving $L\le166324057/750000000<0.221766$ by Dalai’s theorem. The computer-assisted premises await independent replay here. [Preprint](https://arxiv.org/html/2609.19412v1) and [anchor data](https://raw.githubusercontent.com/anadim/binary-deletion-channel-capacity/main/data/anchors.csv).
- **Poisson-repeat limit (Aghajan–Duman, 2026 preprint).** For the ordinary Poisson-repeat channel with mean $\lambda$ copies per input bit, Corollary 6 identifies $\lim_{\lambda\downarrow0} C_{\mathrm{Pois}}(\lambda)/\lambda=L$. This identity concerns unrestricted inputs. [arXiv:2611.36585](https://arxiv.org/html/2611.36585v1).
- **Fixed-sample characterization (2026-12-02, awaiting independent review).** Let $A_k$ be the supremum of the mutual information in $k$ ordered labels of a binary waveform at independent uniform times. Then $L=\lim_{k\to\infty}A_k/k=\inf_{k\ge1}(A_k+1)/(k+1)$. Explicit grid and sampling errors give convergent two-sided bounds from finite exact-deletion channels. [Proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md).
- **Quantitative fixed-sample approximation (2026-12-03, awaiting independent review).** The hidden insertion rank has a bounded information cost, giving $O(k^{-1/2})$ error for $A_k/k$. A grid with $O(k^{3/2}\ln k)$ cells suffices to retain this error rate using the finite exact-deletion channel. [Proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/deletion-channel-high-d-limit/2026-12-03-codex-scheduled.md).
- **Exact value of $L$.** Open, as is renewal optimality. The frozen $L\le1/4$ benchmark has an external Lean proof reported by Soysal and awaits local replay.

## Literature and scope audit

The frozen proposition is an upper benchmark on $L$, the limiting ratio of deletion capacity to retention probability. Soysal’s Theorem 1.1 gives a uniform small-retention bound and Corollary 1.2 records the implication for $L$. This covers the full frozen inequality, a subproblem of the broader Markdown question. It does not identify $L$. The separately reported sharper upper anchor is also an external preprint claim.

[Soysal v2](https://arxiv.org/html/2609.13351v2)

[Audit record](../attempts/deletion-channel-high-d-limit/2026-12-05-sol-lit-audit.md)

## References

- M. Mitzenmacher and E. Drinea, "A simple lower bound for the capacity of the deletion channel," *IEEE Trans. Inf. Theory*, 52(10):4657–4660, 2006.
- A. Kirsch and E. Drinea, "Directly lower bounding the information capacity for channels with i.i.d. deletions and duplications," *IEEE Trans. Inf. Theory*, 56(1):86–102, 2010.
- D. Fertonani and T. M. Duman, "Novel bounds on the capacity of the binary deletion channel," *IEEE Trans. Inf. Theory*, 56(6):2753–2765, 2010.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," *Proc. IEEE ISIT*, pp. 499–502, 2011.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019.
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," arXiv:2305.07156, 2023.
- Ö. Soysal, [A New Upper Bound on the Binary Deletion Channel Capacity](https://arxiv.org/abs/2609.13351), 2026.
- D. Papailiopoulos, [Binary Deletion Channel Capacity to Within One Hundredth of a Bit](https://arxiv.org/abs/2609.19412), 2026.
