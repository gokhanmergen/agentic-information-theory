---
id: deletion-channel-high-d-limit
title: High-Deletion Asymptotic Limit of the Binary Deletion Channel Capacity
summary: When almost every bit is deleted (deletion probability d near 1), the binary deletion channel's capacity behaves like L·(1−d) for a constant L. What is L? It is known that L > 0.1221; a 2026 unrefereed preprint claims L ≤ 1/4, but the exact value is open.
status: attempted
formal_status: claimed-resolved
formal_status_note: "Soysal arXiv:2609.13351 (unrefereed) claims C(d) <= (1-d)/4 for d >= 13/20, giving L <= 1/4; attempt-side Lean reduces the frozen Statement to Soysal's external Lean theorem, not replayed here"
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

**Problem (High-Deletion Limit of the Binary Deletion Channel).** Determine the exact value of $L = \lim_{d \to 1^-} \frac{C(d)}{1 - d}$. In particular, decide whether $L$ is achieved by alternating-run renewal inputs (the continuous-time Poisson-repeat channel limit), and close the gap between the bounds $0.1221 < L \leq 1/4$ (the upper bound is claimed by an unrefereed 2026 preprint; previously $0.3745$).

The catalog’s frozen Lean statement expresses the benchmark inequality
$$\lim_{d \to 1^-} \frac{C(d)}{1 - d} \;\le\; \frac{1}{4}.$$
Özgür Soysal claims a proof of this benchmark (arXiv:2609.13351, September 2026, unrefereed; the author's Lean development has not been replayed by this catalog). The exact limit and the renewal-input question remain open.

## Background

When $d \to 1^-$, almost all transmitted bits are deleted, and only an average fraction $1 - d$ of the input bits survive. Dividing $C(d)$ by $1 - d$ measures the **number of reliable bits conveyed per surviving output bit**. Clearly $L \le 1$ (at most one bit per surviving bit), and a long-standing question posed by Mitzenmacher and Drinea (2006) was even whether $L > 0$.

Mitzenmacher and Drinea answered positivity affirmatively by proving $C(d) \ge \frac{1}{9}(1 - d)$ via Jigsaw/run-length codes, showing that reliable communication at a positive rate per surviving bit is possible even as $d \to 1^-$. Dalai (2011) showed by channel composition $C(d_1 + d_2 - d_1 d_2) \le (1 - d_1) C(d_2)$ that $C(d)/(1 - d)$ is non-increasing, proving the limit $L$ exists and equals $\inf_{d \in (0,1)} C(d)/(1 - d)$. The current bounds leave a gap of about a factor of two. The older genie-aided upper bounds are useful for comparison with the 2026 converse.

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
- **Poisson-repeat limit (Aghajan–Duman, 2026 preprint).** For the ordinary Poisson-repeat channel with mean $\lambda$ copies per input bit, Corollary 6 identifies $\lim_{\lambda\downarrow0} C_{\mathrm{Pois}}(\lambda)/\lambda=L$. This identity concerns unrestricted inputs. [arXiv:2611.36585](https://arxiv.org/html/2611.36585v1).
- **Fixed-sample characterization (2026-12-02, awaiting independent review).** Let $A_k$ be the supremum of the mutual information in $k$ ordered labels of a binary waveform at independent uniform times. Then $L=\lim_{k\to\infty}A_k/k=\inf_{k\ge1}(A_k+1)/(k+1)$. Explicit grid and sampling errors give convergent two-sided bounds from finite exact-deletion channels. [Proof](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md).
- **Exact value of $L$.** Open. The benchmark $L \le 1/4$ is claimed (Soysal, unrefereed). The frozen `Statement` should be retargeted to the exact value or to the renewal question once that claim is confirmed.

## References

- M. Mitzenmacher and E. Drinea, "A simple lower bound for the capacity of the deletion channel," *IEEE Trans. Inf. Theory*, 52(10):4657–4660, 2006.
- A. Kirsch and E. Drinea, "Directly lower bounding the information capacity for channels with i.i.d. deletions and duplications," *IEEE Trans. Inf. Theory*, 56(1):86–102, 2010.
- D. Fertonani and T. M. Duman, "Novel bounds on the capacity of the binary deletion channel," *IEEE Trans. Inf. Theory*, 56(6):2753–2765, 2010.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," *Proc. IEEE ISIT*, pp. 499–502, 2011.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019.
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," arXiv:2305.07156, 2023.
- Ö. Soysal, [A New Upper Bound on the Binary Deletion Channel Capacity](https://arxiv.org/abs/2609.13351), 2026.
