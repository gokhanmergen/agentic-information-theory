---
id: polar-code-scaling-exponent
title: Optimal Scaling Exponent of Binary Polar Codes with Finite Kernels on the BSC
summary: A mathematical proof claim shows that a fixed binary kernel can approach scaling exponent two on the binary symmetric channel under plain successive cancellation. The asymptotic result awaits Lean verification.
status: partially-solved
formal_status: claimed-resolved
formal_status_note: "In-repo unverified fixed-binary-kernel proof claim covers every interior BSC, scaling exponent 2+ε, and plain successive cancellation. Lean checks finite likelihood identities only. The claim extends beyond the frozen model to finite-output BMS channels."
category: coding-theory
posed_by: Erdal Arıkan; S. Hamed Hassani, Kasra Alishahi, and Rüdiger L. Urbanke
posed_year: 2014
tags: [coding-theory, polar-codes, scaling-exponent, finite-blocklength]
lean_module: InfoTheory.Problems.PolarCodeScalingExponent
lean_file: lean/InfoTheory/Problems/PolarCodeScalingExponent.lean
---

## Statement

Let $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ be an invertible $\ell \times \ell$ binary polarization kernel. For $m \ge 1$, the polar transform $G^{\otimes m}$ maps $u \in \mathbb{F}_2^{\ell^m}$ to $x = u G^{\otimes m} \in \mathbb{F}_2^{\ell^m}$ of blocklength $N = \ell^m$. A polar code of dimension $|A|$ is specified by an information set $A \subseteq \{0, \dots, \ell - 1\}^m$ (with frozen bits outside $A$ fixed to $0$) and decoded sequentially by **successive cancellation (SC) decoding** in the natural lexicographic order.

For a binary-input memoryless symmetric channel $W$ with capacity $C(W)$ and target block error probability $\eta \in (0, 1)$, the **scaling exponent** $\mu(G, W)$ is the infimum of all $\mu > 0$ such that polar codes with kernel $G$ achieve block error probability $\le \eta$ at rate $R \ge C(W) - O(N^{-1/\mu})$ (equivalently, blocklength $N = O((C(W) - R)^{-\mu})$). By Strassen's (1962) and Polyanskiy–Poor–Verdú's (2010) finite-blocklength dispersion theorem, no code family over any non-trivial channel can beat $\mu = 2$.

**Open Problem (Hassani–Alishahi–Urbanke 2014):** On the binary symmetric channel $\mathrm{BSC}(p)$ for any $p \in (0, 1/2)$, can binary polar codes with a **single fixed finite-size binary kernel** $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ under successive cancellation decoding achieve scaling exponent $\mu(G, \mathrm{BSC}(p))$ arbitrarily close to the optimal value $\mu = 2$? That is, for every $p \in (0, 1/2)$, $\varepsilon > 0$, and $\eta \in (0, 1)$, does there exist a finite binary kernel $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ achieving SC block error $\le \eta$ at rate $1 - h(p) - O(N^{-1/(2+\varepsilon)})$ for all sufficiently large $N = \ell^m$? Here "SC" means Arıkan's decoder: $\hat u_t = 1$ iff $W_N^{(t)}(y, \hat u_{<t} \mid 1) > W_N^{(t)}(y, \hat u_{<t} \mid 0)$, where the bit-channel likelihood sums over **all** later bits (frozen or not).

## Background

Polar codes (Arıkan 2009) were the first explicit family of error-correcting codes provably achieving the Shannon capacity of every BMS channel with $O(N \log N)$ encoding and SC decoding complexity. However, for Arıkan's original $2 \times 2$ kernel $G_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, the convergence of rate to capacity as a function of blocklength $N$ is significantly slower than the optimal random-coding scaling $N = O((C - R)^{-2})$: on the BEC, $\mu(G_2, \mathrm{BEC}) \approx 3.627$, and on general BMS channels $\mu(G_2, W)$ can be larger still.

Understanding whether large fixed binary kernels $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ drive the scaling exponent all the way down to $\mu \to 2$ on the BSC (and general BMS channels) bridges the gap between explicit $O(N \log N)$-decodable codes and the fundamental second-order dispersion limit of information theory.

## What is known

- **Universal lower bound:** For any channel with positive dispersion $V(W) > 0$, every code family has scaling exponent $\mu \ge 2$ (Strassen 1962; Polyanskiy–Poor–Verdú 2010).
- **Arıkan's $2 \times 2$ kernel:**
  - Hassani, Alishahi, and Urbanke (2014) proved that for $G_2$ on any BMS channel, $3.579 \le \mu(G_2, W) \le 6$, and showed $\mu(G_2, \mathrm{BEC}) \approx 3.627$. (These bounds are stated for the sum-of-Bhattacharyya-parameters criterion, which upper-bounds the SC block error; they are not exact statements about SC block error.)
  - Mondelli, Hassani, and Urbanke (2016) improved the upper bound for $G_2$ on all BMS channels to $\mu(G_2, W) \le 4.714$, and Wang, Lin, Vardy, and Gabrys (arXiv:2204.11683, 2022) lowered it to $\mu \le 4.63$. (Correction 2026-11-28: the $4.63$ bound was previously attributed to "Wang, Duursma, and Riazanov".)
- **Erasure channels (solved):**
  - Pfister and Urbanke (2016) proved that over large $q$-ary alphabets, Reed–Solomon kernels achieve $\mu \to 2$ on the $q$-ary erasure channel.
  - Fazeli, Hassani, Mondelli, and Vardy (2021) proved that **binary** polar codes with large fixed binary kernels $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ achieve scaling exponent arbitrarily close to $2$ on the **BEC**.
- **General BMS / BSC channels (dynamic / non-binary / multiple kernels vs fixed single binary kernel):**
  - Guruswami, Riazanov, and Ye (2020) and Wang and Duursma (2021) constructed polar-type codes achieving $\mu \to 2$ on general BMS channels (including the BSC) using **dynamic / varying sequences of binary kernels** (or growing alphabets) combined with channel polarization analysis. Wang and Guruswami describe the Wang–Duursma result as covering all DMCs.
  - **How many kernels are needed (Wang–Guruswami, ISIT 2023, arXiv:2405.16360).** For BMS channels, $O(\ell^{3/\mu - 1})$ distinct $\ell \times \ell$ kernels suffice for target scaling exponent $\mu$ (up to $O(\alpha)$). In particular, "if one settles for scaling exponent approaching 3, a single kernel suffices", while about $\sqrt{\ell}$ kernels suffice as $\mu \to 2$. This is the closest known result to the question here: one fixed binary kernel reaches $\mu \approx 3$ on every BMS channel, compared with $4.63$ for Arıkan's kernel. Whether one kernel can reach $\mu \to 2$ on the BSC is left open there. The paper notes that it can for totally degradation-ordered families such as BECs or AWGN channels. (`[heuristic]` reading: their single-kernel statement is an existence result inside the Guruswami–Riazanov–Ye framework. We did not check that its decoder is exactly the plain-SC functional of the Lean statement.)
  - **One fixed binary kernel approaching two (2026-12-03, unrefereed):** The proof claim covers finite-output BMS channels and the frozen BSC decoder. A follow-up obtains the same estimates from the $2^\ell-1$ multiplication matrices of a binary field of size $2^\ell$ and gives a finite uniform certificate. Lean verifies translation of the exact BSC likelihood and the corresponding decoder identity. [Mathematical proof claim](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/polar-code-scaling-exponent/2026-12-03-codex-scheduled.md). [Smaller kernel ensemble and Lean support](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/polar-code-scaling-exponent/2026-12-03-codex-attack-polar-scaling.md).

## Formal statement and certificate

- **Statement-fix (2026-11-27).** The earlier Lean statement quantified existentially over
  arbitrary decision functions `dec t y u_{<t}`. Such a `dec` can ignore the prefix and output
  the `t`-th coordinate of the block-MAP estimate (it can also use that later frozen bits are
  `0`). The "SC" error functional was then the **block-MAP** error of the polar code, so the
  statement asked about MAP decoding of polar subcodes, a family that contains Reed–Muller
  codes. That is a different question. The decoder is now pinned to Arıkan's SC rule
  (`bitChannelLik`, `scDecoder` in `Problems/PolarCodeScalingExponent.lean`), with ties broken
  towards `0`.
- **Certificate** (`lean/InfoTheory/Known/Certificates/PolarCodeScalingExponent.lean`): Arıkan's
  kernel is invertible (`arikan_invertible`), and the error functional is nonnegative and
  vanishes for `A = ∅`. Regression: at blocklength `N = 1` the bit-channel likelihood is
  `W(y|b)`, and the SC error of the uncoded bit on `BSC(p)` is exactly `p` (`scError_uncoded`).
  No scaling or polarization fact is certified.

## Literature and scope audit

One fixed invertible binary kernel must work for all sufficiently large tensor depths after the channel and tolerances are fixed. The in-repo mathematical proof claims this regime with plain successive cancellation and a fixed positive target error. Allowing the kernel to vary with depth, using randomized mixed kernels, or retaining only finite likelihood translation identities would leave the asymptotic frozen claim unresolved. The external scaling literature cited above supplies context and earlier general bounds.

[Wang–Guruswami](https://arxiv.org/abs/2405.16360)

[Audit record](../attempts/polar-code-scaling-exponent/2026-12-05-sol-lit-audit.md)

## References

- E. Arıkan, "Channel polarization: A method for constructing capacity-achieving codes for symmetric binary-input memoryless channels," *IEEE Trans. Inf. Theory*, 55(7):3051–3073, 2009.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime," *IEEE Trans. Inf. Theory*, 56(5):2307–2359, 2010.
- S. H. Hassani, K. Alishahi, and R. L. Urbanke, "Finite-length scaling for polar codes," *IEEE Trans. Inf. Theory*, 60(10):5875–5898, 2014.
- M. Mondelli, S. H. Hassani, and R. L. Urbanke, "Unified scaling of polar codes: Error exponent, scaling exponent, moderate deviations, and error floors," *IEEE Trans. Inf. Theory*, 62(12):6698–6712, 2016.
- H. D. Pfister and R. Urbanke, "Near-optimal finite-length scaling for polar codes over large alphabets," *Proc. IEEE ISIT*, pp. 215–219, 2016.
- V. Guruswami, A. Riazanov, and M. Ye, "Arikan meets Shannon: Polar codes with near-optimal convergence to channel capacity," *Proc. 52nd ACM STOC*, pp. 552–564, 2020.
- A. Fazeli, H. Hassani, M. Mondelli, and A. Vardy, "Binary linear codes with optimal scaling: Polar codes with large kernels," *IEEE Trans. Inf. Theory*, 67(9):5693–5710, 2021.
- H.-P. Wang, T.-C. Lin, A. Vardy, and R. Gabrys, "Sub-4.7 scaling exponent of polar codes," arXiv:2204.11683, 2022.
- H.-P. Wang and V. Guruswami, "How many matrices should I prepare to polarize channels optimally fast?," *Proc. IEEE ISIT*, 2023 (arXiv:2405.16360).
