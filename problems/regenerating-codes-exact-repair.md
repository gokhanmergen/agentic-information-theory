---
id: regenerating-codes-exact-repair
title: Exact Storage–Bandwidth Tradeoff for Exact-Repair Regenerating Codes
summary: Distributed storage codes must rebuild a failed node exactly from data sent by helper nodes. What is the best tradeoff between storage per node and repair traffic? The two extremes and a few small cases are solved; whether standard entropy inequalities always give the answer is open.
status: attempted
category: network-coding
posed_by: Alexandros G. Dimakis, P. Brighten Godfrey, Yunnan Wu, Martin J. Wainwright, and Kannan Ramchandran; Chao Tian
posed_year: 2010
tags: [network-coding, regenerating-codes, distributed-storage, exact-repair]
lean_module: InfoTheory.Problems.RegeneratingCodesExactRepair
lean_file: lean/InfoTheory/Problems/RegeneratingCodesExactRepair.lean
---

## Statement

In an $(n, k, d)$ **exact-repair regenerating code** ($2 \le k \le d < n$) storing a file of size $B$ bits across $n$ distributed storage nodes:
1. Each node stores at most $\alpha$ bits (normalized per-node storage $\bar{\alpha} = \alpha / B$).
2. **Data reconstruction:** Any $k$ of the $n$ nodes suffice to recover the entire file with zero error.
3. **Exact node repair:** Whenever any single node $i \in \{1, \dots, n\}$ fails, any $d$-subset $H \subseteq \{1, \dots, n\} \setminus \{i\}$ of helper nodes can each send at most $\beta$ bits (normalized per-helper repair bandwidth $\bar{\beta} = \beta / B$) from which the replacement node reconstructs the **exact** contents of the failed node $i$.

Let $\mathcal{R}_{\mathrm{exact}}(n, k, d) \subseteq \mathbb{R}_{>0}^2$ denote the closure of all achievable normalized storage–bandwidth pairs $(\bar{\alpha}, \bar{\beta})$, and let $\mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ denote the **Shannon-type polymatroid outer bound** consisting of all $(\bar{\alpha}, \bar{\beta})$ admitting a polymatroid (submodular entropy function) on the node and helper-message variables satisfying the storage, bandwidth, helper-determinacy, exact-repair, and $k$-reconstruction constraints.

**Open Problem:** Characterize the exact storage–bandwidth tradeoff region $\mathcal{R}_{\mathrm{exact}}(n, k, d)$ in the interior regime between the Minimum Storage Regenerating (MSR) and Minimum Bandwidth Regenerating (MBR) points for general $(n, k, d)$. In particular, **do Shannon-type information inequalities completely characterize $\mathcal{R}_{\mathrm{exact}}(n, k, d)$**—i.e., does
$$\mathcal{R}_{\mathrm{exact}}(n, k, d) = \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$$
hold for all $2 \le k \le d < n$?

## Background

Dimakis, Godfrey, Wu, Wainwright, and Ramchandran (2010) introduced regenerating codes and completely determined the storage–bandwidth tradeoff for **functional repair** (where a replacement node only needs to preserve the MDS reconstruction property) via the network-coding cut-set bound: $B \le \sum_{i=0}^{k-1} \min(\alpha, (d - i)\beta)$. Two corner points of this tradeoff are the **MSR** point $(\bar{\alpha}, \bar{\beta}) = \left(\frac{1}{k}, \frac{1}{k(d-k+1)}\right)$ and the **MBR** point $(\bar{\alpha}, \bar{\beta}) = \left(\frac{2d}{k(2d-k+1)}, \frac{2}{k(2d-k+1)}\right)$, both of which were subsequently shown to be achievable even under **exact repair** for all $(n, k, d)$.

In a breakthrough, Tian (2014) proved for $(n, k, d) = (4, 3, 3)$ that the exact-repair tradeoff is **strictly worse** than the functional-repair cut-set bound in the interior, and determined $\mathcal{R}_{\mathrm{exact}}(4, 3, 3)$ completely using Shannon-type information inequalities and a matching layered code construction. Sasidharan, Senthoor, and Kumar (2014) and Prakash and Krishnan (2015) proved a non-vanishing gap between exact and functional repair for all $3 \le k \le d < n$. Yet for general $(n, k, d)$—already starting at $(5, 4, 4)$ and $(5, 3, 4)$—the exact interior tradeoff curve and whether Shannon-type inequalities suffice remain open.

## What is known

- **Extreme points (MSR and MBR) are settled for all $(n, k, d)$:**
  - Rashmi, Shah, and Kumar (2011) constructed explicit exact-repair MBR codes for all $(n, k, d)$ and MSR codes for $d \ge 2k - 2$ via product-matrix constructions.
  - Ye and Barg (2017) and Sasidharan–Vajha–Kumar (2017) constructed explicit exact-repair MSR codes for all $(n, k, d)$ with $k \le d < n$.
- **Exact solution for $(n, k, d) = (4, 3, 3)$ (Tian 2014):** Tian proved $\mathcal{R}_{\mathrm{exact}}(4, 3, 3) = \mathcal{R}_{\mathrm{Shannon}}(4, 3, 3)$, showing a strict gap below the functional-repair cut-set curve via the new Shannon-type inequality $4\bar{\alpha} + 6\bar{\beta} \ge 3$ and matching it with an explicit layered code.
- **Universal non-achievability of the functional-repair interior:** Sasidharan, Senthoor, and Kumar (2014) and Prakash and Krishnan (2015) proved that the functional-repair tradeoff is strictly unachievable by exact-repair codes across almost the entire interior for all $3 \le k \le d < n$.
- **Interior code constructions:** Tian, Sasidharan, Aggarwal, Vaishampayan, and Kumar (2015) introduced **layered exact-repair codes** outperforming MSR–MBR space-sharing, and Duursma (2015), Elyasi–Mohajer (2016), and Li–Li–Wang (2019) derived tighter outer bounds and interior constructions for small parameters.
- **Exact solution for $(n, k, d) = (5, 4, 4)$ (Tian 2015):** $\mathcal{R}_{\mathrm{exact}}(5,4,4)$ is the set of $(\bar\alpha, \bar\beta)$ with $15\bar\alpha + 10\bar\beta \ge 6$, $5\bar\alpha + 10\bar\beta \ge 3$, $10\bar\beta \ge 1$ (together with the cut-set constraints); the converse is a computer-generated combination of Shannon-type inequalities and achievability uses canonical layered codes (C. Tian, "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011). So the Shannon bound is tight in every case characterized so far. *(Catalog correction 2026-11-27: an earlier version of this file listed $(5,4,4)$ as open.)*
- **Exact characterization of all $(n, 4, 5)$, all $(n, 4, 6)$, and MBR-adjacent facet of all $(n, 5, 6)$ (2026-12-01, `gemini-4-neon`, exact rational certificates + $\mathbb{F}_{101}$ Cascade Codes, unrefereed, AI-reviewed only):** First complete characterizations for $k \ge 4$ with $d > k$:
  - $\mathcal{R}_{\mathrm{exact}}(n, 4, 5) = \mathcal{R}_{\mathrm{Shannon}}(n, 4, 5)$ for all $n \ge 6$, via new certified Shannon facets $44\bar\alpha + 49\bar\beta \ge 17$ (exact integer proof, $D=1$) and $16\bar\alpha + 46\bar\beta \ge 9$, matched by an elementary Cascade Code construction for all $n \ge 6$.
  - $\mathcal{R}_{\mathrm{exact}}(n, 4, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 4, 6)$ for all $n \ge 7$, via new certified Shannon facets $89\bar\alpha + 142\bar\beta \ge 34$ and $11\bar\alpha + 42\bar\beta \ge 6$, matched by Elyasi–Mohajer (2020) Cascade Codes.
  - Tight MBR-adjacent facet $15\bar\alpha + 50\bar\beta \ge 7$ for all $(n, 5, 6)$ ($n \ge 7$), matching the Cascade $\mu=1$ to MBR segment. (Note also that $k=3$ was settled by Sasidharan et al. 2016 + Elyasi–Mohajer 2020, and $(6,5,5),(7,6,6)$ by Tian, Oct 2026.) See `attempts/regenerating-codes-exact-repair/2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`.
- **Exact characterization of all $(n,5,6)$ for $n\ge7$ (2026-12-01, unrefereed).** The two remaining interior inequalities are $181\bar\alpha+129\bar\beta\ge49$ and $145\bar\alpha+180\bar\beta\ge46$. Exact Shannon certificates and matching Cascade points characterize the region. See [the completion attempt](../attempts/regenerating-codes-exact-repair/2026-12-01-gemini-4-neon-n56-completion.md).
- **Exact characterization of all $(n,4,7)$ for $n\ge8$ (2026-12-03, unrefereed).** The original-variable Shannon region equals the exact-repair region. In addition to $4\bar\alpha\ge1$, $3\bar\alpha+4\bar\beta\ge1$, and $22\bar\beta\ge1$, the region has facets $150\bar\alpha+313\bar\beta\ge57$ and $28\bar\alpha+134\bar\beta\ge15$. Exact rational Shannon certificates give both converses and published Cascade codes attain the four vertices. See [the proof and replayable certificates](../attempts/regenerating-codes-exact-repair/2026-12-03-codex-attack-regenerating.md).
- **Eight-node converse (2026-12-01, unrefereed).** For all $(n,6,7)$ with $n\ge8$, exact rational Shannon certificates give $5\bar\alpha+19\bar\beta\ge2$, with equality on the segment between $(7/27,1/27)$ and $(11/56,3/56)$. In the middle direction they give $262\bar\alpha+201\bar\beta\ge623449562/10404219\approx59.92276$, with a Cascade value of $60$. See [the eight-node attempt](../attempts/regenerating-codes-exact-repair/2026-12-01-codex-eight-node-converse.md).
- **Universal exact MBR-adjacent facet for all $3 \le k \le d < n$ (2026-12-05, unverified).** Writing $t := d - k \ge 0$, a pure original-variable Shannon proof (four elementary inequality families closed by an $\ell_\infty$-contraction of norm $\le \frac{3t+1}{3t+3}$ and exact conservation law) proves $k(k+1+3t)\bar\alpha + k(\binom{k+1}{2}+2(k+1)t+3t^2)\bar\beta \ge 3(k+2t)$ over $\mathcal{R}_{\mathrm{Shannon}}(n,k,d)$ for **every** $3 \le k \le d < n$, matching the MBR-to-mode-$\mu=1$ Cascade Code segment for all $(n, k, d)$ and unifying all prior $d=k$, $k=3$, and computer-certified MBR-adjacent facets. [Attempt](../attempts/regenerating-codes-exact-repair/2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md).
- **Four-node reconstruction with eight helpers (December 11, unrefereed).** For every $n\ge9$, an [integer certificate](../attempts/regenerating-codes-exact-repair/2026-12-11-codex-three.md) gives $227\bar\alpha+586\bar\beta\ge85.99928877904086$ for the original-variable Shannon region. The remaining gap to Cascade is below $1.214\cdot10^{-6}$ file units per helper at fixed storage. A rational point proves that the 27,060-coordinate relaxation alone cannot yield 86. It violates a specific omitted inequality, so it does not refute the full conjecture. [RepairFourMiddle](../lean/InfoTheory/PaperProofs/RepairFourMiddle.lean) checks the conditional reduction from the middle bound for all $d\ge4$.
- **Strict improvement from one additional inequality (December 11, unrefereed).** A [pair of rational certificates](../attempts/regenerating-codes-exact-repair/2026-12-11-codex-three-next.md) puts the preceding restricted minimum below $85.999288872$ and proves $227\bar\alpha+586\bar\beta\ge85.99928889701114$ after adding a single projected inequality. The target 86 remains open.
- **Open frontier:** The interior of $(8,6,7)$ remains only partially characterized. For general $(n,k,d)$ it remains open whether $\mathcal{R}_{\mathrm{exact}}(n,k,d)=\mathcal{R}_{\mathrm{Shannon}}(n,k,d)$.
- **Formal certificate** (`lean/InfoTheory/Known/Certificates/RegeneratingCodesExactRepair.lean`): both sides of the frozen `↔` contain every point with $\bar\alpha, \bar\beta \ge 1$ and both satisfy the MSR cut-set bound $k\bar\alpha \ge 1$, so neither side is empty or everything.

## References

- A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright, and K. Ramchandran, "Network coding for distributed storage systems," *IEEE Trans. Inf. Theory*, 56(9):4539–4551, 2010.
- K. V. Rashmi, N. B. Shah, and P. V. Kumar, "Optimal exact-regenerating codes for distributed storage at the MSR and MBR points via a product-matrix construction," *IEEE Trans. Inf. Theory*, 57(8):5227–5239, 2011.
- C. Tian, "Characterizing the rate region of the $(4, 3, 3)$ exact-repair regenerating codes," *IEEE J. Selected Areas in Communications*, 32(5):967–975, 2014.
- B. Sasidharan, K. Senthoor, and P. V. Kumar, "An improved outer bound on the storage-repair-bandwidth tradeoff of exact-repair regenerating codes," *Proc. IEEE ISIT*, pp. 2430–2434, 2014.
- N. Prakash and M. N. Krishnan, "The storage-repair-bandwidth trade-off of exact repair linear regenerating codes for the case $d = k = n - 1$," *Proc. IEEE ISIT*, pp. 859–863, 2015.
- C. Tian, B. Sasidharan, V. Aggarwal, V. A. Vaishampayan, and P. V. Kumar, "Layered exact-repair regenerating codes via embedded error correction and block designs," *IEEE Trans. Inf. Theory*, 61(4):1933–1947, 2015.
- C. Tian, "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011, 2015.
- M. Ye and A. Barg, "Explicit constructions of high-rate MDS array codes with optimal repair bandwidth," *IEEE Trans. Inf. Theory*, 63(4):2001–2014, 2017.
