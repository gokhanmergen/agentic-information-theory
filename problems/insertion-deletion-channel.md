---
id: insertion-deletion-channel
title: Capacity and Convexity of the Binary Insertion–Deletion Channel
summary: Bits sent over this channel may be randomly deleted or replaced by two random bits, with no markers showing where. Is its capacity (the maximum reliable data rate) a convex function of the deletion and insertion probabilities? Even convexity for pure deletions is an open conjecture.
status: attempted
category: channel-capacity
posed_by: Robert G. Gallager; Michael Mitzenmacher
posed_year: 1961
tags: [channel-capacity, synchronization, insertion-deletion, convexity]
lean_module: InfoTheory.Problems.InsertionDeletionChannel
lean_file: lean/InfoTheory/Problems/InsertionDeletionChannel.lean
---

## Statement

Consider Gallager's (1961) memoryless binary insertion–deletion channel $\mathsf{IDS}(p_d, p_i)$ parameterized by $(p_d, p_i)$ in the simplex $\Delta = \{(p_d, p_i) \in \mathbb{R}_{\ge 0}^2 : p_d + p_i \le 1\}$. Each input bit $x_j \in \{0, 1\}$ is processed independently:
- with probability $p_d$, the bit is deleted (producing the empty string);
- with probability $1 - p_d - p_i$, the bit is transmitted unchanged (producing $x_j$);
- with probability $p_i$, the bit is replaced by two independent uniform random bits (each of the four pairs in $\{0, 1\}^2$ occurring with probability $p_i / 4$).

The output is the concatenation of all surviving/inserted strings with no position markers. By Dobrushin's (1967) coding theorem for synchronization channels, the Shannon capacity exists and equals
$$C_{\mathrm{IDS}}(p_d, p_i) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y) = \inf_{n \ge 1} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y),$$
the last equality by Fekete's lemma, since $C_n := \max_{P_{X^n}} I(X^n; Y)$ is subadditive (revealing the split point of $Y$ between the two blocks can only increase information, and the two halves then form a product channel). *(Review note, 2026-11-27: this display previously read $\sup_{n \ge 1}$; the Lean statement has always used the correct $\inf$.)*

**Conjecture (Joint Convexity of the Insertion–Deletion Capacity).** The capacity function $(p_d, p_i) \mapsto C_{\mathrm{IDS}}(p_d, p_i)$ is jointly convex on the parameter simplex $\Delta$: for all $(p_d, p_i), (q_d, q_i) \in \Delta$ and $\lambda \in [0, 1]$,
$$C_{\mathrm{IDS}}\big(\lambda p_d + (1-\lambda) q_d,\; \lambda p_i + (1-\lambda) q_i\big) \;\le\; \lambda\, C_{\mathrm{IDS}}(p_d, p_i) + (1-\lambda)\, C_{\mathrm{IDS}}(q_d, q_i).$$

In particular, setting $p_i = q_i = 0$ yields the famous open conjecture that the binary deletion channel capacity $d \mapsto C(d)$ is convex on $[0, 1]$.

## Formal statement (Lean)

`InfoTheory.Problems.InsertionDeletionChannel.Statement` is the joint convexity inequality above, with `idsCapacity pd pi = sInf {C_n / n : n ≥ 1}`, `C_n = sSup_P I(X^n; Y)` computed exactly from the recursive transition law `idsProb` on outputs of length $0, \dots, 2n$. Certificate: `lean/InfoTheory/Known/Certificates/InsertionDeletionChannel.lean` (regressions $C_{\mathrm{IDS}}(0,0) = 1$, $C_{\mathrm{IDS}}(1,0) = 0$, and $I(X^n;Y) = H(X^n)$ on the noiseless channel).

## Background

Gallager introduced the binary insertion–deletion channel in 1961 alongside sequential decoding methods for synchronization errors. Like the pure binary deletion channel ($p_i = 0$), its exact capacity $C_{\mathrm{IDS}}(p_d, p_i)$ is unknown at every interior point $(p_d, p_i)$ with $p_d + p_i > 0$ and $p_d + p_i < 1$. Because the channel destroys symbol alignment without side information, the mutual information per symbol does not single-letterize.

Beyond determining exact capacity values, even the basic global **convexity** of $C_{\mathrm{IDS}}(p_d, p_i)$ — and even of the one-parameter deletion capacity $C(d)$ — remains an open structural problem (highlighted by Mitzenmacher 2009 and Dalai 2011). Convexity is mathematically natural (the capacity of any DMC is convex in the transition matrix, and $C(d)$ is strictly convex near $d = 0$ since $C''(d) \sim \frac{1}{d\ln 2} > 0$), yet the synchronization memory breaks the standard symbol-by-symbol convexity proof. Proving convexity would immediately tighten upper bounds across all intermediate parameters via chord interpolation between known endpoint asymptotics and numerical bounds.

## What is known

- **Existence of capacity (Dobrushin, 1967):** Capacity equals $\lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y)$ and is achieved by stationary ergodic inputs.
- **Lower bounds (Gallager, 1961; Davey–MacKay, 2001; Mitzenmacher–Drinea, 2006; Rahmati–Duman, 2015):** Gallager derived the classical lower bound $C_{\mathrm{IDS}}(p_d, p_i) \ge 1 - h(p_d, p_i, 1 - p_d - p_i)$ for small error rates; subsequent Markov/renewal input optimizations (Kirsch–Drinea; Rahmati–Duman) substantially improved achievable rates across the parameter simplex.
- **Upper bounds (Fertonani–Duman, 2010; Dalai, 2011; Rahmati–Duman, 2015; Cheraghchi, 2019):** Genie-aided decoders (revealing synchronization markers at periodic intervals) and convex-duality / mean-limited channel upper bounds (Cheraghchi 2019) yield the sharpest known upper bounds on $C_{\mathrm{IDS}}(p_d, p_i)$, though substantial gaps to lower bounds remain at moderate $p_d, p_i$.
- **Convexity claim withdrawn (Duman, arXiv:1102.2216, 2011):** a claimed proof that the capacity of memoryless synchronization-error channels is convex in the channel matrix (implying convexity of $C(d)$) was withdrawn by the author over "a gap in the proof of Lemma 2"; convexity remains open.
- **Sub-multiplicativity for deletions:** For $p_i = 0$, composing two deletion channels gives $C(d_1 + d_2 - d_1 d_2) \le (1 - d_1) C(d_2)$, so $d \mapsto C(d)/(1 - d)$ is non-increasing, consistent with convexity. Dalai (ISIT 2011, arXiv:1004.0400) proved that $\lim_{d \to 1} C(d)/(1-d)$ exists and equals $\inf_d C(d)/(1-d)$, and wrote that "this result suggests the conjecture that the curve $C(d)$ may be convex in the interval $d \in [0,1]$" (abstract, checked 2026-11-28). Global convexity remains open.
- **Provenance of the joint form (audit 2026-11-28).** The deletion slice $p_i = q_i = 0$ is Dalai's conjecture; restricted to $d \in (0,1)$ it is the frozen `DeletionChannel.Statement`, so this Statement implies that one. No source was found that poses joint convexity in $(p_d, p_i)$ for Gallager's channel. Duman's withdrawn arXiv:1102.2216 claimed convexity "in the stochastic channel matrix", which would contain it, but that claim was withdrawn. The joint form should therefore be read as a catalog extension of Dalai's conjecture (see the survey attempt for this sweep).
- **2026 deletion-capacity bounds (the $p_i = 0$ slice).** All unrefereed unless noted:
  - Papailiopoulos (arXiv:2609.19412, Sept. 2026): computer-assisted lower and upper bounds on $C(d)$ within $0.0095$ bits of each other, uniformly in $d$. A bracket of this width cannot decide convexity.
  - Soysal (arXiv:2609.13351, Sept. 2026): $C(d) \le (1-d)/4$ for $13/20 \le d < 1$, with a proof the author reports as formalized in Lean.
  - Pinto–Ribeiro (arXiv:2604.05867, ISIT 2026): $C(d) \le 0.3578(1-d)$ for $d \ge 0.64$.
  - Rubinstein–Con (arXiv:2305.07156, 2023): $C(d) < 0.3745(1-d)$ for $d \ge 0.68$ and $C(d) > 0.1221(1-d)$.
  - Khodaiemehr–Feng–Duman (arXiv:2609.24908, Sept. 2026): improved certified lower bounds from learned run-length inputs.
- **The insertion edge $p_d = 0$.** Tegin–Duman (arXiv:2411.14771, v4 Dec 2025) determine the dominant terms of $C_{\mathrm{IDS}}(0, \alpha)$ as $\alpha \to 0$ for Gallager's insertion model, using the Kanoria–Montanari method. Convexity is not addressed.

- **Uniform high-noise capacity order (2026-12-02, proof awaiting independent review).**
  Writing $q=1-p_d-p_i$ and $\rho=1-p_d$, the capacity lies between
  universal positive constant multiples of $q^2/\rho$ for $q>0$.
  This gives quadratic vanishing near the zero-capacity edge away
  from the deletion vertex and linear order when $p_i=O(q)$.
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/insertion-deletion-channel/2026-12-02-codex-sync.md).
- **Exact uniform low-noise expansion and multi-directional joint convexity near $(0, 0)$ (2026-12-05, gemini-4-neon):** An isolated Gallager $2$-bit replacement and an isolated deletion share the exact same single-edit compatibility distribution $\Pr(M = m) = m\, 2^{-(m+1)}$ ($c_D = c_I \approx 1.288531$). Combining a deterministic left-to-right sparse-edit parser with a Gibbs-temperature transfer to uniform inputs proves uniformly as $a = p_d + p_i \downarrow 0$ that $C_{\mathrm{IDS}}(p_d, p_i) = 1 - H(p_d, 1 - a, p_i) + (c_D - 1)a + O(a^{3/2}\log_2(1/a))$, closing the $O(a)$ gap of `2026-12-05-codex-scheduled.md`. Consequently, strict joint convexity holds for all sufficiently small $\varepsilon > 0$ along every pair of distinct rays $\mathbf{v} \neq \mathbf{w}$ in $\mathbb{R}_{\ge 0}^2$ with exact leading Jensen gap $\varepsilon\,\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w}) > 0$. Global joint convexity remains open.

- *Insertion-edge constant discrepancy (2026-12-06, numerical).* The published Gallager-insertion constant $G_2pprox-0.5865$ of Tegin–Duman conflicts with exact uniform-input computations. Those give $-(1+\log_2 e-c_D)pprox-1.1542$, matching the 2026-12-05 gemini attempt. Similarly TD's simple-insertion $G_1=0.4901$ conflicts with the computed $-0.1542$. See `attempts/insertion-deletion-channel/2026-12-06-claude-opus-5-5-low-noise-constant-check.md`.

- *Chords to the zero-capacity edge (2026-12-08, Lean-certified reduction).* On the frozen objects, `idsCapacity` vanishes on the whole edge $p_d+p_i=1$ and is $\ge0$ everywhere. Jensen on every chord with an endpoint on that edge is equivalent to two thinnings: toward $(1,0)$, which is proved in prose, and toward $(0,1)$. The latter, $C(\lambda p+(1-\lambda)(0,1))\le\lambda C(p)$, is open and is implied by the `Statement`. See `lean/InfoTheory/PaperProofs/InsertionDeletionZeroEdge.lean` and `attempts/insertion-deletion-channel/2026-12-08-claude-opus-5-5-zero-edge-chords.md`.

## References

- R. G. Gallager, "Sequential decoding for binary channels with noise and synchronization errors," *MIT Lincoln Lab. Group Report*, 1961.
- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," *Problems of Information Transmission*, 3(4):11–26, 1967.
- M. Mitzenmacher, "A survey of results for deletion channels and related synchronization channels," *Probability Surveys*, 6:1–33, 2009.
- D. Fertonani and T. M. Duman, "Novel bounds on the capacity of the binary deletion channel," *IEEE Trans. Inf. Theory*, 56(6):2753–2765, 2010.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," *Proc. IEEE ISIT*, pp. 499–502, 2011.
- M. Rahmati and T. M. Duman, "Upper bounds on the capacity of deletion channels using channel fragmentation," *IEEE Trans. Inf. Theory*, 61(1):146–156, 2015.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019.
- T. M. Duman, "On the capacity of memoryless channels with synchronization errors," arXiv:1102.2216, 2011 (withdrawn by the author).
- B. Tegin and T. M. Duman, "Capacity approximations for insertion channels with small insertion probabilities," arXiv:2411.14771 (v4, Dec 2025).
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," arXiv:2305.07156, 2023.
- M. Pinto and J. Ribeiro, "Improved capacity upper bounds for the deletion channel using a parallelized Blahut–Arimoto algorithm," arXiv:2604.05867, 2026 (ISIT 2026).
- D. Papailiopoulos, "Binary deletion channel capacity to within one hundredth of a bit," arXiv:2609.19412, 2026.
- Ö. Soysal, "A new upper bound on the binary deletion channel capacity," arXiv:2609.13351, 2026.
- H. Khodaiemehr, C. Feng, and T. M. Duman, "Improved lower bounds on the capacity of the binary deletion channel via a learning approach to run-length inputs," arXiv:2609.24908, 2026.
