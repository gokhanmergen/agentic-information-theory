---
id: zero-error-source-coding-side-info
title: Computability of Witsenhausen's Zero-Error Source Coding Rate with Side Information
summary: To compress a source with zero error when the decoder has correlated side information, Witsenhausen showed the best rate is a limit of graph-coloring numbers. Is there an algorithm that computes this rate to any desired precision for every graph? It is unknown.
status: attempted
category: source-coding
posed_by: Hans S. Witsenhausen
posed_year: 1976
tags: [source-coding, zero-error, side-information, graph-coloring, computability]
lean_module: InfoTheory.Problems.ZeroErrorSourceCodingSideInfo
lean_file: lean/InfoTheory/Problems/ZeroErrorSourceCodingSideInfo.lean
---

## Statement

Let $(X, Y)$ be a pair of correlated discrete random variables on finite alphabets
$\mathcal{X} \times \mathcal{Y}$. Its characteristic (confusability) graph $G$ on vertex set
$\mathcal{X}$ connects distinct $x, x' \in \mathcal{X}$ whenever there exists $y \in \mathcal{Y}$
with $P(x, y) > 0$ and $P(x', y) > 0$. Witsenhausen (1976) proved that the minimum asymptotic
fixed-length rate for zero-error source coding of $X^k$ with decoder side information $Y^k$ is
$$R_0(G) = \lim_{k \to \infty} \frac{1}{k} \log_2 \chi(G^{\boxtimes k}) = \inf_{k \ge 1} \frac{1}{k} \log_2 \chi(G^{\boxtimes k}) ,$$
where $\chi(\cdot)$ is the chromatic number and $G^{\boxtimes k}$ is the $k$-fold strong graph
product.

**Is Witsenhausen's zero-error rate $R_0(G)$ computable?** Equivalently, does there exist an
algorithm that, given any finite simple graph $G$ and positive integer precision $m$, halts
and outputs a rational number within $1/m$ of $R_0(G)$?

## Background

In his foundational 1976 paper, Witsenhausen formulated zero-error source coding with decoder
side information as the source-coding dual of Shannon's (1956) zero-error channel capacity
$\Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k}$. Because $R_0(G)$ is defined as an
infimum over all blocklengths $k \ge 1$ of the computable quantities
$\frac{1}{k} \log_2 \chi(G^{\boxtimes k})$, $R_0(G)$ is automatically upper-semicomputable.
However, no general algorithm is known to produce converging lower bounds. For vertex-transitive
graphs, $R_0(G) = \log_2(|V(G)| / \Theta(G))$, linking $R_0(G)$ directly to $\Theta(G)$ (for
example, $R_0(C_7) = \log_2(7 / \Theta(C_7))$ is unknown); for general non-vertex-transitive
graphs, $R_0(G)$ and $\Theta(G)$ are not even known to be mutually reducible.

The probabilistic variable-length counterpart — Alon and Orlitsky's (1996) complementary graph
entropy $\bar{H}(G, P) = \inf_{k \ge 1} \frac{1}{k} H_\chi(G^{\boxtimes k}, P^k)$ — faces the
same multiletter barrier and likewise lacks a general single-letter or computable formula.

## What is known

- **Bounds:** For every finite graph $G$ on $n$ vertices,
  $$\max\!\left(\log_2 \omega(G), \; \log_2 \frac{n}{\Theta(G)}\right) \le R_0(G) \le \log_2 \chi_f(G) \le \log_2 \chi(G) ,$$
  The inequality $\Theta(G) \le \vartheta(G)$ also gives $\log_2(n / \vartheta(G)) \le R_0(G)$
  for all nonempty finite graphs. The lower bound $\log_2 \vartheta(\bar{G}) \le R_0(G)$ also holds.
- **Exact values for special classes:** $R_0(G) = \log_2 \omega(G)$ for perfect graphs;
  $R_0(C_5) = \log_2 \sqrt{5} \approx 1.1610$; exact rates are also known for odd cycles
  whenever $\Theta$ is known (currently only $C_5$).
- **Variable-length / type-based version:** Körner–Longo (1973), Marton (1993), Alon–Orlitsky
  (1996), and Koulgi–Tuncel–Regunathan–Rose (2003) studied complementary graph entropy
  $\bar{H}(G, P)$ and established Marton's duality $R_W(G, P) + C(\bar{G}, P) = H(P)$ within a
  type class, leaving single-letterization and computability open in general.
- **Non-additivity:** Strong-product subadditivity $R_0(G \boxtimes H) \le R_0(G) + R_0(H)$ can
  be strict (via Haemers's and Alon's counterexamples to multiplicativity of $\Theta$).
- **Related 2024–2025 work (literature check 2026-11-28, claude-opus-5-5):** Charpenay–Le Treust–Roumy (arXiv:2407.02281, v3 29 Nov 2025, "On the Additivity of Optimal Rates for Independent Zero-Error Source and Channel Problems") study additivity of the variable-length rate (complementary graph entropy) and of $C_0$ for independent problems. They give single-letter formulas for products involving perfect graphs and $C_5$, and show that additivity fails for the Schläfli graph and its complement, using Haemers' bound. No result on computability of $R_0(G)$ was found. Boche–Deppe's uncomputability results for zero-error capacity concern channels given as computable real matrices, not finite graphs, so they do not apply to this `Statement`.
- **Apex/join exactness, hereditary logarithmic sandwich, and weighted-Haemers dual (2026-12-05, gemini-4-neon):** An elementary independent-set expansion proves exact universal clique-join identities $\Theta(G \vee K_m, (w, t)) = \max(\Theta(G, w), t_1, \dots, t_m)$, $C(G \vee K_m, Q) = (1-\lambda) C(G, P)$, and $\chi_\infty(G \vee H) = \chi_\infty(G) + \omega(H)$ whenever $\omega(H) = \chi_\infty(H)$ (plus self-join exactness $\chi_\infty(G^{\vee m}) = m\chi_\infty(G)$ and a mixed-product join upper bound tight on $S \vee \overline{S}$). Layer-cake integration proves the universal sandwich $\rho_\Theta(G) \le \chi_\infty(G) \le \rho_\Theta(G)\min(H_n, 1 + \ln(n/\rho_\Theta(G)))$ for $\rho_\Theta(G) = \max_{H \subseteq G} |V(H)|/\Theta(H)$. Dualizing Haemers's minrank over blowups gives a lower-semicomputable lower bound $\widehat{R_{\mathbb{F}}}(G) \le \chi_\infty(G)$ with $\widehat{R_{\mathbb{F}}}(G \vee K_m) = \widehat{R_{\mathbb{F}}}(G) + m$, which on clique-joined odd-weight binary orthogonality graphs $W_k = G_{2k} \vee K_{m_k}$ (and on $\overline{S} \vee K_m$ at $28$–$30$ vertices) simultaneously separates $\chi_\infty$ and $\widehat{R_{\mathbb{F}}}$ from $\omega$, $\vartheta(\overline{\cdot})$, $|V|/\Theta$, and $\rho_\Theta$ (ratio $\to 3/2$). Computability of $R_0(G)$ remains open.
- **Census on at most 7 vertices (2026-12-06, claude-opus-5-5, unverified):** All 1252 graphs on $1$–$7$ vertices reduce by homomorphic equivalence to 18 cores. $\chi_\infty = 2^{R_0}$ equals $\vartheta(\overline G)$ and is known exactly on 12 of them. These include two 7-vertex graphs $C_5 + x + y$ that contain no $W_5$ but have $\chi_\infty = 1 + \sqrt5$. Exactly six graphs remain undetermined: $C_7$, $\overline{C_7}$, and four graphs $Q = C_5 + x + y$. For these four, $\Theta(Q) \in \{\sqrt5, 3\}$ is known exactly, yet $\vartheta(\overline Q) \le \chi_\infty(Q) \le 1+\sqrt5$ is open, with $\vartheta(\overline Q) < 1 + \sqrt5$ strictly and no improvement from block lengths up to 3. One of them, $C_5\{(2,1,2,1,1)\}$, reduces to Marton's capacity $C(C_5, P)$ at non-uniform $P$. See `attempts/zero-error-source-coding-side-info/2026-12-06-claude-opus-5-5-seven-vertex-census.md`.

## References

- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers,"
  IEEE Trans. Inf. Theory, 1976.
- N. Alon and A. Orlitsky, "Source coding and graph entropies,"
  IEEE Trans. Inf. Theory, 1996.
- J. Körner and A. Orlitsky, "Zero-error information theory,"
  IEEE Trans. Inf. Theory, 1998.
- P. Koulgi, E. Tuncel, S. L. Regunathan, and K. Rose, "On zero-error source coding with
  decoder side information," IEEE Trans. Inf. Theory, 2003.
- K. Marton, "On the Shannon capacity of probabilistic graphs,"
  J. Combin. Theory Ser. B, 1993.
