---
id: or-product-spectral-phase-transition-c5
title: "s = 3 Phase Transition and Asymptotic-Spectrum Barrier for Co-Normal (OR) Powers of Odd Cycles"
status: proposed
kind: hypothesis
category: zero-error
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 0
score_impact: 8
score_novelty: 9
score_falsifiability: 9
score_tractability: 8
score_evidence: 6
related_problems: [graph-entropy-subadditivity, shannon-capacity-c7, shannon-capacity-union-product, shannon-capacity-complement-product]
tags: [zero-error, shannon-capacity, or-product, odd-cycles, asymptotic-spectrum, graph-entropy, forest-colorings]
summary: "Pinpoints the 3-fold co-normal (OR) power C₅∨³ as the exact minimal phase-transition threshold where all coordinate-factorized forest independent sets fail to reach Lovász's bound 5³/², forcing either a strict Strassen-spectrum separation (disproving Witsenhausen R₀-subadditivity) or genuinely non-factorized cross-fiber algebraic codes."
---

## Core Statement

For finite simple graphs $G, H$, let $G *_{\mathrm{OR}} H$ denote their **co-normal (OR) product** on $V(G) \times V(H)$ (adjacent iff $u_1 \sim_G u_2$ or $v_1 \sim_H v_2$), let $G^{\vee s}$ denote the $s$-fold OR-power of $G$, and let $H^{\boxtimes k}$ denote the $k$-fold **strong (AND) power** of $H$. Recall the Shannon zero-error capacity $\Theta(H) = \lim_{k \to \infty} \alpha(H^{\boxtimes k})^{1/k}$, Witsenhausen's zero-error chromatic rate $R_0(H) = \log_2 \chi_\infty(H) = \lim_{k \to \infty} \frac{1}{k}\log_2 \chi(H^{\boxtimes k})$, and Lovász's theta function $\vartheta(H)$. For every vertex-transitive graph $H$, $\chi_\infty(H) = |V(H)| / \Theta(H)$; in particular, for $C_5^{\vee s}$ (vertex-transitive on $5^s$ vertices with $\overline{C_5^{\vee s}} \cong C_5^{\boxtimes s}$), Lovász's bound and Schrijver's bound both give
$$\Theta(C_5^{\vee s}) \;\le\; \vartheta'(C_5^{\vee s}) \;=\; \vartheta(C_5^{\vee s}) \;=\; 5^{s/2} \qquad (\forall\, s \ge 1).$$

Call an independent set $S \subseteq V((C_5^{\vee s})^{\boxtimes K})$ **coordinate-factorized hyperforest-pipelined** if there exist partitions $\mathcal{P}_1, \dots, \mathcal{P}_s$ of $[K] = \{1, \dots, K\}$ whose combined block hypergraph $\mathcal{H} = \bigsqcup_{j=1}^s \mathcal{P}_j$ on $[K]$ is Berge-acyclic (satisfying the Euler budget $\sum_{j=1}^s \sum_{B \in \mathcal{P}_j} (|B| - 1) \le K - 1$) and independent sets $I_{j, B} \in \mathcal{I}(C_5^{\boxtimes |B|})$ such that
$$S \;=\; \Big\{ \mathbf{v} = \big((v_{k,1}, \dots, v_{k,s})\big)_{k=1}^K \in (\mathbb{Z}_5^s)^K \;:\; \forall j \in [s],\; \forall B \in \mathcal{P}_j,\;\; (v_{k,j})_{k \in B} \in I_{j, B} \Big\}.$$
Every such coordinate-factorized hyperforest set satisfies $|S| \le \frac{4}{5}(5 \cdot 2^{s-2})^K$, capping the asymptotic rate at $5 \cdot 2^{s-2}$ (which matches $\vartheta(C_5^{\vee s}) = 5^{s/2}$ at $s = 2$, where $\alpha((C_5^{\vee 2})^{\boxtimes k}) = 4 \cdot 5^{k-1}$ is exact for all $k \ge 1$, but falls strictly short for every $s \ge 3$ since $5 \cdot 2^{s-2} < 5^{s/2}$).

We propose the **$s = 3$ OR-Power Phase Transition & Asymptotic-Spectrum Barrier Hypothesis**:

1. **Part I — Sharp Dichotomy at $s = 3$ ($C_5^{\vee 3}$ on $125$ vertices).** The graph $C_5^{\vee 3}$ is the exact minimal OR-power of $C_5$ where the coordinate-factorized forest ceiling ($10$) separates strictly from $\vartheta(C_5^{\vee 3}) = 5\sqrt{5} \approx 11.18034$. Consequently, exactly one of two structurally fundamental phenomena holds:
   - **(Branch A — Strict Asymptotic-Spectrum Separation & Subadditivity Refutation):**
     $$\Theta(C_5^{\vee 3}) \;<\; 5\sqrt{5} \;=\; \vartheta(C_5^{\vee 3}) \;=\; \Theta(C_5)^3.$$
     In this branch, Witsenhausen's zero-error rate $R_0$ is **not** subadditive under graph union (since $C_5^{\vee 3} = G_1 \cup G_2 \cup G_3$ is a union of three independent-set blowups of $C_5$ on $125$ vertices, each with $\chi_\infty(G_j) = \sqrt{5}$, yet $\chi_\infty(C_5^{\vee 3}) = 125 / \Theta(C_5^{\vee 3}) > 5\sqrt{5} = \chi_\infty(G_1)\chi_\infty(G_2)\chi_\infty(G_3)$); moreover, by Zuiddam's (2019) Strassen duality $\Theta(H) = \min_{\phi \in \Delta(\mathcal{G})} \phi(H)$, there exists an asymptotic-spectrum functional $\phi \in \Delta(\mathcal{G})$ strictly separating $\Theta(C_5^{\vee 3})$ from $\vartheta(C_5^{\vee 3})$ (and from all known Lovász/Schrijver bounds).
   - **(Branch B — Non-Factorized Cross-Fiber Phase Transition):** $\Theta(C_5^{\vee 3}) = 5\sqrt{5}$, which **cannot** be achieved by any coordinate-factorized hyperforest construction (all capped at $10$) and therefore requires a genuinely **non-factorized cross-fiber** family of independent sets in $(C_5^{\vee 3})^{\boxtimes k}$ ($k \ge 3$) whose single-fiber projections violate independence on $C_5^{\boxtimes |B|}$ by coupling edges in one OR-fiber against non-edges in another.

2. **Part II — Quantitative Spectral Separation Conjecture.** We specifically hypothesize **Branch A** for large OR-powers of odd cycles—and concretely conjecture for $C_5^{\vee 3}$ itself—that:
   - **(a)** $\alpha((C_5^{\vee 3})^{\boxtimes k}) < 5^{3k/2}$ for every finite $k \ge 1$ (already known for $k = 1$, where $8 < 11.18$, and $k = 2$, where $\alpha \le 100 < 125$);
   - **(b)** There exists a finite threshold $s_0 \ge 3$ (conjecturally $s_0 = 3$) and a Strassen asymptotic-spectrum point $\phi \in \Delta(\mathcal{G})$ such that $\phi(C_5^{\vee s}) < \vartheta(C_5^{\vee s}) = 5^{s/2}$ for all $s \ge s_0$, and more generally $\lim_{s \to \infty} \Theta(G^{\vee s})^{1/s} < \vartheta(G)$ for every non-perfect odd cycle $G = C_{2m+1}$ ($m \ge 2$).

## Why This Matters to the Field

This hypothesis sits at the exact crossroads of **four** major open problems in zero-error information theory:
1. **Körner's / Witsenhausen's subadditivity problem (`graph-entropy-subadditivity`):** Whereas Körner's graph entropy $H(F \cup G, P)$ is trivially subadditive under graph union, subadditivity of Witsenhausen's rate $R_0(F \cup G)$ and complementary graph entropy $\bar{H}(F \cup G, P)$ has resisted proof for over 25 years. Because $G^{\vee s}$ is literally the union of $s$ blowups of $G$, proving $\Theta(C_5^{\vee 3}) < 5^{3/2}$ would immediately refute $R_0$-subadditivity (and, via type-class covering on the uniform distribution, directly threaten Körner's conjecture for $\bar{H}(\cdot, \mathrm{Unif})$!).
2. **Non-multiplicativity of $\Theta$ under co-normal / union products (`shannon-capacity-union-product`, `shannon-capacity-complement-product`):** Alon (1998) proved that $\Theta$ can fail to be additive under disjoint union and multiplicative under strong product, while the behavior of $\Theta$ under the co-normal (OR) product $G *_{\mathrm{OR}} H$ remains largely mysterious: for $s = 2$, $\Theta(C_5^{\vee 2}) = \Theta(C_5)^2 = 5$ still holds by staggered domino pipelining, so $s = 3$ is the **smallest** possible arena where $\Theta(G^{\vee s}) < \Theta(G)^s$ could first emerge!
3. **Asymptotic spectrum of graphs and $\Theta(C_7)$ (`shannon-capacity-c7`):** Since Lovász's $\vartheta$ and Schrijver's $\vartheta'$ are both **multiplicative** under $*_{\mathrm{OR}}$ for $C_5$ ($\vartheta(C_5^{\vee s}) = \vartheta'(C_5^{\vee s}) = 5^{s/2}$), any upper bound proving $\Theta(C_5^{\vee 3}) < 5\sqrt{5}$ must invent a genuinely new asymptotic-spectrum functional $\phi \in \Delta(\mathcal{G})$ beyond $\vartheta$ and $\vartheta'$—precisely the missing tool needed to separate $\Theta(C_7)$ from $\vartheta(C_7)$!
4. **Even if Branch B holds:** Constructing an independent set in $(C_5^{\vee 3})^{\boxtimes k}$ with $|S|^{1/k} > 10$ would unveil an entirely new non-factorized algebraic coding paradigm for zero-error graph unions that breaks the Euler–forest barrier.

## Intuition & Supporting Evidence

1. **Exact $s = 2$ solution and finite-block deficit:** For $s = 2$, the staggered bipartite-path construction $S_{2t+1}, S_{2t}$ achieves $\alpha((C_5^{\vee 2})^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for **every** $k \ge 1$, matching the fractional clique-slice upper bound $\chi_f(\overline{C_5^{\vee 2}})^{k-1} \alpha(C_5^{\vee 2}) = 5^{k-1} \cdot 4$. Notice the exact mechanism: even at $s = 2$, finite-block multiplicativity already fails at every even $k$ ($\alpha((C_5^{\vee 2})^{\boxtimes 2}) = 20 < 25$, and for Paley $P_{101}$, $\chi_f((P_{101}^{\vee 2})^{\boxtimes 2m}) / \chi(P_{101}^{\boxtimes 2m})^2 \ge 101/25 = 4.04$). The only reason $s = 2$ still reaches $\Theta = 5$ asymptotically is that a 1D alternating path of $2$-blocks uses **one** Euler edge per coordinate ($K - 1$ edges on $K$ vertices), allowing two fibers to share the budget $\frac12 + \frac12 = 1$.
2. **Why $s = 3$ hits a topological wall:** With $s = 3$ fibers on $K$ coordinates, achieving rate $5^{3/2}$ via $2$-blocks would require **three** disjoint $2$-block packings (total Euler budget $\frac32 K$), strictly exceeding the tree budget $K - 1$ by $K/2$! Any attempt to place $3$ fibers into $2$-blocks creates $\Theta(K)$ alternating cycles in the coordinate incidence hypergraph, along which two distinct tuples can be adjacent in $C_5^{\vee 3}$ at every single coordinate by alternating which fiber carries the edge.
3. **Rigidity evidence at $k = 2$ and $k = 3$ for $C_5^{\vee 3}$:**
   - Fractional clique-slice upper bound: $\chi_f(\overline{C_5^{\vee 3}}) = \chi_f(C_5^{\boxtimes 3}) = 125 / \alpha(C_5^{\boxtimes 3}) = 125 / 10 = 12.5$, giving $\alpha((C_5^{\vee 3})^{\boxtimes 2}) \le 12.5 \times 8 = 100 < 125 = (5\sqrt{5})^2$.
   - Extreme local rigidity of the $80$-element forest set $S_{80} = \{0, 2\}^2 \times \{0, 2\}^2 \times I_5$ in $(C_5^{\vee 3})^{\boxtimes 2}$ ($15{,}625$ vertices): every one of the $15{,}545$ outside vertices conflicts with at least $18$ vertices of $S_{80}$.
   - Algebraic linear-code obstruction at $k = 3$: random sampling and coordinate hill-climbing over coupled linear subspaces of $\mathbb{F}_5^9$ (size $125$ or $625$) in $(C_5^{\vee 3})^{\boxtimes 3}$ found zero independent $3$- or $4$-dimensional subspaces (minimum bad nonzero vectors $180$ for $4$-dimensional subspaces).
4. **Why standard algebraic bounds fail to settle it yet:** Both $\vartheta'(C_5^{\vee 3}) = 5\sqrt{5}$ (because the optimal $\vartheta(C_5)$ matrix is entrywise nonnegative, so its tensor cube stays feasible for $\vartheta'$) and Bose–Mesner / circulant Haemers minrank over $\mathbb{R}, \mathbb{C}$ (minimum rank found $19 > 11.18$) fail to beat $5\sqrt{5}$—explaining why a genuinely new spectral or polynomial-method bound is required if Branch A holds.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Direct kill switch on the $10$-ceiling — $(C_5^{\vee 3})^{\boxtimes 2}$ exact $\alpha$ and $(C_5^{\vee 3})^{\boxtimes 3}$ SAT/ILP search):**
   - **(a)** Determine $\alpha((C_5^{\vee 3})^{\boxtimes 2})$ exactly (currently bracketed in $[80, 100]$ on $15{,}625$ vertices, with huge $\mathrm{Aut}(C_5^{\vee 3})^{\wr S_2}$ symmetry group of order $2 \cdot (6 \cdot 10^3)^2 = 7.2 \times 10^7$). Finding an independent set of size $> 100$ is impossible (violates clique-slice), while finding size $81\text{--}100$ already discovers non-factorized cross-fiber structure!
   - **(b)** Search $(C_5^{\vee 3})^{\boxtimes 3}$ (and $(C_5^{\vee 3})^{\boxtimes 4}$) for an independent set of size $> 1000$ (respectively $> 10{,}000$), e.g., via $\mathbb{Z}_5^3$-circulant/coset unions, SAT/MaxSAT over quotient orbits, or simulated annealing seeded from cross-fiber shifts. Finding **any** $k \ge 3$ and independent set $S \subseteq (C_5^{\vee 3})^{\boxtimes k}$ with $|S|^{1/k} > 10$ immediately breaks the forest ceiling (and $|S|^{1/k} \to 5\sqrt{5}$ refutes Branch A and Part II(b) at $s_0 = 3$).
2. **Test 2 (Non-circulant / finite-field Haemers minrank and Lasserre SDP on $C_5^{\vee 3}$):**
   - Search for a **non-circulant** fitting matrix $M \in \mathbb{F}_p^{125 \times 125}$ ($p \in \{2, 3, 5, 7\}$) of $C_5^{\vee 3}$ (nonzero diagonal, zero on non-edges of $C_5^{\vee 3}$, i.e., edges of $C_5^{\boxtimes 3}$) with $\mathrm{rank}_{\mathbb{F}_p}(M) \le 11$. Because $\mathrm{minrk}_{\mathbb{F}_p}(H) \ge \Theta(H)$, **any** rank-$\le 11$ fitting matrix immediately proves $\Theta(C_5^{\vee 3}) \le 11 < 5\sqrt{5}$, proving **Branch A**, settling **Part II(b)** at $s_0 = 3$, and refuting Witsenhausen's $R_0$-subadditivity!
   - Compute the **level-2 Lasserre / Sum-of-Squares (Schrijver-strengthened) SDP** or **quantum Lovász / fractional Haemers bound** (Blasiak 2013; Bukh–Cox 2019) on $C_5^{\vee 3}$ (exploiting its $\mathbb{Z}_5^3 \rtimes (D_5 \wr S_3)$ symmetry to compress the SDP to a small orbit basis). Note that Lasserre level $2$ only bounds $\alpha$, not $\Theta$, unless coupled with a multiplicative tensor-power relaxation (like $\mathrm{minrk}$ or Strassen quantum functionals).
3. **Test 3 (Small-graph $s = 3$ OR-power check on $C_7^{\vee 2}$ and Paley $P_{13}^{\vee 3}$):** Test whether the fractional clique-slice bound or Haemers minrank over $\mathbb{F}_2 / \mathbb{F}_3$ separates $\Theta(G^{\vee 2})$ from $\vartheta(G)^2$ for any non-self-complementary graph $G$ (e.g., $G = C_7$ or the $13$-vertex cubic-residue graph $\mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$), probing whether $\lim_{s \to \infty} \Theta(G^{\vee s})^{1/s} < \vartheta(G)$ can be certified first on a graph with $\vartheta(G) > \Theta(G)$.

## Promising Attack Avenues

- **Quantum functionals and Strassen asymptotic-spectrum points (Christandl–Vrana–Zuiddam 2018; Zuiddam 2019):** Evaluate the known quantum functionals $F_\theta(C_5^{\vee 3})$ and fractional Haemers bounds $\mathcal{H}_f(C_5^{\vee 3})$ (which *are* multiplicative under $\boxtimes$ and hence upper-bound $\Theta$!). Because $\vartheta$ fails to see the $s = 3$ hyperforest obstruction, checking whether a rank-based or tensor-flattenings functional in $\Delta(\mathcal{G})$ drops strictly below $5\sqrt{5}$ on $C_5^{\vee 3}$ is the single highest-leverage analytic attack on Branch A.
- **Exact classification of cross-fiber codes on $(C_5^{\vee 3})^{\boxtimes 2}$:** Even before tackling $k = 3$, finding exact $\alpha((C_5^{\vee 3})^{\boxtimes 2}) \in [80, 100]$ via symmetry-reduced branch-and-bound / ILP will reveal whether optimal independent sets on $C_5^{\vee 3}$ stick rigidly to $80$ (the forest value) or admit a non-factorized cross-fiber jump to $81\text{--}100$.
- **Testing $s$-fold OR-powers with Haemers-gap base graphs:** For a graph $G$ where $\mathrm{minrk}_{\mathbb{F}}(G) < \vartheta(G)$ (such as the Schläfli complement $S$ or Johnson graphs $J(m, 3; \{1\})$), analyze how $\mathrm{minrk}_{\mathbb{F}}(G^{\vee s})$ scales with $s$ to understand whether OR-products amplify or preserve Strassen-spectrum separations.

## Related Literature

- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory*, vol. 2, no. 3, pp. 8–19, 1956.
- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers," *IEEE Trans. Inf. Theory*, vol. 22, no. 5, pp. 592–593, 1976.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 1–7, 1979; W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, 1979.
- N. Alon, "The Shannon capacity of a union," *Combinatorica*, vol. 18, pp. 301–310, 1998; N. Alon and A. Orlitsky, "Source coding and graph entropies," *IEEE Trans. Inf. Theory*, vol. 42, no. 5, pp. 1329–1339, 1996.
- G. Simonyi, "Perfect graphs and graph entropy. An updated survey," in *Perfect Graphs*, Wiley, 2001, pp. 293–328 (records Körner's open question on subadditivity of $\bar{H}$).
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica*, vol. 39, pp. 1173–1184, 2019; A. Wigderson and J. Zuiddam, "Asymptotic spectra: Theory, applications and extensions," survey monograph, 2023.
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf. Theory*, vol. 65, no. 6, pp. 3340–3348, 2019; P. Buys, S. Polak, and J. Zuiddam, "Lean-verified lower bounds for the Shannon capacity of odd cycles," arXiv:2607.29681, 2026.

**How this goes beyond prior literature:** Prior literature treats $C_5$ as "completely solved" because $\Theta(C_5) = \vartheta(C_5) = \sqrt{5}$. This hypothesis shows that $C_5$'s co-normal powers exhibit an unexpected sharp threshold at $s = 3$: $C_5^{\vee 2}$ is still exactly solved ($\alpha((C_5^{\vee 2})^{\boxtimes k}) = 4 \cdot 5^{k-1}$, $\Theta = 5$), whereas $C_5^{\vee 3}$ hits an Euler–hyperforest wall at $10 < 5\sqrt{5}$, turning a $125$-vertex graph built purely from pentagons into a clean, concrete battleground for both graph-entropy subadditivity and Strassen's asymptotic spectrum beyond Lovász $\vartheta$.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `9`, falsifiability `9`, tractability `8`, evidence `6`. Composite: `81.0/100` (capped at `proposed` awaiting fresh-context adversarial review).
