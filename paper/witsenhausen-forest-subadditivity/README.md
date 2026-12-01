# Forest-Factorized Colorings, Strong-Square Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate

This directory contains a self-contained LaTeX manuscript (`main.tex`, `references.bib`, `main.pdf`) presenting our results on the subadditivity of Witsenhausen's zero-error rate $R_0(F \cup G)$ and complementary graph entropy $\bar{H}(F \cup G, P)$ under graph union (`problems/graph-entropy-subadditivity.md`).

**Plain-language summary:** When a decoder cannot distinguish certain pairs of source symbols, the minimum zero-error description rate is captured by a graph quantity called Witsenhausen's rate, and the paper asks whether combining two sources of confusion (taking the union of two graphs) can cost more than the sum of their separate rates, a question open since the work of Körner, Marton and Simonyi. It does not settle the question in general, but proves the expected inequality for two broad families of graph pairs using colorings built on forest-shaped block patterns, computes exact independence numbers for powers of a 25-vertex test graph, and shows where such forest constructions must stop, leaving the triple OR-power of the 5-cycle as the sharpest open test case. The manuscript is AI-generated and unrefereed (no Lean formalization; finite computations are checked by a Python script), and an internal review in REVIEW.md notes that the catalog problem has since been retargeted to the complementary graph entropy and that the ceiling for three or more graph factors (Theorem 6(a)) has an unproved step.

## Main Results

1. **Exact Berge-Hyperforest Characterization (Theorem 1):** For $s \ge 2$ graphs with private edges, block-factorized independent sets in $(G_1 \cup \dots \cup G_s)^{\boxtimes K}$ are universally independent if and only if the incidence bipartite graph of the coordinate partitions is acyclic (a Berge hyperforest).
2. **Euler--Forest Coloring & Capacity Bounds (Theorem 2):** For all finitely supported distributions $\alpha, \beta$ on $\mathbb{Z}_{\ge 1}$ satisfying $\sum_m \alpha_m/m + \sum_\ell \beta_\ell/\ell \ge 1$,
   - $R_0(F \cup G) \le \sum_m \alpha_m r_m(F) + \sum_\ell \beta_\ell r_\ell(G)$,
   - $\bar{H}(F \cup G, P) \le \sum_m \alpha_m r_m(F, P) + \sum_\ell \beta_\ell r_\ell(G, P)$,
   - $\Theta(G *_{\mathrm{OR}} H) \ge \prod_m \alpha(G^{\boxtimes m})^{\alpha_m/m} \prod_\ell \alpha(H^{\boxtimes \ell})^{\beta_\ell/\ell}$.
3. **New Subadditive Families & Caterpillar Separation (Corollaries 1--2, Theorem 3):** Resolves subadditivity for all one-sided $\chi_f$-tight pairs and all strong-square-tight pairs (including $C_5$, all Paley graphs $P_q$, and all self-complementary vertex-transitive graphs), and proves a strict mixed caterpillar separation on $\mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2) *_{\mathrm{OR}} C_5$.
4. **Exact All-Powers Formula & Finite-Block Violation (Theorems 4--5):** Proves $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for all $k \ge 1$ and shows finite-block submultiplicativity fails at every even $k = 2m$ by factor $\ge q/\alpha(G)^2$ (reaching $4.04$ for $P_{101}$ and $\ge 2 - o(1)$ asymptotically via Hanson--Petridis).
5. **Exponential Forest Ceiling on $C_5^{\vee s}$ (Theorem 6):** Proves every $s$-partite forest bound caps $\Theta(C_5^{\vee s})$ at $5 \cdot 2^{s-2}$ versus $5^{s/2}$, and every $2$-graph Euler--forest bound on $(C_5 *_{\mathrm{OR}} C_5) *_{\mathrm{OR}} C_5$ caps $\Theta(C_5^{\vee 3})$ at $10 < 5\sqrt{5}$, isolating $C_5^{\vee 3}$ as the sharpest concrete test case.

## Building the PDF

```bash
cd paper/witsenhausen-forest-subadditivity
/opt/homebrew/bin/tectonic main.tex
```

## Computational Verification

All finite computations (staggered codes $S_k$, exact $\alpha(P_q)$ for $q \le 101$, exact $\alpha(F^{\boxtimes 2}) = 5$ for $F = \mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$, forest realization checks, and $C_5^{\vee 3}$ local optimality) are verified by:

```bash
.venv/bin/python3 attempts/graph-entropy-subadditivity/code/forest_subadditivity_verify.py
```
