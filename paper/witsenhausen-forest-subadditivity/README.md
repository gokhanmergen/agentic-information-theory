# Forest-Factorized Colorings, Strong-Square Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate

This directory contains a self-contained LaTeX manuscript (`main.tex`, `references.bib`, `main.pdf`) studying the subadditivity of both Witsenhausen's unweighted zero-error rate $R_0(F \cup G)$ and Körner's probabilistic complementary graph entropy $\bar{H}(F \cup G, P)$ (Simonyi 2001, §7.4) under graph union (`problems/graph-entropy-subadditivity.md`).

**Plain-language summary:** When a decoder cannot distinguish certain pairs of source symbols, the minimum zero-error description rate is captured by Witsenhausen's rate $R_0$ (fixed-length) or Körner's complementary graph entropy $\bar{H}$ (probabilistic, Simonyi 2001 §7.4), and this paper asks whether combining two sources of confusion (taking the union of two graphs) can cost more than the sum of their separate rates. It does not settle either question in general, but develops a forest-factorized coloring theory that proves Körner's $\bar{H}$-subadditivity whenever at least one of the two graphs is perfect (extending Marton's 1993 "both perfect" case), resolves $R_0$-subadditivity for one-sided $\chi_f$-tight and strong-square-tight pairs, computes exact independence numbers for all powers of $C_5 *_{\mathrm{OR}} C_5$, and proves barriers showing where coordinate-factorized forest constructions must stop, leaving the triple OR-power of the 5-cycle as the sharpest open test case for $R_0$. The manuscript is AI-generated (Gemini 4 Neon), independently audited by a second AI system (Claude Opus 5.5; pre-revision audit preserved in `REVIEW.md`), and revised to close the Theorem 6(a) projection gap (restricting to coordinate-factorized $s$-partite forest codes with an explicit counterexample for cross-factor blowups), highlight the one-sided perfect-graph $\bar{H}$ corollary, and align framing across $R_0$ and $\bar{H}$; it is checked computationally in Python (no Lean formalization) and has not yet undergone human expert peer review.

## Main Results

1. **Exact Berge-Hyperforest Characterization (Theorem 1):** For $s \ge 2$ graphs with private edges, block-factorized independent sets in $(G_1 \cup \dots \cup G_s)^{\boxtimes K}$ are universally independent if and only if the incidence bipartite graph of the coordinate partitions is acyclic (a Berge hyperforest).
2. **Euler--Forest Coloring & Capacity Bounds (Theorem 2):** For all finitely supported distributions $\alpha, \beta$ on $\mathbb{Z}_{\ge 1}$ satisfying $\sum_m \alpha_m/m + \sum_\ell \beta_\ell/\ell \ge 1$,
   - $R_0(F \cup G) \le \sum_m \alpha_m r_m(F) + \sum_\ell \beta_\ell r_\ell(G)$,
   - $\bar{H}(F \cup G, P) \le \sum_m \alpha_m r_m(F, P) + \sum_\ell \beta_\ell r_\ell(G, P)$,
   - $\Theta(G *_{\mathrm{OR}} H) \ge \prod_m \alpha(G^{\boxtimes m})^{\alpha_m/m} \prod_\ell \alpha(H^{\boxtimes \ell})^{\beta_\ell/\ell}$.
3. **New Subadditive Families for $R_0$ and $\bar{H}$, & Caterpillar Separation (Corollaries 1--3, Theorem 3):** Establishes elementary one-sided bounds yielding **Körner's $\bar{H}$-subadditivity whenever at least one of $F, G$ is perfect** (Corollary 2, extending Marton 1993) and $R_0$-subadditivity for one-sided $\chi_f$-tight pairs; resolves $R_0$-subadditivity for all strong-square-tight pairs (including $C_5$, all Paley graphs $P_q$, and all self-complementary vertex-transitive graphs) and $\bar{H}$-subadditivity for $m \le 2$-tight triples; and proves a strict mixed caterpillar separation on $\mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2) *_{\mathrm{OR}} C_5$.
4. **Exact All-Powers Formula & Finite-Block Violation (Theorems 4--5):** Proves $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for all $k \ge 1$ and shows finite-block submultiplicativity fails at every even $k = 2m$ by factor $\ge q/\alpha(G)^2$ (reaching $4.04$ for $P_{101}$ and $\ge 2 - o(1)$ asymptotically via Hanson--Petridis).
5. **Exponential Coordinate-Factorized Forest Ceiling on $C_5^{\vee s}$ (Theorem 6):** Proves every coordinate-factorized $s$-partite forest bound caps $\Theta(C_5^{\vee s})$ at $5 \cdot 2^{s-2}$ versus $5^{s/2}$ (with Remark 2 documenting why arbitrary cross-factor blown-up independent sets need not project onto independent sets of $C_5^{\boxtimes |B|}$), and every $2$-graph Euler--forest bound on $(C_5 *_{\mathrm{OR}} C_5) *_{\mathrm{OR}} C_5$ unconditionally caps $\Theta(C_5^{\vee 3})$ at $10 < 5\sqrt{5}$, isolating $C_5^{\vee 3}$ as the sharpest concrete test case for $R_0$-subadditivity.

## Contents

- `main.tex` — LaTeX manuscript (with self-contained TikZ figures).
- `references.bib` — BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Preserved independent AI audit record (Claude Opus 5.5, 2026-11-28) of the pre-revision manuscript.

## Building the PDF

```bash
cd paper/witsenhausen-forest-subadditivity
/opt/homebrew/bin/tectonic main.tex
```

## Computational Verification

Finite computations (staggered codes $S_k$, exact $\alpha(P_q)$ for $q \le 101$, exact $\alpha(F^{\boxtimes 2}) = 5$ for $F = \mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2)$, forest realization checks, and $C_5^{\vee 3}$ local optimality) are checked by:

```bash
.venv/bin/python3 attempts/graph-entropy-subadditivity/code/forest_subadditivity_verify.py
python3 attempts/graph-entropy-subadditivity/code/review_alpha_or_power_check.py
```
