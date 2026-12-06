# Forest-Factorized Colorings, Subadditivity, and Exact OR-Power Barriers for Witsenhausen's Zero-Error Rate and Complementary Graph Entropy

Standalone manuscript in *Transactions on Information Theory* format (`main.tex`, `references.bib`, `main.pdf`) developing a combinatorial theory of forest-factorized colorings, subadditivity results, and exact OR-power barriers for Witsenhausen's zero-error rate $R_0(G)$ and Körner's complementary graph entropy $\bar{H}(G, P)$ under graph edge union $F \cup G$.

**Plain-language summary:** When a decoder cannot distinguish certain pairs of source symbols, the minimum zero-error description rate is captured by Witsenhausen's unweighted rate $R_0$ (fixed-length) or Körner's complementary graph entropy $\bar{H}$ (probabilistic), and a longstanding open problem asks whether combining two sources of confusion (taking the edge union of two graphs) can cost more than the sum of their separate rates. This paper develops a forest-factorized coloring theory applying uniformly to both $R_0$ and $\bar{H}$: it recovers the known $\bar{H}$-subadditivity whenever at least one of the two graphs is perfect (Koulgi et al., 2001), resolves $R_0$-subadditivity for one-sided $\chi_f$-tight and strong-square-tight pairs (including all self-complementary vertex-transitive graphs), and exhibits a mixed caterpillar forest strictly outperforming all pure bounds on $\mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2) *_{\mathrm{OR}} C_5$. Specializing to the unweighted capacity setting, it computes exact independence numbers $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for all $k \ge 1$, proves systematic finite-block submultiplicativity violations, and establishes an exponential ceiling $5 \cdot 2^{s-2}$ on coordinate-factorized forest bounds for $C_5^{\vee s}$, isolating the triple OR-power $C_5^{\vee 3}$ as the sharpest concrete test case for $R_0$-subadditivity. The manuscript was prepared and reviewed by AI agents under human direction; status: Accepted as Full Paper (`t-it-ready`; coordinator Lean 4 replay verified 2026-12-05; see `REVIEW.md`). *(Post-acceptance note: on December 4, 2026, general $\bar{H}$-subadditivity was refuted in Lean on the $C_5^{\vee 3}$ test case isolated here; see `lean/InfoTheory/Solutions/GraphEntropySubadditivity.lean`.)*

## Main Results

1. **Exact Berge-Hyperforest Characterization (Theorem 1):** For $s \ge 2$ graphs with private edges, block-factorized independent sets in $(G_1 \cup \dots \cup G_s)^{\boxtimes K}$ are universally independent if and only if the incidence bipartite graph of the coordinate partitions is acyclic (a Berge hyperforest).
2. **Euler–Forest Coloring & Capacity Bounds (Theorem 2):** For all finitely supported distributions $\alpha, \beta$ on $\mathbb{Z}_{\ge 1}$ satisfying $\sum_m \alpha_m/m + \sum_\ell \beta_\ell/\ell \ge 1$,
   - $R_0(F \cup G) \le \sum_m \alpha_m r_m(F) + \sum_\ell \beta_\ell r_\ell(G)$,
   - $\bar{H}(F \cup G, P) \le \sum_m \alpha_m r_m(F, P) + \sum_\ell \beta_\ell r_\ell(G, P)$,
   - $\Theta(G *_{\mathrm{OR}} H) \ge \prod_m \alpha(G^{\boxtimes m})^{\alpha_m/m} \prod_\ell \alpha(H^{\boxtimes \ell})^{\beta_\ell/\ell}$.
3. **Subadditive Families for $R_0$ and $\bar{H}$, & Caterpillar Separation (Corollaries 1–3, Theorem 3):** Recovers Körner's $\bar{H}$-subadditivity whenever at least one of $F, G$ is perfect (Corollary 2, Koulgi et al. 2001) and $R_0$-subadditivity for one-sided $\chi_f$-tight pairs; resolves $R_0$-subadditivity for all strong-square-tight pairs (including $C_5$, all Paley graphs $P_q$, and all self-complementary vertex-transitive graphs) and $\bar{H}$-subadditivity for $m \le 2$-tight triples; and proves a strict mixed caterpillar separation on $\mathrm{Cay}(\mathbb{Z}_{13}, H_1 \cup H_2) *_{\mathrm{OR}} C_5$.
4. **Exact All-Powers Formula & Finite-Block Violation (Theorems 4–5):** Proves $\alpha((C_5 *_{\mathrm{OR}} C_5)^{\boxtimes k}) = 4 \cdot 5^{k-1}$ for all $k \ge 1$ and bounds the finite-block ratio below at every even $k = 2m$ by a factor $\ge q/\alpha(G)^2$ (a lower bound of $4.04$ for $P_{101}$ and $\ge 2 - o(1)$ asymptotically via Hanson–Petridis).
5. **Exponential Coordinate-Factorized Forest Ceiling on $C_5^{\vee s}$ (Theorem 6):** Proves every coordinate-factorized $s$-partite forest bound caps $\Theta(C_5^{\vee s})$ at $5 \cdot 2^{s-2}$ versus $5^{s/2}$ (with Remark 2 exhibiting the cross-factor blowup projection obstruction), and every $2$-graph Euler–forest bound on $(C_5 *_{\mathrm{OR}} C_5) *_{\mathrm{OR}} C_5$ unconditionally caps $\Theta(C_5^{\vee 3})$ at $10 < 5\sqrt{5}$, isolating $C_5^{\vee 3}$ as a sharp concrete test case for $R_0$-subadditivity.

## Contents

- `main.tex` — Standalone LaTeX manuscript (`IEEEtran` format) (with self-contained TikZ figures).
- `references.bib` — IEEEtran BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Editorial review status and revision record.

## Building the PDF

```bash
cd paper/witsenhausen-forest-subadditivity
/opt/homebrew/bin/tectonic -X compile main.tex
```
