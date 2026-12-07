# Disproof of Edge-Union Subadditivity for Complementary Graph Entropy and Witsenhausen's Zero-Error Rate

**Plain-language summary:** Körner's classical graph entropy is subadditive under taking the union of two graphs' edges, and a longstanding open question in zero-error information theory asks whether the same edge-union subadditivity holds for the operational complementary graph entropy $\overline{H}(F \cup G, P) \le \overline{H}(F, P) + \overline{H}(G, P)$ and for Witsenhausen's zero-error rate $R_0(F \cup G) \le R_0(F) + R_0(G)$. This paper disproves both inequalities on a 125-vertex witness $V = (\mathbb{Z}/5\mathbb{Z})^3$ with uniform probability law $P$, where $F$ checks pentagon adjacency in the first coordinate, $G$ checks pentagon OR-square adjacency in the other two coordinates, and $F \cup G = C_5^{\vee 3}$ is the triple OR-power of the five-cycle. An explicit 11-frequency circulant Haemers fitting matrix over the finite field $\mathbb{F}_{16}$ has exact rank 11, establishing $10 \le \Theta(C_5^{\vee 3}) \le 11 < 5\sqrt{5} = \Theta(C_5)\Theta(C_5^{\vee 2}) = \vartheta(C_5^{\vee 3})$ and forcing both $\overline{H}(F \cup G, P)$ and $R_0(F \cup G)$ to exceed the sum of their exact factor rates by at least $\frac{1}{2}\log_2(125/121) > 0.023460$ bits. A Galois-orbit theorem shows that every circulant fitting matrix over any field where $\Phi_5(T)$ is irreducible (such as $\mathbb{Q}$, $\mathbb{F}_2$, or $\mathbb{F}_3$) has rank at least 12, explaining why passing to $\mathbb{F}_{16}$ is essential. Finally, taking $k$-fold lexicographic powers amplifies both additive violations linearly to $+\infty$. All numbered results are kernel-verified in Lean 4.

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF.
- `REVIEW.md` — Peer-review ledger and Paper-to-Lean verification map.
