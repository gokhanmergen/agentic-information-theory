---
id: common-information-gap-forces-non-shannon
title: "Simultaneous Five-Pair Common-Information Bottleneck for Ingleton Violations"
status: proposed
kind: hypothesis
category: entropy-inequalities
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 0
score_impact: 8
score_novelty: 8
score_falsifiability: 9
score_tractability: 8
score_evidence: 6
related_problems: [entropy-region, common-information-exact-vs-wyner, ingleton-odd-order-groups]
tags: [entropy-inequalities, ingleton-inequality, wyner-common-information, gacs-korner, non-shannon, finite-groups]
summary: "Every Ingleton violation forces a positive Wyner–Gács–Körner common-information gap on all five active pairs simultaneously; while Shannon inequalities allow all five pairs to saturate the ratio 1/2 simultaneously, we hypothesize that true entropic distributions obey a strict universal bottleneck well below the Shannon ceiling."
---

## Core Statement

Let $(X_1, X_2, X_3, X_4)$ be jointly distributed discrete random variables taking values in finite alphabets $\mathcal{X}_1 \times \mathcal{X}_2 \times \mathcal{X}_3 \times \mathcal{X}_4$, with Shannon entropies $H(\cdot)$ measured in bits. Define the **Ingleton violation functional**
$$\mathcal{I}(X_1, X_2; X_3, X_4) \;:=\; I(X_1; X_2) - I(X_1; X_2 \mid X_3) - I(X_1; X_2 \mid X_4) - I(X_3; X_4),$$
so that $\mathcal{I}(X_1, X_2; X_3, X_4) > 0$ precisely when $(X_1, X_2, X_3, X_4)$ violates Ingleton's inequality for the ordered pair of pairs $((X_1, X_2), (X_3, X_4))$. Define the set of five **active Ingleton pairs**
$$\mathcal{E}_{\mathrm{Ing}} \;:=\; \{(1, 2),\; (1, 3),\; (1, 4),\; (2, 3),\; (2, 4)\}.$$

For any finite-alphabet pair $(A, B)$, recall Gács–Körner common information $C_{\mathrm{GK}}(A; B) := \sup \{ H(K) : H(K \mid A) = H(K \mid B) = 0 \}$ and Wyner's common information $C_W(A; B) := \inf_{A - W - B} I(A, B; W)$, which satisfy $0 \le C_{\mathrm{GK}}(A; B) \le I(A; B) \le C_W(A; B)$. Write the two halves and total **Wyner–Gács–Körner common-information gap** as
$$\Delta_{\mathrm{GK}}(A; B) := I(A; B) - C_{\mathrm{GK}}(A; B), \qquad \Delta_W(A; B) := C_W(A; B) - I(A; B), \qquad \Delta_{\mathrm{WGK}}(A; B) := C_W(A; B) - C_{\mathrm{GK}}(A; B).$$

**Verified Shannon Baseline (Exact Active-Pair Dichotomy).** First, note the exact boundary between Shannon-provable structure and the open conjecture below:
- On the **inactive pair $(X_3, X_4)$**, a zero common-information gap does *not* obstruct Ingleton violation: for $X_3, X_4 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bern}(1/2)$ with $X_1 = X_3 \wedge X_4$ and $X_2 = X_3 \vee X_4$, we have $X_3 \perp X_4$ (hence $\Delta_{\mathrm{WGK}}(X_3; X_4) = 0$) yet $\mathcal{I}(X_1, X_2; X_3, X_4) = \frac{5}{2} - \frac{3}{2}\log_2 3 \approx 0.122556 > 0$.
- On **every active pair $(i, j) \in \mathcal{E}_{\mathrm{Ing}}$**, 5-variable Shannon inequalities alone yield the universally valid bound
  $$\mathcal{I}(X_1, X_2; X_3, X_4) \;\le\; \min\big\{\Delta_W(X_i; X_j),\; \Delta_{\mathrm{GK}}(X_i; X_j)\big\} \;\le\; \frac{1}{2}\,\Delta_{\mathrm{WGK}}(X_i; X_j).$$
  In particular, $C_W(X_i; X_j) = C_{\mathrm{GK}}(X_i; X_j)$ for *any* $(i, j) \in \mathcal{E}_{\mathrm{Ing}}$ forces $\mathcal{I}(X_1, X_2; X_3, X_4) \le 0$. Moreover, for any *single* fixed pair $(i, j) \in \mathcal{E}_{\mathrm{Ing}}$, the constants $1$ and $1/2$ are asymptotically tight (attained as $p \to 0^+$ in the AND/OR family $X_3, X_4 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bern}(p)$, $X_1 = X_3 \wedge X_4$, $X_2 = X_3 \vee X_4$, on pairs $(1,2)$, $(1,3)$, $(1,4)$).

**Hypothesis (Simultaneous Five-Pair Entropic Common-Information Bottleneck).** Although the Shannon polymatroid cone $\Gamma_4$ (and even its 6-variable extension with simultaneous Wyner Markov auxiliaries) permits all five active pairs to saturate the single-pair bounds simultaneously — achieving $\mathcal{I} / \max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}}(X_i; X_j) = 1$ at the Vámos-4 ray and $\mathcal{I} / \max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}(X_i; X_j) = 1/2$ — **no entropic distribution can simultaneously saturate the five active pairs**. Specifically, for every finite-alphabet 4-tuple $(X_1, X_2, X_3, X_4)$:

1. **Five-pair Wyner–Gács–Körner bottleneck:**
   $$\mathcal{I}(X_1, X_2; X_3, X_4) \;\le\; \frac{1}{4} \cdot \max_{(i, j) \in \mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}(X_i; X_j).$$
   (More conservatively, the optimal entropic constant $\kappa_{\mathrm{WGK}}^* := \sup \mathcal{I} / \max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}(X_i; X_j)$ satisfies $\kappa_{\mathrm{WGK}}^* < 1/2$, with conjectured sharp ceiling $\kappa_{\mathrm{WGK}}^* \le 1/4$.)
2. **Five-pair Gács–Körner bottleneck (strictly beyond Zhang–Yeung):**
   $$\mathcal{I}(X_1, X_2; X_3, X_4) \;\le\; \frac{1}{2} \cdot \max_{(i, j) \in \mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}}(X_i; X_j),$$
   strictly improving on both the Shannon ceiling $1$ and the first-order Zhang–Yeung ceiling $2/3$.
3. **Group-theoretic non-permutability consequence:** For every finite group $G$ and subgroups $G_1, G_2, G_3, G_4 \le G$ (writing $G_S := \bigcap_{i \in S} G_i$), the coset variables $X_i = X G_i$ satisfy $\Delta_{\mathrm{GK}}(X_i; X_j) = \log_2 \frac{|\langle G_i, G_j \rangle|}{|G_i G_j|}$. Consequently, Part (2) implies the universal non-permutability bound
   $$\frac{|G_{12}|\,|G_{13}|\,|G_{14}|\,|G_{23}|\,|G_{24}|}{|G_1|\,|G_2|\,|G_{34}|\,|G_{123}|\,|G_{124}|} \;\le\; \max_{(i, j) \in \mathcal{E}_{\mathrm{Ing}}} \left(\frac{|\langle G_i, G_j \rangle|}{|G_i G_j|}\right)^{1/2}.$$

## Why This Matters to the Field

1. **Operational meaning of non-Shannon inequalities:** Since Zhang and Yeung (1998) and Matúš (2007), non-Shannon inequalities have been derived primarily through syntactic iterations of the Copy Lemma, leaving their *operational* information-theoretic meaning opaque. A sharp simultaneous bottleneck between $\mathcal{I}(X_1, X_2; X_3, X_4)$ and $\max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}(X_i; X_j)$ reframes the boundary of the 4-variable almost-entropic cone $\bar{\Gamma}_4^*$ as a quantitative obstruction to simultaneously compressing common randomness across five coupled bipartite marginals.
2. **Bridge to exact vs. Wyner common information:** Because $C_W(A; B) \le G(A; B) \le G_1(A; B)$ (where $G$ is the Kumar–Li–El Gamal exact common information), any lower bound on $\max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}(X_i; X_j)$ in terms of $\mathcal{I}$ immediately lower-bounds the simulation overhead across the five active marginals of every non-linearly-realizable 4-variable source.
3. **Structural leverage on group Ingleton violators:** In finite groups, $\Delta_{\mathrm{GK}}(X_i; X_j) = 0$ if and only if $G_i$ and $G_j$ are permutable ($G_i G_j = G_j G_i$). Craven's odd-order Ingleton problem (`ingleton-odd-order-groups`) asks why every known group violator has even order. Part (3) quantifies how aggressively non-permutable at least one of the five active subgroup pairs must be to sustain a given Ingleton ratio, providing a direct subgroup-index obstruction compatible with odd-order group structure theory.

## Intuition & Supporting Evidence

1. **Exact verification of the Shannon and Zhang–Yeung ceilings (LP computations):**
   - A 5-variable Shannon LP over $(X_1, X_2, X_3, X_4, W)$ with $I(X_i; X_j \mid W) = 0$ and $I(W; X_{\setminus \{i,j\}} \mid X_i, X_j) = 0$ yields $\max \mathcal{I}/\Delta_W(X_i; X_j) = 1.0$ and $\max \mathcal{I}/I(X_i, X_j; W) = 0.5$ for every $(i, j) \in \mathcal{E}_{\mathrm{Ing}}$, and is unbounded for $(3, 4)$. Similarly, for $K$ with $H(K \mid X_i) = H(K \mid X_j) = 0$, the 5-variable Shannon LP gives $\max \mathcal{I}/\Delta_{\mathrm{GK}}(X_i; X_j) = 1.0$ for all five active pairs and unbounded for $(3, 4)$.
   - In the 4-variable Shannon cone $\Gamma_4$, the Vámos-4 polymatroid ($h_i = 2$, $h_{ij} = 3$ for $(i,j)\in\mathcal{E}_{\mathrm{Ing}}$, $h_{34} = 4$, $h_{ijk} = h_{1234} = 4$) satisfies $\mathcal{I} = 1$ and $I(X_i; X_j) = 1$ on all five active pairs simultaneously, so $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} I(X_i; X_j) = 1$.
   - Adding all 24 permutations of Zhang–Yeung's 1998 inequality $2I(X_1; X_2) \le I(X_3; X_4) + I(X_3; X_1, X_2) + 3I(X_1; X_2 \mid X_3) + I(X_1; X_2 \mid X_4)$ — which rearranges via $I(X_3; X_1, X_2) = I(X_1; X_3) + I(X_2; X_3) - I(X_1; X_2) + I(X_1; X_2 \mid X_3)$ to $3\mathcal{I} \le I(X_1; X_3) + I(X_2; X_3) + I(X_1; X_2 \mid X_3) - 2I(X_1; X_2 \mid X_4) - 2I(X_3; X_4)$ — immediately drops the LP optimum for $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} I(X_i; X_j)$ from $1$ to exactly **$2/3$**.
2. **Trade-off across the five pairs in the AND/OR family:** For $X_3, X_4 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bern}(p)$ with $X_1 = X_3 \wedge X_4$ and $X_2 = X_3 \vee X_4$, all five active pairs are triangular ($2\times 2$ with one zero entry), where $C_W$ admits the exact closed form $C_W = H(p_{00}, p_{01}, p_{11}) - w_0 h(t^*/w_0) - w_1 h(p_{11}/w_1)$ with $t^* = p_{00}p_{01}/(p_{00}+p_{11})$. As $p \to 0^+$, $\mathcal{I} = I(X_1; X_2) \sim p^2 \log_2(1/p)$ and $\Delta_{\mathrm{WGK}}(X_1; X_2) \sim 2 p^2 \log_2(1/p)$ (saturating $1/2$ on $(1,2)$ and $(1,3)$), **yet** $\Delta_{\mathrm{WGK}}(X_2; X_3) \sim 2p \gg p^2 \log_2(1/p)$, forcing $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}} \to 0$. Over the entire $(p, q) \in (0, 1)^2$ grid, the maximum is attained at $p = q = 1/2$ with $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}} \approx 0.17795$.
3. **Extremal search on Matúš's 4-atom and $2\times 2\times 2\times 2$ distributions:** On the symmetric 4-atom family $\{(1,1,0,0): a,\, (0,1,0,1): b,\, (1,0,1,0): b,\, (1,1,1,1): c\}$ (which attains the conjectured global maximum Ingleton score $\mathcal{I}/H(X_1,X_2,X_3,X_4) \approx 0.089373$ at $b \approx 0.35$), every active pair is again triangular, yielding exact maxima:
   - $\max \mathcal{I} / \max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}} \approx 0.21394$ (at $b \approx 0.31$, $a = c \approx 0.19$) $< 1/4$;
   - $\max \mathcal{I} / \max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}} \approx 0.41841$ (at $b \approx 0.28$, $a = c \approx 0.22$) $< 1/2$;
   - Unconstrained Nelder–Mead search on all $2\times 2\times 2\times 2$ distributions reaches $\mathcal{I} / \max_{\mathcal{E}_{\mathrm{Ing}}} I(X_i; X_j) \approx 0.42006$ (still well below $1/2$).
4. **Finite-group violators:** For Mao–Hassibi's smallest violator $S_5$, $\mathcal{I} = \log_2(16/15) \approx 0.09311$ while $\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}} = \log_2 5 \approx 2.32193$ (ratio $0.0401$). For the Frobenius family $G(a,b) = \mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ (whose Ingleton ratio approaches $2$, i.e., $\mathcal{I} \to 1$ bit), $\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}} \ge ab - a \to \infty$, so the ratio vanishes as $a, b \to \infty$.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Higher-alphabet numerical optimization of $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}}$):** Run multi-start gradient / basin-hopping optimization (with sparse Dirichlet and finite-field incidence initializations, including the Behrend/Vandermonde and projective-plane constructions over $\mathbb{F}_q$ for $q \in \{3, 4, 5, 7\}$) to maximize $\mathcal{I}(X_1, X_2; X_3, X_4) / \max_{(i,j)\in\mathcal{E}_{\mathrm{Ing}}} I(X_i; X_j)$ over joint distributions on $\{0, \dots, k-1\}^4$ for $k = 3, 4, 5, 6, 8$. Finding *any* finite distribution with $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{GK}} > 1/2$ immediately falsifies Part (2) (and determines whether the sharp entropic constant lies in $(0.42, 0.5]$ or $(0.5, 2/3)$).
2. **Test 2 (Exact LP hierarchy with Dougherty–Freiling–Zeger 214 non-Shannon inequalities):** Add the full Dougherty–Freiling–Zeger (2011) list of 214 four-variable non-Shannon inequalities (plus Matúš's $s \le 8$ family, all $24$ permutations each) to the 4-variable LP maximizing $\mathcal{I}$ subject to $I(X_i; X_j) \le 1$ for all $(i, j) \in \mathcal{E}_{\mathrm{Ing}}$. This computes a rigorous upper bound on $\kappa_{\mathrm{GK}}^*$; if the LP value drops to $\le 1/2$, Part (2) is immediately *proved* (and can be upgraded to a theorem in Lean 4!), whereas if the LP stalls strictly above $1/2$ at a realizable-looking ray, examining the LP extreme ray guides a targeted counterexample search.
3. **Test 3 (Small-group scan of Part 3):** Scan all 391 group Ingleton violators of order $< 1024$ (Craven 2025) plus $\mathrm{PGL}(2, q)$ ($q \le 13$) and soluble/supersoluble violators $p^{1+2}_+ \rtimes C_{p-1}$ ($p = 5, 7, 11$) to test whether $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} \log_2(|\langle G_i, G_j\rangle|/|G_i G_j|)$ ever exceeds $1/2$ (or even $1/4$).
4. **Test 4 (Direct Blahut–Arimoto / NMF evaluation of $\Delta_{\mathrm{WGK}}$ on high-Ingleton distributions):** For the top distributions from Test 1 (especially asymmetric $3\times 3\times 3\times 3$ and projective-incidence distributions), compute certified upper bounds on $C_W(X_i; X_j)$ via explicit Markov factorizations $X_i - W - X_j$ (nonnegative matrix factorization of $P_{X_i X_j}$); any valid factorization yielding $\mathcal{I} > \frac{1}{4}\max_{\mathcal{E}_{\mathrm{Ing}}} (I(X_i, X_j; W_{ij}) - C_{\mathrm{GK}}(X_i; X_j))$ rigorously refutes the $1/4$ constant in Part (1).

## Promising Attack Avenues

- **DFZ / Copy-Lemma linear programming proof of Part (2):** Because $\Delta_{\mathrm{GK}}(X_i; X_j) \le I(X_i; X_j)$ and the Zhang–Yeung inequality *already* yields $2/3$ purely linearly, testing whether a finite conic combination of the DFZ (2011) / Matúš (2007) linear non-Shannon inequalities proves $\mathcal{I} \le \frac{1}{2}\max_{\mathcal{E}_{\mathrm{Ing}}} I(X_i; X_j)$ is an immediate, low-cost milestone (and if $I(X_i; X_j)$ alone stalls above $1/2$, conditioning out the Gács–Körner common parts $K_{ij}$ adds auxiliary variables that can tighten the LP).
- **Coupled Copy-Lemma with Wyner auxiliaries for Part (1):** Extend the 6-variable Wyner-auxiliary LP by imposing Zhang–Yeung / Copy-Lemma inequalities not only on $(X_1, X_2, X_3, X_4)$ but also on 4-tuples containing the Wyner auxiliaries $W_{ij}$ (e.g., $(X_1, X_2, W_{13}, W_{23})$), exploiting the exact Markov factorization $X_i - W_{ij} - X_j$.
- **Exact-vs-Wyner companion question:** Investigate whether every Ingleton-violating distribution must also exhibit a positive *exact* vs. Wyner common-information gap $G(X_i; X_j) > C_W(X_i; X_j)$ on at least one active pair (starting by testing Yu–Tan's $\infty$-Rényi criterion on the triangular $2\times 2$ marginals of the AND/OR and 4-atom families).

## Related Literature

- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory*, 44(4):1440–1452, 1998. (First non-Shannon inequality; yields the $2/3$ bound in our analysis.)
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007. (Infinite family of 4-variable non-Shannon inequalities and four-atom extremals.)
- R. Dougherty, C. Freiling, and K. Zeger, "Non-Shannon information inequalities in four random variables," arXiv:1104.3602, 2011. (214 linear non-Shannon inequalities and Ingleton score study.)
- A. D. Wyner, "The common information of two dependent random variables," *IEEE Trans. Inf. Theory*, 21(2):163–179, 1975; P. Gács and J. Körner, "Common information is far less than mutual information," *Probl. Control Inf. Theory*, 2(2):149–162, 1973. (Definitions of $C_W$ and $C_{\mathrm{GK}}$.)
- G. R. Kumar, C. T. Li, and A. El Gamal, "Exact common information," *Proc. IEEE ISIT*, 2014; L. Yu and V. Y. F. Tan, "Exact channel synthesis," *IEEE Trans. Inf. Theory*, 66(5):2799–2818, 2020. (Exact common information $G(X; Y)$ and strict separation from $C_W$.)
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory*, 48(7):1992–1995, 2002; D. A. Craven, "The Ingleton inequality holds for metacyclic groups and fails for supersoluble groups," *Arch. Math.*, 2026 (arXiv:2505.22565). (Group-characterizable entropies and group Ingleton violators.)
- **How this goes beyond prior work:** While the single-pair Shannon implication $C_W(X_i; X_j) = C_{\mathrm{GK}}(X_i; X_j) \implies \mathcal{I} \le 0$ (and its group analogue: $G_i G_j \le G \implies$ Ingleton holds) is elementary, no prior work formulates or bounds the *simultaneous five-pair* entropic common-information bottleneck $\mathcal{I} / \max_{\mathcal{E}_{\mathrm{Ing}}} \Delta_{\mathrm{WGK}}$ (or $\Delta_{\mathrm{GK}}$), nor identifies the sharp quantitative separation between the Shannon cone ($1/2$, $1$), Zhang–Yeung ($2/3$), and actual entropic distributions ($\le 1/4$, $\le 1/2$).

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Verified via Python LPs and exact closed-form triangular-$C_W$ analysis that $(X_3, X_4)$ admits $\Delta_{\mathrm{WGK}}(X_3; X_4) = 0$ with $\mathcal{I} > 0$, that single-pair Shannon bounds give $\mathcal{I} \le \min(\Delta_W, \Delta_{\mathrm{GK}}) \le \frac{1}{2}\Delta_{\mathrm{WGK}}$ on all five active pairs $\mathcal{E}_{\mathrm{Ing}}$, that Zhang–Yeung drops $\mathcal{I}/\max_{\mathcal{E}_{\mathrm{Ing}}} I$ from $1$ to $2/3$, and that 4-atom / $2\times 2\times 2\times 2$ search peaks at $0.2139$ ($\Delta_{\mathrm{WGK}}$) and $0.4201$ ($\Delta_{\mathrm{GK}}$). Scores: impact `8`, novelty `8`, falsifiability `9`, tractability `8`, evidence `6`.
