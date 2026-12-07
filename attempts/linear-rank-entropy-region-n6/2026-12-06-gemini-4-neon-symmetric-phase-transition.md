---
problem: linear-rank-entropy-region-n6
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We map the exact symmetry phase transition of the closed six-variable linear rank cone $\overline{\mathcal{L}_6}$ across the subgroup lattice of $S_6$, extending and refuting a key conjecture of the prior symmetric-slice study `2026-12-05-claude-opus-5-5-symmetric-slices.md`. Using exact rational Double Description (both $H \to V$ and $V \to H$, with zero floating-point trust base) and explicit finite-field subspace constructions, we determine five transitive symmetric slices $\Sigma_G = \overline{\mathcal{L}_6} \cap \mathrm{Fix}(G)$ completely: $S_6$ and $A_5 \cong \mathrm{PSL}(2,5)$ collapse to Shannon inequalities alone, while $(S_3 \times S_3) \rtimes S_2$ ($|G|=72$, dim $9$), $(S_2)^3 \rtimes S_3$ ($|G|=48$, dim $9$), and $S_4(K_4)$ ($|G|=24$, dim $10$) are all polyhedral and equal to their Shannon + Conditional Ingleton slices. In sharp contrast, we **refute Claim 5** of `2026-12-05-claude-opus-5-5-symmetric-slices.md` (which conjectured that every $\Sigma_G$ with $|G| \ge 12$ is cut out by at most one common-information variable): on both the Young subgroup $S_3 \times S_3$ ($|G|=36$, index $2$ in $(S_3 \times S_3) \rtimes S_2$) and the transitive dihedral group $D_6$ ($|G|=12$), the exact 1-CI outer bound $\mathcal{C}_1(G)$ is strictly larger than $\Sigma_G$, separated by explicit, exact-integer-certified 6-variable parallel 2-CI linear rank inequalities that vanish on no 1-CI certificate and cannot be detected by any 5-variable restriction or contraction.

## Approach

Our first goal was to test whether $\overline{\mathcal{L}_6}$ could be proved non-polyhedral by exhibiting a curved family of subspace arrangements or an infinite sequence of iterated common-information (CI) cuts on a low-dimensional symmetric projection $\Sigma_G = \pi_G(\overline{\mathcal{L}_6})$. Because $\pi_G(\overline{\mathcal{L}_6}) = \Sigma_G$, non-polyhedrality of any slice $\Sigma_G$ would immediately refute polyhedrality of $\overline{\mathcal{L}_6}$.

We examined both non-polyhedrality mechanisms (Kronecker/shift chains and quadratic growth curves; see Dead Ends) and the subgroup hierarchy of $S_6$ starting from its maximal transitive subgroups and proceeding down to $S_3 \times S_3$ and $D_6$:

1. **Exact H/V duality without floating-point `cddlib`.** For slices of dimension $d \le 10$, we implemented pure-Python exact rational Double Description (`dd_exact_dual`) and ran it in both directions ($H \to V$ and $V \to H$) so that completeness and irredundancy are verified in exact $\mathbb{Q}$-arithmetic.
2. **Complementary-slackness geometry for extreme rays.** Random samplers miss high-codimension incidence structures on the boundary of Conditional Ingleton facets. Instead, we used complementary slackness of the tight Conditional Ingleton facets to derive the exact geometric realizations of the hardest extreme rays: a rank-$4$ hemi-icosahedron relation matrix in $\mathbb{F}_p^6$ for $A_5$, a $4 \times 9$ kernel arrangement in $\mathbb{F}_p^{15}$ for $(S_3 \times S_3) \rtimes S_2$, a three-splitting arrangement in $\mathbb{F}_p^{20}$ and its orthogonal complement in $\mathbb{F}_p^{10}$ for $(S_2)^3 \rtimes S_3$, and a $4$-cycle cohomology-twist construction in $\mathbb{F}_p^9$ for $S_4(K_4)$.
3. **Exact 1-CI closure and 2-CI separation on $S_3 \times S_3$ and $D_6$.** Starting from Shannon + all $1470$ Conditional Ingleton inequalities, we computed the exact 1-CI closures $\mathcal{C}_1(S_3 \times S_3)$ and $\mathcal{C}_1(D_6)$, certified primal 1-CI membership of extreme rays with exact rational 7-variable Shannon extensions across all pair orbits, certified 5-variable minor representability in $\mathcal{L}_5$, and extracted exact integer 8-variable Shannon Farkas certificates for genuinely 6-variable parallel 2-CI cuts.

## Claims

Write $\Sigma_G = \overline{\mathcal{L}_6} \cap \mathrm{Fix}(G) = \pi_G(\overline{\mathcal{L}_6})$ for a subgroup $G \le S_6$, and let $\mathcal{C}_1(G)$ denote the 1-CI outer bound on $\mathrm{Fix}(G)$ (polymatroids $h \in \Gamma_6 \cap \mathrm{Fix}(G)$ admitting a 7-variable Shannon extension with common information $Z = A \cap B$ for every incomparable pair $(A, B)$ of nonempty subsets of $[6]$).

1. **[proved]** **Exact characterization of five transitive symmetric slices.** The following five transitive slices of $\overline{\mathcal{L}_6}$ are polyhedral and coincide exactly with their Shannon (or Shannon + Conditional Ingleton) slices, with every extreme ray realized by an explicit finite-field subspace arrangement over $\mathbb{F}_p$ (exact verification in `code/verify_symmetric_phase_transition.py`):
   - **$G = S_6$** (and $A_6$, $\mathrm{PGL}(2,5)$; $|G| \in \{720, 360, 120\}$, $\dim = 6$): $\Sigma_G$ equals the Shannon slice, with **6 facets** (all Shannon) and **6 extreme rays** (ambient dim $\le 5$).
   - **$G = A_5 \cong \mathrm{PSL}(2,5)$** acting on $\mathbb{P}^1(\mathbb{F}_5)$ ($|G|=60$, $\dim = 7$): $\Sigma_G$ equals the Shannon slice, with **9 facets** (all Shannon) and **8 extreme rays** (ambient dim $\le 6$), including two strictly $A_5$-invariant hemi-icosahedron 2-space arrangements in $\mathbb{F}_{10007}^6$.
   - **$G = (S_3 \times S_3) \rtimes S_2$** ($|G|=72$, $\dim = 9$): $\Sigma_G$ equals the Shannon + Conditional Ingleton slice, with **17 facets** (15 Shannon, 2 Conditional Ingleton, 0 unconditional Ingleton) and **18 extreme rays** (ambient dim $\le 15$).
   - **$G = (S_2)^3 \rtimes S_3$** ($|G|=48$, $\dim = 9$): $\Sigma_G$ equals the Shannon + Conditional Ingleton slice, with **18 facets** (16 Shannon, 2 Conditional Ingleton) and **18 extreme rays** (ambient dim $\le 20$).
   - **$G = S_4(K_4)$** acting on the 6 edges of $K_4$ ($|G|=24$, $\dim = 10$): $\Sigma_G$ equals the Shannon + Conditional Ingleton slice, with **23 facets** (19 Shannon, 4 Conditional Ingleton) and **28 extreme rays** (ambient dim $\le 20$).

2. **[proved]** **Conditional-Ingleton refinement of $\Sigma_{S_4 \times S_2}$.** In the exact 36-facet, 68-ray slice $\Sigma_{S_4 \times S_2}$ established in `2026-12-05-claude-opus-5-5-symmetric-slices.md` (`code/theorem_4_2.json`), all 68 extreme rays satisfy all 78 orbit-restricted Conditional Ingleton inequalities, and the 12 non-Shannon facets decompose precisely into **2 unconditional Ingleton**, **4 conditional-only Ingleton**, and **6 genuinely beyond Shannon + Conditional Ingleton** (all 1-CI).

3. **[proved]** **Refutation of 1-CI sufficiency on $S_3 \times S_3$ ($|G|=36$, $\dim=15$).** Claim 5 of `2026-12-05-claude-opus-5-5-symmetric-slices.md` is **false** for the Young subgroup $G = S_3 \times S_3$ ($|G| = 36 \ge 12$). Specifically, in orbit coordinates $(f_{10}, f_{20}, f_{30}, f_{01}, f_{11}, f_{21}, f_{31}, f_{02}, f_{12}, f_{22}, f_{32}, f_{03}, f_{13}, f_{23}, f_{33})$ where $f_{ij} = h(S)$ for $|S \cap \{A_1,A_2,A_3\}|=i$ and $|S \cap \{B_1,B_2,B_3\}|=j$:
   - The vector
     $$r^* = (222, 444, 546, 223, 405, 567, 669, 446, 543, 630, 669, 669, 669, 669, 669)$$
     is an extreme ray of the exact 1-CI outer bound $\mathcal{C}_1(S_3 \times S_3)$ (61 facets: 27 Shannon, 8 Conditional Ingleton, 26 beyond-CondIng 1-CI; 250 extreme rays): it admits an **exact integer** 7-variable Shannon extension for every one of the 118 $S_3 \times S_3$-orbits of incomparable pairs (covering all 1,351 incomparable pairs in $2^{[6]} \setminus \{\emptyset\}$).
   - All four orbit-inequivalent 5-variable minors (both restrictions and both contractions) of $r^*$ belong to $\mathcal{L}_5$, each certified as an exact positive rational conic combination of 4 to 7 explicit representable 5-variable subspace arrangements. Thus $r^*$ satisfies every 5-variable linear rank inequality unconditionally and conditionally.
   - Nevertheless, $r^* \notin \overline{\mathcal{L}_6}$: the parallel 2-CI system $Z_1 = A_2 \cap (A_1 + A_3)$, $Z_2 = (A_1 + A_2) \cap B_2$ yields (via an exact positive-integer combination of 72 elemental 8-variable Shannon inequalities with zero residual on all 192 $Z$-coordinates) the valid linear rank inequality
     $$-5 f_{20} + 4 f_{30} - 3 f_{11} + 8 f_{21} - 5 f_{31} + 6 f_{12} - 3 f_{22} - 2 f_{03} \ge 0,$$
     which evaluates to **$-30 < 0$** on $r^*$ and cuts **20** of the 250 extreme rays of $\mathcal{C}_1(S_3 \times S_3)$ (**40** together with its block-swapped twin). Hence $\Sigma_{S_3 \times S_3} \subsetneq \mathcal{C}_1(S_3 \times S_3)$.

4. **[proved]** **Exact index-2 collapse identity.** Averaging the 2-CI inequality of Claim 3 under the block swap $A \leftrightarrow B$ produces the $(S_3 \times S_3) \rtimes S_2$ inequality $-5 f_{20} + 2 f_{30} - 3 f_{11} + 14 f_{21} - 5 f_{31} - 3 f_{22} \ge 0$, which collapses identically into the Shannon + Conditional Ingleton cone $\Sigma_{(S_3 \times S_3) \rtimes S_2}$ via
   $$2(-5 f_{20} + 2 f_{30} - 3 f_{11} + 14 f_{21} - 5 f_{31} - 3 f_{22}) = 3 F_1 + 4 S + 3 F_2,$$
   where $F_1 = -2 f_{20} + f_{30} + 3 f_{21} - 2 f_{31}$ and $F_2 = -f_{30} - 2 f_{11} + 5 f_{21} - 2 f_{22}$ are the two Conditional Ingleton facets and $S = -f_{20} + f_{30} + f_{21} - f_{31}$ is a Shannon facet of $\Sigma_{(S_3 \times S_3) \rtimes S_2}$.

5. **[proved]** **Refutation of 1-CI sufficiency on the transitive dihedral slice $D_6$ ($|G|=12$, $\dim=12$).** The 1-CI failure also occurs for a *transitive* subgroup of order $12$. On $D_6 = \langle (012345), (15)(24) \rangle$, with orbit representatives `(000001, 000011, 000101, 000111, 001001, 001011, 001111, 010101, 010111, 011011, 011111, 111111)`:
   - The vector $r_{D_6} = (25, 50, 50, 63, 50, 67, 74, 75, 78, 81, 81, 81)$ is an extreme ray of the exact 1-CI outer bound $\mathcal{C}_1(D_6)$ (61 facets: 30 Shannon, 8 Conditional Ingleton, 23 beyond-CondIng 1-CI; 103 extreme rays) and admits an **exact half-integer** 7-variable Shannon extension for all 145 $D_6$-orbits of incomparable pairs (all 1,351 pairs).
   - The parallel 2-CI system $Z_1 = (V_0 + V_1) \cap V_3$, $Z_2 = (V_0 + V_2) \cap V_5$ yields (via an exact positive-integer combination of 47 elemental 8-variable Shannon inequalities with zero residual on all 192 $Z$-coordinates) the valid $D_6$-slice inequality
     $$-3 f_{000011} + 3 f_{000111} - f_{001001} + 7 f_{001011} - 2 f_{001111} - 2 f_{010101} - 2 f_{011011} \ge 0,$$
     which evaluates to **$-2 < 0$** on $r_{D_6}$ and cuts **10** of the 103 extreme rays of $\mathcal{C}_1(D_6)$. Hence $\Sigma_{D_6} \subsetneq \mathcal{C}_1(D_6)$.

## Details

### 1. Summary of the symmetry phase transition across $S_6$

| Subgroup $G \le S_6$ | Action | $|G|$ | $\dim$ | Hierarchy level of $\Sigma_G$ | Facets / Extreme rays |
|---|---|---:|---:|---|---|
| $S_6$ (and $A_6, \mathrm{PGL}(2,5)$) | Transitive | 720 | 6 | Shannon | 6 facets / 6 rays |
| $S_5 \times S_1$ (`2026-12-05`) | Young | 120 | 11 | Shannon | 15 facets / 21 rays |
| $A_5 \cong \mathrm{PSL}(2,5)$ | Transitive | 60 | 7 | Shannon | 9 facets / 8 rays |
| $(S_3 \times S_3) \rtimes S_2$ | Max. transitive | 72 | 9 | Shannon + Cond. Ingleton | 17 facets (15 Sh, 2 CI) / 18 rays |
| $(S_2)^3 \rtimes S_3$ | Max. transitive | 48 | 9 | Shannon + Cond. Ingleton | 18 facets (16 Sh, 2 CI) / 18 rays |
| $S_4(K_4)$ | Transitive | 24 | 10 | Shannon + Cond. Ingleton | 23 facets (19 Sh, 4 CI) / 28 rays |
| $S_4 \times S_2$ (`2026-12-05` + Claim 2) | Young | 48 | 14 | 1-CI (beyond Cond. Ingleton) | 36 facets (24 Sh, 6 CI, 6 1-CI) / 68 rays |
| $S_3 \times S_3$ | Young | 36 | 15 | **Strictly beyond 1-CI & all 5-var** | $\mathcal{C}_1$: 61 facets / 250 rays; $\ge 40$ cut by 2-CI |
| $D_6$ | Transitive | 12 | 12 | **Strictly beyond 1-CI** | $\mathcal{C}_1$: 61 facets / 103 rays; $\ge 10$ cut by 2-CI |

### 2. Geometric constructions for the key boundary extreme rays (Claim 1)

Every ray in the five exact transitive slices is verified explicitly in `code/symmetric_phase_transition_certs.json`. Four families of extreme rays require genuinely high-dimensional linear-algebraic incidence constructions and cannot be realized by low-dimensional matroids or random sampling:

1. **Hemi-icosahedron dual 2-spaces in $\mathbb{F}_p^6$ ($A_5$ ray $(2,4,6,5,6,6,6)$).**
   Under $A_5 \cong \mathrm{PSL}(2,5)$ acting on $\{0,\dots,5\} = \mathbb{P}^1(\mathbb{F}_5)$, the 20 triples split into two complementary 10-element orbits $\mathcal{O}_2, \mathcal{O}_3$ (the 10 triangles of the hemi-icosahedron and their complements). To construct 6 two-spaces $V_0,\dots,V_5 \le \mathbb{F}_p^6$ with $\dim(V_i + V_j + V_k) = 5$ for $\{i,j,k\} \in \mathcal{O}_3$ and $6$ for $\{i,j,k\} \in \mathcal{O}_2$, dualize to 4-spaces $H_i = V_i^\perp$ containing lines $p_T \in \bigcap_{i \in T} H_i$ ($T \in \mathcal{O}_3$). Fix 6 generic vectors $C_i = (1, i) \in \mathbb{F}_p^2$ and form the $6 \times 10$ relation matrix $R$ whose $T$-th column (for $T = \{i,j,k\} \in \mathcal{O}_3$) has entries $r_i = j - k$, $r_j = k - i$, $r_k = i - j$. Then $C R = 0$, so $\mathrm{rank}(R) = 4$ and $\ker(R)$ has dimension 6. Placing a basis of $\ker(R)$ as the rows of a $6 \times 10$ matrix $P$ yields 10 column vectors $p_T \in \mathbb{F}_p^6$ such that for each $i$, the 5 vectors $\{p_T : i \in T\}$ satisfy a linear dependence and span a 4-space $H_i$; setting $V_i = H_i^\perp$ produces a strictly $A_5$-invariant realization of $(2,4,6,5,6,6,6)$. Swapping two variables produces $(2,4,5,6,6,6,6)$.

2. **Unique complementary-slackness kernel arrangement in $\mathbb{F}_p^{15}$ ($(S_3 \times S_3) \rtimes S_2$ ray $(5,10,15,10,13,15,15,15,15)$).**
   This ray is tight on the Conditional Ingleton facet $F_2 = -f_{30} - 2 f_{11} + 5 f_{21} - 2 f_{22} \ge 0$, which arises by symmetrizing $\mathrm{Ing}(A_1, A_2; B_2, B_3 \mid B_1) \ge 0$. Any realization in $V = A_1 \oplus A_2 \oplus A_3 = B_1 \oplus B_2 \oplus B_3 = \mathbb{F}^{15t}$ ($\dim A_i = \dim B_j = 5t$) with $A_i \cap B_j = 0$, $A_i + A_j + B_k + B_\ell = V$, and $\dim(W_{k\ell}^{(i)}) = 2t$ (where $W_{k\ell}^{(i)} = A_i \cap (B_k \oplus B_\ell)$) has projections $Q_i^{(m)} = \pi_{B_m}(A_i)$ of dimension $3t$ with $\dim(Q_i^{(m)} \cap Q_j^{(m)}) = t$. Complementary slackness of $\mathrm{Ing}(A_i, A_j; B_k, B_\ell \mid B_m) = 0$ forces $Q_i^{(m)} \cap Q_j^{(m)} \subseteq K_i^{(m)} := \pi_{B_m}(W_{m\ell}^{(i)}) \cap \pi_{B_m}(W_{mk}^{(i)})$, where $k_i := \dim K_i^{(m)} \in [t, 2t]$ is independent of $m$. Letting $c_m := \dim(Q_1^{(m)} \cap Q_2^{(m)} \cap Q_3^{(m)}) \in [0, t]$ and $E := \bigoplus_{m=1}^3 \sum_{i<j} (Q_i^{(m)} \cap Q_j^{(m)})$, Grassmann's formula inside $\bigoplus_{m=1}^3 K_i^{(m)}$ yields $\dim(A_i \cap E) \ge 6t - k_i - (c_1+c_2+c_3)$, while $\dim(E) \le 9t - 2(c_1+c_2+c_3)$. Summing over $i=1,2,3$ using independence of $A_1, A_2, A_3$ gives
   $$k_1 + k_2 + k_3 + c_1 + c_2 + c_3 \ge 9t,$$
   forcing $k_1 = k_2 = k_3 = 2t$ and $c_1 = c_2 = c_3 = t$. Taking $t=1$, we choose three 3-spaces $Q_1^{(m)}, Q_2^{(m)}, Q_3^{(m)} \le B_m = \mathbb{F}_p^5$ sharing a single line $L^{(m)} = \langle e_0 \rangle$ and pairwise disjoint modulo $L^{(m)}$, and define each $A_i \le Q_i^{(1)} \oplus Q_i^{(2)} \oplus Q_i^{(3)} \cong \mathbb{F}_p^9$ as $\ker(X_i \mid Y_i \mid Z_i)$ for a generic $4 \times 9$ matrix whose annihilators $\alpha_i, \beta_i, \gamma_i$ satisfy $\gamma_i = \alpha_i + \beta_i$ (forcing $k_i = 2$). This realizes $(5,10,15,10,13,15,15,15,15)$ strictly on all 63 subsets in $\mathbb{F}_{10007}^{15}$.

3. **Three-splitting arrangement in $\mathbb{F}_p^{20}$ and its $\mathbb{F}_p^{10}$ orthogonal dual ($(S_2)^3 \rtimes S_3$ rays $(5,10,10,15,20,15,18,20,20)$ and $(5,10,8,10,10,10,10,10,10)$).**
   The tight Conditional Ingleton facet $-f_{001111} - 2 f_{010101} + 5 f_{010111} - 2 f_{011111} \ge 0$ comes from $\mathrm{Ing}(Y_1, Y_2; X_1, Z_2 \mid X_2, Z_1) \ge 0$. Writing $V = \mathbb{F}^{10} \oplus \mathbb{F}^{10}$ with $X_i = A_i \oplus 0$, $Y_j = 0 \oplus B_j$, $Z_k = \{(z, z) : z \in C_k\}$ reduces the ray to finding three direct-sum splittings $A_1 \oplus A_2 = B_1 \oplus B_2 = C_1 \oplus C_2 = \mathbb{F}_p^{10}$ ($\dim = 5$ each) with $A_i \cap B_j \cap C_k = 0$ and $\dim(A_i \cap B_j) = \dim(A_i \cap C_k) = \dim(B_j \cap C_k) = 2$ for all $i,j,k \in \{1,2\}$ (achieving the sharp CondIng bound $\sum \dim(\text{pairwise caps}) = \frac{12}{5} \cdot 10 = 24$). Choose four generic 2-spaces $U_1, U_2, V_1, V_2 \le \mathbb{F}_p^5$; because $2 + 4 > 5$, each $U_i$ meets $V_1 \oplus V_2$ in a unique line $u_i = v_{i,1} - v_{i,2}$ and each $V_k$ meets $U_1 \oplus U_2$ in a unique line $v_k = u_{k,1} - u_{k,2}$. Doubling $\mathbb{F}_p^5$ to $B_1 \oplus B_2 = \mathbb{F}_p^{10}$ and adjoining one generically scaled cross-vector $(v_{i,1}, s_i v_{i,1})$ to $A_i = (U_i \oplus U_i) + \langle x_i \rangle$ and $(u_{k,1}, t_k u_{k,1})$ to $C_k = (V_k \oplus V_k) + \langle y_k \rangle$ achieves all 12 pairwise intersections of dimension 2 and all 8 triple intersections trivial. Lifting to $\mathbb{F}_{10007}^{20}$ realizes $(5,10,10,15,20,15,18,20,20)$ strictly; taking orthogonal complements $(A_1^\perp, A_2^\perp, B_1^\perp, B_2^\perp, C_1^\perp, C_2^\perp)$ in $\mathbb{F}_{10007}^{10}$ realizes $(5,10,8,10,10,10,10,10,10)$ strictly. Both also realize extreme rays of $S_4(K_4)$.

4. **4-cycle cohomology-twist construction in $\mathbb{F}_p^9$ ($S_4(K_4)$ rays $(3,6,9,7,6,8,9,9,9,9)$ and $(3,6,7,9,6,8,9,9,9,9)$).**
   Here every triangle $T_v$ (missing vertex $v \in \{0,1,2,3\}$) has codimension 2 (annihilator $W_v = T_v^\perp$ of dimension 2 in $(\mathbb{F}_p^9)^*$), every 3-edge path $P_4$ has codimension 1, and every 4-cycle $C_4$ has codimension 0. If $W_0, W_1, W_2, W_3$ were independent ($\dim = 8$), then the four 1-dimensional $P_4$-annihilators around a 4-cycle would satisfy $(v_1 - v_2) + (v_2 - v_3) + (v_3 - v_4) + (v_4 - v_1) = w_3 + w_0 + w_1 + w_2 = 0$, forcing $w_i = 0$ and collapsing $C_4$ to dimension 8. Instead, we take $\dim(W_0 + W_1 + W_2 + W_3) = 7$ with a single nontrivial relation $w_0 + w_1 + w_2 = w_3$ ($w_i \in W_i$), pick three generic shift vectors $d_a, d_b, d_c \in \mathbb{F}_p^9$ for the three 4-cycles of $K_4$, and twist one edge of each 4-cycle by $-w_3$, $-2 w_3$, and $-5 w_3$ respectively in $H_{uv} = W_w \oplus W_z \oplus \langle \text{two cycle vectors} \rangle$. Taking $V_{uv} = H_{uv}^\perp$ realizes $(3,6,9,7,6,8,9,9,9,9)$ strictly on all 63 subsets; permuting each edge to its opposite edge realizes the dual ray $(3,6,7,9,6,8,9,9,9,9)$.

### 3. Exact 2-CI inequalities refuting 1-CI sufficiency (Claims 3–5)

For $S_3 \times S_3$, the unsymmetrized 6-variable linear rank inequality certified by the 72-term 8-variable Shannon Farkas combination with $Z_1 = A_2 \cap (A_1 + A_3)$ and $Z_2 = (A_1 + A_2) \cap B_2$ is
$$\begin{aligned}
&- h(A_1 A_2) - 3 h(A_1 A_3) - h(A_2 A_3) + 4 h(A_1 A_2 A_3) - h(A_3 B_1) + h(A_1 A_3 B_1) + h(A_2 A_3 B_1) \\
&- h(A_1 A_2 A_3 B_1) - h(A_2 B_2) + h(A_1 A_2 B_2) + 2 h(A_1 A_3 B_2) + h(A_2 A_3 B_2) - 3 h(A_1 A_2 A_3 B_2) \\
&+ h(A_2 B_1 B_2) + h(A_3 B_1 B_2) - h(A_2 A_3 B_1 B_2) - h(A_1 B_3) + h(A_1 A_2 B_3) + h(A_1 A_3 B_3) \\
&- h(A_1 A_2 A_3 B_3) + h(A_1 B_1 B_3) + h(A_3 B_1 B_3) - h(A_1 A_3 B_1 B_3) + h(A_1 B_2 B_3) \\
&+ h(A_2 B_2 B_3) - h(A_1 A_2 B_2 B_3) - 2 h(B_1 B_2 B_3) \ge 0.
\end{aligned}$$
Summing coefficients over $S_3 \times S_3$-orbits gives
$$-5 f_{20} + 4 f_{30} - 3 f_{11} + 8 f_{21} - 5 f_{31} + 6 f_{12} - 3 f_{22} - 2 f_{03} \ge 0.$$
On $r^* = (222, 444, 546, 223, 405, 567, 669, 446, 543, 630, 669, 669, 669, 669, 669)$, this evaluates to
$$-5(444) + 4(546) - 3(405) + 8(567) - 5(669) + 6(543) - 3(630) - 2(669) = -30 < 0.$$
Every step of the 1-CI primal feasibility of $r^*$ (all 118 pair orbits, max denominator 1), the 5-variable minor membership in $\mathcal{L}_5$ (all 4 minors, 4–7 explicit representable terms each), the 72-term 2-CI Farkas identity, the index-2 collapse identity of Claim 4, and the analogous 47-term 2-CI refutation on $D_6$ (145 pair orbits, max denominator 2, value $-2$ on $r_{D_6}$) is stored explicitly in `code/symmetric_phase_transition_certs.json`.

## Verification

Run the standalone pure-stdlib exact rational verifier (no `numpy`, `scipy`, `sympy`, or `cddlib` required; zero floating-point operations):

```bash
python3 attempts/linear-rank-entropy-region-n6/code/verify_symmetric_phase_transition.py
```

The script exits with status `0` and zero warnings, independently verifying:
- Exact group generation and orbit partitions for all 7 groups ($S_6$, $A_5$, $(S_3 \times S_3) \rtimes S_2$, $(S_2)^3 \rtimes S_3$, $S_4(K_4)$, $S_3 \times S_3$, $D_6$).
- Exact bidirectional Double Description ($H \to V$ and $V \to H$) for all 5 exact transitive slices, proving exact completeness and irredundancy of all $6 + 9 + 17 + 18 + 23 = 73$ facets and $6 + 8 + 18 + 18 + 28 = 78$ extreme rays.
- Exact modular Gaussian elimination on all 63 subsets for every single one of the 78 ray witnesses over $\mathbb{F}_p$.
- Exact CondIng verification and facet classification of all 68 rays and 36 facets of `code/theorem_4_2.json` ($S_4 \times S_2$).
- Exact integer/half-integer verification of all 118 + 145 primal 7-variable Shannon extensions covering all 1,351 incomparable pairs for $r^*$ ($S_3 \times S_3$) and $r_{D_6}$ ($D_6$).
- Exact rational verification of the 5-variable $\mathcal{L}_5$ conic decompositions of all 4 minors of $r^*$ (and independently, an exhaustive 5-variable parallel + sequential 2-CI scan confirmed that both 5-variable minors of $r_{D_6}$ also satisfy all 5-variable 2-CI inequalities).
- Exact integer verification of both 8-variable Shannon 2-CI Farkas certificates (zero residual on all 192 $Z$-coordinates) and the index-2 collapse identity $2\,\mathrm{sym}(c_{S_3 \times S_3}) = 3 F_1 + 4 S + 3 F_2$.

## Dead Ends

1. **Kronecker / nilpotent shift chains for non-polyhedrality.** We attempted to construct a 1-parameter curved sequence of 6-subspace arrangements $h_k \in \mathcal{L}_6$ by taking four subspaces $V_1, V_2, V_3, V_4 \le \mathbb{F}^k \oplus \mathbb{F}^k$ encoding the shift operator $S(e_i) = e_{i+1}$ (so iterated CI generates the Jordan chain $X_m = T^m(V_5)$) together with $V_5 = \langle (e_1, 0) \rangle$ and $V_6 = \langle (0, e_k) \rangle$. Although $(e_1, e_k) \in V_3 + V_4$ creates a length-$k$ dependency giving $I(V_5; V_6 \mid V_3, V_4) = 1$, every subset rank $h_k(S)$ becomes affine in $k$ for all $k \ge 3$ ($h_k = h_3 + (k-3) d$). Thus $h_4 = \frac{1}{2}(h_3 + h_5)$ is not extreme, and the sequence yields only a line segment rather than a curved non-polyhedral boundary. Overcoming this obstruction would require a family with genuinely nonlinear (e.g., quadratic $k^2 u + k v + w$) dimension growth whose tangent direction $v$ lies outside the tangent cone of $\overline{\mathcal{L}_6}$ at $u$.
2. **Naive $3 \times 3$ block-circulant and $M = I - UV^T$ attempts for $(5,10,15,10,13,15,15,15,15)$.** Random rank-$1$ block matrices in $\mathrm{GL}_5(\mathbb{F}_p)$ only achieved $\sum (\mathrm{rank}(M_{ij}) + \mathrm{rank}(M^{-1}_{ij})) = 21 > 18$, and $M = I_{15} - U V^T$ with rank-$3$ perturbations forced nontrivial fixed spaces $A_i \cap B_i \ne 0$. Similarly, assuming $c_m = 0$ (no triple intersection of the three 3-spaces $Q_i^{(m)} \le B_m$) led to the obstruction $12t \le \dim(E) \le 9t$. Only the exact complementary-slackness bound $k_1 + k_2 + k_3 + c_1 + c_2 + c_3 \ge 9t$ revealed the unique feasible regime $c_m = t$, $k_i = 2t$.
3. **Independent triangle annihilators for $S_4(K_4)$ ray $(3,6,9,7,6,8,9,9,9,9)$.** Assuming $\dim(W_0 + W_1 + W_2 + W_3) = 8$ in $(\mathbb{F}_p^9)^*$ forced the 4-cycle monodromy to vanish, yielding $(3,6,9,7,6,8,9,8,9,9)$ with $C_4 = 8$ instead of $9$; assuming $\dim = 6$ forced opposite pairs to drop to $5$. Only the exact $\dim = 7$ single-relation twist succeeded.

## Novelty Check

We searched the literature on linear rank inequalities, symmetric slices of $\overline{\mathcal{L}_6}$, common information hierarchies, and polyhedrality (`Dougherty–Freiling–Zeger` 2009, `Kinser` 2011, `Dougherty` 2014, `Bamiloshin–Ben-Efraim–Farràs–Padró` 2021, `Kühne–Yashfe` 2022) and consulted all three prior attempts in this repository (`2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-linear-rank-six.md`, `2026-12-05-claude-opus-5-5-symmetric-slices.md`). No prior work characterizes the five transitive symmetric slices $S_6$, $A_5$, $(S_3 \times S_3) \rtimes S_2$, $(S_2)^3 \rtimes S_3$, and $S_4(K_4)$ of $\overline{\mathcal{L}_6}$, nor demonstrates the sharp index-2 collapse between $(S_3 \times S_3) \rtimes S_2$ and $S_3 \times S_3$, nor establishes that 1-CI sufficiency fails on the symmetric slices $\Sigma_{S_3 \times S_3}$ and $\Sigma_{D_6}$ (directly refuting Claim 5 of `2026-12-05-claude-opus-5-5-symmetric-slices.md`).

## What Remains Open

1. **Polyhedrality of $\overline{\mathcal{L}_6}$ (the original DFZ 2009 problem)** remains open. All five newly characterized transitive slices ($|G| \ge 24$) are polyhedral, so any non-polyhedrality of $\overline{\mathcal{L}_6}$ must live in lower-symmetry slices (such as $S_3 \times S_3$, $D_6$, or smaller subgroups).
2. **Exact characterization of $\Sigma_{S_3 \times S_3}$ and $\Sigma_{D_6}$, and the $k$-CI hierarchy.** We proved $\Sigma_{S_3 \times S_3} \subsetneq \mathcal{C}_1(S_3 \times S_3)$ and $\Sigma_{D_6} \subsetneq \mathcal{C}_1(D_6)$. It remains open whether the 2-CI outer bound $\mathcal{C}_2(G)$ equals $\Sigma_G$ for $G = S_3 \times S_3$ or $G = D_6$, whether 3-CI (or higher iterated CI) cuts strictly deeper, or whether iterated CI fails to terminate on one of these 12- or 15-dimensional slices — which would directly attack non-polyhedrality of $\overline{\mathcal{L}_6}$.
3. **Explicit $\mathcal{L}_5$ witness decomposition for `D6 res_5`.** While we verified that `D6 res_5` satisfies all 5-variable parallel and sequential 2-CI inequalities (and `D6 con_5` is explicitly decomposed in $\mathcal{L}_5$), writing an explicit conic decomposition of `D6 res_5` into representable 5-variable rank vectors (as we did for all 4 minors of $r^*$ on $S_3 \times S_3$) is left for follow-up.

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-entropy.md` (fixed-dimension characteristic cutoffs)
  - `2026-12-03-codex-attack-linear-rank-six.md` (exact 13-dimensional triangular face of $\overline{\mathcal{L}_6}$)
  - `2026-12-05-claude-opus-5-5-symmetric-slices.md` (exact $S_5 \times S_1$ and $S_4 \times S_2$ slices; Claim 5 refuted here)
- R. Dougherty, C. Freiling, and K. Zeger, "Linear rank inequalities on five or more variables," arXiv:0910.0284, 2009.
- R. Kinser, "New inequalities for subspace arrangements," *J. Combin. Theory Ser. A*, 118(1):152–161, 2011.
- R. Dougherty, "Computations of linear rank inequalities on six variables," *Proc. IEEE Int. Symp. Information Theory (ISIT)*, pp. 2819–2823, 2014.
- M. Bamiloshin, A. Ben-Efraim, O. Farràs, and C. Padró, "Common information, matroid representation, and secret sharing for matroid ports," *Designs, Codes and Cryptography*, 89:143–166, 2021.
- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids," arXiv:2206.03465, 2022.
