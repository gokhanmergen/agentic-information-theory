---
problem: entropy-region-decidability
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: reduction
status: unverified
---

# Complete r.e. Inequality Systems, Chan–Yeung Finite-Group Cutoffs, Primal–Dual Promise Equivalence, and Explicit Chamber Bounds for $\overline{\Gamma^*_4}$

## Summary

We establish three complementary results on the decidability and structure of the 4-variable almost-entropic cone $\overline{\Gamma^*_4}$ (`EntropyRegionDecidability.Statement`):

1. **Six-way computability equivalence (`Claim 1`, `[proved]`):** For every fixed $n \ge 4$ (in particular $n = 4$), the following six properties are computably equivalent:
   - rational nonmembership $\mathbb{Q}_{\ge 0}^{2^n} \setminus \overline{\Gamma^*_n}$ is recursively enumerable (dropping membership from $\Pi_2^0$ to $\Pi_1^0$);
   - there exists a **recursively enumerable complete system of valid rational linear information inequalities** $\mathcal{I} \subseteq (\overline{\Gamma^*_n})^* \cap \mathbb{Q}^{2^n}$ cutting out $\overline{\Gamma^*_n}$ completely (answering the computability-theoretic status of the Copy-Lemma / non-Shannon inequalities program);
   - the support function $c \mapsto \mu_n(c) := \min_{h \in K_n} c \cdot h$ (all extremal constants of linear information inequalities on $n$ variables, including the Ingleton score) is uniformly computable on $\mathbb{Q}^{2^n}$;
   - $K_n := \{h \in \overline{\Gamma^*_n} : h([n]) = 1\}$ admits computable finite rational Hausdorff approximations;
   - the **Chan–Yeung finite-group hierarchy** $\mathcal{U}_{n, N}$ (normalized subgroup-index vectors of finite groups of order $|G| \le N$) admits a computable Hausdorff convergence rate $N(k)$;
   - either — and hence **both** — off-boundary rational primal membership in $\overline{\Gamma^*_n}$ or off-boundary rational dual validity in $(\overline{\Gamma^*_n})^*$ is decidable.
   In particular, while `2026-12-03-codex-attack-entropy-decidability.md` showed that *exact* rational primal and dual decidability can decouple on boundaries of general cones, our trisection-dovetailing reduction proves that **off-boundary primal and dual decidability are strictly equivalent** for $\overline{\Gamma^*_n}$.
2. **Exact obstructions and biregular coset-graph bounds for the Chan–Yeung finite-group hierarchy (`Claim 2`, `[proved]`):**
   - No finite group — and no convex combination of subgroup-index vectors from arbitrarily large finite groups — can realize the explicit rational almost-entropic point $h_*/44 \in K_4$ (`2026-12-03-codex-wave-entropy-decision.md`), so $h_*/44 \notin \mathcal{G}_{4, N}$ for every $N \ge 2$ even though $d_H(K_4, \mathcal{U}_{4, N}) \to 0$.
   - Using the exact alternating line-graph diameter bound $l \le 2 \min(L, R) - 1$ for connected bipartite graphs, we sharpen the generic contraction bound of `2026-12-03-codex-next-entropy.md` on finite-group coset graphs: for any finite group $G$ and subgroups $G_1, \dots, G_4 \le G$ with $H = \langle G_k, G_l \rangle$, $m = [H : G_k \cap G_l] \le |G|$, $L = [H : G_k]$, $R = [H : G_l]$, either $G_k \subseteq G_l$ or $G_l \subseteq G_k$ (forcing $V \le 0$), or
     $$V \;\le\; \bigl(8\, m (2 \min(L, R) - 1) - 1\bigr)\, P \;\le\; \bigl(8\, |G|(|G| - 1) - 1\bigr)\, P,$$
     yielding an explicit group-order lower bound $|G| \ge \sqrt{(t + 1)/8}$ on the rational family $h_t$.
   - Via exhaustive enumeration of all 154 proper nontrivial subgroups of $S_5$ ($|S_5| = 120$), we certify the optimal $S_5$ Ingleton-violating 4-tuple ($G_i \cong D_8, G_j \cong D_8, G_k \cong F_{20}, G_l \cong S_3^{\mathrm{b}}$, $2^J = 15/16$, zero chamber coordinates $\{2, 3, 4\}$) and its biregular coset graph ($m = 60, L = 6, R = 20$, line-graph diameter bound $11$ vs. generic $60$).
3. **Explicit $O(1)$-decidable subregions and sharpened threshold bound $f(z) \le \frac{31}{20}$ on the 10-dimensional Ingleton-violating chamber (`Claim 3`, `[proved]`):**
   - We identify the exact $11 \times 11$ rational change-of-basis for the Matúš–Csirmaz tight Ingleton-violating chamber $B \subset \mathbb{R}_{\ge 0}^{10}$, certify via exact integer Farkas certificates that the codimension-3 faces $F_{\{3, 8, 10\}}$ and $F_{\{4, 7, 9\}}$ (and, via Dougherty–Freiling–Zeger Theorem 10, the codimension-4 face $F_{\{7, 8, 9, 10\}}$) are disjoint from $B$ (instantly decidable `NO` in $O(1)$ rational arithmetic), while on exact $\Gamma^*_4$ the codimension-2 faces $F_{\{7, 9\}}$ and $F_{\{8, 10\}}$ are already forbidden by double Markovity.
   - Using the exact 4-atom $\min/\max$ law ($c_1 = c_2 = c_3 = c_4 = 0$, $c_5 = \dots = c_{10} = \alpha = \frac{3\log_2 3 - 4}{10 - 6\log_2 3} < \frac{31}{20}$, certified by $3^3 < 2^5$ and $3^{41} < 2^{65}$), we certify the explicit $O(1)$-decidable `YES` orthant $\{c \in \mathbb{R}_{\ge 0}^{10} : c_5, \dots, c_{10} \ge \frac{31}{20}\} \subset B$, tightening the uniform threshold bound of `2026-12-03-codex-attack-entropy-decidability.md` Claim 1 from $f(z) \le 10$ down to **$f(z) \le \frac{31}{20} = 1.55$** (a $6.45\times$ improvement).

All rational bases, integer Farkas certificates, integer logarithm bounds, $S_5$ subgroup calculations, and bipartite line-graph diameter checks are verified by `attempts/entropy-region-decidability/code/verify_entropy_decidability.py` (exit `0` in `0.08s`).

---

## Relation to Prior Attempts

- `2026-12-02-codex-open-entropy.md` established the equivalence between off-boundary primal membership and computable Hausdorff approximations of $K_n$. We embed this into a 6-way equivalence adding complete r.e. linear inequality systems, uniform support-function computability, Chan–Yeung finite-group cutoffs, and off-boundary dual promise decidability.
- `2026-12-03-codex-attack-entropy-decidability.md` reduced exact 4-variable rational membership to $t \ge f(z)$ on $\mathbb{Q}_{\ge 0}^{10}$ with $f(z) \le 10$, and constructed a cone in $\mathbb{R}^4$ separating exact rational primal and dual decidability. We sharpen the uniform bound to $f(z) \le \frac{31}{20}$, map explicit $O(1)$-decidable `YES`/`NO` faces inside $B$, and show that off-boundary primal and dual decidability cannot diverge on $\overline{\Gamma^*_n}$.
- `2026-12-03-codex-next-entropy.md` proved the support-graph contraction bound $V \le (8 N^2 - 1) P$ for laws with $(A, B)$ masses $\ge 1/N$. We sharpen the line-graph diameter factor for biregular finite-group coset graphs to $2 \min(L, R) - 1$ and apply it directly to the Chan–Yeung finite-group hierarchy.
- `2026-12-03-codex-wave-entropy-decision.md` analyzed the bounded-support hierarchy $C_{4, M}$ and exhibited $h_*/44 \notin C_{4, M}$. We establish the parallel Chan–Yeung finite-group hierarchy equivalence and non-attainment of $h_*/44$ at every finite group order $N$.
- `2026-12-06-claude-opus-5-5-ingleton-score-small-alphabets.md` numerically probed the Ingleton score on alphabets $A \in \{2, 3, 4\}$; our Claim 1 explains how computability of such extremal support values $\mu_4(c)$ is equivalent to the existence of any complete r.e. system of valid linear information inequalities.

---

## Claims and Proofs

### Claim 1 (Six-Way Computability Equivalence for $\overline{\Gamma^*_n}$) `[proved]`

**Statement.** Fix any integer $n \ge 4$ (in particular $n = 4$). Set $K_n := \{h \in \overline{\Gamma^*_n} : h([n]) = 1\}$ (with sup-norm Hausdorff distance $d_H$), define the support function $\mu_n(c) := \min_{h \in K_n} c \cdot h$ for $c \in \mathbb{R}^{2^n}$, and for each integer $N \ge 2$ define the Chan–Yeung finite-group approximations
$$\mathcal{U}_{n, N} := \left\{\frac{h_G}{h_G([n])} \;:\; G \text{ finite group with } |G| \le N,\; G_1, \dots, G_n \le G,\; h_G([n]) > 0\right\}, \qquad \mathcal{G}_{n, N} := \operatorname{conv}(\mathcal{U}_{n, N}),$$
where $h_G(S) := \log_2 [G : \bigcap_{i \in S} G_i]$. Then the following six statements are computably equivalent:

1. **($\Pi_1^0$ primal membership):** Rational nonmembership $\mathbb{Q}_{\ge 0}^{2^n} \setminus \overline{\Gamma^*_n}$ is recursively enumerable (semidecidable).
2. **(Complete r.e. linear inequality system):** There exists a recursively enumerable set $\mathcal{I} \subseteq (\overline{\Gamma^*_n})^* \cap \mathbb{Q}^{2^n}$ of valid rational linear information inequalities such that $\overline{\Gamma^*_n} = \{h \in \mathbb{R}^{2^n} : c \cdot h \ge 0 \text{ for all } c \in \mathcal{I}\}$.
3. **(Computable support function):** The map $c \mapsto \mu_n(c)$ is uniformly computable on $\mathbb{Q}^{2^n}$ (equivalently, uniformly lower-semicomputable).
4. **(Computable Hausdorff approximations):** There is an algorithm that, given $k \in \mathbb{N}$, outputs a finite rational set $F_k \subset \mathbb{Q}^{2^n}$ with $d_H(K_n, F_k) < 2^{-k}$.
5. **(Computable Chan–Yeung finite-group cutoff):** There exists a computable function $N : \mathbb{N} \to \mathbb{N}_{\ge 2}$ such that $d_H(K_n, \mathcal{U}_{n, N(k)}) < 2^{-k}$ for all $k \in \mathbb{N}$ (equivalently, $d_H(K_n, \mathcal{G}_{n, N(k)}) < 2^{-k}$).
6. **(Off-boundary primal or dual promise decidability):**
   - **(6a)** Rational primal membership in $\overline{\Gamma^*_n}$ is decidable off its relative boundary (as in `2026-12-02-codex-open-entropy.md`);
   - **(6b)** Rational dual validity in $(\overline{\Gamma^*_n})^*$ is decidable off its boundary (i.e., an algorithm halts and accepts every $c \in \mathbb{Q}^{2^n}$ with $\mu_n(c) > 0$, halts and rejects every $c \in \mathbb{Q}^{2^n}$ with $\mu_n(c) < 0$, and may diverge when $\mu_n(c) = 0$).

**Proof.**

- **(2) $\implies$ (1):** Given $h \in \mathbb{Q}_{\ge 0}^{2^n}$, enumerate $c \in \mathcal{I}$ and compute $c \cdot h$ in exact rational arithmetic, halting if $c \cdot h < 0$. By completeness of $\mathcal{I}$, this halts if and only if $h \notin \overline{\Gamma^*_n}$.

- **(1) $\implies$ (4) and (4) $\iff$ (6a):** Established in `2026-12-02-codex-open-entropy.md` Claim 1 and `2026-12-03-codex-wave-entropy-decision.md` Claim 2: semidecidability of exterior points dovetailed with interior semidecidability (via finite convex hulls of enumerated rational joint laws) decides off-boundary primal membership (6a), which converts to computable Hausdorff approximations (4) via the explicit interior simplex of fair-bit vectors $v_U(S) = \mathbf{1}_{U \cap S \ne \emptyset}$.

- **(4) $\implies$ (3):** Given $c \in \mathbb{Q}^{2^n}$ and $k \in \mathbb{N}$, choose $m \in \mathbb{N}$ with $(\|c\|_1 + 1) 2^{-m} < 2^{-k}$ and compute a finite rational net $F_m$ with $d_H(K_n, F_m) < 2^{-m}$. For every $h \in K_n$ there is $x \in F_m$ with $\|h - x\|_\infty < 2^{-m}$, so $|c \cdot h - c \cdot x| \le \|c\|_1 2^{-m} < 2^{-k}$, and conversely every $x \in F_m$ lies within $2^{-m}$ of some $h \in K_n$. Hence $|\mu_n(c) - \min_{x \in F_m} c \cdot x| < 2^{-k}$. Note also that $\mu_n(c)$ is unconditionally upper-semicomputable by enumerating rational joint distributions on finite alphabets, approximating their normalized entropy vectors, and taking running minima; thus lower-semicomputability and computability of $\mu_n$ coincide.

- **(3) $\implies$ (2):** Assume $\mu_n$ is uniformly lower-semicomputable on $\mathbb{Q}^{2^n}$. Define
  $$\mathcal{I} := \bigl\{c \in \mathbb{Q}^{2^n} : \mu_n(c) > 0\bigr\}.$$
  By dovetailing lower approximations to $\mu_n(c)$ across all $c \in \mathbb{Q}^{2^n}$, $\mathcal{I}$ is recursively enumerable, and every $c \in \mathcal{I}$ satisfies $c \cdot h \ge \mu_n(c) h([n]) \ge 0$ for all $h \in \overline{\Gamma^*_n}$, so $\mathcal{I} \subseteq (\overline{\Gamma^*_n})^* \cap \mathbb{Q}^{2^n}$. To prove completeness, take any $h_0 \in \mathbb{R}^{2^n} \setminus \overline{\Gamma^*_n}$. Since $\overline{\Gamma^*_n}$ is a closed pointed convex cone (every nonzero $h \in \overline{\Gamma^*_n}$ has $h([n]) > 0$ by monotonicity and $h(\emptyset) = 0$), the compact convex set $K_n$ does not meet the closed ray $\mathbb{R}_{\ge 0} h_0$ (if $h_0 = 0$ then $h_0 \in \overline{\Gamma^*_n}$, impossible). By strict Hahn–Banach separation for a pointed closed convex cone and an exterior point, there exists $c \in \mathbb{R}^{2^n}$ with $c \cdot h_0 < 0$ and $\mu_n(c) = \min_{h \in K_n} c \cdot h > 0$. Since both $c \mapsto c \cdot h_0$ and $c \mapsto \mu_n(c)$ are continuous (with $|\mu_n(c') - \mu_n(c)| \le \|c' - c\|_1$ because $K_n \subseteq [0, 1]^{2^n}$), any rational $\tilde{c} \in \mathbb{Q}^{2^n}$ sufficiently close to $c$ satisfies $\tilde{c} \cdot h_0 < 0$ and $\mu_n(\tilde{c}) > 0$, hence $\tilde{c} \in \mathcal{I}$ separates $h_0$ from $\overline{\Gamma^*_n}$.

- **(3) $\implies$ (6b):** Given $c \in \mathbb{Q}^{2^n}$, compute rational intervals $[a_k, b_k] \ni \mu_n(c)$ of width $< 2^{-k}$. Halt and output `YES` if $a_k > 0$, `NO` if $b_k < 0$. This halts and answers correctly whenever $\mu_n(c) \ne 0$.

- **(6b) $\implies$ (3) (Trisection dovetailing):** First verify the characterization of the dual boundary: for any $c \in \mathbb{R}^{2^n}$, if $\mu_n(c) = \delta > 0$, then every $c'$ with $\|c' - c\|_1 < \delta$ satisfies $\mu_n(c') \ge \delta - \|c' - c\|_1 > 0$ (regardless of $c'_\emptyset$, since $h(\emptyset) = 0$ on $K_n$), so $c \in \operatorname{int}((\overline{\Gamma^*_n})^*)$; if $\mu_n(c) < 0$ then $c \notin (\overline{\Gamma^*_n})^*$; and if $\mu_n(c) = 0$ (attained at $h_0 \in K_n$) then $(c - \varepsilon e_{[n]}) \cdot h_0 = -\varepsilon < 0$ for all $\varepsilon > 0$, so $c \in \partial((\overline{\Gamma^*_n})^*)$. Thus the promise oracle (6b) decides the sign of $\mu_n(c)$ whenever $\mu_n(c) \ne 0$.

  Now given any $c \in \mathbb{Q}^{2^n}$ and target precision $2^{-k}$, start with the certified bracket $[a_0, b_0] := [-\|c\|_1, \|c\|_1] \ni \mu_n(c)$ (since $K_n \subseteq [0, 1]^{2^n}$). Given a rational bracket $[a_j, b_j] \ni \mu_n(c)$ with $b_j - a_j \ge 2^{-k}$, set the two distinct rational trisection points
  $$m_1 := \frac{2 a_j + b_j}{3}, \qquad m_2 := \frac{a_j + 2 b_j}{3},$$
  and dovetail the dual promise oracle (6b) on the two shifted rational queries $c - m_1 e_{[n]}$ and $c - m_2 e_{[n]}$. Since $\mu_n(c - \lambda e_{[n]}) = \mu_n(c) - \lambda$ and $m_1 \ne m_2$, at most one of the two queries has $\mu_n = 0$, so at least one call must halt:
  - if $c - m_1 e_{[n]}$ halts with `YES` ($\mu_n(c) > m_1$), set $[a_{j+1}, b_{j+1}] = [m_1, b_j]$; if `NO`, set $[a_j, m_1]$;
  - symmetrically for $m_2$.
  In every case $b_{j+1} - a_{j+1} \le \frac{2}{3}(b_j - a_j)$ and $\mu_n(c) \in [a_{j+1}, b_{j+1}]$. After $\lceil \log_{3/2}(2^{k+1}(\|c\|_1 + 1)) \rceil$ steps, the midpoint approximates $\mu_n(c)$ within $2^{-k}$.

- **(4) $\iff$ (5) (Chan–Yeung finite-group cutoff):** By Chan and Yeung (2002), Theorem 1, $\overline{\operatorname{cone}(\Upsilon_n)} = \overline{\Gamma^*_n}$, where $\Upsilon_n$ is the set of subgroup-index entropy vectors of finite groups. For any $h \in K_n$, pick $\lambda_j > 0$ and $g_j \in \Upsilon_n$ with $\lambda_j g_j \to h$; since $h([n]) = 1$, $\lambda_j g_j([n]) \to 1$, so $g_j / g_j([n]) \to h$. Thus $\mathcal{U}_{n, 2} \subseteq \mathcal{U}_{n, 3} \subseteq \dots \subseteq K_n$ has dense union in the compact set $K_n$, whence $d_H(K_n, \mathcal{G}_{n, N}) \le d_H(K_n, \mathcal{U}_{n, N}) \to 0$ as $N \to \infty$.

  Moreover, for every $N \ge 2$ and every $m \in \mathbb{N}$, a finite rational $2^{-m}$-Hausdorff approximation $U_{n, N}^{(m)}$ to $\mathcal{U}_{n, N}$ is uniformly computable: enumerate all multiplication tables on $\{1, \dots, M\}$ for $2 \le M \le N$, test the group axioms (identity, inverses, associativity), enumerate all $n$-tuples of subsets $G_1, \dots, G_n$ passing the subgroup closure test with $\bigcap_{i=1}^n G_i \ne G$, compute the exact positive integer indices $d_S = [G : \bigcap_{i \in S} G_i]$ ($d_{[n]} \ge 2$), and approximate each ratio $\frac{\log_2 d_S}{\log_2 d_{[n]}}$ to accuracy $2^{-m}$ via exact integer binary search ($\frac{\log_2 d_S}{\log_2 d_{[n]}} \ge \frac{p}{q} \iff d_S^q \ge d_{[n]}^p$). (And taking the finite polytope $\operatorname{conv}(U_{n, N}^{(m)})$ approximates $\mathcal{G}_{n, N}$ within $2^{-m}$.)
  - *(5) $\implies$ (4):* Given $k$, output $U_{n, N(k+1)}^{(k+1)}$; by the triangle inequality, $d_H(K_n, U_{n, N(k+1)}^{(k+1)}) < 2^{-(k+1)} + 2^{-(k+1)} = 2^{-k}$. (For $\mathcal{G}_{n, N}$, take a rational $2^{-(k+2)}$-mesh of the finite polytope $\operatorname{conv}(U_{n, N(k+1)}^{(k+2)})$.)
  - *(4) $\implies$ (5):* Given $k$, compute a finite rational net $F$ with $d_H(K_n, F) < 2^{-(k+2)}$. Search $N = 2, 3, \dots$ computing $U_{n, N}^{(k+2)}$ and stop at the first $N$ for which $\max_{x \in F} \min_{y \in U_{n, N}^{(k+2)}} \|x - y\|_\infty < 2^{-(k+1)}$. By the triangle inequality this guarantees $d_H(K_n, \mathcal{U}_{n, N}) < 2^{-k}$ (since $\mathcal{U}_{n, N} \subseteq K_n$), and termination is guaranteed because $d_H(K_n, \mathcal{U}_{n, N}) \to 0$. $\square$

---

### Claim 2 (Finite-Group Obstructions: Non-Attainment on Matúš's Face $E$, Biregular Coset-Graph Contraction Bound, and Exact $S_5$ Witness) `[proved]`

**Statement.**
1. *(Non-attainment at every finite group order):* For the explicit integer almost-entropic vector $h_* = (0, 23, 23, 44, 23, 31, 36, 44, 23, 36, 31, 44, 43, 44, 44, 44)$ from `2026-12-03-codex-wave-entropy-decision.md`, we have $h_*/44 \in K_4$ yet $h_*/44 \notin \mathcal{G}_{4, N}$ for **every** finite group order bound $N \ge 2$ (and in fact no convex combination of normalized group-characterizable vectors from arbitrarily large finite groups lies in Matúš's face $E \cap \{J < 0\}$).
2. *(Bipartite line-graph diameter and refined finite-group contraction bound):* Let $G$ be a finite group with subgroups $G_1, G_2, G_3, G_4 \le G$ (labeled $i, j, k, l$), and let $V = -J = I(k; l) - I(k; l \mid i) - I(k; l \mid j) - I(i; j)$ and $P = I(j; l \mid k) + I(i; l \mid k) + I(j; k \mid l) + I(i; k \mid l)$. Set $H := \langle G_k, G_l \rangle \le G$, $m := [H : G_k \cap G_l] \le |G|$, $a := [G_k : G_k \cap G_l]$, $b := [G_l : G_k \cap G_l]$, $L := [H : G_k] = m / a$, and $R := [H : G_l] = m / b$. Then:
   - If $a = 1$ or $b = 1$, then $V \le 0$.
   - If $a \ge 2$ and $b \ge 2$, then the $(k, l)$ coset bipartite graph on each connected component has $m$ uniform edges and line-graph diameter at most $2 \min(L, R) - 1 \le m - 1$, yielding KL endpoint contraction gap $1 - \eta \ge \frac{1}{16 m (2 \min(L, R) - 1)}$ and
     $$V \;\le\; \bigl(8\, m (2 \min(L, R) - 1) - 1\bigr)\, P \;\le\; \bigl(8\, |G|(|G| - 1) - 1\bigr)\, P.$$
   Consequently, every vector in the closed conic hull of subgroup-index vectors of groups of order $\le N$ satisfies $V \le (8 N (N - 1) - 1) P$, so representing or approximating the rational family $h_t \in \overline{\Gamma^*_4}$ of `2026-12-03-codex-next-entropy.md` ($V/P = t$) by conic combinations or limits of groups of order $\le N$ requires $N > \sqrt{(t + 1)/8}$.
3. *(Exact $S_5$ witness):* Among all 154 proper nontrivial subgroups of $S_5$ ($|S_5| = 120$), the subgroups $G_i \cong D_8$, $G_j \cong D_8$, $G_k \cong F_{20}$, $G_l \cong S_3^{\mathrm{b}}$ (generated by a 3-cycle and an element of cycle type $(2, 2)$) realize the intersection lattice $|G_S| = (120, 8, 8, 1, 20, 4, 4, 1, 6, 2, 2, 1, 2, 1, 1, 1)$ in 4-bit mask order, giving exact violation $2^J = 15/16 < 1$ ($J/H(X_{ijkl}) \approx -0.013481$), zero chamber coordinates $\{c_2, c_3, c_4\}$, and connected biregular coset graph parameters $(m, L, R) = (60, 6, 20)$ with line-graph diameter bound $2\min(6, 20) - 1 = 11$ (vs. generic $m = 60$).

**Proof.**
1. Every subgroup-index vector $h_G$ ($|G| \le N$) is an **exact** finite-alphabet entropic vector (realized by uniform $g \in G$ and $X_a = g G_a$). Every constraint defining Matúš's tight face $E$ ($h^{\mathrm{ti}} = h$ and $c_2 = c_3 = c_4 = c_5 = c_6 = 0$) is the vanishing of a nonnegative Shannon functional. Hence if a convex combination $\sum_r \lambda_r h_{G^{(r)}} / h_{G^{(r)}}([4])$ lies in $E$, every summand with $\lambda_r > 0$ lies in $E$. By Matúš–Csirmaz (2016), Remark 3 (as detailed in `2026-12-03-codex-wave-entropy-decision.md` §3), no exact entropic vector in $E$ has $J < 0$. Thus every summand has $J \ge 0$, contradicting $J(h_*/44) = -1/44 < 0$.
2. If $a = 1$ (resp. $b = 1$), then $G_k \subseteq G_l$ (resp. $G_l \subseteq G_k$), so $X_l$ is a deterministic function of $X_k$ (resp. vice versa). Without loss of generality $H(X_l \mid X_k) = 0$; then $I(k; l) = H(l)$, $I(k; l \mid i) = H(l \mid i)$, $I(k; l \mid j) = H(l \mid j)$, and hence
   $$-V = J = H(l \mid i) + H(l \mid j) + I(i; j) - H(l) = H(l \mid i, j) + I(i; j \mid l) \ge 0.$$
   Now assume $a, b \ge 2$. In the subgroup-index distribution $(X_k, X_l) = (g G_k, g G_l)$, two cosets $g G_k$ and $g' G_l$ share an edge iff $g G_k \cap g' G_l \ne \emptyset$, which implies $g^{-1} g' \in G_k G_l \subseteq H = \langle G_k, G_l \rangle$; conversely $H$ acts transitively on the edges of each left coset $x H$, so every connected component of the bipartite support graph of $(X_k, X_l)$ is isomorphic to the $(a, b)$-biregular coset graph between $H / G_k$ ($L = m / a$ vertices) and $H / G_l$ ($R = m / b$ vertices) with $m = [H : G_k \cap G_l]$ uniform edges of conditional weight $p_w = 1/m$.

   Let $e_0, e_1, \dots, e_l$ be a shortest path in the line graph of a connected bipartite graph with bipartition sizes $(L, R)$. As noted in `2026-12-03-codex-next-entropy.md` §2, the consecutive shared vertices $v_1, \dots, v_l$ ($v_t = e_{t-1} \cap e_t$) must be pairwise distinct (otherwise a repeated vertex yields an adjacency shortcutting the path). Moreover, since the graph is bipartite and $e_t = \{v_t, v_{t+1}\}$ for $1 \le t \le l - 1$, the vertices $v_1, v_2, \dots, v_l$ strictly alternate between the two sides of the bipartition. Let $s := \min(L, R)$. If $l \ge 2 s$, then $v_1, \dots, v_{2s}$ already consume all $s$ vertices of the smaller side (say $S$); hence if $l \ge 2s$, then either $v_1 \notin S$ (so $v_2, v_4, \dots, v_{2s}$ exhaust $S$ and the edge $e_0$ touches some vertex of $S$, which must already be one of $\{v_2, \dots, v_{2s}\}$, giving a shortcut to $e_1, \dots, e_{2s-1}$ unless it is $v_2$, in which case $e_0 = \{v_1, v_2\} = e_1$, contradiction!) or $v_1 \in S$ (so $v_1, v_3, \dots, v_{2s-1}$ exhaust $S$ and $e_{2s}$ touches a vertex of $S$, which must already be one of $\{v_1, \dots, v_{2s-1}\}$, contradiction!). Therefore every shortest line-graph path satisfies
   $$l \;\le\; 2 \min(L, R) - 1.$$
   Since $a, b \ge 2$, $\min(L, R) \le m / 2$, so $l \le m - 1$. Substituting $p_w = 1/m$ and $l \le 2\min(L, R) - 1$ into the oscillation KL-contraction estimate of `2026-12-03-codex-next-entropy.md` Claim 1–2 ($\mathbb{E}_{\pi K}[\operatorname{Var}(f \mid U)] \ge \frac{1}{4 m l}\omega^2$ and $D(\nu \| \pi) \le 4\omega^2$) gives $1 - \eta \ge \frac{1}{16 m l} \ge \frac{1}{16 m(2\min(L, R) - 1)}$ and
   $$V \;\le\; \left(\frac{1}{2(1 - \eta)} - 1\right) P \;\le\; \bigl(8\, m(2\min(L, R) - 1) - 1\bigr)\, P \;\le\; \bigl(8\, |G|(|G| - 1) - 1\bigr)\, P.$$
   Linearity passes the bound to the closed conic hull.
3. Certified by exact finite-group arithmetic in `verify_entropy_decidability.py`. $\square$

---

### Claim 3 (Exact Chamber Coordinates, Decidable Forbidden Faces, and Sharpened Threshold Bound $f(z) \le \frac{31}{20}$) `[proved]`

**Statement.** In the Matúš–Csirmaz tight Ingleton-violating chamber $h^{\mathrm{ti}} / (-J(h)) = r + \sum_{s=1}^{10} c_s v_s$ with $B := \{c \in \mathbb{R}_{\ge 0}^{10} : r + \sum_{s=1}^{10} c_s v_s \in \overline{\Gamma^*_4}\}$ and $f(z) := \min\{u \ge 0 : z + u\mathbf{1} \in B\}$ (as defined in `2026-12-03-codex-attack-entropy-decidability.md`):
1. The exact dual coordinates $c_1, \dots, c_{10}$ corresponding to the ten representable rays $v_1, \dots, v_{10}$ are
   $$(c_1, \dots, c_{10}) = \frac{1}{-J(h)}\Bigl(I(i; j),\; I(k; l \mid ij),\; I(k; l \mid i),\; I(k; l \mid j),\; I(i; j \mid l),\; I(i; j \mid k),\; I(j; l \mid k),\; I(i; l \mid k),\; I(j; k \mid l),\; I(i; k \mid l)\Bigr).$$
2. *(Explicit $O(1)$-decidable `NO` faces in $B$):*
   - The codimension-3 faces $F_{\{3, 8, 10\}} = \{c_3 = c_8 = c_{10} = 0\}$ and $F_{\{4, 7, 9\}} = \{c_4 = c_7 = c_9 = 0\}$ satisfy $F_{\{3, 8, 10\}} \cap B = \emptyset$ and $F_{\{4, 7, 9\}} \cap B = \emptyset$ (via the Zhang–Yeung inequalities $-J \le c_3 + c_8 + c_{10}$ and $-J \le c_4 + c_7 + c_9$, certified by an explicit 11-term integer 5-variable Copy-Lemma Farkas proof).
   - The codimension-4 face $F_{\{7, 8, 9, 10\}} = \{c_7 = c_8 = c_9 = c_{10} = 0\}$ satisfies $F_{\{7, 8, 9, 10\}} \cap B = \emptyset$ (via Dougherty–Freiling–Zeger Theorem 10: $(2^s - 1)(-J) \le c_3 + \frac{s 2^s}{2}(c_7 + c_8 + c_9 + c_{10})$ as $s \to \infty$).
   - On exact entropic vectors $\Gamma^*_4$, the strictly larger codimension-2 faces $F_{\{7, 9\}}$ and $F_{\{8, 10\}}$ already contain no Ingleton-violating vector (via the Gács–Körner double-Markov property).
3. *(Explicit $O(1)$-decidable `YES` orthant and sharpened threshold height $f(z) \le \frac{31}{20}$):* Every vector $c \in \mathbb{R}_{\ge 0}^{10}$ satisfying $c_5, c_6, c_7, c_8, c_9, c_{10} \ge \frac{31}{20}$ belongs to $B$ (with no lower bound on $c_1, c_2, c_3, c_4$). In particular, the scalar threshold function of `2026-12-03-codex-attack-entropy-decidability.md` Claim 1 satisfies the sharpened uniform bound
   $$0 \;\le\; f(z) \;\le\; \frac{31}{20} \;=\; 1.55 \qquad \forall\, z \in \mathbb{R}_{\ge 0}^{10}.$$

**Proof.**
1. Direct evaluation of the 11 functionals $(-J, c_1, \dots, c_{10})$ on the 11 tight basis rays $(r, v_1, \dots, v_{10})$ yields the $11 \times 11$ identity matrix (verified in exact `fractions.Fraction` arithmetic in `verify_entropy_decidability.py`).
2. For $F_{\{3, 8, 10\}}$, letting $X_4$ be a conditional copy of $X_0 = X_i$ over $(X_2, X_3) = (X_k, X_l)$ (so $(X_2, X_3, X_4) \stackrel{d}{=} (X_2, X_3, X_0)$ and $I(X_4; X_0, X_1 \mid X_2, X_3) = 0$), the exact 11-term nonnegative integer identity
   $$c_3 + c_8 + c_{10} + J \;=\; I(0;1|4) + I(0;4|2) + I(0;4|3) + I(0;4|123) + I(1;4|2) + I(1;4|3) + I(1;4|023) + I(2;3|04) + I(2;3|14) + I(2;4|013) + I(3;4|01) \;\ge\; 0$$
   (modulo the copy equalities; verified identically across all 32 subset coordinates in `verify_entropy_decidability.py`) proves $-J \le c_3 + c_8 + c_{10}$ on $\Gamma^*_4$, hence on $\overline{\Gamma^*_4}$ by continuity. Swapping $i \leftrightarrow j$ yields $-J \le c_4 + c_7 + c_9$. Thus $c_3 + c_8 + c_{10} \ge 1$ and $c_4 + c_7 + c_9 \ge 1$ on $B$, excluding $F_{\{3, 8, 10\}}$ and $F_{\{4, 7, 9\}}$. For $F_{\{7, 8, 9, 10\}}$, Dougherty–Freiling–Zeger (2011) Theorem 10 (with parameter $s + 1$, as used in `2026-12-03-codex-wave-entropy-decision.md` §4) yields $(2^s - 1)(-J) \le c_3 + \frac{s 2^s}{2}(c_7 + c_8 + c_9 + c_{10})$ on $\overline{\Gamma^*_4}$ for every $s \ge 1$; setting $c_7 = c_8 = c_9 = c_{10} = 0$ and letting $s \to \infty$ forces $-J \le 0$, contradicting $-J = 1$ on $B$. For exact entropic vectors with $c_7 = c_9 = 0$ (i.e., $I(j; l \mid k) = I(j; k \mid l) = 0$), let $W$ be the Gács–Körner common part of $(X_k, X_l)$; by double Markovity $X_j - W - (X_k, X_l)$ is Markov, so $I(k; l) - I(k; l \mid j) = H(W) - H(W \mid j) = I(j; W) \le I(j; i, W) = I(i; j) + I(j; W \mid i) \le I(i; j) + H(W \mid i) \le I(i; j) + I(k; l \mid i)$, giving $J \ge 0$.
3. Take independent fair bits $X_i, X_j$ and set $X_k = \min(X_i, X_j)$, $X_l = \max(X_i, X_j)$. The distribution is tight ($H(X_a \mid X_{[4]\setminus\{a\}}) = 0$ for all $a$), with $H(i) = H(j) = 1$, $H(k) = H(l) = h_2(1/4) = 2 - \frac{3}{4}\log_2 3$, $H(ik) = H(il) = H(jk) = H(jl) = H(kl) = \frac{3}{2}$, and $H(ij) = H(ijkl) = 2$. Direct substitution gives:
   - $-J = I(k; l) = 2\bigl(2 - \frac{3}{4}\log_2 3\bigr) - \frac{3}{2} = \frac{5}{2} - \frac{3}{2}\log_2 3 > 0$ (since $3^3 = 27 < 32 = 2^5$);
   - $c_1 = c_2 = c_3 = c_4 = 0$;
   - $I(i; j \mid l) = I(i; j \mid k) = I(j; l \mid k) = I(i; l \mid k) = I(j; k \mid l) = I(i; k \mid l) = \frac{3}{4}\log_2 3 - 1$.
   Therefore the normalized chamber vector is $c^{(\mathrm{mm})} = (0, 0, 0, 0, \alpha, \alpha, \alpha, \alpha, \alpha, \alpha) \in B$, where
   $$\alpha \;=\; \frac{\frac{3}{4}\log_2 3 - 1}{\frac{5}{2} - \frac{3}{2}\log_2 3} \;=\; \frac{3\log_2 3 - 4}{10 - 6\log_2 3} \;\approx\; 1.539880.$$
   Since $10 - 6\log_2 3 > 0$ ($3^6 = 729 < 1024 = 2^{10}$), $\alpha < \frac{31}{20}$ is equivalent to $20(3\log_2 3 - 4) < 31(10 - 6\log_2 3) \iff 41\log_2 3 < 65 \iff 3^{41} < 2^{65}$ ($36472996377170786403 < 36893488147419103232$). By upward closure of $B$, every $c \ge (0, 0, 0, 0, \frac{31}{20}, \dots, \frac{31}{20})$ lies in $B$; in particular $\frac{31}{20}\mathbf{1} \in B$, so $f(z) \le f(0) \le \frac{31}{20}$ for all $z \in \mathbb{R}_{\ge 0}^{10}$. $\square$

---

## Dead Ends

1. **Classifying all $2^{10}$ coordinate faces of $B$ via low-step Copy-Lemma LPs alone:** Exhaustive 5-variable (1-step) and 6-variable (pair-copy) Copy-Lemma LPs forbid only the two Zhang–Yeung faces $F_{\{3, 8, 10\}}$ and $F_{\{4, 7, 9\}}$. Even though BFGS optimization on $A \in \{2, 3\}$ also failed to find Ingleton violations on $F_{\{7, 8\}}$, $F_{\{7, 10\}}$, and $F_{\{1, 5, 6\}}$, we did not accept uncertified numerical zeros as proofs (indeed, naive 8-start BFGS on $A = 2$ even missed the $\min/\max$ violation on $F_{\{2, 3\}}$). Separating exact-entropic double-Markov faces ($F_{\{7, 9\}}, F_{\{8, 10\}}$) from almost-entropic faces requires careful handling of Kaced–Romashchenko (2013) essentially conditional inequalities.
2. **Proving decidability or undecidability of the full problem `EntropyRegionDecidability.Statement`:** Our Claim 1 sharpens the barrier: proving $\overline{\Gamma^*_4}$ is even co-r.e. ($\Pi_1^0$) is equivalent to exhibiting a complete r.e. list of valid 4-variable linear information inequalities and computing every extremal constant $\mu_4(c)$ (and a computable finite-group order cutoff $N(k)$), while Yashfe (2025) / Kühne–Yashfe (2022) undecidability reductions still require unbounded arity $n$.

---

## Verification

- Script: `attempts/entropy-region-decidability/code/verify_entropy_decidability.py`
- Run command: `python3 attempts/entropy-region-decidability/code/verify_entropy_decidability.py`
- Result: exit code `0` in `0.08s`:
  - Exact $11 \times 11$ `fractions.Fraction` duality verified for $(-J, c_1, \dots, c_{10})$ on $(r, v_1, \dots, v_{10})$.
  - Exact 11-term integer Farkas certificate verified identically across all 32 subset coordinates for $c_3 + c_8 + c_{10} + J \ge 0$.
  - Exact integer inequalities $3^3 < 2^5$, $3^6 < 2^{10}$, $3^{41} < 2^{65}$ verified for $\alpha < 31/20$.
  - All 154 proper nontrivial subgroups of $S_5$ constructed; $S_5$ witness $(D_8, D_8, F_{20}, S_3^{\mathrm{b}})$ verified with $|G_S| = [120, 8, 8, 1, 20, 4, 4, 1, 6, 2, 2, 1, 2, 1, 1, 1]$, $2^J = 15/16$, connected coset graph $(m, L, R) = (60, 6, 20)$.
  - Bipartite line-graph diameter bound $l \le 2\min(L, R) - 1$ verified tight across 1,000 random connected bipartite graphs (`max diff = 0`).

---

## Novelty Check

We read all five prior attempts in `attempts/entropy-region-decidability/` and checked Chan–Yeung (2002), Matúš–Csirmaz (2016), Dougherty–Freiling–Zeger (2011), Kaced–Romashchenko (2013), Mao–Thill–Hassibi (2017), and Yashfe (2025).
- The 6-way computability equivalence linking complete r.e. systems of valid linear information inequalities, uniform support-function computability, Chan–Yeung finite-group cutoffs, and off-boundary primal–dual equivalence (via trisection dovetailing) does not appear in prior attempts and directly complements `2026-12-02`, `2026-12-03-attack`, and `2026-12-03-wave`.
- The bipartite line-graph diameter refinement $l \le 2\min(L, R) - 1$ for finite-group coset graphs, non-attainment of $h_*/44$ in $\mathcal{G}_{4, N}$, and the exact $f(z) \le 31/20$ sharpening with certified `YES`/`NO` faces inside the 10-dimensional Ingleton chamber sharpen `2026-12-03-attack` and `2026-12-03-next`.

---

## What Remains Open

1. **Whether ANY of the six equivalent conditions in Claim 1 holds for $n = 4$** (in particular, whether the Copy Lemma or any r.e. proof system of linear information inequalities is complete for $\overline{\Gamma^*_4}$, or whether even $\mathbb{Q}_{\ge 0}^{16} \setminus \overline{\Gamma^*_4}$ is r.e.).
2. **Exact boundary rational membership ($t = f(z)$):** Even if all six conditions of Claim 1 hold (giving off-boundary decidability and computable Hausdorff approximations), deciding exact equality on rational boundary points of $\overline{\Gamma^*_4}$ remains open (cf. `2026-12-02-codex-open-entropy.md` Claim 2).
3. **Complete classification of the $2^{10}$ coordinate faces of $B$:** Determining whether $F_{\{7, 9\}} \cap B$, $F_{\{7, 8\}} \cap B$, $F_{\{7, 10\}} \cap B$, and $F_{\{1, 5, 6\}} \cap B$ are empty on $\overline{\Gamma^*_4}$ (not merely on $\Gamma^*_4$).

---

## References

- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory*, 48(7):1992–1995, 2002.
- R. Dougherty, C. Freiling, and K. Zeger, "Non-Shannon information inequalities in four random variables," arXiv:1104.3602, 2011.
- T. Kaced and A. Romashchenko, "Conditional information inequalities for entropic and almost entropic points," *IEEE Trans. Inf. Theory*, 59(11):7149–7167, 2013.
- W. Mao, M. Thill, and B. Hassibi, "On Ingleton-violating finite groups," *IEEE Trans. Inf. Theory*, 63(1):183–200, 2017.
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007.
- F. Matúš and L. Csirmaz, "Entropy region and convolution," *IEEE Trans. Inf. Theory*, 62(11):6007–6018, 2016.
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302, 2025.
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory*, 44(4):1440–1452, 1998.
