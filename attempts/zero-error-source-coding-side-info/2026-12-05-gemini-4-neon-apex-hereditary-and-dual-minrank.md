---
problem: zero-error-source-coding-side-info
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish five structural, extremal, and algebraic theorems on Witsenhausen's zero-error source-coding rate $R_0(G) = \inf_{k \ge 1} \frac{1}{k}\log_2 \chi(G^{\boxtimes k})$ and its exponential scale $\chi_\infty(G) = 2^{R_0(G)}$. First, an elementary independent-set expansion yields exact universal formulas for joining any graph $G$ with a clique $K_m$ — for weighted Shannon capacity, probabilistic Shannon capacity $C(G \vee K_m, Q)$, probabilistic Witsenhausen rate $B(G \vee K_m, Q)$, and Witsenhausen's rate $\chi_\infty(G \vee H) = \chi_\infty(G) + \omega(H)$ whenever $\omega(H) = \chi_\infty(H)$ — together with self-join exactness $\chi_\infty(G^{\vee m}) = m\,\chi_\infty(G)$ and a mixed-product join upper bound that is tight on $S \vee \overline{S}$. Second, a layer-cake argument proves that the hereditary Shannon-capacity ratio $\rho_\Theta(G) = \max_{\emptyset \neq H \subseteq_{\mathrm{ind}} G} |V(H)|/\Theta(H)$ sandwiches $\chi_\infty(G)$ within a factor $\min(H_n, 1 + \ln(n/\rho_\Theta(G)))$ for every $n$-vertex graph $G$. Third, combining Zuiddam's asymptotic-spectrum duality with weighted-capacity duality produces a lower-semicomputable weighted-Haemers (dual minrank) lower bound $\widehat{R_{\mathbb{F}}}(G) \le \chi_\infty(G)$ satisfying exact apex additivity $\widehat{R_{\mathbb{F}}}(G \vee K_m) = \widehat{R_{\mathbb{F}}}(G) + m$. Fourth, on the $2^{2k-1}$-vertex odd-weight binary orthogonality graphs $G_{2k}$, we determine $\Theta$, $\vartheta$, $\vartheta(\overline{\cdot})$, $\omega$, $\widehat{R_{\mathbb{F}_2}}$, and $\chi_\infty$ in exact closed form, giving a $\Theta(\sqrt{n}/\log n)$ single-graph gap between $\chi_\infty$ and $\vartheta(\overline{\cdot})$. Fifth, joining $G_{2k}$ (and $\overline{S}$) with cliques simultaneously separates $\widehat{R_{\mathbb{F}}}$ and $\chi_\infty$ from all four single-letter and hereditary lower bounds $\omega$, $\vartheta(\overline{\cdot})$, $|V|/\Theta$, and $\rho_\Theta$ (resolving the hereditary-detection limitation noted in `2026-12-02-codex-open-quantum.md`), reaching ratio $3/2$ as $k \to \infty$ and starting at $28$–$30$ vertices over $\mathbb{R}$ and $35$ vertices over $\mathbb{F}_2$. General Turing computability of $R_0(G)$ remains open.

## Approach

Direct resolution of the frozen register-machine computability statement is equivalent to deciding Turing computability of Shannon capacity $\Theta(G)$ on connected Cayley graphs (`2026-12-03-codex-scheduled`), which remains open. We therefore target three structural barriers left open by prior attempts (`2026-11-26-gemini-4-neon.md`, `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-witsenhausen.md`, `2026-12-04-codex-scheduled.md`):

1. **Exact join laws beyond $\vartheta$-tight graphs:** Earlier work proved join subadditivity $\chi_\infty(G \vee H) \le \chi_\infty(G) + \chi_\infty(H)$ and exact $\chi_\infty(W_5) = \sqrt{5}+1$ only via $\vartheta(\overline{W_5})$. We construct a direct coordinate-expansion map on independent sets of $(G \vee K_1)^{\boxtimes k}$ that replaces every occurrence of the universal apex vertex $u$ by an optimal independent set of $G^{\boxtimes |U(x)|}$ without creating edges or collisions.
2. **Hereditary vs. weighted capacity duality:** Using weighted-capacity duality $\chi_\infty(G) = \sup_{w \ge 0} \|w\|_1/\Theta(G, w)$ (Bu–Gu–Jaffe 2020; Vrana 2021; `2026-12-04-codex-scheduled.md`), $\rho_\Theta(G)$ is the restriction to $\{0,1\}$-weights. Integrating superlevel sets $S_t = \{v : w_v \ge t\}$ bounds the worst-case loss by $1 + \ln(n/\rho_\Theta(G))$.
3. **Dualizing Haemers's minrank over independent-set blowups:** Substituting any upper bound $\psi \ge \Theta$ (in particular Haemers's minrank $R_{\mathbb{F}}$) into the blowup dual yields explicit linear-algebraic certificates $\widehat{R_{\mathbb{F}}}(G) \le \chi_\infty(G)$ that strictly beat $\max(\omega, \vartheta(\overline{\cdot}), |V|/\Theta, \rho_\Theta)$ on clique-joined orthogonality and Schläfli-complement graphs.

## Claims

All logarithms are base $2$. For a nonempty finite graph $G = (V, E)$, write $\chi_\infty(G) := 2^{R_0(G)}$, $\Theta(G, w) := \lim_{k\to\infty} \alpha(G^{\boxtimes k}, w^{\otimes k})^{1/k}$ for $w \in \mathbb{R}_{\ge 0}^V$, $C(G, P)$ for the probabilistic Shannon capacity (Marton 1993), and $B(G, P) = H(P) - C(G, P)$ for the probabilistic Witsenhausen rate on exact type classes $T_{k, P}$.

1. **[proved]** *(Universal Apex, Perfect-Join, Self-Join, and Mixed-Product Join Laws)* Let $G = (V, E)$ be any finite nonempty graph and $m \ge 1$ an integer, with vertices $u_1, \dots, u_m$ of $K_m$.
   - **(a) Exact weighted Shannon capacity:** For every $w \in \mathbb{R}_{\ge 0}^V$ and $t_1, \dots, t_m \ge 0$,
     $$
     \Theta\big(G \vee K_m,\ (w, t_1, \dots, t_m)\big) \ =\ \max\big(\Theta(G, w),\ t_1,\ \dots,\ t_m\big).
     $$
   - **(b) Exact finite-$k$ type-class inequality and probabilistic capacities:** For every rational $P \in \Delta(V) \cap \mathbb{Q}^V$ with common denominator $D$ and rational $\lambda = p/q \in (0, 1) \cap \mathbb{Q}$, whenever $k$ is a positive multiple of $qD$ and $j = \lambda k$,
     $$
     \alpha\big((G \vee K_1)^{\boxtimes k}[T_{k, (1-\lambda)P \oplus \lambda \delta_u}]\big) \cdot \alpha\big(G^{\boxtimes j}[T_{j, P}]\big) \ \le\ \alpha\big(G^{\boxtimes k}[T_{k, P}]\big).
     $$
     Consequently, for all $P \in \Delta(V)$, $\lambda = \sum_{i=1}^m \lambda_i \in [0, 1]$, and $Q = (1-\lambda)P \oplus \sum_{i=1}^m \lambda_i \delta_{u_i}$ (with $0 \cdot H(\cdot) = 0$ at $\lambda = 0$),
     $$
     C(G \vee K_m,\ Q) \ =\ (1 - \lambda)\, C(G, P), \qquad
     B(G \vee K_m,\ Q) \ =\ h_2(\lambda) + (1 - \lambda)\, B(G, P) + \lambda\, H\Big(\frac{\lambda_1}{\lambda}, \dots, \frac{\lambda_m}{\lambda}\Big).
     $$
   - **(c) Clique-saturated joins, self-joins, and general mixed-product join sandwich:** For every finite nonempty graph $H$ satisfying $\omega(H) = \chi_\infty(H)$ (in particular every $K_m$ and every perfect graph $H$),
     $$
     \chi_\infty(G \vee H) \ =\ \chi_\infty(G) + \omega(H) \ =\ \chi_\infty(G) + \chi_\infty(H),
     $$
     and for every $m \ge 1$, the $m$-fold self-join $G^{\vee m} = K_m[G]$ satisfies $\chi_\infty(K_m[G]) = m\,\chi_\infty(G)$. More generally, for any two finite nonempty graphs $G, H$,
     $$
     \max\big(\chi_\infty(G) + \omega(H),\ \omega(G) + \chi_\infty(H)\big) \ \le\ \chi_\infty(G \vee H) \ \le\ \max_{\lambda \in [0, 1]} 2^{h_2(\lambda) + R_{G, H}(\lambda)} \ \le\ \chi_\infty(G) + \chi_\infty(H),
     $$
     where $R_{G, H} : [0, 1] \to \mathbb{R}_{\ge 0}$ is the unique continuous convex extension of $R_{G, H}(p/q) := \frac{1}{q} R_0(G^{\boxtimes (q-p)} \boxtimes H^{\boxtimes p})$.

2. **[proved]** *(Universal Logarithmic Sandwich with the Hereditary Shannon-Capacity Ratio)* Define $\rho_\Theta(G) := \max_{\emptyset \neq H \subseteq_{\mathrm{ind}} G} \frac{|V(H)|}{\Theta(H)}$. For every finite nonempty graph $G$ on $n = |V(G)|$ vertices,
   $$
   \rho_\Theta(G) \ \le\ \chi_\infty(G) \ \le\ \rho_\Theta(G) \cdot \min\Big(H_n,\ 1 + \ln \frac{n}{\rho_\Theta(G)}\Big), \qquad H_n := \sum_{j=1}^n \frac{1}{j}.
   $$
   Equivalently,
   $$
   0 \ \le\ R_0(G) - \max_{\emptyset \neq H \subseteq_{\mathrm{ind}} G} \log_2 \frac{|V(H)|}{\Theta(H)} \ \le\ \log_2\Big(1 + \ln \frac{n}{\rho_\Theta(G)}\Big) \ \le\ \log_2(1 + \ln n),
   $$
   and at block length $k$,
   $$
   0 \ \le\ R_0(G) - \frac{1}{k}\max_{\emptyset \neq H \subseteq_{\mathrm{ind}} G^{\boxtimes k}} \log_2 \frac{|V(H)|}{\Theta(H)} \ \le\ \frac{\log_2(1 + k \ln n)}{k}.
   $$

3. **[proved]** *(Asymptotic-Spectrum Dual Representation and Computable Weighted-Haemers Lower Bound)* Let $\Delta(\mathcal{G})$ be Zuiddam's asymptotic spectrum of graphs, and for any graph invariant $\psi$ define its unit-weight blowup dual $\widehat{\psi}(G) := \sup_{w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}} \frac{\|w\|_1}{\psi(G[w])}$, where $G[w]$ is the independent-set blowup of $G$ with vertex multiplicities $w$. Then
   $$
   \chi_\infty(G) \ =\ \sup_{\phi \in \Delta(\mathcal{G})} \widehat{\phi}(G),
   $$
   and for every field $\mathbb{F}$, Haemers's minrank $R_{\mathbb{F}}$ satisfies $\widehat{R_{\mathbb{F}}}(G) \le \chi_\infty(G)$ (equivalently, any biorthogonal subspace family $U_v, V_v \in \mathbb{F}^{d_v \times r}$ with $U_v V_v^\top$ diagonal invertible and $U_u V_v^\top = 0$ for all non-edges $u \not\sim_G v$ certifies $\chi_\infty(G) \ge \frac{1}{r}\sum_{v \in V} d_v$). Moreover:
   - **(a)** For all nonempty graphs $A, B$, $R_{\mathbb{F}}(A \vee B) = \max(R_{\mathbb{F}}(A), R_{\mathbb{F}}(B))$, and for every $G$ and $m \ge 1$,
     $$
     \widehat{R_{\mathbb{F}}}(G \vee K_m) \ =\ \widehat{R_{\mathbb{F}}}(G) + m.
     $$
   - **(b)** For every finite field $\mathbb{F}_q$ (and for $\mathbb{F} = \mathbb{R}$ via decidability of the existential theory of the reals), $\log_2 \widehat{R_{\mathbb{F}}}(G)$ is a lower-semicomputable lower bound on $R_0(G)$.

4. **[proved]** *(Exact Invariants and $\Theta(\sqrt{n}/\log n)$ Lovász Gap on Odd-Weight Binary Orthogonality Graphs)* For every integer $k \ge 2$, let $G_{2k}$ be the graph whose vertex set is the set of all $n = 2^{2k-1}$ odd-weight vectors in $\mathbb{F}_2^{2k}$, with $x \sim y \iff \langle x, y \rangle_{\mathbb{F}_2} = 1$. Then $G_{2k}$ is connected, $(2^{2k-2}-1)$-regular, vertex-transitive, and satisfies
   $$
   \alpha(G_{2k}) = \Theta(G_{2k}) = R_{\mathbb{F}_2}(G_{2k}) = 2k, \qquad \vartheta(G_{2k}) = 2^k, \qquad \omega(G_{2k}) = \vartheta(\overline{G_{2k}}) = 2^{k-1},
   $$
   $$
   \widehat{R_{\mathbb{F}_2}}(G_{2k}) = \chi_\infty(G_{2k}) = \chi_f(G_{2k}) = \frac{2^{2k-2}}{k}, \qquad R_0(G_{2k}) = 2k - 2 - \log_2 k.
   $$
   Consequently, on a single $n$-vertex vertex-transitive graph with no strong powers,
   $$
   \frac{\chi_\infty(G_{2k})}{\vartheta(\overline{G_{2k}})} \ =\ \frac{2^{k-1}}{k} \ =\ \frac{\sqrt{2n}}{\log_2(2n)}, \qquad R_0(G_{2k}) - \log_2 \vartheta(\overline{G_{2k}}) \ =\ \frac{1}{2}\log_2 n - \log_2\log_2(2n) + \frac{1}{2}.
   $$

5. **[proved]** *(Simultaneous Strict Separation from $\omega$, $\vartheta(\overline{\cdot})$, $|V|/\Theta$, and $\rho_\Theta$)*
   - **(a) Explicit infinite exact-rate family $W_k := G_{2k} \vee K_{m_k}$ ($k \ge 3$):** Setting $m_k := \lceil 2(\frac{2^{2k-2}}{k} - 2^{k-1}) \rceil$, each $W_k$ is connected of diameter $2$ on $2^{2k-1} + m_k$ vertices and satisfies the exact evaluations
     $$
     \frac{|V(W_k)|}{\Theta(W_k)} = \frac{2^{2k-1} + m_k}{2k} \ <\ \omega(W_k) = \vartheta(\overline{W_k}) = \rho_\Theta(W_k) = 2^{k-1} + m_k \ <\ \widehat{R_{\mathbb{F}_2}}(W_k) = \chi_\infty(W_k) = \frac{2^{2k-2}}{k} + m_k.
     $$
     At $k = 3$ ($35$ vertices, $m_3 = 3$), $\max(\omega, \vartheta(\overline{\cdot}), |V|/\Theta, \rho_\Theta) = 7 < \frac{25}{3} = \widehat{R_{\mathbb{F}_2}}(W_3) = \chi_\infty(W_3)$ (ratio $25/21 \approx 1.1905$). As $k \to \infty$, the simultaneous multiplicative separation ratio converges to $\frac{3}{2}$ (additive gap $\to \log_2(3/2) \approx 0.5850$ bits/symbol).
   - **(b) Smallest real-field witnesses ($28$ and $30$ vertices via the Schläfli complement $\overline{S}$):**
     - For the $30$-vertex connected graph $G_{30} := \overline{S} \vee K_3$, we have exact equality $\omega(G_{30}) = \vartheta(\overline{G_{30}}) = \rho_\Theta(G_{30}) = 6$ (and $|V(G_{30})|/\Theta(G_{30}) \le 5$), while $\chi_\infty(G_{30}) \ge \widehat{R_{\mathbb{R}}}(G_{30}) \ge \frac{48}{7} \approx 6.85714 > 6$, certified by an explicit $48 \times 48$ real matrix of rank $7$.
     - For the $28$-vertex connected graph $G_{28} := \overline{S} \vee K_1$, $\chi_\infty(G_{28}) \ge \widehat{R_{\mathbb{R}}}(G_{28}) \ge \frac{34}{7} \approx 4.85714 > \frac{29}{6} \approx 4.83333 \ge \rho_\Theta(G_{28}) \ge \omega(G_{28}) = \vartheta(\overline{G_{28}}) = 4$ (with $|V(G_{28})|/\Theta(G_{28}) \le \frac{14}{3}$), and in fact $\chi_\infty(G_{28}) - \rho_\Theta(G_{28}) \ge \frac{5}{14}$ analytically from $R(4, 3) = 9$ (and $\ge \frac{2}{3}$ using the exhaustively verified identity $\max\{|F| : F \subseteq \overline{S},\, \alpha(\overline{S}[F]) \le 2\} = 6$).

## Details

### Proof of Claim 1

**Part (a) (Exact weighted capacity of $G \vee K_m$).** By induction on $m$ it suffices to prove $m = 1$ with apex vertex $u$ of weight $t \ge 0$. The lower bound $\Theta(G \vee K_1, (w, t)) \ge \max(\Theta(G, w), t)$ is immediate from the induced subgraphs $G$ and $\{u\}$. For the upper bound, set $M := \max(\Theta(G, w), t)$. If $M = 0$ or $\Theta(G, w) = 0$, the identity is trivial (only $\{u\}$ has positive weight, giving $\alpha((G \vee K_1)^{\boxtimes k}, (0, t)^{\otimes k}) = t^k$). Assume $\Theta(G, w) > 0$, and scale $w$ up to $w' := \frac{M}{\Theta(G, w)} w \ge w$ entrywise, so $\Theta(G, w') = M \ge t$ and $\alpha((G \vee K_1)^{\boxtimes k}, (w, t)^{\otimes k}) \le \alpha((G \vee K_1)^{\boxtimes k}, (w', M)^{\otimes k})$.

Fix $\varepsilon \in (0, M)$ and let $a_j := \alpha(G^{\boxtimes j}, (w')^{\otimes j})$ for $j \ge 0$ ($a_0 = 1$). Since $\lim_{j \to \infty} a_j^{1/j} = M$, there exists $c_\varepsilon > 0$ such that $a_j \ge c_\varepsilon (M - \varepsilon)^j$ for all $j \ge 0$. For each $j \ge 0$, fix an independent set $S_j \subseteq V^j$ of $G^{\boxtimes j}$ attaining weight $(w')^{\otimes j}(S_j) = a_j$.

Given any independent set $I \subseteq (V \cup \{u\})^k$ of $(G \vee K_1)^{\boxtimes k}$, let $U(x) := \{r \in [k] : x_r = u\}$ for $x \in I$, and define the expansion
$$
E(x) \ :=\ \big\{ z \in V^k : z_r = x_r \text{ for } r \notin U(x),\ \text{ and }\ z|_{U(x)} \in S_{|U(x)|} \big\},
$$
identifying $V^{U(x)}$ with $V^{|U(x)|}$ in increasing coordinate order. We claim the sets $\{E(x) : x \in I\}$ are pairwise disjoint and $\widetilde{I} := \bigcup_{x \in I} E(x)$ is independent in $G^{\boxtimes k}$. Indeed, let $x, y \in I$, $z \in E(x)$, $z' \in E(y)$ with $(x, z) \neq (y, z')$:
- If $x = y$, then $z \neq z'$ agree outside $U(x)$ while $z|_{U(x)}, z'|_{U(x)}$ are distinct elements of the independent set $S_{|U(x)|}$ in $G^{\boxtimes |U(x)|}$, so some $r \in U(x)$ satisfies $z_r \neq z'_r$ and $z_r \not\sim_G z'_r$.
- If $x \neq y$, since $x \not\sim_{(G \vee K_1)^{\boxtimes k}} y$, some coordinate $r \in [k]$ satisfies $x_r \neq y_r$ and $x_r \not\sim_{G \vee K_1} y_r$. Because $u$ is adjacent to every other vertex in $G \vee K_1$, neither $x_r$ nor $y_r$ can equal $u$, so $r \notin U(x) \cup U(y)$; hence $z_r = x_r \neq y_r = z'_r$ and $z_r \not\sim_G z'_r$.

In both cases $z \neq z'$ and $z \not\sim_{G^{\boxtimes k}} z'$, establishing pairwise disjointness and independence of $\widetilde{I}$. Summing $(w')^{\otimes k}$ over $\widetilde{I}$ yields
$$
M^k \ \ge\ a_k \ \ge\ (w')^{\otimes k}(\widetilde{I}) \ =\ \sum_{x \in I} a_{|U(x)|} \prod_{r \notin U(x)} w'_{x_r} \ =\ \sum_{x \in I} \frac{a_{|U(x)|}}{M^{|U(x)|}} (w', M)^{\otimes k}(x) \ \ge\ c_\varepsilon \Big(\frac{M-\varepsilon}{M}\Big)^k (w', M)^{\otimes k}(I).
$$
Taking $k$-th roots, letting $k \to \infty$, and then letting $\varepsilon \to 0^+$ yields $\Theta(G \vee K_1, (w, t)) \le M$.

**Part (b) (Finite-$k$ type-class expansion and probabilistic capacities).** Let $P \in \Delta(V) \cap \mathbb{Q}^V$ have common denominator $D$, $\lambda = p/q \in (0, 1) \cap \mathbb{Q}$, $k$ be a positive multiple of $qD$, and $j = \lambda k$. Then $jP, (k-j)P, kP \in \mathbb{Z}_{\ge 0}^V$. Let $Q = (1-\lambda)P \oplus \lambda \delta_u$, let $I \subseteq T_{k, Q}$ be a maximum independent set in $(G \vee K_1)^{\boxtimes k}[T_{k, Q}]$, and let $S_j \subseteq T_{j, P}$ be a maximum independent set in $G^{\boxtimes j}[T_{j, P}]$. Every $x \in I$ has $|U(x)| = j$ and symbol counts $(k-j)P$ outside $U(x)$. Thus every $z \in E(x)$ has total symbol counts $(k-j)P + jP = kP$, i.e., $E(x) \subseteq T_{k, P}$. By the exact same disjointness/independence verification as in Part (a), $\widetilde{I} = \bigsqcup_{x \in I} E(x)$ is an independent set in $G^{\boxtimes k}[T_{k, P}]$ of size $|I| \cdot |S_j|$, proving
$$
\alpha\big((G \vee K_1)^{\boxtimes k}[T_{k, Q}]\big) \cdot \alpha\big(G^{\boxtimes j}[T_{j, P}]\big) \ \le\ \alpha\big(G^{\boxtimes k}[T_{k, P}]\big).
$$
Taking $\frac{1}{k}\log_2$ and letting $k \to \infty$ along multiples of $qD$ gives $C(G \vee K_1, Q) \le C(G, P) - \lambda C(G, P) = (1 - \lambda) C(G, P)$. The matching lower bound $C(G \vee K_1, Q) \ge (1 - \lambda) C(G, P)$ follows by fixing the first $j$ coordinates to $u$ and taking a maximum independent set in $G^{\boxtimes (k-j)}[T_{k-j, P}]$ on the remaining $k-j$ coordinates. Continuity of $C(\cdot, \cdot)$ on the simplex (Marton 1993; `2026-12-03-codex-attack-witsenhausen.md`) extends $C(G \vee K_1, (1-\lambda)P \oplus \lambda \delta_u) = (1-\lambda) C(G, P)$ to all $P \in \Delta(V)$ and $\lambda \in [0, 1]$ (checking $\lambda = 0, 1$ directly).

For general $m \ge 1$, write $G \vee K_m = (G \vee K_{m-1}) \vee K_1$ and induct on $m$: for $\lambda < 1$, put $\mu := \lambda_m < 1$ and $Q' := \frac{1-\lambda}{1-\mu} P \oplus \sum_{i=1}^{m-1} \frac{\lambda_i}{1-\mu} \delta_{u_i}$, so $Q = (1-\mu)Q' \oplus \mu \delta_{u_m}$ and
$$
C(G \vee K_m, Q) = (1-\mu) C(G \vee K_{m-1}, Q') = (1-\mu)\frac{1-\lambda}{1-\mu} C(G, P) = (1-\lambda) C(G, P);
$$
at $\lambda = 1$, $Q$ is supported on the clique $K_m$, so $C(G \vee K_m, Q) = 0 = (1-1)C(G, P)$. Finally, $B(G \vee K_m, Q) = H(Q) - C(G \vee K_m, Q)$ and the chain rule $H(Q) = h_2(\lambda) + (1-\lambda) H(P) + \lambda H(\lambda_1/\lambda, \dots, \lambda_m/\lambda)$ give the stated formula for $B$.

**Part (c) (Perfect joins, self-joins, and mixed-product join sandwich).** First, by Simonyi's formula $R_0(F) = \max_Q B(F, Q)$ (or directly from Part (a) plus weighted-capacity duality $\chi_\infty(F) = \sup_{w \ge 0} \|w\|_1/\Theta(F, w)$): for any $w \ge 0$ on $V(G)$, setting $t_1 = \dots = t_m = \Theta(G, w)$ gives
$$
\chi_\infty(G \vee K_m) \ \ge\ \frac{\|w\|_1 + m \Theta(G, w)}{\max(\Theta(G, w), \Theta(G, w))} \ =\ \frac{\|w\|_1}{\Theta(G, w)} + m.
$$
Taking the supremum over $w$ gives $\chi_\infty(G \vee K_m) \ge \chi_\infty(G) + m$, while join subadditivity (`2026-11-26-gemini-4-neon.md` Claim 3) gives $\chi_\infty(G \vee K_m) \le \chi_\infty(G) + m$. Now let $H$ be any finite nonempty graph. Since $K_{\omega(H)} \subseteq_{\mathrm{ind}} H$, induced monotonicity yields $\chi_\infty(G \vee H) \ge \chi_\infty(G \vee K_{\omega(H)}) = \chi_\infty(G) + \omega(H)$; by symmetry we get the lower bound $\max(\chi_\infty(G)+\omega(H), \omega(G)+\chi_\infty(H))$. When $\omega(H) = \chi_\infty(H)$, this matches join subadditivity $\chi_\infty(G \vee H) \le \chi_\infty(G) + \chi_\infty(H)$.

For the $m$-fold self-join $K_m[G] = G^{\vee m}$, the projection $\pi : V(K_m[G]) \to V(G)$ sending each copy of $v$ to $v$ maps any two distinct vertices in the same fiber to an adjacent pair in $K_m[G]$. Hence for any independent set $I$ in $(K_m[G])^{\boxtimes k}$, $\pi^{\otimes k}$ is injective on $I$ and preserves non-adjacency, so for replicated weights $w^{(m)} = (w, \dots, w)$ we obtain $\alpha((K_m[G])^{\boxtimes k}, (w^{(m)})^{\otimes k}) = \alpha(G^{\boxtimes k}, w^{\otimes k})$ for all $k \ge 1$, hence $\Theta(K_m[G], w^{(m)}) = \Theta(G, w)$ and $\chi_\infty(K_m[G]) \ge \frac{m\|w\|_1}{\Theta(G, w)}$. Taking $\sup_w$ gives $\chi_\infty(K_m[G]) \ge m\,\chi_\infty(G)$, matching join subadditivity $\chi_\infty(K_m[G]) \le m\,\chi_\infty(G)$.

For the mixed-product upper bound on arbitrary $G \vee H$, let $f(a, b) := \log_2 \chi(G^{\boxtimes a} \boxtimes H^{\boxtimes b})$ ($f(0,0) = 0$). Then $f$ is subadditive on $\mathbb{Z}_{\ge 0}^2$ with $0 \le f(a, b) \le a\log_2|V(G)| + b\log_2|V(H)|$, so $R_{G, H}(p/q) := \frac{1}{q} R_0(G^{\boxtimes (q-p)} \boxtimes H^{\boxtimes p}) = \inf_{r \ge 1} \frac{1}{rq} f(r(q-p), rp)$ is well-defined, bounded, and midpoint-convex on $[0, 1] \cap \mathbb{Q}$, hence extends uniquely to a continuous convex function $R_{G, H}$ on $[0, 1]$. Fix $\varepsilon > 0$ and choose $q \ge 1$ so $|R_{G, H}(\lambda) - R_{G, H}(\lambda')| \le \varepsilon$ whenever $|\lambda - \lambda'| \le 1/q$. For each $p \in \{0, \dots, q\}$, pick $r_p \ge 1$ with $\frac{1}{r_p q} f(r_p(q-p), r_p p) \le R_{G, H}(p/q) + \varepsilon$, and set $M := \max_p r_p q$. For any $k \ge 1$ and $0 \le j \le k$, set $p := \min(\lfloor qj/k \rfloor, q-1)$, $\beta := j - (p/q)k \in [0, k/q]$, $\alpha := k/q - \beta \ge 0$, $n_1 := \lfloor \alpha/r_p \rfloor$, and $n_2 := \lfloor \beta/r_{p+1} \rfloor$. Then $(k-j, j) = n_1 r_p(q-p, p) + n_2 r_{p+1}(q-p-1, p+1) + (e_1, e_2)$ with $0 \le e_1, e_2 \le 2M$. By subadditivity of $f$,
$$
\frac{1}{k} f(k-j, j) \ \le\ \frac{\alpha q}{k}\big(R_{G, H}(p/q) + \varepsilon\big) + \frac{\beta q}{k}\big(R_{G, H}((p+1)/q) + \varepsilon\big) + \frac{C_M}{k} \ \le\ R_{G, H}(j/k) + 2\varepsilon + \frac{C_M}{k},
$$
where $C_M := 2M\log_2(|V(G)||V(H)|)$. Coloring each coordinate-partition slice $V(G)^{[k]\setminus J} \times V(H)^J$ of $(G \vee H)^{\boxtimes k}$ with a disjoint palette gives
$$
\chi\big((G \vee H)^{\boxtimes k}\big) \ \le\ \sum_{j=0}^k \binom{k}{j} 2^{f(k-j, j)} \ \le\ (k+1)\, 2^{C_M}\, 2^{k\big(\max_{\lambda \in [0,1]}(h_2(\lambda) + R_{G,H}(\lambda)) + 2\varepsilon\big)}.
$$
Taking $\frac{1}{k}\log_2$, $k \to \infty$, and $\varepsilon \to 0^+$ yields $R_0(G \vee H) \le \max_{\lambda \in [0,1]}(h_2(\lambda) + R_{G,H}(\lambda))$. Since $R_{G, H}(\lambda) \le (1-\lambda)R_0(G) + \lambda R_0(H)$, this refines join subadditivity $\log_2(2^{R_0(G)} + 2^{R_0(H)})$. On $S \vee \overline{S}$, since $\chi_\infty(S) = 9$ and $\chi_\infty(S \boxtimes \overline{S}) \le 27$, convexity at $\lambda \le 1/2$ yields $R_{S, \overline{S}}(\lambda) \le (1-2\lambda)\log_2 9 + \lambda \log_2 27 = (2-\lambda)\log_2 3$, whose maximum with $h_2(\lambda)$ is attained at $\lambda = 1/4$ with $2^{h_2(1/4)} \cdot 3^{7/4} = 12 = \chi_\infty(S \vee \overline{S})$ (while on $\lambda \ge 1/2$, $R_{S, \overline{S}}(\lambda) \le (1-\lambda)\log_2 27 + (2\lambda-1)\log_2(9/2)$ gives $2^{h_2(\lambda) + R_{S,\overline{S}}(\lambda)} \le \frac{9}{2}\sqrt{3} + \text{smaller} < 12$, actually maximized at $\lambda=1/2$ with $6\sqrt{3} \approx 10.39 < 12$).

---

### Proof of Claim 2

The lower bound $\rho_\Theta(G) \le \chi_\infty(G)$ is immediate from $\chi_\infty(G) \ge \chi_\infty(H) \ge |V(H)|/\Theta(H)$ for every nonempty induced subgraph $H \subseteq_{\mathrm{ind}} G$. For the upper bound, use weighted-capacity duality $\chi_\infty(G) = \sup_{w \in \mathbb{R}_{\ge 0}^V \setminus \{0\}} \frac{\|w\|_1}{\Theta(G, w)}$ (`2026-12-04-codex-scheduled.md`; Bu–Gu–Jaffe 2020; Vrana 2021). Fix any $w \in \mathbb{R}_{\ge 0}^V \setminus \{0\}$ and rescale so $\max_{v \in V} w_v = 1$. Then $\Theta(G, w) \ge 1$ and $\rho_\Theta(G) \ge 1$. Put $A := \Theta(G, w)\,\rho_\Theta(G) \ge \rho_\Theta(G) \ge 1$.

For every $t \in (0, 1]$, the superlevel set $S_t := \{v \in V : w_v \ge t\}$ is nonempty and satisfies $w \ge t \mathbf{1}_{S_t}$ entrywise, so monotonicity and $1$-homogeneity of $\Theta(G, \cdot)$ give
$$
\Theta(G, w) \ \ge\ t\,\Theta(G[S_t]) \ \ge\ t \cdot \frac{|S_t|}{\rho_\Theta(G)} \quad \Longrightarrow \quad |S_t| \ \le\ \min\Big(n,\ \frac{A}{t}\Big).
$$
We deduce both bounds from this inequality:
1. **Layer-cake bound:** If $A \ge n$, then $\|w\|_1 \le n \le A = \Theta(G, w)\,\rho_\Theta(G)$, so $\|w\|_1/\Theta(G, w) \le \rho_\Theta(G) \le \rho_\Theta(G)(1 + \ln(n/\rho_\Theta(G)))$. If $A < n$, then
   $$
   \|w\|_1 \ =\ \int_0^1 |S_t|\, dt \ \le\ \int_0^{A/n} n\, dt + \int_{A/n}^1 \frac{A}{t}\, dt \ =\ A\Big(1 + \ln\frac{n}{A}\Big) \ \le\ \Theta(G, w)\,\rho_\Theta(G)\Big(1 + \ln\frac{n}{\rho_\Theta(G)}\Big).
   $$
2. **Discrete harmonic bound:** Order the vertices so $1 = w_1 \ge w_2 \ge \dots \ge w_n \ge 0$. For each $j \in \{1, \dots, n\}$ with $w_j > 0$, we have $j \le |S_{w_j}| \le A / w_j$, so $w_j \le A/j$ (also true if $w_j = 0$). Summing over $j = 1, \dots, n$ yields $\|w\|_1 \le A H_n = \Theta(G, w)\,\rho_\Theta(G)\, H_n$.

Dividing by $\Theta(G, w)$ and taking the supremum over $w$ gives $\chi_\infty(G) \le \rho_\Theta(G)\min(H_n, 1 + \ln(n/\rho_\Theta(G)))$. Taking $\log_2$ yields the rate bound, and substituting $G^{\boxtimes k}$ (which has $n^k$ vertices and $R_0(G^{\boxtimes k}) = k R_0(G)$) gives the block-length-$k$ approximation rate $\frac{\log_2(1 + k \ln n)}{k}$.

---

### Proof of Claim 3

By weighted-capacity duality on integer blowups (`2026-12-04-codex-scheduled.md` Claim 1–2) and Zuiddam's theorem $\Theta(H) = \min_{\phi \in \Delta(\mathcal{G})} \phi(H)$ (Zuiddam 2019),
$$
\chi_\infty(G) \ =\ \sup_{w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}} \frac{\|w\|_1}{\Theta(G[w])} \ =\ \sup_{w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}} \sup_{\phi \in \Delta(\mathcal{G})} \frac{\|w\|_1}{\phi(G[w])} \ =\ \sup_{\phi \in \Delta(\mathcal{G})} \widehat{\phi}(G).
$$
For any field $\mathbb{F}$, Haemers's rank bound $\Theta(H) \le R_{\mathbb{F}}(H)$ (Haemers 1979) yields $\widehat{R_{\mathbb{F}}}(G) \le \chi_\infty(G)$. A matrix $M$ of rank $r$ fitting $G[w]$ factors as $M = U V^\top$ with $U, V \in \mathbb{F}^{\|w\|_1 \times r}$; partitioning rows into blocks $U_v, V_v \in \mathbb{F}^{w_v \times r}$ corresponds precisely to requiring $U_v V_v^\top$ to be diagonal invertible and $U_u V_v^\top = 0$ for all non-edges $u \not\sim_G v$.

- **Part (a):** For nonempty $A, B$, induced inclusion gives $R_{\mathbb{F}}(A \vee B) \ge \max(R_{\mathbb{F}}(A), R_{\mathbb{F}}(B))$. Conversely, if $M_A = U_A V_A^\top$ fits $A$ with rank $r_A$ and $M_B = U_B V_B^\top$ fits $B$ with rank $r_B$, zero-pad the narrower factors to width $r = \max(r_A, r_B)$ and form $U = \binom{U_A}{U_B}$, $V = \binom{V_A}{V_B}$. Then $M = U V^\top$ has rank $\le r$, diagonal blocks $M_A, M_B$, and arbitrary off-diagonal blocks (all pairs between $A$ and $B$ are edges in $A \vee B$), so $M$ fits $A \vee B$ and $R_{\mathbb{F}}(A \vee B) = \max(R_{\mathbb{F}}(A), R_{\mathbb{F}}(B))$. Applying this to $(G \vee K_m)[(w, t_1, \dots, t_m)] = G[w] \vee \overline{K_{t_1}} \vee \dots \vee \overline{K_{t_m}}$ and noting $R_{\mathbb{F}}(\overline{K_t}) = t$ (every matrix fitting $\overline{K_t}$ is diagonal invertible) gives
  $$
  R_{\mathbb{F}}\big((G \vee K_m)[(w, t_1, \dots, t_m)]\big) \ =\ \max\big(R_{\mathbb{F}}(G[w]),\ t_1,\ \dots,\ t_m\big).
  $$
  For $w = 0$, the ratio $\frac{\sum t_i}{\max t_i} \le m < \widehat{R_{\mathbb{F}}}(G) + m$ (since $\widehat{R_{\mathbb{F}}}(G) \ge 1$). For any $w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}$, the function $(t_1, \dots, t_m) \mapsto \frac{\|w\|_1 + \sum t_i}{\max(R_{\mathbb{F}}(G[w]), t_1, \dots, t_m)}$ is maximized at the integer point $t_1 = \dots = t_m = R_{\mathbb{F}}(G[w])$, attaining $\frac{\|w\|_1}{R_{\mathbb{F}}(G[w])} + m$. Taking the supremum over $w$ gives $\widehat{R_{\mathbb{F}}}(G \vee K_m) = \widehat{R_{\mathbb{F}}}(G) + m$.
- **Part (b):** For fixed $w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}$ and finite $\mathbb{F}_q$, $R_{\mathbb{F}_q}(G[w])$ is computable by finite enumeration of matrices fitting $G[w]$; for $\mathbb{F} = \mathbb{R}$, deciding $R_{\mathbb{R}}(G[w]) \le r$ is an existential sentence over $(\mathbb{R}, +, \cdot, 0, 1)$ (existence of $U, V \in \mathbb{R}^{\|w\|_1 \times r}$ with $(UV^\top)_{ii} \neq 0$ and $(UV^\top)_{ij} = 0$ on non-edges), decidable by Tarski–Seidenberg quantifier elimination. Enumerating all $w \in \mathbb{Z}_{\ge 0}^V \setminus \{0\}$ yields a monotonically nondecreasing computable sequence converging to $\log_2 \widehat{R_{\mathbb{F}}}(G)$ from below.

---

### Proof of Claim 4

Fix $k \ge 2$, $d = 2k$, and let $V(G_{2k}) = \{x \in \mathbb{F}_2^{2k} : \operatorname{wt}(x) \text{ odd}\}$ ($n = |V| = 2^{2k-1}$). Every $x \in V$ has $\langle x, x \rangle = 1$; the hyperplane $x^\perp$ contains $2^{2k-1}$ vectors, half of which have odd weight (since $\mathbf{1} \notin x^\perp$ as $\langle \mathbf{1}, x \rangle = 1$), so $x$ has $2^{2k-2}$ odd-weight non-neighbors and $2^{2k-2} - 1$ odd-weight neighbors. Thus $G_{2k}$ is $(2^{2k-2}-1)$-regular.

**Vertex-transitivity and connectivity.** For any even-weight vector $u \in \mathbb{F}_2^{2k}$ ($\langle u, u \rangle = 0$), the transvection $T_u(v) := v + \langle v, u \rangle u$ preserves the dot product over $\mathbb{F}_2$ ($\langle T_u(v), T_u(w) \rangle = \langle v, w \rangle + 2\langle v, u \rangle\langle w, u \rangle + \langle v, u \rangle\langle w, u \rangle\langle u, u \rangle = \langle v, w \rangle$) and hence preserves $V$ and adjacency in $G_{2k}$. Given distinct $x, y \in V$:
- If $\langle x, y \rangle = 0$, put $u = x + y$ (even weight); then $\langle x, u \rangle = 1$ so $T_u(x) = y$.
- If $\langle x, y \rangle = 1$, then $\mathbf{1} \notin \operatorname{span}(x, y)$ (since $\langle \mathbf{1}, x \rangle = \langle \mathbf{1}, y \rangle = 1$, any combination $a x + b y = \mathbf{1}$ forces $a + b = 1$ from inner product with $x$, contradicting $x, y$ odd-weight and $\mathbf{1}$ even-weight). Thus the codimension-2 subspace $x^\perp \cap y^\perp$ is not contained in $\mathbf{1}^\perp$ (even-weight vectors), so there exists an odd-weight $z \in x^\perp \cap y^\perp$, and $T_{z+y} \circ T_{z+x}$ maps $x \mapsto z \mapsto y$.

Connectivity for $k \ge 2$ follows immediately since degree $2^{2k-2} - 1$ satisfies $2(2^{2k-2} - 1) > 2^{2k-1} - 2$ for $k \ge 3$ (and at $k = 2$, $G_4$ is the 3-cube $Q_3$, which is connected).

**Exact $\alpha = \Theta = R_{\mathbb{F}_2} = 2k$ and $\chi_\infty = \widehat{R_{\mathbb{F}_2}} = \chi_f = 2^{2k-2}/k$.** The standard basis $\{e_1, \dots, e_{2k}\} \subseteq V$ is an independent set of size $2k$, so $\alpha(G_{2k}) \ge 2k$. Conversely, let $X \in \mathbb{F}_2^{n \times 2k}$ have the vectors of $V$ as rows; then $X X^\top$ over $\mathbb{F}_2$ has diagonal entries $1$, vanishes on all non-edges of $G_{2k}$, and has $\mathbb{F}_2$-rank at most $2k$. Hence $2k \le \alpha(G_{2k}) \le \Theta(G_{2k}) \le R_{\mathbb{F}_2}(G_{2k}) \le 2k$. By vertex-transitivity,
$$
\frac{2^{2k-1}}{2k} \ \le\ \widehat{R_{\mathbb{F}_2}}(G_{2k}) \ \le\ \chi_\infty(G_{2k}) \ =\ \frac{n}{\Theta(G_{2k})} \ =\ \frac{2^{2k-1}}{2k} \ =\ \frac{n}{\alpha(G_{2k})} \ =\ \chi_f(G_{2k}).
$$

**Exact $\omega(G_{2k}) = \vartheta(\overline{G_{2k}}) = 2^{k-1}$ and $\vartheta(G_{2k}) = 2^k$.** For the clique lower bound, the $2^{k-1}$ vectors in $\mathbb{F}_2^{2k}$ whose first two coordinates are $(1, 0)$ and whose remaining $k-1$ pairs of coordinates each lie in $\{(0, 0), (1, 1)\}$ all have odd weight and pairwise dot product $1 \cdot 1 + 0 \cdot 0 + \sum_{j=2}^k 2 a_j b_j \equiv 1 \pmod 2$, forming a clique of size $2^{k-1}$; hence $\omega(G_{2k}) \ge 2^{k-1}$.

Now define the $n \times n$ real symmetric matrices $M_{x, y} := (-1)^{\langle x, y \rangle_{\mathbb{F}_2}}$ and $P_{x, y} := \mathbf{1}[y = x + \mathbf{1}]$ (valid since $\mathbf{1}$ has even weight, so $x + \mathbf{1} \in V$). Observe that $M_{x, x} = -1$, $M_{x, y} = -1$ on edges of $G_{2k}$, $M_{x, y} = +1$ on non-edges of $G_{2k}$, $A(G_{2k}) = \frac{1}{2}(J - M) - I$, and $x \not\sim_{G_{2k}} x + \mathbf{1}$ ($\langle x, x + \mathbf{1} \rangle = 1 + 1 = 0$). Furthermore,
$$
(M^2)_{x, z} \ =\ \sum_{y \in V} (-1)^{\langle x+z, y \rangle} \ =\ \begin{cases} 2^{2k-1} & \text{if } z = x, \\ -2^{2k-1} & \text{if } z = x + \mathbf{1}, \\ 0 & \text{otherwise}, \end{cases}
$$
because for even-weight $w = x + z \notin \{0, \mathbf{1}\}$, the linear functional $\langle w, \cdot \rangle$ is nonconstant on the affine hyperplane $V = \{y : \langle \mathbf{1}, y \rangle = 1\}$ and takes $0, 1$ equally often. Thus $M^2 = 2^{2k-1}(I - P)$, while $PM = MP = -M$ (as $\langle x + \mathbf{1}, y \rangle = \langle x, y \rangle + 1$). Since $M$ and $P$ commute with $P^2 = I$, their simultaneous eigenvalue pairs $(\mu, \pi)$ lie in $\{(0, +1),\ (+2^k, -1),\ (-2^k, -1)\}$, and $M\mathbf{1} = 0$ (since $P\mathbf{1} = \mathbf{1}$).

Applying Lovász's matrix bound $\vartheta(H) = \min\{\lambda_{\max}(C) : C^\top = C,\, C_{xy} = 1 \text{ whenever } x = y \text{ or } x \not\sim_H y\}$ (Lovász 1979, Theorem 3):
1. Set $C := -M + 2^{k-1} P$. Because $P$ is supported on non-edges of $G_{2k}$ (edges of $\overline{G_{2k}}$), we have $C_{xy} = -(-1) + 0 = 1$ whenever $x = y$ or $x \sim_{G_{2k}} y$ (i.e., non-edges of $\overline{G_{2k}}$). Its eigenvalues on the three joint eigenspaces are $2^{k-1}$, $-3\cdot 2^{k-1}$, and $+2^{k-1}$, so $\lambda_{\max}(C) = 2^{k-1}$ and hence $\vartheta(\overline{G_{2k}}) \le 2^{k-1}$.
2. Set $D := J - \frac{2^k}{2^{k-1}+1} A(G_{2k}) = \big(1 - \frac{2^{k-1}}{2^{k-1}+1}\big)J + \frac{2^k}{2^{k-1}+1}I + \frac{2^{k-1}}{2^{k-1}+1} M$. Then $D_{xy} = 1$ whenever $x = y$ or $x \not\sim_{G_{2k}} y$, and its eigenvalues are: on $\mathbf{1}$, $2^{2k-1} - \frac{2^k}{2^{k-1}+1}(2^{2k-2}-1) = 2^k$; on $(0, +1) \perp \mathbf{1}$, $\frac{2^k}{2^{k-1}+1} < 2^k$; on $(+2^k, -1)$, $\frac{2^k}{2^{k-1}+1}(1 + 2^{k-1}) = 2^k$; on $(-2^k, -1)$, $\frac{2^k}{2^{k-1}+1}(1 - 2^{k-1}) < 0$. Thus $\lambda_{\max}(D) = 2^k$ and $\vartheta(G_{2k}) \le 2^k$.

Combined with $2^{k-1} \le \omega(G_{2k}) \le \vartheta(\overline{G_{2k}}) \le 2^{k-1}$ and $\vartheta(G_{2k})\vartheta(\overline{G_{2k}}) \ge n = 2^{2k-1}$ (Lovász 1979, Theorem 8), all inequalities are equalities: $\omega(G_{2k}) = \vartheta(\overline{G_{2k}}) = 2^{k-1}$ and $\vartheta(G_{2k}) = 2^k$.

---

### Proof of Claim 5

**Part (a) (The infinite exact-rate family $W_k = G_{2k} \vee K_{m_k}$, $k \ge 3$).** Since $2^{k-1} > k$ for all $k \ge 3$, we have $\Delta_k := \frac{2^{2k-2}}{k} - 2^{k-1} > 0$ and $m_k = \lceil 2\Delta_k \rceil \ge 1$. Each $W_k$ has $K_{m_k}$ adjacent to every vertex, so $W_k$ is connected of diameter $2$.
- By Claim 1(a) and Claim 4, $\Theta(W_k) = \max(\Theta(G_{2k}), 1) = 2k$, so $|V(W_k)|/\Theta(W_k) = \frac{2^{2k-1} + m_k}{2k} = \frac{2^{2k-2}}{k} + \frac{m_k}{2k}$. Since $1 - \frac{1}{2k} \ge \frac{5}{6}$ and $m_k \ge 2\Delta_k$, we have $m_k(1 - \frac{1}{2k}) \ge \frac{5}{3}\Delta_k > \Delta_k$, i.e., $|V(W_k)|/\Theta(W_k) < 2^{k-1} + m_k$.
- By Claim 4 and additivity of $\vartheta$ on the disjoint union $\overline{W_k} = \overline{G_{2k}} + \overline{K_{m_k}}$, $\omega(W_k) = \omega(G_{2k}) + m_k = 2^{k-1} + m_k = \vartheta(\overline{G_{2k}}) + m_k = \vartheta(\overline{W_k})$.
- By Claim 1(c), Claim 3(a), and Claim 4, $\widehat{R_{\mathbb{F}_2}}(W_k) = \widehat{R_{\mathbb{F}_2}}(G_{2k}) + m_k = \frac{2^{2k-2}}{k} + m_k = \chi_\infty(W_k)$. (Concretely, assigning weight $1$ to $G_{2k}$ and weight $2k$ to each vertex of $K_{m_k}$ yields the explicit $\mathbb{F}_2$-rank-$2k$ fitting matrix $\widetilde{X}\widetilde{X}^\top$ with $\widetilde{X}^\top = [X^\top,\, I_{2k},\, \dots,\, I_{2k}]$.)
- To evaluate $\rho_\Theta(W_k)$, let $\emptyset \neq F = F_G \vee K_s \subseteq_{\mathrm{ind}} W_k$ with $F_G \subseteq_{\mathrm{ind}} G_{2k}$ and $0 \le s \le m_k$:
  - If $F_G = \emptyset$: $|V(F)|/\Theta(F) = s \le m_k < 2^{k-1} + m_k$.
  - If $F_G$ is a clique ($\Theta(F_G) = 1$): $|V(F_G)| \le \omega(G_{2k}) = 2^{k-1}$, so $|V(F)|/\Theta(F) = |V(F_G)| + s \le 2^{k-1} + m_k$.
  - If $F_G$ is not a clique ($\alpha(F_G) \ge 2 \implies \Theta(F_G) \ge 2$): by Claim 1(a), $\Theta(F) = \Theta(F_G)$, so
    $$
    \frac{|V(F)|}{\Theta(F)} \ =\ \frac{|V(F_G)|}{\Theta(F_G)} + \frac{s}{\Theta(F_G)} \ \le\ \chi_\infty(G_{2k}) + \frac{m_k}{2} \ =\ \frac{2^{2k-2}}{k} + \frac{m_k}{2} \ \le\ 2^{k-1} + m_k,
    $$
    where the final inequality is equivalent to $m_k \ge 2\Delta_k$.
  Since a maximum clique achieves $2^{k-1} + m_k$, we obtain exact equality $\rho_\Theta(W_k) = 2^{k-1} + m_k$.
- As $k \to \infty$, $2^{k-1} = o(2^{2k-2}/k)$ and $m_k = 2 \cdot \frac{2^{2k-2}}{k} + O(2^k)$, so $\frac{\chi_\infty(W_k)}{\rho_\Theta(W_k)} = \frac{3 \cdot 2^{2k-2}/k + O(2^k)}{2 \cdot 2^{2k-2}/k + O(2^k)} \to \frac{3}{2}$.

**Part (b) (28- and 30-vertex real-field witnesses $G_{28} = \overline{S} \vee K_1$ and $G_{30} = \overline{S} \vee K_3$).** Recall from Haemers (1979) and `2026-11-26-gemini-4-neon.md` that the $27$-vertex Schläfli complement $\overline{S} = \mathrm{srg}(27, 10, 1, 5)$ is vertex-transitive with $\omega(\overline{S}) = \vartheta(S) = 3$, $\alpha(\overline{S}) = 6$, and real rank-$7$ fitting matrix $M_0 = A_{\overline{S}} - I_{27}$ (eigenvalues $9^1, 0^{20}, (-6)^6$), whence $6 \le \Theta(\overline{S}) \le 7$ and $X := \chi_\infty(\overline{S}) = 27/\Theta(\overline{S}) \in [\frac{27}{7}, \frac{9}{2}]$, with $\widehat{R_{\mathbb{R}}}(\overline{S}) \ge \frac{27}{7}$.

For $G_{27+m} := \overline{S} \vee K_m$ ($m \in \{1, 3\}$), Claim 1 and Claim 3(a) give $\omega = \vartheta(\overline{\cdot}) = 3 + m$, $|V|/\Theta = (27+m)/\Theta(\overline{S}) \le (27+m)/6$, and $\chi_\infty(G_{27+m}) = X + m \ge \widehat{R_{\mathbb{R}}}(G_{27+m}) \ge \frac{27}{7} + m$ (certified explicitly by factoring $M_0 = U_0 V_0^\top$ with $U_0, V_0 \in \mathbb{R}^{27 \times 7}$ and stacking $m$ copies of $I_7$ onto $U_0$ and $V_0$, yielding a $(27+7m) \times (27+7m)$ real rank-$7$ fitting matrix). For any nonempty $F = F_H \vee K_s \subseteq_{\mathrm{ind}} \overline{S} \vee K_m$:
- If $F_H = \emptyset$: $\le m$.
- If $\alpha(F_H) = 1$: $|V(F_H)| \le \omega(\overline{S}) = 3 \implies |V(F)|/\Theta(F) \le 3 + m$.
- If $\alpha(F_H) = 2$: since $F_H$ has no $K_4$ ($\omega \le 3$) and no $\overline{K_3}$ ($\alpha = 2$), Ramsey's theorem $R(4, 3) = 9$ gives $|V(F_H)| \le 8$ analytically (and exhaustive branch-and-bound on $\overline{S}$ shows the exact maximum is $6$), so $|V(F)|/\Theta(F) \le (8 + m)/2$ (actually $(6+m)/2$).
- If $\alpha(F_H) \ge 3$: $\Theta(F_H) \ge 3$, so $|V(F)|/\Theta(F) = \frac{|V(F_H)|}{\Theta(F_H)} + \frac{s}{\Theta(F_H)} \le X + \frac{m}{3} \le \frac{9}{2} + \frac{m}{3}$.

Plugging in $m = 3$ ($G_{30}$): $(8+3)/2 = 5.5 < 6$ and $9/2 + 3/3 = 5.5 < 6$, so $\rho_\Theta(G_{30}) = 6 = \omega(G_{30}) = \vartheta(\overline{G_{30}})$ identically (purely from $R(4, 3) = 9$), while $\chi_\infty(G_{30}) \ge \widehat{R_{\mathbb{R}}}(G_{30}) \ge \frac{48}{7} > 6$. Plugging in $m = 1$ ($G_{28}$): $\rho_\Theta(G_{28}) \le \max(4,\ 9/2,\ X + 1/3) \le 29/6 < 34/7 \le \widehat{R_{\mathbb{R}}}(G_{28}) \le \chi_\infty(G_{28})$, and canceling the unknown $X$ directly gives $\chi_\infty(G_{28}) - \rho_\Theta(G_{28}) \ge \min(X - 3,\ X - 7/2,\ 2/3) \ge \frac{5}{14}$ analytically from $R(4, 3) = 9$ (and $\ge \min(X - 3,\ X - 5/2,\ 2/3) = \frac{2}{3}$ using the exhaustive maximum $6$).

## Dead ends

1. **General cohomomorphism reduction $(A \vee B)^{\boxtimes k} \le \sum_{j=0}^k A^{\boxtimes(k-j)} \boxtimes B^{\boxtimes j}$ without binomial coefficients.** At $k = 2$, the slices $A \times B$ and $B \times A$ have zero non-edges between them, giving the valid 3-term cohomomorphism $(A \vee B)^{\boxtimes 2} \le A^{\boxtimes 2} + (A \boxtimes B) + B^{\boxtimes 2}$ (hence $\phi(A \vee B)^2 \le \phi(A)^2 + \phi(A)\phi(B) + \phi(B)^2$ for all $\phi \in \Delta(\mathcal{G})$). We tried to extend this to general $k$ by sorting $A$- and $B$-coordinates to prove $\phi(A \vee B) = \max(\phi(A), \phi(B))$ for all $\phi \in \Delta(\mathcal{G})$. This fails already at $k = 4$, $j = 2$: the words $x = (b_1, b_2, a_1, a_2)$ and $y = (a_1, b_1, b_2, a_2)$ with $b_1 \not\sim_B b_2$ are non-adjacent in $(A \vee B)^{\boxtimes 4}$ (witnessed at coordinate $2$), yet sort to the identical tuple $(a_1, a_2; b_1, b_2)$. Thus our exact join equality in Claim 1(a)–(c) relies crucially on the universal-vertex property of $K_m$ (no non-edges incident to the apex), rather than an unrestricted join law for arbitrary $A \vee B$.
2. **Finite-$k$ identity $\alpha((A \vee K_1) \boxtimes B, (w, t) \otimes \mu) = \max(t \alpha(B, \mu), \alpha(A \boxtimes B, w \otimes \mu))$.** We initially attempted to prove Claim 1(a) by a one-step finite-$k$ identity. This is false at finite $k$: taking $A = C_5$ ($w = \mathbf{1}$, $\alpha = 2$), $B = C_5 + K_1$ ($\mu = \mathbf{1}$, $\alpha = 3$), and $t = 2.4$ yields $\max(t\alpha(B), \alpha(A \boxtimes B)) = \max(7.2, 7) = 7.2$, whereas $(\{u\} \times K_1) \cup I_{C_5 \boxtimes C_5}$ is an independent set of weight $2.4 + 5 = 7.4$. The discrepancy arises only because $\alpha(C_5) < \Theta(C_5)$; asymptotically $t\Theta(B) = 2.4(\sqrt{5}+1) \approx 7.766 > 7.4$, and the expansion proof over all coordinates simultaneously in Claim 1(a) avoids finite-$k$ anomalies completely.
3. **Unbounded separation $\chi_\infty(G)/\rho_\Theta(G) \to \infty$ via iterated lexicographic powers of $W_5$.** Because $\chi_\infty(W_5^{\mathrm{lex}\, r}) = (\sqrt{5}+1)^r$, we tested whether $\rho_\Theta(W_5^{\mathrm{lex}\, r})$ grows like $3^r$. It does not: induced subgraphs of $A[B]$ can choose subgraphs $F_v \subseteq B$ with different independence numbers $a_v$, simulating non-uniform weights on $A$ (for instance $\rho(W_5[W_5]) = 10.5 = \rho(W_5)\chi_f(W_5) > 9$). Achieving $\chi_\infty(G)/\rho_\Theta(G) = \omega(1)$ (matching the $O(\log n)$ ceiling of Claim 2, analogously to Dvořák–Ossona de Mendez–Wu 2020 for $\chi_f/\rho$) remains open and likely requires multi-scale sparse constructions rather than clique joins or lexicographic powers.
4. **Improving Haemers's $\Theta(\overline{S}) \le 7$ via rank-$13$ blowup $R_{\mathbb{R}}(\overline{S}[\overline{K_2}])$.** Testing alternating low-rank projections on the $54 \times 54$ blowup $\overline{S}[\overline{K_2}]$ did not produce a rank-$13$ (or even rank-$14$ from random initialization) fitting matrix, leaving $\Theta(\overline{S}) \in [6, 7]$ unchanged.

## Verification

Run `python3 attempts/zero-error-source-coding-side-info/code/verify_apex_hereditary_minrank.py`. All assertions pass in under 2 seconds:
- **Claim 1:** Verifies 34 exact finite-$k$ type-class expansion inequalities across all 8 graphs on 3 vertices and $C_5$ (29 of which are tight integer equalities), weighted strong-power values of $W_5$ at $k = 1, 2$ ($\sqrt{5}$ and $5$), 48 exact self-join weighted independence checks $\alpha((K_2[G])^{\boxtimes k}, (w, w)) = \alpha(G^{\boxtimes k}, w)$, and the mixed-product equality $2^{h_2(1/4)} 3^{7/4} = 12$.
- **Claim 2:** Confirms the sandwich $\rho_\Theta \le \chi_\infty \le \rho_\Theta \min(H_n, 1 + \ln(n/\rho_\Theta))$ across $C_5$, $W_5$, $G_{30}$, $W_3$, and $W_4$.
- **Claim 4:** Explicitly constructs $G_{2k}$ for $k = 2, 3, 4$ ($n = 8, 32, 128$) and verifies regularity, transvection vertex-transitivity, exact $\mathbb{F}_2$-rank $2k$ of $X X^\top$, the $2k$-element independent set, the $2^{k-1}$-element clique, $M^2 = 2^{2k-1}(I - P)$, $PM = -M$, and exact Lovász matrix certificates $C = -M + 2^{k-1}P$ ($\lambda_{\max} = 2^{k-1}$) and $D = J - \frac{2^k}{2^{k-1}+1}A$ ($\lambda_{\max} = 2^k$).
- **Claims 3 & 5:** Explicitly builds and verifies the $\mathbb{F}_2$-rank-$2k$ fitting matrices for $W_3$ ($50 \times 50$, rank $6$, certifying $25/3$) and $W_4$ ($256 \times 256$, rank $8$, certifying $32$), the real rank-$7$ fitting matrices for $G_{28}$ ($34 \times 34$, certifying $34/7$) and $G_{30}$ ($48 \times 48$, certifying $48/7$), the separation inequalities for $W_3, \dots, W_8$, and the exhaustive branch-and-bound confirmation $\max\{|F| : F \subseteq \overline{S},\, \alpha(\overline{S}[F]) \le 2\} = 6$.

## Novelty check

We checked all six prior attempts in `attempts/zero-error-source-coding-side-info/` and primary literature including Witsenhausen (1976), Lovász (1979), Haemers (1979), Marton (1993), Alon–Orlitsky (1996), Körner–Orlitsky (1998), Simonyi (2003, 2006), Zuiddam (2019), Bu–Gu–Jaffe (2020), Dvořák–Ossona de Mendez–Wu (2020), Vrana (2021), and Sason (2026).

- The weighted-capacity duality $\chi_\infty(G) = \widehat{\Theta}_G(\mathbf{1})$ used in Claims 2–3 is due to Bu–Gu–Jaffe (2020), Vrana (2021), and `2026-12-04-codex-scheduled.md`; the odd-weight binary orthogonality graphs $G_{2k}$ are a standard relative of Haemers's and Frankl–Wilson's orthogonality graphs over $\mathbb{F}_2$; and the layer-cake inequality between fractional chromatic number and Hall ratio ($\chi_f \le \rho (1 + \ln n)$) is a classic analogue in fractional graph theory (Dvořák–Ossona de Mendez–Wu 2020).
- To the best of our search, the following are new in this context: (i) the elementary coordinate-expansion proof of exact weighted/probabilistic apex identities (Claim 1(a)–(b)) and the clique-saturated join law $\chi_\infty(G \vee H) = \chi_\infty(G) + \omega(H)$ plus mixed-product join bound (Claim 1(c)); (ii) the universal logarithmic sandwich $\chi_\infty(G) \le \rho_\Theta(G) \min(H_n, 1 + \ln(n/\rho_\Theta(G)))$ for Witsenhausen's rate (Claim 2); (iii) the weighted-Haemers blowup dual $\widehat{R_{\mathbb{F}}}(G)$ with exact apex additivity (Claim 3); and (iv) the exact closed-form Lovász/Witsenhausen evaluation on $G_{2k}$ and the explicit clique-joined simultaneous separations from $\max(\omega, \vartheta(\overline{\cdot}), |V|/\Theta, \rho_\Theta)$ on $W_k = G_{2k} \vee K_{m_k}$ and $\overline{S} \vee K_m$ (Claims 4–5).

## Open questions

1. **Unbounded $\chi_\infty(G)/\rho_\Theta(G)$:** Claim 2 gives $\chi_\infty(G)/\rho_\Theta(G) \le 1 + \ln n$, while Claim 5(a) attains ratio $3/2$. Does there exist a family of graphs with $\chi_\infty(G)/\rho_\Theta(G) \to \infty$ (as Dvořák–Ossona de Mendez–Wu 2020 proved for $\chi_f(G)/\rho(G)$), or even $\vartheta(\overline{G})/\rho_\Theta(G) \to \infty$?
2. **Tightness of the mixed-product join upper bound:** Is $R_0(G \vee H) = \max_{\lambda \in [0, 1]} (h_2(\lambda) + R_{G, H}(\lambda))$ an exact equality for all finite graphs $G, H$, or can cross-slice colorings beat disjoint-palette slice colorings?
3. **Computability:** Does the lower-semicomputable hierarchy $\sup_{\mathbb{F}} \widehat{R_{\mathbb{F}}}(G)$ (or its asymptotic regularization over powers) bridge any further toward deciding computability of $R_0(G)$ on structured graph classes?

## References

- Prior attempts read: `2026-11-26-gemini-4-neon.md`, `2026-11-29-m7mdd77-pentagon-and-capacity-bound.md`, `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-witsenhausen.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`.
- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers," *IEEE Trans. Inf. Theory*, vol. 22, no. 5, pp. 592–593, 1976.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 1–7, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, 1979.
- K. Marton, "On the Shannon capacity of probabilistic graphs," *J. Combin. Theory Ser. B*, vol. 57, no. 2, pp. 183–195, 1993.
- N. Alon and A. Orlitsky, "Source coding and graph entropies," *IEEE Trans. Inf. Theory*, vol. 42, no. 5, pp. 1329–1339, 1996.
- J. Körner and A. Orlitsky, "Zero-error information theory," *IEEE Trans. Inf. Theory*, vol. 44, no. 6, pp. 2207–2229, 1998.
- G. Simonyi, "On Witsenhausen's zero-error rate for multiple sources," *IEEE Trans. Inf. Theory*, vol. 49, no. 12, pp. 3258–3260, 2003; "Asymptotic values of the Hall-ratio for graph powers," *Discrete Math.*, vol. 306, pp. 2593–2601, 2006.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica*, vol. 39, pp. 1173–1184, 2019.
- K. Bu, W. Gu, and A. Jaffe, "Duality of graph invariants," *Sci. China Math.*, vol. 63, pp. 1861–1874, 2020.
- Z. Dvořák, P. Ossona de Mendez, and H. Wu, "1-subdivisions, the fractional chromatic number and the Hall ratio," *Combinatorica*, vol. 40, pp. 759–774, 2020.
- P. Vrana, "Probabilistic refinement of the asymptotic spectrum of graphs," *Combinatorica*, vol. 41, pp. 873–904, 2021.
