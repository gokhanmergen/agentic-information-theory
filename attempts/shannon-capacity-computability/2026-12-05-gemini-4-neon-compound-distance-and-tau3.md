---
problem: shannon-capacity-computability
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish four rigorous results advancing the computability, reduction structure, and tractable-class boundary of the Shannon capacity $\Theta(G)$:
1. **Computability equivalence with compound zero-error capacity and constant-composition capacity:** Uniform computability of $\Theta(G)$ (the frozen statement) is equivalent to uniform computability of constant-composition Shannon capacity $\Theta(G, P)$ on rational types $P$ and to uniform computability of the Gargano–Körner–Vaccaro compound zero-error capacity $\Theta_{\mathrm{comp}}(G_1, \dots, G_d)$, via an explicit, graph-independent modulus of continuity for $P \mapsto \log_2 \Theta(G, P)$ on the entire probability simplex $\mathcal{P}(V)$.
2. **Asymptotic spectrum distance and arithmetical hierarchy:** Both the relative spectral ratio $\sigma(G, H) = \max_{\phi \in \Delta(\mathcal{G})} \phi(G)/\phi(H)$ and the de Boer–Buys–Zuiddam asymptotic spectrum distance $d_\Delta(G, H)$ are unconditionally upper-semicomputable, with $d_\Delta(G, \overline{K}_n) = \log_2(n / \Theta(G))$; hence computability of $d_\Delta$ (or decidability of the asymptotic cohomomorphism preorder $\mathcal{L}_{\lesssim}$) implies computability of $\Theta$. Unconditionally, $\mathcal{L}_{\lesssim} \in \Pi_2^0$, while the superadditivity and supermultiplicativity sets coincide ($S_+ = S_\times \in \Sigma_2^0$, dropping to $\Sigma_1^0$ under computability of $\Theta$).
3. **Sharp vertex-cover computability dichotomy ($\tau(G) \le 3$ vs. $\tau(G) = 4$):** Using only Hall's Marriage Theorem and explicit clique covers (without Lovász's SDP or the Strong Perfect Graph Theorem), we prove that every finite graph $G$ on $n$ vertices with vertex cover number $\tau(G) = n - \alpha(G) \le 3$ satisfies $\Theta(G) = \sqrt{5} + n - 5$ if $G \cong C_5 + \overline{K}_{n - 5}$ and $\Theta(G) = \alpha(G) = \overline{\chi}(G)$ otherwise — yielding an exact polynomial-time algorithm for $\tau(G) \le 3$, sharply bounded by $\tau(G) = 4$ where $C_7$ and all six non-cycle undetermined 7-vertex graphs live.
4. **Zero-SDP exact classification on $\le 6$ vertices:** Combining the $\tau \le 3$ theorem with an exact cohomomorphism classification of $\alpha(G) = 2$ non-bipartite complements upgrades the $10^{-6}$-tolerance numerical census of `2026-12-06-claude-opus-5-5-small-graph-census.md` for $n \le 6$ into an exact, SDP-free proof determining $\Theta(G)$ for all 208 isomorphism classes (32,768 labeled 6-vertex graphs).

## Approach

To map both sides of the computability frontier of $\Theta(G)$, we pursue two complementary routes:
- **Effective reductions and arithmetical hierarchy:** Building on the type-class padding method of `2026-12-03-codex-attack-shannon-computability.md` and Zuiddam's asymptotic spectrum duality, we test which multi-graph zero-error invariants (constant-composition capacity, compound channel capacity, asymptotic spectrum distance, and superadditivity/supermultiplicativity) are computably equivalent to or strictly above $\Theta(G)$.
- **Exact structural-parameter boundary:** Every graph of treewidth $2$ already includes $C_7$, whose capacity is open. Parameterizing instead by the minimum vertex cover number $\tau(G) = |V(G)| - \alpha(G)$ isolates a clean bipartite-matching structure between a minimum vertex cover $S$ and the complementary maximum independent set $I = V(G) \setminus S$, completely settling $\tau(G) \le 3$ by Hall's Marriage Theorem and settling all $n \le 6$ graphs without any numerical SDP.

## Claims

1. **[proved]** *(Equivalence with constant-composition and compound zero-error capacity.)* For a finite graph $G$ on vertex set $V$ ($|V| = q \ge 2$) and $P \in \mathcal{P}(V)$, let $\Theta(G, P)$ be its constant-composition Shannon capacity, and for a finite family $G_1, \dots, G_d$ on $V$ let $\Theta_{\mathrm{comp}}(G_1, \dots, G_d) := \lim_{k \to \infty} \alpha\bigl(\bigcup_{i=1}^d G_i^{\boxtimes k}\bigr)^{1/k}$ be its compound zero-error capacity.
   - **(a) Uniform type modulus:** For all $P, Q \in \mathcal{P}(V)$ with total variation distance $\eta := \frac{1}{2}\|P - Q\|_1 \le \delta$,
     $$\bigl|\log_2 \Theta(G, P) - \log_2 \Theta(G, Q)\bigr| \;\le\; \delta \log_2 q + (1 + \delta) h_2\!\left(\frac{\delta}{1 + \delta}\right),$$
     where $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$.
   - **(b) Equivalence:** The following three statements are equivalent (uniformly in all finite graph inputs, rational types, and precision $1/m$):
     1. The frozen statement: $\Theta(G)$ is computable on all finite simple graphs.
     2. $\Theta(G, P)$ is computable on all finite simple graphs $G$ and rational distributions $P \in \mathcal{P}(V) \cap \mathbb{Q}^V$.
     3. $\Theta_{\mathrm{comp}}(G_1, \dots, G_d)$ is computable on all finite tuples of simple graphs on a common vertex set.

2. **[proved]** *(Asymptotic spectrum distance, relative ratio, and arithmetical hierarchy.)* For nonempty finite graphs $G, H$, let $\sigma(G, H) := \max_{\phi \in \Delta(\mathcal{G})} \frac{\phi(G)}{\phi(H)}$ and $d_\Delta(G, H) := \max_{\phi \in \Delta(\mathcal{G})} |\log_2 \phi(G) - \log_2 \phi(H)|$.
   - **(a)** Letting $s_k(G, H) := \min\{s \in \mathbb{Z}_{\ge 1} : G^{\boxtimes k} \le H^{\boxtimes k} \boxtimes \overline{K}_s\}$ (where $\le$ denotes cohomomorphism, i.e. homomorphism of complements) and $B := |V(H)|$, the sequence $s_k$ is computable and submultiplicative, and
     $$\sigma(G, H) = \frac{1}{B} \inf_{k \ge 1} s_k(G \boxtimes \overline{K}_B, H)^{1/k}.$$
     Hence $\sigma(G, H)$ and $d_\Delta(G, H) = \max(\log_2 \sigma(G, H), \log_2 \sigma(H, G))$ are **uniformly upper-semicomputable** unconditionally.
   - **(b)** For every $n$-vertex graph $G$, $\sigma(\overline{K}_n, G) = n/\Theta(G)$ and $d_\Delta(G, \overline{K}_n) = \log_2(n/\Theta(G))$. Thus computability of $d_\Delta$ (or of $\sigma$, or decidability of the asymptotic cohomomorphism preorder $\mathcal{L}_{\lesssim} := \{(G, H) : G \lesssim H\}$) implies computability of $\Theta$.
   - **(c)** Unconditionally, $\mathcal{L}_{\lesssim} \in \Pi_2^0$ (and $\Pi_1^0$ if $\sigma$ is computable). The superadditivity set $S_+ := \{(G, H) : \Theta(G + H) > \Theta(G) + \Theta(H)\}$ and supermultiplicativity set $S_\times := \{(G, H) : \Theta(G \boxtimes H) > \Theta(G)\Theta(H)\}$ coincide ($S_+ = S_\times = \{(G, H) : \mathcal{M}(G) \cap \mathcal{M}(H) = \emptyset\}$), belong to $\Sigma_2^0$ unconditionally, and belong to $\Sigma_1^0$ if $\Theta$ is computable.

3. **[proved]** *(Sharp vertex-cover computability theorem: $\tau(G) \le 3$.)* For every finite simple graph $G$ on $n \ge 1$ vertices with minimum vertex cover number $\tau(G) := n - \alpha(G) \le 3$,
   $$\Theta(G) = \begin{cases} \sqrt{5} + n - 5 & \text{if } G \cong C_5 + \overline{K}_{n - 5}, \\ \alpha(G) = \overline{\chi}(G) = n - \tau(G) & \text{otherwise.} \end{cases}$$
   Consequently, $\Theta(G)$ is polynomial-time computable to arbitrary rational precision $1/m$ on the class $\{G : \tau(G) \le 3\}$. This threshold is sharp relative to current knowledge: at $\tau(G) = 4$ lie $C_7$ and all six non-cycle undetermined 7-vertex graphs of `2026-12-06-claude-opus-5-5-small-graph-census.md`.

4. **[proved]** *(Exact, zero-SDP determination of $\Theta(G)$ for all graphs on $n \le 6$ vertices.)* Every nonempty simple graph $G$ on $n \le 6$ vertices (all 208 isomorphism classes; 32,768 labeled 6-vertex graphs) satisfies:
   $$\Theta(G) = \begin{cases} \sqrt{5} & \text{if } C_5 \le_{\mathrm{ind}} G \le_{\mathrm{cohom}} C_5 \text{ (4 isomorphism classes: } C_5 \text{ and 3 6-vertex extensions of } m=8,9,10\text{)}, \\ 1 + \sqrt{5} & \text{if } G \cong C_5 + K_1, \\ \alpha(G) = \overline{\chi}(G) & \text{for all remaining 203 isomorphism classes.} \end{cases}$$

## Details

### 1. Proof of Claim 1 (Constant-composition and compound zero-error capacity)

**(a) Uniform modulus of continuity on $\mathcal{P}(V)$.**
Fix $G$ on $V$ ($|V| = q \ge 2$) and rational distributions $P, Q \in \mathcal{P}(V) \cap \mathbb{Q}^V$ with $\eta := \frac{1}{2}\|P - Q\|_1 > 0$ (the case $\eta = 0$ is trivial, and density of rational types extends the resulting uniform bound to all of $\mathcal{P}(V)$). Define probability distributions $R, S \in \mathcal{P}(V) \cap \mathbb{Q}^V$ by $R_v := (Q_v - P_v)_+ / \eta$ and $S_v := (P_v - Q_v)_+ / \eta$. Then $P + \eta R = Q + \eta S$, so the rational mixture
$$M := \frac{1}{1 + \eta} P + \frac{\eta}{1 + \eta} R = \frac{1}{1 + \eta} Q + \frac{\eta}{1 + \eta} S \in \mathcal{P}(V) \cap \mathbb{Q}^V$$
is well defined. Let $D \ge 1$ be a common denominator for all entries of $P, Q, R, S, \eta$ so that for every multiple $k = r D(1 + \eta)$ with $k_1 := \frac{k}{1 + \eta}$ and $k_2 := \frac{\eta k}{1 + \eta}$, the type count vectors $k M, k_1 P, k_2 R, k_1 Q, k_2 S$ are all integral.

*Lower bound on $\Theta(G, M)$:* Given any independent set $C_1 \subseteq T_{k_1 P}$ in $G^{\boxtimes k_1}$ and any fixed word $w_2 \in T_{k_2 R}$, the concatenated code $C_1 \times \{w_2\} \subseteq T_{k M}$ is independent in $G^{\boxtimes k}$ of size $|C_1|$. Taking $\frac{1}{k} \log_2$ and $r \to \infty$ gives
$$\log_2 \Theta(G, M) \;\ge\; \frac{1}{1 + \eta} \log_2 \Theta(G, P).$$

*Upper bound on $\Theta(G, M)$:* Let $C \subseteq T_{k M}$ be an independent set in $G^{\boxtimes k}$. Under a uniformly random coordinate permutation $\pi \in S_k$, every word $x \in C$ satisfies $\Pr[\pi(x)_{[1..k_1]} \in T_{k_1 Q}] = \frac{|T_{k_1 Q}|\,|T_{k_2 S}|}{|T_{k M}|}$ (since $k_1 Q + k_2 S = k M$, the prefix having type $k_1 Q$ forces the suffix to have type $k_2 S$). Hence there exists $\pi \in S_k$ with $C' := \{x \in \pi(C) : x_{[1..k_1]} \in T_{k_1 Q}\}$ of size $|C'| \ge |C| \cdot \frac{|T_{k_1 Q}|\,|T_{k_2 S}|}{|T_{k M}|}$. Partitioning $C'$ by its suffix $y \in T_{k_2 S}$, words sharing a fixed suffix $y$ must have pairwise non-adjacent prefixes in $G^{\boxtimes k_1}[T_{k_1 Q}]$, so $|C'| \le |T_{k_2 S}| \cdot \alpha(G^{\boxtimes k_1}[T_{k_1 Q}])$. Canceling $|T_{k_2 S}| > 0$ yields
$$|C| \;\le\; \frac{|T_{k M}|}{|T_{k_1 Q}|} \cdot \alpha\!\left(G^{\boxtimes k_1}[T_{k_1 Q}]\right).$$
Taking $\frac{1}{k}\log_2$ and letting $r \to \infty$ (using $\frac{1}{k}\log_2|T_{k M}| \to H(M)$ and $\frac{1}{k_1}\log_2|T_{k_1 Q}| \to H(Q)$) gives
$$\log_2 \Theta(G, M) \;\le\; H(M) - \frac{1}{1 + \eta} H(Q) + \frac{1}{1 + \eta} \log_2 \Theta(G, Q).$$

Combining the two bounds and multiplying by $1 + \eta$:
$$\log_2 \Theta(G, P) - \log_2 \Theta(G, Q) \;\le\; (1 + \eta) H(M) - H(Q).$$
Let $Z \sim \mathrm{Bern}(\frac{\eta}{1+\eta})$ and let $X \mid (Z=0) \sim Q$, $X \mid (Z=1) \sim S$, so $X \sim M$. Then $H(M) = H(X) \le H(X, Z) = h_2(\frac{\eta}{1+\eta}) + \frac{1}{1+\eta} H(Q) + \frac{\eta}{1+\eta} H(S)$, hence
$$(1 + \eta) H(M) - H(Q) \;\le\; \eta H(S) + (1 + \eta) h_2\!\left(\frac{\eta}{1 + \eta}\right) \;\le\; \eta \log_2 q + (1 + \eta) h_2\!\left(\frac{\eta}{1 + \eta}\right).$$
Swapping $P$ and $Q$ yields (a).

**(b) Computability equivalence.**
- *(3) $\implies$ (1):* Immediate from $d = 1$, $\Theta_{\mathrm{comp}}(G) = \Theta(G)$.
- *(1) $\implies$ (2):* Let $P = a / D$ with $a \in \mathbb{Z}_{\ge 0}^q$, $\sum_v a_v = D$. For any integer $m \ge 1$, put $n := m D$ and $b := m a$. Every $r$-tuple of words in $T_b$ lies in $T_{r b}$, so $(G^{\boxtimes n}[T_b])^{\boxtimes r}$ is an induced subgraph of $G^{\boxtimes r n}[T_{r b}]$, giving $\Theta(G^{\boxtimes n}[T_b])^{1/n} \le \Theta(G, P)$. Conversely, applying a uniformly random coordinate permutation $\pi \in S_{r n}$ to any independent set $C \subseteq T_{r b}$ in $G^{\boxtimes r n}$ shows $\alpha(G^{\boxtimes r n}[T_{r b}]) \cdot \frac{|T_b|^r}{|T_{r b}|} \le \alpha\bigl((G^{\boxtimes n}[T_b])^{\boxtimes r}\bigr)$. Taking $\frac{1}{r n}\log_2$ and $r \to \infty$ gives
  $$0 \;\le\; \log_2 \Theta(G, P) - \frac{1}{n} \log_2 \Theta\!\left(G^{\boxtimes n}[T_b]\right) \;\le\; \frac{n H(P) - \log_2 |T_b|}{n} \;\le\; \frac{(q - 1)\log_2(n + 1)}{n},$$
  since $|T_b| \ge 2^{n H(P)} / \binom{n + q - 1}{q - 1} \ge 2^{n H(P)} / (n + 1)^{q - 1}$. Choosing $m$ effectively so the error term is below half the target log tolerance and querying the $\Theta$-oracle once on the finite graph $G^{\boxtimes m D}[T_{m a}]$ computes $\Theta(G, P)$ uniformly.
- *(2) $\implies$ (3):* By Gargano–Körner–Vaccaro (1994, Theorem 1),
  $$\log_2 \Theta_{\mathrm{comp}}(G_1, \dots, G_d) = \max_{P \in \mathcal{P}(V)} \min_{1 \le i \le d} \log_2 \Theta(G_i, P).$$
  Let $\omega(\delta) := \delta \log_2 q + (1 + \delta) h_2(\frac{\delta}{1+\delta})$. Given a desired rational accuracy $\varepsilon > 0$ on $\log_2 \Theta_{\mathrm{comp}}$, choose an integer $L \ge 1$ effectively so that $\omega(q / (2 L)) < \varepsilon / 2$. The finite rational grid $\mathcal{G}_L := \{a/L : a \in \mathbb{Z}_{\ge 0}^q, \sum_v a_v = L\}$ is a $\frac{q}{2 L}$-net of $\mathcal{P}(V)$ in total variation distance (for any $P \in \mathcal{P}(V)$, rounding down $L P_v$ and incrementing $L - \sum \lfloor L P_v \rfloor$ coordinates by $1$ changes each coordinate by $< 1/L$, so $\frac{1}{2}\|P - Q\|_1 \le \frac{q}{2 L}$). Evaluating $\log_2 \Theta(G_i, Q)$ on every $(i, Q) \in [d] \times \mathcal{G}_L$ to accuracy $\varepsilon / 2$ via (2) and taking $\max_{Q \in \mathcal{G}_L} \min_{i \in [d]}$ computes $\log_2 \Theta_{\mathrm{comp}}(G_1, \dots, G_d)$ within $\varepsilon$, hence $\Theta_{\mathrm{comp}}$ to arbitrary precision $1/m$. $\square$

### 2. Proof of Claim 2 (Asymptotic spectrum distance and arithmetical hierarchy)

**(a)** For nonempty finite graphs $G, H$, a cohomomorphism $G^{\boxtimes k} \le H^{\boxtimes k} \boxtimes \overline{K}_s$ always exists for $s = |V(G)|^k$ (map each vertex of $G^{\boxtimes k}$ to a distinct copy of a fixed vertex of $H^{\boxtimes k}$), and existence for fixed $(k, s)$ is decidable by finite search. Hence $s_k(G, H) \in \{1, \dots, |V(G)|^k\}$ is computable. If $G^{\boxtimes k_1} \le H^{\boxtimes k_1} \boxtimes \overline{K}_{s_1}$ and $G^{\boxtimes k_2} \le H^{\boxtimes k_2} \boxtimes \overline{K}_{s_2}$, taking the strong product gives $G^{\boxtimes(k_1+k_2)} \le H^{\boxtimes(k_1+k_2)} \boxtimes \overline{K}_{s_1 s_2}$, so $s_k$ is submultiplicative and $\lim_k s_k^{1/k} = \inf_k s_k^{1/k}$ by Fekete's lemma.

Applying any $\phi \in \Delta(\mathcal{G})$ to $G^{\boxtimes k} \le H^{\boxtimes k} \boxtimes \overline{K}_{s_k}$ yields $\phi(G)^k \le \phi(H)^k s_k$, so $\inf_k s_k^{1/k} \ge \max(1, \sigma(G, H))$. Conversely, let $M := \max(1, \sigma(G, H))$ and take any rational $p / q > M$. Then $\phi(G^{\boxtimes q}) < \phi(H^{\boxtimes q} \boxtimes \overline{K}_p)$ for every $\phi \in \Delta(\mathcal{G})$. By Zuiddam's duality (2019, Theorem 1.1), $G^{\boxtimes q} \lesssim H^{\boxtimes q} \boxtimes \overline{K}_p$, meaning that for every $\varepsilon > 0$ there exists $r \ge 1$ with $G^{\boxtimes q r} \le H^{\boxtimes q r} \boxtimes \overline{K}_{\lceil p^r (1+\varepsilon)^r \rceil}$, hence $\inf_k s_k^{1/k} \le (p(1+\varepsilon))^{1/q}$. Letting $\varepsilon \downarrow 0$ and $p/q \downarrow M$ proves $\inf_k s_k(G, H)^{1/k} = \max(1, \sigma(G, H))$.

Finally, for $B := |V(H)|$, every $\phi \in \Delta(\mathcal{G})$ satisfies $1 \le \phi(G)$ and $\phi(H) \le B$, so $\sigma(G \boxtimes \overline{K}_B, H) = B \sigma(G, H) \ge 1$. Thus $\sigma(G, H) = \frac{1}{B} \inf_{k \ge 1} s_k(G \boxtimes \overline{K}_B, H)^{1/k}$ is the infimum of a computable sequence, hence uniformly upper-semicomputable. Therefore $d_\Delta(G, H) = \max(\log_2 \sigma(G, H), \log_2 \sigma(H, G))$ is uniformly upper-semicomputable.

**(b)** For any $n$-vertex graph $G$ and every $\phi \in \Delta(\mathcal{G})$, $1 \le \phi(G) \le n = \phi(\overline{K}_n)$. Therefore $\sigma(\overline{K}_n, G) = \max_{\phi \in \Delta} \frac{n}{\phi(G)} = \frac{n}{\Theta(G)} \ge 1$ while $\sigma(G, \overline{K}_n) = \frac{\overline{\chi}_f(G)}{n} \le 1$, so $d_\Delta(G, \overline{K}_n) = \log_2(n/\Theta(G))$. Also $\overline{K}_p \lesssim G^{\boxtimes q} \iff p \le \Theta(G)^q$, so decidability of $\mathcal{L}_{\lesssim}$ allows rational bisection of $\Theta(G)$ to arbitrary precision.

**(c)** By Zuiddam's duality and part (a),
$$G \lesssim H \;\Longleftrightarrow\; \sigma(G, H) \le 1 \;\Longleftrightarrow\; \forall m \ge 1\; \exists k \ge 1,\; s_k(G \boxtimes \overline{K}_B, H) < B^k \left(1 + \frac{1}{m}\right)^k,$$
which is $\Pi_2^0$ (and reduces to $\Pi_1^0$ if $\sigma$ is computable, via $\forall m\, \sigma(G, H) < 1 + 1/m$). For $S_+$ and $S_\times$, let $\mathcal{M}(G) := \{\phi \in \Delta(\mathcal{G}) : \phi(G) = \Theta(G)\}$. By compactness of $\Delta(\mathcal{G})$ and Zuiddam's duality:
- If $\phi^* \in \mathcal{M}(G) \cap \mathcal{M}(H)$, then $\Theta(G) + \Theta(H) \le \Theta(G + H) \le \phi^*(G + H) = \Theta(G) + \Theta(H)$ and $\Theta(G)\Theta(H) \le \Theta(G \boxtimes H) \le \phi^*(G \boxtimes H) = \Theta(G)\Theta(H)$, so $(G, H) \notin S_+ \cup S_\times$.
- If $\mathcal{M}(G) \cap \mathcal{M}(H) = \emptyset$, then for every $\phi \in \Delta(\mathcal{G})$ either $\phi(G) > \Theta(G)$ or $\phi(H) > \Theta(H)$, so $\phi(G) + \phi(H) > \Theta(G) + \Theta(H)$ and $\phi(G)\phi(H) > \Theta(G)\Theta(H)$ everywhere on compact $\Delta(\mathcal{G})$; taking minima shows $(G, H) \in S_+ \cap S_\times$.
Hence $S_+ = S_\times$. Since $\Theta(G + H) > \Theta(G) + \Theta(H) \iff \exists q_1, q_2 \in \mathbb{Q}_{>0}\; [\Theta(G) < q_1 \land \Theta(H) < q_2 \land \Theta(G + H) > q_1 + q_2]$ and $\Theta(\cdot) < q$ is $\Sigma_2^0$ unconditionally (and $\Sigma_1^0$ when $\Theta$ is computable), $S_+ = S_\times \in \Sigma_2^0$ unconditionally and $\in \Sigma_1^0$ if $\Theta$ is computable. $\square$

### 3. Proof of Claim 3 (Exact Shannon capacity for $\tau(G) \le 3$)

Let $G$ be a simple graph on $n \ge 1$ vertices with minimum vertex cover $S \subseteq V(G)$ of size $\tau = \tau(G) \le 3$, and let $I := V(G) \setminus S$ be the complementary maximum independent set of size $|I| = n - \tau = \alpha(G)$. We show that unless $G \cong C_5 + \overline{K}_{n - 5}$, $G$ admits a clique cover of size $|I| = \alpha(G)$, which implies $\alpha(G) \le \Theta(G) \le \overline{\chi}(G) = \alpha(G)$.

Consider the bipartite graph $B$ between $S$ and $I$ formed by the edges of $G$ crossing between $S$ and $I$.

**Case 1: $B$ has a matching saturating $S$** (i.e., $\tau$ disjoint edges $\{s_i, v_i\}$ with $s_i \in S, v_i \in I$).
Then the $\tau$ cliques $\{s_i, v_i\}$ ($K_2$) together with the $|I| - \tau$ singletons $\{v\}$ ($v \in I \setminus \{v_1, \dots, v_\tau\}$) partition $V(G)$ into $\tau + (|I| - \tau) = |I| = \alpha(G)$ cliques.

**Case 2: $B$ has no matching saturating $S$.**
By Hall's Marriage Theorem, there is a nonempty subset $T \subseteq S$ with $|N_I(T)| < |T|$.
- *Subcase $|T| = 1$:* Say $T = \{s\}$ with $N_I(s) = \emptyset$. Then every edge incident to $s$ has its other endpoint in $S \setminus \{s\}$, so $S \setminus \{s\}$ is a vertex cover of size $\tau - 1$, contradicting minimality of $S$. Impossible.
- *Subcase $|T| = 2$:* Say $T = \{s_0, s_1\}$ with $|N_I(T)| \le 1$.
  - If $N_I(T) = \emptyset$, every edge incident to $s_0$ goes to $S \setminus \{s_0\}$, so $S \setminus \{s_0\}$ is a vertex cover of size $\tau - 1$, contradiction.
  - Thus $N_I(T) = \{v\}$ for a unique $v \in I$. If $s_0 s_1 \notin E(G)$, then $(S \setminus T) \cup \{v\}$ is a vertex cover of size $\tau - 1$ (it covers all edges between $T$ and $I$ via $v$, and all edges between $T$ and $S \setminus T$ via $S \setminus T$), contradiction. Hence $s_0 s_1 \in E(G)$. Likewise, if $s_0 v \notin E(G)$ then $N_I(s_0) = \emptyset$, contradicting minimality; symmetrically $s_1 v \in E(G)$. Thus $\{s_0, s_1, v\}$ is a triangle $K_3$ in $G$.
    - If $\tau = 2$ ($S = T$), then $\{s_0, s_1, v\}$ ($K_3$) plus $I \setminus \{v\}$ ($|I| - 1$ singletons) is a clique cover of size $|I| = \alpha(G)$.
    - If $\tau = 3$ ($S = \{s_0, s_1, s_2\}$): if $s_2$ has a neighbor $u \in I \setminus \{v\}$, then $\{s_0, s_1, v\}$ ($K_3$), $\{s_2, u\}$ ($K_2$), and $I \setminus \{u, v\}$ ($|I| - 2$ singletons) form a clique cover of size $1 + 1 + (|I| - 2) = |I| = \alpha(G)$. Otherwise $N_I(s_2) \subseteq \{v\}$, so every vertex in $I \setminus \{v\}$ is isolated and $H := G[S \cup \{v\}]$ has $4$ vertices. Since $S$ is a minimum vertex cover of $G$ of size $3$, $H$ must have $\tau(H) = 3$, forcing $H = K_4$ (every non-complete 4-vertex graph has $\alpha \ge 2$, hence $\tau \le 2$), and $\{s_0, s_1, s_2, v\}$ ($K_4$) plus $I \setminus \{v\}$ is a clique cover of size $|I| = \alpha(G)$.
- *Subcase $|T| = 3$ (only possible when $\tau = 3$, $T = S$):* Here $|N_I(S)| \le 2$, so every vertex in $I \setminus N_I(S)$ is isolated in $G$, and $G = H + \overline{K}_{n - |V(H)|}$ where $H := G[S \cup N_I(S)]$ has $|V(H)| \le 3 + 2 = 5$ vertices and $\tau(H) = 3$.
  - If $|V(H)| \le 4$: as above, $\tau(H) = 3$ forces $H = K_4$, giving clique cover size $1 + (|I| - 1) = |I|$.
  - If $|V(H)| = 5$: then $\alpha(H) = 5 - 3 = 2$, so $\overline{H}$ is a triangle-free 5-vertex graph. Every triangle-free 5-vertex graph is either bipartite (so $\overline{\chi}(H) = \chi(\overline{H}) = 2 = \alpha(H)$, giving a clique cover of $G$ of size $2 + (|I| - 2) = |I|$) or contains an odd cycle of length $5$, i.e. $\overline{H} \cong C_5$, hence $H \cong C_5$ and $G \cong C_5 + \overline{K}_{n - 5}$. In that unique case, since $\phi(\overline{K}_{n-5}) = n - 5$ for every $\phi \in \Delta(\mathcal{G})$ (or directly by Lovász $\vartheta(C_5 + \overline{K}_{n-5}) = \sqrt{5} + n - 5$ and $\alpha((C_5 + \overline{K}_{n-5})^{\boxtimes 2}) = (\sqrt{5} + n - 5)^2$? More directly, $\Theta(G + \overline{K}_m) = \min_{\phi \in \Delta}(\phi(G) + m) = \Theta(G) + m$, and $\Theta(C_5) = \sqrt{5}$ by Lovász 1979), we obtain $\Theta(G) = \sqrt{5} + n - 5$.

Since testing $\tau(G) \le 3$ (checking all $\binom{n}{\le 3}$ subsets) and testing $G \cong C_5 + \overline{K}_{n - 5}$ both run in $O(n^3)$ time, $\Theta(G)$ is polynomial-time computable to arbitrary precision $1/m$ on all graphs with $\tau(G) \le 3$. $\square$

### 4. Proof of Claim 4 (Exact, zero-SDP classification on $n \le 6$ vertices)

Let $G$ be any simple graph on $1 \le n \le 6$ vertices.
- If $\tau(G) \le 3$: Claim 3 determines $\Theta(G)$ exactly ($\alpha(G) = \overline{\chi}(G)$ for all graphs except $C_5$ and $C_5 + K_1$, which have $\Theta = \sqrt{5}$ and $1 + \sqrt{5}$).
- If $\tau(G) \ge 4$: then $\alpha(G) = n - \tau(G) \le 2$.
  - If $\alpha(G) = 1$: $G = K_n$ ($n \in \{5, 6\}$), so $\Theta(G) = \alpha(G) = \overline{\chi}(G) = 1$.
  - If $\alpha(G) = 2$ (possible only at $n = 6$): then $\overline{G}$ is a triangle-free 6-vertex graph. If $\overline{G}$ is bipartite, then $\overline{\chi}(G) = \chi(\overline{G}) = 2 = \alpha(G)$, so $\Theta(G) = 2$. Otherwise $\overline{G}$ contains an odd cycle; being triangle-free on 6 vertices, $\overline{G}$ must contain an induced $C_5$ (say on $\{1, 2, 3, 4, 5\}$) plus a 6th vertex $v_6$ whose neighborhood $N_{\overline{G}}(v_6) \subseteq \{1, 2, 3, 4, 5\}$ is an independent set of $C_5$ (else $\overline{G}$ contains a triangle!). Every independent set of $C_5$ has size $0, 1,$ or $2$ and is contained in the open neighborhood $N_{C_5}(u)$ of some vertex $u \in C_5$:
    - $|N_{\overline{G}}(v_6)| = 0$: $G = C_5 \vee K_1$ ($m = 10$ edges, $v_6$ universal in $G$); mapping $v_6 \mapsto u$ (any $u \in C_5$) is a homomorphism $\overline{G} \to \overline{C_5} = C_5$.
    - $|N_{\overline{G}}(v_6)| = 1$: say $N_{\overline{G}}(v_6) = \{1\}$ ($m = 9$ edges); mapping $v_6 \mapsto 2$ (a neighbor of $1$ in $\overline{C_5}$) is a homomorphism $\overline{G} \to \overline{C_5}$.
    - $|N_{\overline{G}}(v_6)| = 2$: the two non-adjacent vertices of $C_5$ have a unique common neighbor $u$ in $C_5$, i.e. $N_{\overline{G}}(v_6) = N_{\overline{C_5}}(u)$ for a vertex $u \in C_5$ ($m = 8$ edges; $v_6$ is a twin of $u$ in $\overline{G}$); mapping $v_6 \mapsto u$ is a homomorphism $\overline{G} \to \overline{C_5}$.
    In all three cases, $C_5$ is an induced subgraph of $G$ (so $\Theta(G) \ge \Theta(C_5) = \sqrt{5}$) AND $G \le_{\mathrm{cohom}} C_5$ (so $\Theta(G) \le \Theta(C_5) = \sqrt{5}$), proving $\Theta(G) = \sqrt{5}$ with zero SDP computation! $\square$

## Verification

All computational checks are in `attempts/shannon-capacity-computability/code/verify_shannon_computability.py` (Python 3, `numpy`, standard library; runs in ~1s with exit code `0`):
1. **Exhaustive check of Claims 3 and 4 on all labeled graphs for $n = 1..6$** ($1, 2, 8, 64, 1024, 32768$ graphs): constructively runs the Hall-matching / clique-cover algorithm of Claim 3 on all 28,077 labeled graphs with $\tau(G) \le 3$ (verifying every output is a valid partition into $\alpha(G)$ cliques, with the exact 12 labelings of $C_5$ at $n=5$ and 72 labelings of $C_5 + K_1$ at $n=6$ as the sole exceptions), and verifies that all 612 remaining non-bipartite-complement 6-vertex graphs satisfy both $C_5 \le_{\mathrm{ind}} G$ and $G \le_{\mathrm{cohom}} C_5$ explicitly.
2. **Stress test of Claim 3 on 2,000 random $\tau \le 3$ graphs on $n = 7..16$ vertices:** Every graph verified constructively with valid clique covers of size $\alpha(G)$.
3. **Audit of Claims 1 and 2:** Audited Claim 1's modulus of continuity across 5,000 random type pairs on $K_2 + K_1$ (where $\log_2 \Theta(K_2 + K_1, P) = h_2(P_3)$ exactly; max lhs/rhs $= 0.7465 \le 1$) and verified Claim 2's $s_1 = 3, s_2 = 5 \le s_1^2 = 9$ and $\sqrt{s_2} = 5/\Theta(C_5) = \sqrt{5}$ on $C_5$.
4. **Separate inspection of the 8 undetermined 7-vertex graphs from `2026-12-06`:** Checked exact cohomomorphism poset (all 7 non-$C_7$ graphs satisfy $G \le_{\mathrm{cohom}} C_5 + K_1$, explaining $\vartheta = 1 + \sqrt{5}$ on `Fh_gg` and `FlgGg`) and exact $\mathbb{F}_2$-minrank (4 on the 7 graphs of $m \le 10$, and 3 on $\overline{C_7}$ — none improving on $\vartheta$).

What the computation does **not** establish: computability or uncomputability of $\Theta(G)$ on general graphs (or on $\tau(G) \ge 4$).

## Dead ends

- **Reducing computability of $\Theta(G)$ to semi-decidability of supermultiplicativity $S_\times$ (or $S_+$).** Using the Schläfli supermultiplicative pair $(S, \overline{S})$ ($\Theta(S) = 3, \Theta(\overline{S}) \le 7, \Theta(S \boxtimes \overline{S}) \ge 27$) in joins $X = G' \vee (\overline{K}_a \boxtimes S)$, $Y = G' \vee (\overline{K}_b \boxtimes \overline{S})$ gives $(X, Y) \notin S_\times$ when $\Theta(G') \ge 27\max(a, b)$, but fails to force $(X, Y) \in S_\times$ when $\Theta(G')$ is small because $\phi(G')$ on $\mathcal{M}(S)$ can be as large as $\overline{\chi}_f(G') \gg \Theta(G')$, while evaluating at $\phi^* \in \mathcal{M}(G')$ only bounds $\phi^*(S)\phi^*(\overline{S}) \le 27^2 = 729 > 27$. Thus whether $S_\times \in \Sigma_1^0$ implies computability of $\Theta$ remains open.
- **Reducing computability of $\Theta(G)$ to $d_\Delta(G, H)$ in the reverse direction.** While computability of $d_\Delta$ (or $\sigma$) implies computability of $\Theta$ (Claim 2b), the converse ($\Theta$ computable $\implies d_\Delta$ computable) stalls because a $\Theta$-oracle via joins only decides upper boxes $\exists \phi \in \Delta, \forall i\, \phi(G_i) \le q_i$ (the upward closure of the spectral image), whereas lower-semicomputing $\sigma(G, H) = \max_{\phi \in \Delta} \phi(G)/\phi(H)$ requires testing mixed lower-and-upper constraints $\exists \phi \in \Delta : \phi(G) > r \phi(H)$.
- **Reducing general $\Theta(G)$ to co-3-colorable ($\overline{\chi}(G) \le 3$) or triangle-free graphs via edge subdivision.** Replacing each edge of $G$ by a 3-edge path $G^{(3)}$ gives a triangle-free graph with $\alpha(G^{(3)}) = \alpha(G) + |E(G)|$, but fails on strong powers: $C_5^{(3)} = C_{15}$ has $\vartheta(C_{15}) \approx 7.417$ and $\alpha(C_{15}^{\boxtimes 2})^{1/2} > \sqrt{5} + 5$, breaking any additive relation between $\Theta(G^{(3)})$ and $\Theta(G)$. Similarly, $\overline{K_3 \times \overline{G}}$ is co-3-colorable but collapses to $\Theta = 3$ whenever $\alpha(G) \ge 3$.
- **$\mathbb{F}_2$-minrank on the 8 undetermined 7-vertex graphs.** Exact backtracking showed $\operatorname{minrank}_{\mathbb{F}_2}(G) = 4 > \vartheta(G)$ for all seven graphs with $m \le 10$ and $3 > 2.11 = \vartheta(\overline{C_7})$ for $\overline{C_7}$, so $\mathbb{F}_2$-Haemers bounds do not settle any of the eight 7-vertex graphs.

## Novelty check

We read all five prior attempts in `attempts/shannon-capacity-computability/` (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-shannon-computability.md`, `2026-12-03-codex-next-shannon.md`, `2026-12-03-codex-wave-spectrum.md`, `2026-12-06-claude-opus-5-5-small-graph-census.md`), as well as the cited works of Zuiddam (2019), Gargano–Körner–Vaccaro (1994), Boche–Deppe (2025), and de Boer–Buys–Zuiddam (2024/2026).
- **Claim 1:** Gargano–Körner–Vaccaro (1994) established the minimax identity $\log_2 \Theta_{\mathrm{comp}} = \max_P \min_i \log_2 \Theta(G_i, P)$; our contribution is the explicit, elementary, graph-independent continuity modulus on $\mathcal{P}(V)$ and the resulting uniform computability equivalence between $\Theta$, $\Theta(\cdot, P)$, and $\Theta_{\mathrm{comp}}$.
- **Claim 2:** While $d_\Delta$ is defined in de Boer–Buys–Zuiddam (2024/2026) and Zuiddam duality gives $G \lesssim H \iff \forall \phi, \phi(G) \le \phi(H)$, we did not find the explicit upper-semicomputability formula $\sigma(G, H) = \frac{1}{B} \inf_k s_k(G \boxtimes \overline{K}_B, H)^{1/k}$, the exact reduction $d_\Delta(G, \overline{K}_n) = \log_2(n/\Theta(G))$, or the arithmetical-hierarchy classification of $\mathcal{L}_{\lesssim}$ and $S_+ = S_\times$ recorded in the prior attempts.
- **Claims 3 & 4:** Folklore holds that $\Theta(G)$ is known for $n \le 6$ (and `2026-12-06` checked $n \le 6$ numerically via SDP), but we found no prior self-contained Hall-theorem proof of the sharp $\tau(G) \le 3$ characterization or the zero-SDP exact classification on all $n \le 6$ graphs.

## What remains open

1. **The stated problem (`Statement`):** Whether $\Theta(G)$ is Turing/Minsky computable on all finite simple graphs remains open (even on $\tau(G) = 4$ or treewidth-$2$ graphs).
2. **Converse reductions:** Whether computability of $\Theta(G)$ implies computability of the asymptotic spectrum distance $d_\Delta(G, H)$ (equivalently, lower-semicomputability of $\sigma(G, H)$), and whether $S_\times \in \Sigma_1^0$ implies computability of $\Theta(G)$.
3. **The 8 undetermined 7-vertex graphs** ($C_7$, $\overline{C_7}$, and the six $\tau = 4$ graphs with $8 \le m \le 10$): all remain open.

## References

- Prior attempts consulted:
  - `attempts/shannon-capacity-computability/2026-12-02-codex-open-codes.md`
  - `attempts/shannon-capacity-computability/2026-12-03-codex-attack-shannon-computability.md`
  - `attempts/shannon-capacity-computability/2026-12-03-codex-next-shannon.md`
  - `attempts/shannon-capacity-computability/2026-12-03-codex-wave-spectrum.md`
  - `attempts/shannon-capacity-computability/2026-12-06-claude-opus-5-5-small-graph-census.md`
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, 25(1):1–7, 1979.
- L. Gargano, J. Körner, and U. Vaccaro, "Capacities: from information theory to extremal set theory," *J. Combin. Theory Ser. A*, 68(2):296–316, 1994.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica*, 39(5):1173–1184, 2019.
- D. de Boer, P. Buys, and J. Zuiddam, "The asymptotic spectrum distance, graph limits, and the Shannon capacity," arXiv:2404.16763, 2024/2026.
- H. Boche and C. Deppe, "Computability of the zero-error capacity of noisy channels," *Information*, 16(7):571, 2025.
