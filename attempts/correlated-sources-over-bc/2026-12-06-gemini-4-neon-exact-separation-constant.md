---
problem: correlated-sources-over-bc
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We determine the **exact worst-case multiplicative loss of Gray–Wyner source–channel separation** over all finite-alphabet correlated sources $P_{UV}$ and all finite-alphabet two-receiver discrete memoryless broadcast channels (DMBCs) $W$:
$$\inf_{P_{UV},\ W} \frac{\rho_{\mathrm{sep}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} = \frac{3 - \sqrt{2}}{2} \approx 0.79289322,$$
equivalently $\sup_{P_{UV}, W} \rho_{\mathrm{BC}}^*(P_{UV}, W) / \rho_{\mathrm{sep}}(P_{UV}, W) = \frac{6 + 2\sqrt{2}}{7} \approx 1.26120387$. This sharpens the trivial time-sharing bound of $1/2$ to the exact universal constant, shows that even trivial-auxiliary separation (using only $W_s \in \{\emptyset, U, V\}$) achieves the same sharp ratio, and pins down the exact worst-case separation curve $\max\big(\frac{t}{2}, \frac{t^2 - 4t + 7}{4}\big)$ for every equal-marginal correlation ratio $t = H(U, V)/H(U) \in [1, 2]$. On the upper-bound side, we match the entire curve $t \in (1, 2)$ using random bipartite deterministic graph channels via dyadic bucketing, and we give an explicit algebraic family — the point–line incidence graphs of projective planes $\mathrm{PG}(2, q)$ — whose exact asymptotic separation ratio is $\frac{13}{16} = 0.8125$ via a three-line Jensen + Riesz–Thorin spectral proof (strictly beating the Han–Costa Blackwell separation ratio $\approx 0.8772$ already at $q = 128$).

## Approach

Direct resolution of the frozen computability `Statement` in `lean/InfoTheory/Problems/CorrelatedSourcesOverBc.lean` is obstructed by the reduction in `2026-12-03-codex-wave-correlated-bc.md` (Claim 5): deciding $\rho_{\mathrm{BC}}^*$ for rational instances would compute Hausdorff approximations to the general two-receiver DMBC capacity region $\mathcal{C}(W)$ (an open problem since Cover 1972). Conversely, continuity of $\rho_{\mathrm{BC}}^*$ in both the source law (`2026-12-02-codex-open-network.md`) and channel marginals (`2026-12-03-codex-attack-correlated-bc.md`) obstructs uncomputability reductions on fixed finite alphabets.

We therefore ask the central quantitative question left open after the Blackwell separation gap (`2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`, ratio $\approx 0.8772$) and the noisy DSBS separation gap (`2026-12-03-codex-attack-correlated-bc.md`, ratio $\le 977/1026 \approx 0.9522$): **how much transmission rate can Gray–Wyner source–channel separation lose in the worst case over all $(P_{UV}, W)$?**

1. **Universal lower bound (Claims 1–2):** Given any reliable JSCC code for $P_{UV}$ over $W$ at ratio $\rho < \rho_{\mathrm{BC}}^*$, we extract operational broadcast channel codes directly from the JSCC code without single-letterizing $W$. First, a distributed leftover hash lemma extracts the full pure-private pentagon $(0, \rho^* r_1, \rho^* r_2) \in \mathcal{C}(W)$ for $r_1 \le H(U), r_2 \le H(V), r_1 + r_2 \le H(U, V)$. Second — the key new ingredient — jointly encoding a **single** common message $M_0$ across two independent JSCC blocks of relative lengths $\theta$ (with $U^{k_1}$ carrying $M_0$ and $V^{k_1} \mid U^{k_1}$ carrying $M_2$) and $1 - \theta$ (with $V^{k_2}$ carrying $M_0$ and $U^{k_2} \mid V^{k_2}$ carrying $M_1$) lifts the common rate from $\rho^* I(U; V)$ to $\rho^* \min(\theta H(U) + (1-\theta) I(U; V),\ \theta I(U; V) + (1-\theta) H(V))$ while simultaneously carrying private rates $\rho^*((1-\theta)H(U|V), \theta H(V|U))$. Matching these two extracted channel operating modes against convex combinations of the three trivial Gray–Wyner points $W_s \in \{\emptyset, U, V\}$ yields an exact closed-form lower bound whose global minimum over all entropy triples $(H(U), H(V), H(U, V))$ is $\frac{3-\sqrt{2}}{2}$.
2. **Matching upper bounds (Claims 3–5):** For any deterministic graph channel $W_G$ defined by a bipartite graph $G = (\mathcal{U}, \mathcal{V}, E)$ and uniform edge source $P_G = \mathrm{Unif}(E)$, uncoded transmission achieves $\rho_{\mathrm{BC}}^* = 1$. On the separation side, applying Lagrangian duality to Han's (1981) deterministic-BC capacity region and the Gray–Wyner region reduces upper-bounding $\rho_{\mathrm{sep}}(P_G, W_G)$ to bounding the single functional $H_\mu(U, V) - c(H_\mu(U) + H_\mu(V))$ over distributions $\mu$ on $E(G)$ at $c = (1+\lambda)/2$ and $c' = 1/(1+\lambda)$. For random bipartite graphs $G(M, M, M^{t-2})$ ($t \in (1, 2)$), dyadic probability bucketing at $\lambda = 2 - t$ matches the universal lower bound identically for every $t \in (1, 2)$. For the explicit projective plane family $\mathrm{PG}(2, q)$ ($t \to 3/2$), Jensen's inequality + Riesz–Thorin interpolation on the centered adjacency matrix $R = A - \frac{q+1}{q^2+q+1} J$ yields an explicit three-line non-asymptotic bound converging to $\frac{13}{16} = 0.8125$ at rate $O(1/\log q)$.

## Claims

All logarithms and entropies are in base $2$ unless written $\ln$. Let $P_{UV}$ be any finite-alphabet 2-DMS with $H(U, V) > 0$, and let $W(y_1, y_2 \mid x)$ be any finite-alphabet two-receiver DMBC. Write $\rho_{\mathrm{BC}}^*(P_{UV}, W)$ for the optimal lossless transmission ratio (`optimalBcTransmissionRatio` in `lean/InfoTheory/Problems/CorrelatedSourcesOverBc.lean`), $\mathcal{R}_{\mathrm{GW}}(P_{UV}) \subset \mathbb{R}_{\ge 0}^3$ for the Gray–Wyner lossless source-coding rate region, and $\mathcal{C}(W) \subset \mathbb{R}_{\ge 0}^3$ for the two-receiver DMBC capacity region with one common message and two private messages. Define the **informational separation ratio**
$$\rho_{\mathrm{sep}}(P_{UV}, W) := \sup\big\{\rho \ge 0 : \rho\,\mathcal{R}_{\mathrm{GW}}(P_{UV}) \cap \mathcal{C}(W) \neq \emptyset\big\},$$
and the **trivial-split separation ratio**
$$\rho_{\mathrm{sep}}^{\mathrm{triv}}(P_{UV}, W) := \sup\big\{\rho \ge 0 : \rho\,\mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV}) \cap \mathcal{C}(W) \neq \emptyset\big\},$$
where $\mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV}) := \operatorname{conv}\{(0, H(U), H(V)),\ (H(U), 0, H(V|U)),\ (H(V), H(U|V), 0)\} + \mathbb{R}_{\ge 0}^3 \subseteq \mathcal{R}_{\mathrm{GW}}(P_{UV})$ uses only the three trivial auxiliaries $W_s \in \{\emptyset, U, V\}$ and time-sharing. Every $\rho < \rho_{\mathrm{sep}}(P_{UV}, W)$ is operationally transmissible in the frozen sense `IsBcTransmissibleAtRatio`, so $\rho_{\mathrm{sep}}^{\mathrm{triv}} \le \rho_{\mathrm{sep}} \le \rho_{\mathrm{BC}}^*$.

1. **[proved]** *(Operational Virtual-Channel Extraction Lemma.)* For every 2-DMS $P_{UV}$ and every 2-DMBC $W$, write $\rho^* = \rho_{\mathrm{BC}}^*(P_{UV}, W)$. Then:
   - (a) For every $(r_1, r_2) \ge 0$ with $r_1 \le H(U)$, $r_2 \le H(V)$, and $r_1 + r_2 \le H(U, V)$,
     $$(0,\ \rho^* r_1,\ \rho^* r_2) \in \mathcal{C}(W).$$
   - (b) For every $\theta \in [0, 1]$,
     $$\rho^* \Big(\min\big(\theta H(U) + (1-\theta) I(U; V),\ \theta I(U; V) + (1-\theta) H(V)\big),\ (1-\theta) H(U|V),\ \theta H(V|U)\Big) \in \mathcal{C}(W).$$

2. **[proved]** *(Universal Separation Lower Bound.)* For every finite-alphabet 2-DMS $P_{UV}$ with $H(U, V) > 0$ and every finite-alphabet 2-DMBC $W$ with $\rho_{\mathrm{BC}}^*(P_{UV}, W) > 0$, write $h_1 = H(U)$, $h_2 = H(V)$, $h_{12} = H(U, V)$, $a = H(U|V)$, $b = H(V|U)$. Then
   $$\frac{\rho_{\mathrm{sep}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \frac{\rho_{\mathrm{sep}}^{\mathrm{triv}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \max\big(R_{\mathrm{priv}}(P_{UV}),\ R_{\mathrm{joint}}(P_{UV})\big),$$
   where
   $$R_{\mathrm{priv}}(P_{UV}) := \frac{h_{12}}{h_1 + h_2}, \qquad R_{\mathrm{joint}}(P_{UV}) := \begin{cases} 1, & \text{if } a = 0 \text{ or } b = 0, \\[4pt] 1 - \dfrac{a b\,(h_1 b + h_2 a - a b)}{h_1 h_2 (a + b)^2}, & \text{if } a > 0 \text{ and } b > 0. \end{cases}$$
   In particular:
   - (a) Whenever $H(U) = H(V) > 0$ and $t := H(U, V)/H(U) \in [1, 2]$,
     $$\frac{\rho_{\mathrm{sep}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \frac{\rho_{\mathrm{sep}}^{\mathrm{triv}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \max\!\left(\frac{t}{2},\ \frac{t^2 - 4t + 7}{4}\right).$$
   - (b) Universally over **all** $(P_{UV}, W)$ (including asymmetric $H(U) \neq H(V)$),
     $$\frac{\rho_{\mathrm{sep}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \frac{\rho_{\mathrm{sep}}^{\mathrm{triv}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} \ge \frac{3 - \sqrt{2}}{2} \approx 0.79289322,$$
     equivalently $\rho_{\mathrm{BC}}^*(P_{UV}, W) \le \frac{6 + 2\sqrt{2}}{7}\,\rho_{\mathrm{sep}}(P_{UV}, W) \approx 1.26120387\,\rho_{\mathrm{sep}}(P_{UV}, W)$. Equality in $\max(R_{\mathrm{priv}}, R_{\mathrm{joint}}) = \frac{3-\sqrt{2}}{2}$ occurs if and only if $H(U) = H(V)$ and $H(U, V) = (3 - \sqrt{2}) H(U)$.
   - (c) Separation is asymptotically optimal ($\rho_{\mathrm{sep}}/\rho_{\mathrm{BC}}^* \to 1$) whenever $I(U; V)/(H(U)+H(V)) \to 0$ or $\min(H(U|V)/H(U), H(V|U)/H(V)) \to 0$.

3. **[proved]** *(General Dyadic-Bucketing Separation Upper Bound for Deterministic Graph Channels.)* Let $G = (\mathcal{U}, \mathcal{V}, E)$ be a bipartite graph with $|\mathcal{U}| = |\mathcal{V}| = M \ge 2$ and $|E| \ge 2$. Let $W_G$ be the deterministic DMBC with input alphabet $E$ and outputs $Y_1(u, v) = u$, $Y_2(u, v) = v$, and let $P_G = \mathrm{Unif}(E)$. Then $\rho_{\mathrm{BC}}^*(P_G, W_G) = 1$. Suppose $g : [0, 1]^2 \to \mathbb{R}_{\ge 0}$ is nondecreasing in each coordinate with $g(0, 0) = 0$ and $K_M \ge 0$ satisfies
   $$\log_2 e_G(S, T) \le g\!\left(\frac{\log_2 |S|}{\log_2 M},\ \frac{\log_2 |T|}{\log_2 M}\right) \log_2 M + K_M$$
   for all nonempty $S \subseteq \mathcal{U}$, $T \subseteq \mathcal{V}$. Set $\Phi_g(c) := \max_{(a, b) \in [0, 1]^2} [g(a, b) - c(a + b)]$ and $E_M(c) := K_M + 2\log_2(\lceil 2\log_2 M\rceil + 1) + \frac{4\log_2 M}{M} + 2c$. Then for every $\lambda \in [0, 1]$, setting $c = (1+\lambda)/2$ and $c' = 1/(1+\lambda)$, whenever the denominator is positive:
   $$\rho_{\mathrm{sep}}(P_G, W_G) \le \frac{\big(2c + \Phi_g(c)\big)\log_2 M + E_M(c)}{(1+\lambda)\log_2 |E| - (1+\lambda)\big(\Phi_g(c')\log_2 M + E_M(c')\big)}.$$

4. **[proved]** *(Sharpness Across All $t \in (1, 2)$ and Exactness of the Universal Constant.)* For every $t \in (1, 2)$, there exists a sequence of bipartite graphs $G_M$ on $M \times M$ vertices (drawn from the Erdős–Rényi model $G(M, M, M^{t-2})$) such that for $P_M = \mathrm{Unif}(E(G_M))$ and $W_M = W_{G_M}$:
   - $H(U)/\log_2 M \to 1$, $H(V)/\log_2 M \to 1$, $H(U, V)/\log_2 M \to t$, and $\rho_{\mathrm{BC}}^*(P_M, W_M) = 1$;
   - $\displaystyle \lim_{M \to \infty} \rho_{\mathrm{sep}}(P_M, W_M) = \lim_{M \to \infty} \rho_{\mathrm{sep}}^{\mathrm{triv}}(P_M, W_M) = \max\!\left(\frac{t}{2},\ \frac{t^2 - 4t + 7}{4}\right).$

   Consequently, taking $t = 3 - \sqrt{2}$, the universal constant of Claim 2 is exact:
   $$\inf_{P_{UV},\ W} \frac{\rho_{\mathrm{sep}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} = \inf_{P_{UV},\ W} \frac{\rho_{\mathrm{sep}}^{\mathrm{triv}}(P_{UV}, W)}{\rho_{\mathrm{BC}}^*(P_{UV}, W)} = \frac{3 - \sqrt{2}}{2} \approx 0.79289322.$$

5. **[proved]** *(Explicit Projective-Plane Family $\mathrm{PG}(2, q)$ Reaching $\frac{13}{16} = 0.8125$.)* For every prime power $q \ge 2$, let $G_q$ be the point–line incidence graph of the projective plane $\mathrm{PG}(2, q)$ ($M = q^2 + q + 1$, degree $d = q + 1$, $|E| = M d$), with $P_q = \mathrm{Unif}(E)$ and $W_q = W_{G_q}$. Then $\rho_{\mathrm{BC}}^*(P_q, W_q) = 1$, and for every $\lambda \in [0, 1]$ with $c = (1+\lambda)/2$, $c' = 1/(1+\lambda)$ and positive denominator,
   $$\rho_{\mathrm{sep}}(P_q, W_q) \le \frac{2c \log_2 M + \log_2\!\big((q+1) M^{1-2c} + q^{1-c}\big)}{(1+\lambda)\Big(\log_2(M(q+1)) - \log_2\!\big((q+1) M^{1-2c'} + q^{1-c'}\big)\Big)}.$$
   At $\lambda = 1/2$ this gives $\rho_{\mathrm{sep}}(P_q, W_q) \le \frac{13}{16} + O(1/\log q)$, matching Claim 2(a) to yield
   $$\lim_{q \to \infty} \rho_{\mathrm{sep}}(P_q, W_q) = \lim_{q \to \infty} \rho_{\mathrm{sep}}^{\mathrm{triv}}(P_q, W_q) = \frac{13}{16} = 0.8125.$$
   Explicitly, this closed-form bound already gives $\rho_{\mathrm{sep}}(P_7, W_7) \le 0.9924 < 1$ and $\rho_{\mathrm{sep}}(P_{128}, W_{128}) \le 0.8680$ (at $\lambda = 0.42$; $\le 0.8725$ at $\lambda = 1/2$), strictly below the Han–Costa Blackwell separation ratio $\in [0.87699, 0.87739]$.

## Details

### Preliminaries: Operational Achievability of $\rho_{\mathrm{sep}}(P_{UV}, W)$

We first verify that every $\rho < \rho_{\mathrm{sep}}(P_{UV}, W)$ satisfies `IsBcTransmissibleAtRatio P W ρ` (without invoking maximal-error equivalence for three-message broadcast channels). Pick $\rho' \in (\rho, \rho_{\mathrm{sep}})$ and $(r_0, r_1, r_2) \in \mathcal{R}_{\mathrm{GW}}(P_{UV})$ with $\rho'(r_0, r_1, r_2) \in \mathcal{C}(W)$. For any active pipe $r_j > 0$, choose $\tilde r_j \in (\rho r_j, \rho' r_j)$; for $r_j = 0$, set $\tilde r_j = 0$ (singleton message set $[L_j]$ with $L_j = 1$). For all large $n$ and $k = \lfloor \rho n \rfloor$, by Gray–Wyner achievability (Gray–Wyner 1974) there is a source encoder mapping $(U^k, V^k) \mapsto (M_0, M_1, M_2) \in [L_0] \times [L_1] \times [L_2]$ with $L_j = \lceil 2^{n \tilde r_j} \rceil$ (or $1$ if $r_j = 0$) and source decoders recovering $(U^k, V^k)$ with error $\epsilon_n^{\mathrm{src}} \to 0$. Since $\tilde r_j < \rho' r_j$ on active pipes and $(\rho' r_0, \rho' r_1, \rho' r_2) \in \mathcal{C}(W)$, there is a length-$n$ broadcast channel code for independent uniform messages on $[L_0] \times [L_1] \times [L_2]$ with average joint error $\epsilon_n^{\mathrm{ch}} \to 0$. Draw an independent uniform key $(K_0, K_1, K_2) \sim \mathrm{Unif}([L_0] \times [L_1] \times [L_2])$ and apply the channel encoder to $\widetilde M_j = (M_j + K_j) \bmod L_j$, subtracting $K_j$ at the decoders before source decoding. Regardless of the joint law of $(M_0, M_1, M_2)$, $(\widetilde M_0, \widetilde M_1, \widetilde M_2)$ is uniform on $[L_0] \times [L_1] \times [L_2]$, so the expected joint error over $(K_0, K_1, K_2)$ is at most $\epsilon_n^{\mathrm{src}} + \epsilon_n^{\mathrm{ch}} \to 0$. Fixing a deterministic key achieving at most the average gives a deterministic code with `bcJsccError` $\le \epsilon_n^{\mathrm{src}} + \epsilon_n^{\mathrm{ch}} \to 0$. Hence $\rho_{\mathrm{sep}}(P_{UV}, W) \le \rho_{\mathrm{BC}}^*(P_{UV}, W)$.

### Proof of Claim 1

If $\rho^* = 0$, both assertions hold trivially since $(0, 0, 0) \in \mathcal{C}(W)$. Assume $\rho^* > 0$. Because $\mathcal{C}(W)$ is closed, it suffices to prove achievability for every $\rho \in (0, \rho^*)$ and every strictly interior rate triple. Fix $\rho \in (0, \rho^*)$ and $\epsilon > 0$. By `IsBcTransmissibleAtRatio`, for all sufficiently large $n$ and $k = \lfloor \rho n \rfloor$, there exists a deterministic JSCC code $(f_n, \mathrm{dec}_{1,n}, \mathrm{dec}_{2,n})$ with joint error $\delta_n \to 0$.

#### Part (a): Pure-private pentagon via distributed leftover hashing

Fix $(r_1, r_2) > 0$ with $r_1 < H(U) - 2\epsilon$, $r_2 < H(V) - 2\epsilon$, and $r_1 + r_2 < H(U, V) - 2\epsilon$ (if $r_1 = 0$ or $r_2 = 0$, replace the zero-rate hash by a constant map into a singleton). Set $M_1 = \lfloor 2^{k r_1} \rfloor$, $M_2 = \lfloor 2^{k r_2} \rfloor$. Let $\mathcal{T} = \mathcal{T}_\epsilon^{(k)}(U, V)$ be the weak jointly typical set of pairs $(u^k, v^k)$ satisfying
$$P^k(u^k, v^k) \le 2^{-k(H(U, V) - \epsilon)}, \qquad P_U^k(u^k) \le 2^{-k(H(U) - \epsilon)}, \qquad P_V^k(v^k) \le 2^{-k(H(V) - \epsilon)},$$
with $\eta_k := 1 - P^k(\mathcal{T}) \to 0$ by the weak law of large numbers.

Draw independent uniform random hash functions $B_1 : \mathcal{U}^k \to [M_1]$ and $B_2 : \mathcal{V}^k \to [M_2]$. For each $(m_1, m_2) \in [M_1] \times [M_2]$, let $q(m_1, m_2) := \sum_{(u^k, v^k) \in \mathcal{T}} P^k(u^k, v^k) \mathbf{1}\{B_1(u^k) = m_1,\ B_2(v^k) = m_2\}$. Then $\mathbb{E}[q(m_1, m_2)] = P^k(\mathcal{T})/(M_1 M_2)$, and expanding the second moment over pairs $(u^k, v^k), (\tilde u^k, \tilde v^k) \in \mathcal{T}$:
$$\mathbb{E}\!\sum_{m_1, m_2} \!\left(q(m_1, m_2) - \frac{P^k(\mathcal{T})}{M_1 M_2}\right)^2 = \sum_{(u^k, v^k), (\tilde u^k, \tilde v^k) \in \mathcal{T}} P^k(u^k, v^k) P^k(\tilde u^k, \tilde v^k) \left(\Pr\big(B_1(u^k) = B_1(\tilde u^k),\ B_2(v^k) = B_2(\tilde v^k)\big) - \frac{1}{M_1 M_2}\right).$$
The parenthetical factor is $0$ when $u^k \neq \tilde u^k$ and $v^k \neq \tilde v^k$; at most $1$ when $(u^k, v^k) = (\tilde u^k, \tilde v^k)$; at most $1/M_2$ when $u^k = \tilde u^k, v^k \neq \tilde v^k$; and at most $1/M_1$ when $u^k \neq \tilde u^k, v^k = \tilde v^k$. Bounding the three nonzero cases via the typicality probability upper bounds gives
$$\mathbb{E}\!\sum_{m_1, m_2} \!\left(q(m_1, m_2) - \frac{P^k(\mathcal{T})}{M_1 M_2}\right)^2 \le 2^{-k(H(U, V) - \epsilon)} + \frac{2^{-k(H(U) - \epsilon)}}{M_2} + \frac{2^{-k(H(V) - \epsilon)}}{M_1}.$$
By Cauchy–Schwarz and the triangle inequality (accounting for $\eta_k$ outside $\mathcal{T}$),
$$\mathbb{E}_{B_1, B_2} \big\|P_{B_1(U^k), B_2(V^k)} - \mathrm{Unif}([M_1] \times [M_2])\big\|_1 \le 2\eta_k + \sqrt{2^{k(r_1 + r_2 - H(U, V) + \epsilon)} + 2^{k(r_1 - H(U) + \epsilon)} + 2^{k(r_2 - H(V) + \epsilon)}} =: \varepsilon_k \to 0.$$

Fix deterministic $(B_1, B_2)$ achieving at most $\varepsilon_k$. Construct a randomized BC code for $(M_1, M_2) \sim \mathrm{Unif}([M_1] \times [M_2])$: given $(m_1, m_2)$, if $P(B_1(U^k) = m_1, B_2(V^k) = m_2) > 0$, sample $(\widetilde U^k, \widetilde V^k)$ from the posterior $P_{U^k V^k \mid B_1(U^k) = m_1, B_2(V^k) = m_2}$ (otherwise output a fixed pair) and transmit $X^n = f_n(\widetilde U^k, \widetilde V^k)$. Receiver 1 outputs $\hat m_1 = B_1(\mathrm{dec}_{1,n}(Y_1^n))$ and Receiver 2 outputs $\hat m_2 = B_2(\mathrm{dec}_{2,n}(Y_2^n))$. Since the true law $P(B_1(U^k), B_2(V^k), U^k, V^k)$ and the simulated law $\mathrm{Unif}(m_1, m_2)\,P(u^k, v^k \mid m_1, m_2)$ share the same posterior kernel wherever $P(m_1, m_2) > 0$, their $L_1$ distance equals $\|P_{B_1(U^k), B_2(V^k)} - \mathrm{Unif}([M_1] \times [M_2])\|_1 \le \varepsilon_k$, so the total variation distance between $(\widetilde U^k, \widetilde V^k)$ and $P^k$ is at most $\varepsilon_k/2$. Hence the average decoding error is at most $\delta_n + \varepsilon_k/2 \to 0$. Fixing the encoder's local randomness by averaging produces a deterministic BC code achieving rates $(\rho r_1, \rho r_2)$. Letting $\epsilon \downarrow 0$ and $\rho \uparrow \rho^*$ yields Part (a).

#### Part (b): Joint common-message coding across two JSCC phases

By closure of $\mathcal{C}(W)$ it suffices to treat $\theta \in (0, 1)$. For large $n$, split the $n$ channel uses into two independent blocks of lengths $n_1 = \lfloor \theta n \rfloor$ and $n_2 = n - n_1$, with $k_1 = \lfloor \rho n_1 \rfloor$, $k_2 = \lfloor \rho n_2 \rfloor$, and $k = k_1 + k_2$ (so $k_1/n \to \rho \theta$ and $k_2/n \to \rho(1-\theta)$). Let $(f^{(1)}, \mathrm{dec}_1^{(1)}, \mathrm{dec}_2^{(1)})$ and $(f^{(2)}, \mathrm{dec}_1^{(2)}, \mathrm{dec}_2^{(2)})$ be reliable JSCC codes on the two blocks with errors $\delta_{n_1}, \delta_{n_2} \to 0$.

Fix rates $R_0, R_1, R_2 \ge 0$ satisfying
$$R_0 < \min\big(\theta H(U) + (1-\theta) I(U; V),\ \theta I(U; V) + (1-\theta) H(V)\big) - 5\epsilon,$$
$$R_1 < (1-\theta)(H(U|V) - 2\epsilon) \text{ (or } R_1 = 0 \text{ if } H(U|V) = 0\text{)}, \qquad R_2 < \theta(H(V|U) - 2\epsilon) \text{ (or } R_2 = 0 \text{ if } H(V|U) = 0\text{)}.$$
Set $M_0 = \lfloor 2^{k R_0} \rfloor$, $M_1 = \lfloor 2^{k R_1} \rfloor$ (with $M_1 = 1$ if $R_1 = 0$), and $M_2 = \lfloor 2^{k R_2} \rfloor$ (with $M_2 = 1$ if $R_2 = 0$). Let $\mathcal{T}_\epsilon^{(m)}(U, V)$ denote the two-sided weak jointly typical set where $P_U^m(u^m) \in [2^{-m(H(U)+\epsilon)}, 2^{-m(H(U)-\epsilon)}]$, $P_V^m(v^m) \in [2^{-m(H(V)+\epsilon)}, 2^{-m(H(V)-\epsilon)}]$, and $P_{UV}^m(u^m, v^m) \in [2^{-m(H(U, V)+\epsilon)}, 2^{-m(H(U, V)-\epsilon)}]$; denote its marginals by $\mathcal{T}_\epsilon^{(m)}(U)$ and $\mathcal{T}_\epsilon^{(m)}(V)$. For every $(u^m, v^m) \in \mathcal{T}_\epsilon^{(m)}(U, V)$, we have $P_{V|U}^m(v^m|u^m) \in [2^{-m(H(V|U)+2\epsilon)}, 2^{-m(H(V|U)-2\epsilon)}]$ and symmetrically for $P_{U|V}^m(u^m|v^m)$.

Generate the random codebook and hashes independently as follows:
- For each $m_0 \in [M_0]$, draw $U_1^{k_1}(m_0) \sim P_U^{\otimes k_1}$ and $V_2^{k_2}(m_0) \sim P_V^{\otimes k_2}$ independently.
- Draw uniform random hashes $B_2 : \mathcal{V}^{k_1} \to [M_2]$ and $B_1 : \mathcal{U}^{k_2} \to [M_1]$.

**Encoding** uniform $(M_0, M_1, M_2) \in [M_0] \times [M_1] \times [M_2]$:
- **Block 1:** Set $\widetilde U_1^{k_1} = U_1^{k_1}(M_0)$, sample $\widetilde V_1^{k_1}$ from $P_{V^{k_1} \mid U^{k_1} = \widetilde U_1^{k_1},\ B_2(V^{k_1}) = M_2}$ (if that event has positive probability, else arbitrary), and send $f^{(1)}(\widetilde U_1^{k_1}, \widetilde V_1^{k_1})$ over the first $n_1$ channel uses.
- **Block 2:** Set $\widetilde V_2^{k_2} = V_2^{k_2}(M_0)$, sample $\widetilde U_2^{k_2}$ from $P_{U^{k_2} \mid V^{k_2} = \widetilde V_2^{k_2},\ B_1(U^{k_2}) = M_1}$ (if positive probability, else arbitrary), and send $f^{(2)}(\widetilde U_2^{k_2}, \widetilde V_2^{k_2})$ over the remaining $n_2$ channel uses.

**Decoding:**
- **Receiver 1** runs the two JSCC decoders to obtain $(\hat U_1^{k_1}, \hat U_2^{k_2})$. It searches for a unique $m_0' \in [M_0]$ such that $U_1^{k_1}(m_0') = \hat U_1^{k_1}$ and $(\hat U_2^{k_2}, V_2^{k_2}(m_0')) \in \mathcal{T}_\epsilon^{(k_2)}(U, V)$, and then outputs $\hat M_0 = m_0'$ and $\hat M_1 = B_1(\hat U_2^{k_2})$.
- **Receiver 2** runs the two JSCC decoders to obtain $(\hat V_1^{k_1}, \hat V_2^{k_2})$. It searches for a unique $m_0' \in [M_0]$ such that $(U_1^{k_1}(m_0'), \hat V_1^{k_1}) \in \mathcal{T}_\epsilon^{(k_1)}(U, V)$ and $V_2^{k_2}(m_0') = \hat V_2^{k_2}$, and then outputs $\hat M_0 = m_0'$ and $\hat M_2 = B_2(\hat V_1^{k_1})$.

**Error analysis (averaged over the random codebook, hashes, and messages):**
1. *Conditional leftover hashing in each block.* For any fixed $u^{k_1} \in \mathcal{T}_\epsilon^{(k_1)}(U)$ (when $R_2 > 0$), restrict $P_{V^{k_1}|U^{k_1}=u^{k_1}}$ to the slice $\mathcal{T}_{u^{k_1}} := \{v^{k_1} : (u^{k_1}, v^{k_1}) \in \mathcal{T}_\epsilon^{(k_1)}(U, V)\}$, where every point has conditional mass at most $2^{-k_1(H(V|U)-2\epsilon)}$. By the same second-moment leftover hash calculation as in Part (a),
   $$\mathbb{E}_{B_2}\big\|P_{B_2(V^{k_1}) \mid U^{k_1} = u^{k_1}} - \mathrm{Unif}([M_2])\big\|_1 \le 2\big(1 - P_{V^{k_1}|u^{k_1}}(\mathcal{T}_{u^{k_1}})\big) + \sqrt{M_2 \cdot 2^{-k_1(H(V|U)-2\epsilon)}}.$$
   Taking expectation over $U_1^{k_1}(M_0) \sim P_U^{\otimes k_1}$ (and noting $\Pr((U_1^{k_1}, V_1^{k_1}) \notin \mathcal{T}_\epsilon^{(k_1)}(U, V)) \to 0$ and $M_2 \le 2^{k_1(H(V|U)-2\epsilon) - \Omega(k)}$ for large $n$ since $k R_2 < k_1(H(V|U)-2\epsilon)$ as $k_1/k \to \theta$), the expected total variation distance between the Block-1 encoded pair $(\widetilde U_1^{k_1}, \widetilde V_1^{k_1})$ and $P_{UV}^{\otimes k_1}$ vanishes: $\varepsilon_{1,n} \to 0$. (If $R_2 = 0$, $M_2 = 1$ and $\varepsilon_{1,n} = 0$.) Symmetrically, the expected TV distance in Block 2 between $(\widetilde U_2^{k_2}, \widetilde V_2^{k_2})$ and $P_{UV}^{\otimes k_2}$ vanishes: $\varepsilon_{2,n} \to 0$.
2. *JSCC decoding and typicality of the true message.* Because the simulated pairs are within $\varepsilon_{1,n}$ and $\varepsilon_{2,n}$ in TV of $P_{UV}^{\otimes k_1}$ and $P_{UV}^{\otimes k_2}$, the expected probability that any of the four JSCC reconstructions fails is at most $\delta_{n_1} + \delta_{n_2} + \varepsilon_{1,n} + \varepsilon_{2,n} \to 0$. Likewise, the probability that $(U_1^{k_1}(M_0), \widetilde V_1^{k_1}) \notin \mathcal{T}_\epsilon^{(k_1)}(U, V)$ or $(\widetilde U_2^{k_2}, V_2^{k_2}(M_0)) \notin \mathcal{T}_\epsilon^{(k_2)}(U, V)$ vanishes.
3. *Packing bound for wrong $m_0' \neq M_0$.* Condition on the transmitted realization $(U_1^{k_1}(M_0), \widetilde U_2^{k_2}) = (u_1, u_2)$ lying in $\mathcal{T}_\epsilon^{(k_1)}(U) \times \mathcal{T}_\epsilon^{(k_2)}(U)$ (probability $1 - o(1)$). For every $m_0' \neq M_0$, the pair $(U_1^{k_1}(m_0'), V_2^{k_2}(m_0')) \sim P_U^{\otimes k_1} \otimes P_V^{\otimes k_2}$ is **completely independent** of $(U_1^{k_1}(M_0), \widetilde U_2^{k_2})$. Therefore:
   - $\Pr(U_1^{k_1}(m_0') = u_1) = P_U^{\otimes k_1}(u_1) \le 2^{-k_1(H(U)-\epsilon)}$;
   - For any $v_2$ with $(u_2, v_2) \in \mathcal{T}_\epsilon^{(k_2)}(U, V)$, we have $P_{V|U}^{k_2}(v_2|u_2) \ge 2^{-k_2(H(V|U)+2\epsilon)}$, so there are at most $2^{k_2(H(V|U)+2\epsilon)}$ such $v_2$, each with $P_V^{k_2}(v_2) \le 2^{-k_2(H(V)-\epsilon)}$; hence
     $$\Pr\big((u_2, V_2^{k_2}(m_0')) \in \mathcal{T}_\epsilon^{(k_2)}(U, V)\big) \le 2^{k_2(H(V|U)+2\epsilon)} \cdot 2^{-k_2(H(V)-\epsilon)} = 2^{-k_2(I(U; V) - 3\epsilon)}.$$
   By independence of the two blocks and the union bound over $m_0' \neq M_0$, Receiver 1's wrong-$m_0'$ collision probability is at most
   $$M_0 \cdot 2^{-k_1(H(U)-\epsilon) - k_2(I(U; V)-3\epsilon)} = 2^{k\big(R_0 - \frac{k_1}{k}(H(U)-\epsilon) - \frac{k_2}{k}(I(U; V)-3\epsilon)\big)} \to 0,$$
   since $k_1/k \to \theta$, $k_2/k \to 1-\theta$, and $R_0 < \theta H(U) + (1-\theta) I(U; V) - 5\epsilon$. Symmetrically, Receiver 2's wrong-$m_0'$ collision probability vanishes since $R_0 < \theta I(U; V) + (1-\theta) H(V) - 5\epsilon$.
4. *Derandomization.* Combining (1)–(3), the expected joint error probability over random codebook, hashes, and local sampling randomness vanishes as $n \to \infty$. Fixing a deterministic codebook, deterministic hashes $(B_1, B_2)$, and deterministic encoder choices for each $(m_0, m_1, m_2)$ achieving at most the expectation proves $(\rho R_0, \rho R_1, \rho R_2) \in \mathcal{C}(W)$. Letting $\epsilon \downarrow 0$ and $\rho \uparrow \rho^*$ completes Claim 1. $\square$

### Proof of Claim 2

Write $I = I(U; V) = h_1 + h_2 - h_{12} \ge 0$, $a = H(U|V) = h_{12} - h_2 \ge 0$, $b = H(V|U) = h_{12} - h_1 \ge 0$, and $\rho^* = \rho_{\mathrm{BC}}^*(P_{UV}, W) > 0$.

**Strategy 1 ($R_{\mathrm{priv}}$):** Set $r_1 = \frac{h_{12}}{h_1 + h_2} h_1$ and $r_2 = \frac{h_{12}}{h_1 + h_2} h_2$. Since $h_{12} \le h_1 + h_2$, we have $r_1 \le h_1$, $r_2 \le h_2$, and $r_1 + r_2 = h_{12}$. By Claim 1(a), $\big(0, \rho^* \frac{h_{12}}{h_1+h_2} h_1, \rho^* \frac{h_{12}}{h_1+h_2} h_2\big) \in \mathcal{C}(W)$. Since $(0, h_1, h_2) \in \mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV})$, this gives $\rho_{\mathrm{sep}}^{\mathrm{triv}} / \rho^* \ge R_{\mathrm{priv}}(P_{UV}) = h_{12}/(h_1 + h_2)$.

**Strategy 2 ($R_{\mathrm{joint}}$):**
- If $a = 0$, then $I = h_1$. Taking $\theta = 1$ in Claim 1(b) gives $(\rho^* h_1, 0, \rho^* b) \in \mathcal{C}(W)$, which matches $(h_1, 0, b) \in \mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV})$ at ratio $1$. Symmetrically, $b = 0$ gives ratio $1$ via $\theta = 0$.
- Now assume $a > 0$ and $b > 0$ (hence $h_1 = I + a > 0$, $h_2 = I + b > 0$). Choose
  $$\theta := \frac{b}{a + b} \in (0, 1), \qquad \alpha_0 := \frac{a^2 b^2}{h_1 h_2 (a + b)^2} > 0, \qquad \alpha_1 := \frac{b}{a + b} - \alpha_0 \frac{h_2}{b}, \qquad \alpha_2 := \frac{a}{a + b} - \alpha_0 \frac{h_1}{a}.$$
  Verify nonnegativity: $\alpha_1 = \frac{b}{a+b}\big(1 - \frac{a^2}{h_1(a+b)}\big) \ge 0$ since $a \le h_1$ and $a < a + b$; similarly $\alpha_2 = \frac{a}{a+b}\big(1 - \frac{b^2}{h_2(a+b)}\big) \ge 0$. Set $\gamma := \alpha_0 + \alpha_1 + \alpha_2 > 0$. By convexity of $\mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV})$, the triple
  $$(R_0^{\mathrm{GW}}, R_1^{\mathrm{GW}}, R_2^{\mathrm{GW}}) := \alpha_0(0, h_1, h_2) + \alpha_1(h_1, 0, b) + \alpha_2(h_2, a, 0)$$
  belongs to $\gamma\,\mathcal{R}_{\mathrm{GW}}^{\mathrm{triv}}(P_{UV})$. Direct substitution gives:
  $$R_0^{\mathrm{GW}} = \alpha_1 h_1 + \alpha_2 h_2 = \frac{b h_1 + a h_2}{a + b} - \alpha_0 \frac{h_1 h_2 (a + b)}{a b} = \frac{b(I+a) + a(I+b) - ab}{a + b} = I + \frac{ab}{a + b},$$
  $$R_1^{\mathrm{GW}} = \alpha_0 h_1 + \alpha_2 a = \frac{a^2}{a + b} = (1 - \theta) a, \qquad R_2^{\mathrm{GW}} = \alpha_0 h_2 + \alpha_1 b = \frac{b^2}{a + b} = \theta b.$$
  On the channel side, Claim 1(b) at $\theta = b/(a+b)$ equalizes the two arguments of $\min$ to $\theta h_1 + (1-\theta) I = \theta I + (1-\theta) h_2 = I + \frac{ab}{a+b}$, so $\rho^*(R_0^{\mathrm{GW}}, R_1^{\mathrm{GW}}, R_2^{\mathrm{GW}}) \in \mathcal{C}(W)$. Therefore $\rho_{\mathrm{sep}}^{\mathrm{triv}} / \rho^* \ge \gamma$, where
  $$\gamma = \alpha_0 + \alpha_1 + \alpha_2 = 1 + \alpha_0\!\left(1 - \frac{h_2}{b} - \frac{h_1}{a}\right) = 1 - \frac{ab\,(h_1 b + h_2 a - ab)}{h_1 h_2 (a + b)^2} = R_{\mathrm{joint}}(P_{UV}).$$

**Part (a) (Equal marginal entropies):** When $h_1 = h_2 = h > 0$ and $h_{12} = t h$ ($t \in [1, 2]$), we have $a = b = (t - 1) h$, so $R_{\mathrm{priv}} = t/2$ and (for $t > 1$)
$$R_{\mathrm{joint}} = 1 - \frac{(t-1)^2 (2(t-1) - (t-1)^2)}{4 (t-1)^2} = 1 - \frac{2t - 2 - (t^2 - 2t + 1)}{4} = \frac{t^2 - 4t + 7}{4},$$
which also equals $1$ at $t = 1$.

**Part (b) (Universal global minimum $\frac{3-\sqrt{2}}{2}$):** If $I = 0$ then $R_{\mathrm{priv}} = 1$; if $a = 0$ or $b = 0$ then $R_{\mathrm{joint}} = 1$. Assume $I, a, b > 0$, and by scale invariance normalize $I = 1$, so $h_1 = 1 + a$, $h_2 = 1 + b$, $h_{12} = 1 + a + b$. Set $S := a + b > 0$ and $P := ab \in (0, S^2/4]$. Then:
1. $R_{\mathrm{priv}} = \dfrac{1 + S}{2 + S} = 1 - \dfrac{1}{2 + S}$, which is strictly increasing in $S$ and satisfies $R_{\mathrm{priv}} \ge \frac{3-\sqrt{2}}{2}$ iff $2 + S \ge \frac{2}{\sqrt{2}-1} = 2 + 2\sqrt{2}$, i.e., $S \ge 2\sqrt{2}$.
2. Since $h_1 h_2 = 1 + S + P$ and $h_1 b + h_2 a - ab = (1+a)b + (1+b)a - ab = S + P$,
   $$R_{\mathrm{joint}} = 1 - \frac{P(S + P)}{S^2(1 + S + P)}.$$
   For fixed $S > 0$, the function $g_S(P) = \frac{P(S+P)}{1+S+P}$ satisfies
   $$g_S'(P) = \frac{(S + 2P)(1 + S + P) - P(S + P)}{(1 + S + P)^2} = \frac{S(1+S) + 2P(1+S) + P^2}{(1 + S + P)^2} > 0,$$
   so $R_{\mathrm{joint}}$ is strictly decreasing in $P$. By AM–GM ($P \le S^2/4$, with equality iff $a = b = S/2$),
   $$R_{\mathrm{joint}} \ge 1 - \frac{(S^2/4)(S + S^2/4)}{S^2(1 + S + S^2/4)} = 1 - \frac{S(4 + S)}{4(2 + S)^2} = \frac{3}{4} + \frac{1}{(2 + S)^2},$$
   which is strictly decreasing in $S$. Hence for all $S \le 2\sqrt{2}$,
   $$R_{\mathrm{joint}} \ge \frac{3}{4} + \frac{1}{(2 + 2\sqrt{2})^2} = \frac{3}{4} + \frac{(\sqrt{2} - 1)^2}{4} = \frac{3 - \sqrt{2}}{2}.$$
Combining (1) and (2), $\max(R_{\mathrm{priv}}, R_{\mathrm{joint}}) \ge \frac{3-\sqrt{2}}{2}$ everywhere, with equality iff $S = 2\sqrt{2}$ and $P = S^2/4$, i.e., $a = b = \sqrt{2}\,I \iff H(U) = H(V)$ and $H(U, V) = \frac{1+2\sqrt{2}}{1+\sqrt{2}} H(U) = (3 - \sqrt{2}) H(U)$.

**Part (c) (Asymptotic optimality limits):** $R_{\mathrm{priv}} = 1 - \frac{I}{h_1+h_2} \to 1$ as $\frac{I}{h_1+h_2} \to 0$. For the near-functional limit $a/h_1 \to 0$, note that $h_2 \ge I = h_1(1 - a/h_1)$, so $a/h_2 \le \frac{a/h_1}{1 - a/h_1} \to 0$, and splitting $h_1 b + h_2 a - ab = h_1 b + a I$ gives
$$1 - R_{\mathrm{joint}} = \frac{a}{h_2}\cdot\frac{b^2}{(a+b)^2} + \frac{a}{h_1}\cdot\frac{ab}{(a+b)^2}\cdot\frac{I}{h_2} \le \frac{a}{h_2} + \frac{a}{4 h_1} \to 0.$$
Symmetrically, $b/h_2 \to 0 \implies R_{\mathrm{joint}} \to 1$. $\square$

### Proof of Claim 3

**Joint ratio $\rho_{\mathrm{BC}}^*(P_G, W_G) = 1$:** For any $\rho \le 1$ and $k = \lfloor \rho n \rfloor \le n$, uncoded transmission maps each source edge $s_i = (u_i, v_i) \in E$ to channel input $x_i = s_i$ for $i < k$ (and a fixed edge for $i \ge k$), giving zero error; hence $\rho_{\mathrm{BC}}^* \ge 1$. Conversely, any $(k, n)$ code with error $\delta$ satisfies $k \log_2 |E| = H(U^k, V^k) \le I(X^n; Y_1^n, Y_2^n) + 1 + \delta k \log_2 |E| \le n \log_2 |E| + 1 + \delta k \log_2 |E|$ by Fano's inequality, forcing $\rho \le 1$.

**Dyadic-bucketing entropy lemma:** Fix any probability distribution $\mu$ on $E(G)$ and any $c \in [1/2, 1]$. Set $L := \lceil 2 \log_2 M \rceil$. Partition $\mathcal{U}$ into $S_i := \{u \in \mathcal{U} : 2^{-i} < \mu_U(u) \le 2^{-(i-1)}\}$ ($i = 1, \dots, L$) and $S_0 := \{u \in \mathcal{U} : \mu_U(u) \le 2^{-L}\}$, and similarly partition $\mathcal{V}$ into $T_1, \dots, T_L, T_0$. Let $I, J \in \{0, \dots, L\}$ be the bucket indices of $U, V$, and write $w_{ij} := \mu(S_i \times T_j)$ and $w_{\mathrm{tail}} := \Pr(I = 0 \lor J = 0)$.
1. Since $2^{-L} \le M^{-2}$, $\mu_U(S_0) \le M \cdot M^{-2} = M^{-1}$ and $\mu_V(T_0) \le M^{-1}$, so $w_{\mathrm{tail}} \le 2/M$.
2. By the chain rule and $\log_2 |E| \le 2 \log_2 M$,
   $$H_\mu(U, V) \le H(I, J) + H_\mu(U, V \mid I, J) \le 2\log_2(L + 1) + \frac{4 \log_2 M}{M} + \sum_{i=1}^L \sum_{j=1}^L w_{ij} \log_2 e_G(S_i, T_j).$$
3. For every $i \ge 1$ with $S_i \neq \emptyset$, $1 \ge \mu_U(S_i) > |S_i| 2^{-i}$ and $|S_i| \le M$, so $\log_2 |S_i| \le \tilde i := \min(i, \log_2 M)$; likewise $\log_2 |T_j| \le \tilde j := \min(j, \log_2 M)$. Putting $a_i := \tilde i / \log_2 M \in [0, 1]$ and $b_j := \tilde j / \log_2 M \in [0, 1]$, monotonicity of $g$ gives $\log_2 e_G(S_i, T_j) \le g(a_i, b_j) \log_2 M + K_M$ whenever $w_{ij} > 0$.
4. For every $u \in S_i$ ($i \ge 1$), $\log_2(1/\mu_U(u)) \ge i - 1 \ge \tilde i - 1$, so
   $$H_\mu(U) \ge \sum_{i=1}^L \mu_U(S_i)(\tilde i - 1) \ge \sum_{i=1}^L \sum_{j=1}^L w_{ij} \tilde i - 1, \qquad H_\mu(V) \ge \sum_{i=1}^L \sum_{j=1}^L w_{ij} \tilde j - 1.$$
5. Combining (2)–(4) with $\sum_{i,j \ge 1} w_{ij} = 1 - w_{\mathrm{tail}} \le 1$ and $\Phi_g(c) \ge g(0, 0) = 0$:
   $$H_\mu(U, V) - c\big(H_\mu(U) + H_\mu(V)\big) \le \Phi_g(c)\log_2 M + K_M + 2\log_2(L+1) + \frac{4\log_2 M}{M} + 2c = \Phi_g(c)\log_2 M + E_M(c). \tag{$\star$}$$

**Lagrangian separation upper bound:** Suppose $\rho\,\mathcal{R}_{\mathrm{GW}}(P_G) \cap \mathcal{C}(W_G) \neq \emptyset$. By the Gray–Wyner converse (Gray–Wyner 1974) and Han's (1981) deterministic-BC common-message capacity region (re-derived as Claim 3 of `2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`), there exist auxiliaries $W_s$ (with $P_{UV W_s}$ preserving $P_G$) and $W$ (with $W - X - (Y_1, Y_2)$) such that, writing $\bar I := \frac{1}{2}(I(W; Y_1) + I(W; Y_2)) \ge \min_j I(W; Y_j)$,
$$\rho I(U, V; W_s) \le \bar I, \qquad \rho\big(I(U, V; W_s) + H(U|W_s) + H(V|W_s)\big) \le \bar I + H(Y_1, Y_2 | W).$$
Multiply the first inequality by $\lambda \in [0, 1]$ and add the second. With $c = (1+\lambda)/2 \in [1/2, 1]$ and $c' = 1/(1+\lambda) \in [1/2, 1]$:
- **LHS divided by $\rho$:**
  $$(1+\lambda)\log_2|E| - (1+\lambda)\,\mathbb{E}_{W_s}\!\Big[H(U, V | W_s) - c'\big(H(U|W_s) + H(V|W_s)\big)\Big] \ge (1+\lambda)\Big(\log_2|E| - \Phi_g(c')\log_2 M - E_M(c')\Big),$$
  applying $(\star)$ to each conditional law $\mu = P_{UV | W_s = w_s}$ (supported on $E$).
- **RHS:** Using $H(Y_1), H(Y_2) \le \log_2 M$ and applying $(\star)$ to each conditional law $\mu = P_{Y_1 Y_2 | W = w}$ (supported on $E$):
  $$c\big(H(Y_1) + H(Y_2)\big) + \mathbb{E}_W\!\Big[H(Y_1, Y_2 | W) - c\big(H(Y_1|W) + H(Y_2|W)\big)\Big] \le \big(2c + \Phi_g(c)\big)\log_2 M + E_M(c).$$
Dividing by the positive denominator yields Claim 3. $\square$

### Proof of Claim 4

Fix $t \in (1, 2)$ and draw $G \sim G(M, M, p)$ with $p = M^{t-2}$ (each of the $M^2$ edges included independently with probability $p$). Set $\delta_M := M^{-(t-1)/3} \to 0$.

1. **Degree concentration:** Each vertex degree is $\mathrm{Bin}(M, p)$ with mean $\mu_d = M^{t-1}$. By the multiplicative Chernoff bound, $\Pr(|\deg(v) - \mu_d| > \delta_M \mu_d) \le 2\exp(-\delta_M^2 \mu_d / 3) = 2\exp(-M^{(t-1)/3}/3)$, so a union bound over all $2M$ vertices gives failure probability $\le 4M\exp(-M^{(t-1)/3}/3) \to 0$. Whenever this holds (for $M$ large enough that $\delta_M \le 1/2$), every vertex has degree in $[(1-\delta_M)M^{t-1}, (1+\delta_M)M^{t-1}]$, $|E| \in [(1-\delta_M)M^t, (1+\delta_M)M^t]$, and $P_G = \mathrm{Unif}(E)$ satisfies $P_U(u) = \deg(u)/|E| \in [\frac{1-\delta_M}{(1+\delta_M)M}, \frac{1+\delta_M}{(1-\delta_M)M}]$, whence $H(U) = \log_2 M - O(\delta_M)$, $H(V) = \log_2 M - O(\delta_M)$, and $H(U, V) = \log_2 |E| = t \log_2 M + O(\delta_M)$.

2. **Uniform subset edge density:** Set $C = 10$. For any nonempty $S \subseteq \mathcal{U}, T \subseteq \mathcal{V}$ of sizes $s = |S|, r = |T|$, let $K(s, r) := \lceil C \max(s r p, s + r) \log_2 M \rceil$. Note that for $M \ge 2$, $C \log_2 M \ge 10 > e^2$, so $K(s, r) \ge e^2 (s r p)$. By Markov's inequality on $e^{\theta X}$ for $X = e_G(S, T) \sim \mathrm{Bin}(s r, p)$ with $e^\theta = K/(s r p) \ge e^2$ (using $1 + x \le e^x$):
   $$\Pr(e_G(S, T) \ge K) \le \left(\frac{s r p}{K}\right)^K (1 - p + p e^\theta)^{sr} \le \left(\frac{e s r p}{K}\right)^K \le e^{-K} \le e^{-C(s+r)\log_2 M} = M^{-(C/\ln 2)(s+r)}.$$
   Since $\binom{M}{s}\binom{M}{r} \le M^{s+r}$ and $C/\ln 2 - 1 > 13$, the union bound over all nonempty $(S, T)$ is at most
   $$\sum_{s=1}^M \sum_{r=1}^M M^{-(C/\ln 2 - 1)(s+r)} \le \left(\frac{M^{-13}}{1 - M^{-13}}\right)^2 \to 0.$$
   Hence for all sufficiently large $M$, there exists a deterministic graph $G_M$ satisfying both (1) and $e_{G_M}(S, T) \le 20 \max(|S||T| M^{t-2}, |S|, |T|) \log_2 M$ for all nonempty $S, T$.

3. **Closed-form evaluation of $\Phi_{g_t}(c)$:** Combining (1) and (2), $G_M$ satisfies the hypothesis of Claim 3 with $K_M = \log_2(20 \log_2 M) \ge 1$ and
   $$g_t(a, b) := \min\Big(a + t - 1,\ b + t - 1,\ \max\big(a,\ b,\ a + b + t - 2\big)\Big).$$
   We claim that for every $t \in [1, 2]$ and $c \in [1/2, 1]$,
   $$\Phi_{g_t}(c) = \max_{(a, b) \in [0, 1]^2} \big(g_t(a, b) - c(a + b)\big) = \max\Big(0,\ (t - 1)(1 - c),\ t - 2c\Big).$$
   *Proof:* By symmetry assume $a \le b$, so $g_t(a, b) = \min(a + t - 1,\ \max(b, a + b + t - 2))$.
   - If $a \le 2 - t$, then $\max(b, a + b + t - 2) = b$. When $b \le a + t - 1$, $g_t(a, b) - c(a+b) = (1-c)b - ca \le (1-c)(a+t-1) - ca = (t-1)(1-c) + (1-2c)a \le (t-1)(1-c)$ (using $c \ge 1/2$). When $b > a + t - 1$, $g_t(a, b) - c(a+b) = (a+t-1) - c(a+b) < (a+t-1) - c(2a+t-1) = (t-1)(1-c) + (1-2c)a \le (t-1)(1-c)$.
   - If $a > 2 - t$, then $\max(b, a + b + t - 2) = a + b + t - 2 \le a + t - 1$ (since $b \le 1$), so $g_t(a, b) - c(a+b) = (1-c)(a+b) + t - 2 \le 2(1-c) + t - 2 = t - 2c$ (using $c \le 1$ and $a, b \le 1$).
   Since $(0, 0)$, $(0, t-1)$, and $(1, 1)$ attain $0$, $(t-1)(1-c)$, and $t - 2c$ respectively, the identity holds.

4. **Exact matching at $\lambda = 2 - t$:** Plug $\lambda = 2 - t \in (0, 1)$ into Claim 3, so $1 + \lambda = 3 - t$, $c = (3 - t)/2 \in (1/2, 1)$, and $c' = 1/(3 - t) \in (1/2, 1)$:
   - At $c'$: $(t - 1)(1 - c') = \frac{(t-1)(2-t)}{3-t}$ and $t - 2c' = t - \frac{2}{3-t} = \frac{(t-1)(2-t)}{3-t}$, so $\Phi_{g_t}(c') = \frac{(t-1)(2-t)}{3-t}$ identically. The leading coefficient of the denominator in Claim 3 is therefore
     $$(3 - t) t - (3 - t) \Phi_{g_t}(c') = (3 - t) t - (t - 1)(2 - t) \equiv 2.$$
   - At $c$: $(t - 1)(1 - c) = \frac{(t-1)^2}{2}$ and $t - 2c = 2t - 3$. Since $\frac{(t-1)^2}{2} - (2t - 3) = \frac{t^2 - 6t + 7}{2}$ changes sign on $[1, 2]$ at $t = 3 - \sqrt{2}$, the leading coefficient of the numerator divided by $2$ is
     $$\frac{(3 - t) + \max\big(\frac{(t-1)^2}{2},\ 2t - 3\big)}{2} = \max\!\left(\frac{t^2 - 4t + 7}{4},\ \frac{t}{2}\right).$$
   Since $E_M(c), E_M(c') = O(\log \log M) = o(\log_2 M)$ and $\log_2|E|/\log_2 M \to t$, Claim 3 gives $\limsup_{M \to \infty} \rho_{\mathrm{sep}}(P_M, W_M) \le \max(\frac{t}{2}, \frac{t^2 - 4t + 7}{4})$. Meanwhile, Claim 2 (by continuity of $R_{\mathrm{priv}}, R_{\mathrm{joint}}$ as $H(U)/\log_2 M, H(V)/\log_2 M \to 1$ and $H(U, V)/\log_2 M \to t$) gives $\liminf_{M \to \infty} \rho_{\mathrm{sep}}^{\mathrm{triv}}(P_M, W_M) \ge \max(\frac{t}{2}, \frac{t^2 - 4t + 7}{4})$. Setting $t = 3 - \sqrt{2}$ completes Claim 4. $\square$

### Proof of Claim 5

For any prime power $q \ge 2$, the point–line incidence matrix $A \in \{0, 1\}^{M \times M}$ of $\mathrm{PG}(2, q)$ ($M = q^2 + q + 1$, $d = q + 1$) satisfies $A \mathbf{1} = A^T \mathbf{1} = d \mathbf{1}$ and $A^T A = q I + J$ (every point lies on $q+1$ lines and every pair of distinct points determines a unique line). Set $R := A - \frac{d}{M} J$. Then:
1. $R^T R = A^T A - \frac{d^2}{M} J = q I + \big(1 - \frac{(q+1)^2}{q^2+q+1}\big) J = q\big(I - \frac{1}{M} J\big)$, so $\|R\|_{2 \to 2} = \sqrt{q}$.
2. Every entry of $R$ lies in $\{-d/M,\ 1 - d/M\}$, so $\|R\|_{1 \to \infty} = \max_{u, v} |R_{uv}| = 1 - \frac{d}{M} < 1$.
3. Viewing $R : \mathbb{C}^M \to \mathbb{C}^M$ (whose $1 \to \infty$ and $2 \to 2$ norms over $\mathbb{C}$ equal those over $\mathbb{R}$), the **Riesz–Thorin interpolation theorem** between $(p_0, q_0) = (1, \infty)$ and $(p_1, q_1) = (2, 2)$ with interpolation weight $\theta = 2(1-c) \in [0, 1]$ (for any $c \in [1/2, 1]$, giving $p_\theta = 1/c$ and $q_\theta = 1/(1-c)$) yields
   $$\|R\|_{1/c \to 1/(1-c)} \le \|R\|_{1 \to \infty}^{1-\theta}\,\|R\|_{2 \to 2}^{\theta} \le 1^{2c-1} (\sqrt{q})^{2(1-c)} = q^{1-c}.$$

Now let $\mu$ be any distribution on $E(G_q)$ with marginals $p = \mu_U$ and $\tilde q = \mu_V$, and fix $c \in [1/2, 1]$. Put $x_u = p_u^c$ and $y_v = \tilde q_v^c$, so $\|x\|_{1/c} = \|y\|_{1/c} = 1$, and by Hölder's inequality $\|x\|_1 \le M^{1-c}$ and $\|y\|_1 \le M^{1-c}$. Applying Jensen's inequality (concavity of $\log_2$), $A = \frac{d}{M} J + R$, and Hölder's inequality with conjugates $(1/c, 1/(1-c))$:
$$H_\mu(U, V) - c\big(H_\mu(U) + H_\mu(V)\big) = \sum_{(u, v) \in E} \mu(u, v) \log_2 \frac{p_u^c \tilde q_v^c}{\mu(u, v)} \le \log_2\!\left(\sum_{(u, v) \in E} p_u^c \tilde q_v^c\right) = \log_2 \langle y, A x \rangle$$
$$= \log_2\!\left(\frac{d}{M}\|x\|_1\|y\|_1 + \langle y, R x \rangle\right) \le \log_2\!\left(d M^{1 - 2c} + \|y\|_{1/c}\|R x\|_{1/(1-c)}\right) \le \log_2\!\Big((q + 1) M^{1-2c} + q^{1-c}\Big).$$

Substituting this exact entropy inequality into the same Lagrangian relaxation of Gray–Wyner + Han (1981) used in Claim 3 (at $c = (1+\lambda)/2$ and $c' = 1/(1+\lambda)$) immediately yields the displayed finite-$q$ bound in Claim 5. At $\lambda = 1/2$ ($c = 3/4, c' = 2/3$):
- Numerator: $\frac{3}{2}\log_2 M + \log_2\big((q+1)M^{-1/2} + q^{1/4}\big) = \frac{3}{2}(2\log_2 q) + \frac{1}{4}\log_2 q + O(1) = \frac{13}{4}\log_2 q + O(1)$.
- Denominator: $\frac{3}{2}\big(3\log_2 q - \frac{1}{3}\log_2 q + O(1)\big) = 4\log_2 q + O(1)$.
Their ratio is $\frac{13}{16} + O(1/\log q)$. Combining with Claim 2(a) at $t_q = \log_2(Md)/\log_2 M \to 3/2$ gives $\lim_{q \to \infty} \rho_{\mathrm{sep}}(P_q, W_q) = \lim_{q \to \infty} \rho_{\mathrm{sep}}^{\mathrm{triv}}(P_q, W_q) = \frac{13}{16}$. Numerical evaluation of the closed-form bound at $q = 7$ and $q = 128$ yields $\le 0.992301$ and $\le 0.872421$ (at $\lambda = 1/2$; $\le 0.867976$ at $\lambda = 0.42$). $\square$

## Verification

All algebraic identities, linear-programming cross-checks, spectral properties of $\mathrm{PG}(2, q)$, and finite-$q$ bounds were verified by the standalone script `attempts/correlated-sources-over-bc/code/verify_separation_constant.py` (Python 3 with `numpy` and `scipy`), which exits with status `0`:
1. Verified the Strategy-2 exact rate-matching identities and nonnegativity of $(\alpha_0, \alpha_1, \alpha_2)$ on 1,000 random valid entropy triples $(h_1, h_2, h_{12})$, and checked $\max(R_{\mathrm{priv}}, R_{\mathrm{joint}}) \ge (3-\sqrt{2})/2$ across a $200 \times 200$ grid over all normalized asymmetric triples $(x, 1, y)$.
2. Verified via `scipy.optimize.linprog` (`highs`) that optimizing over all Claim 1 modes plus single-input cut-set common capacity $C_0 \ge \rho^* \min(H(U), H(V))$ and all four trivial Gray–Wyner vertices $W_s \in \{\emptyset, U, V, (U, V)\}$ reproduces the exact value $(3-\sqrt{2})/2 = 0.792893218813$ at $(1, 1, 3-\sqrt{2})$ and matches $\max(t/2, (t^2-4t+7)/4)$ to $10^{-11}$ across $t \in [1, 2]$.
3. Verified $\Phi_{g_t}(c) = \max(0, (t-1)(1-c), t-2c)$ to $2.22 \times 10^{-16}$ across a $201 \times 201$ grid (augmented with breakpoints) for 19 values of $t \in [1.05, 1.95]$ and 21 values of $c \in [0.5, 1.0]$, and confirmed the denominator identity $(3-t)(t - \Phi_{g_t}(1/(3-t))) = 2$ identically.
4. Constructed exact incidence matrices of $\mathrm{PG}(2, q)$ for $q \in \{2, 3, 5, 7\}$, verified $A^T A = q I + J$, $\|R\|_{2 \to 2} = \sqrt{q}$, $\|R\|_{1 \to \infty} = 1 - d/M$, spot-checked $\langle y, A x \rangle \le d M^{1-2c} + q^{1-c}$ on 800 random Dirichlet pairs per $q$, and computed the finite-$q$ table ($q = 7 \implies \le 0.992301$; $q = 128 \implies \le 0.867976$; $q = 65536 \implies \le 0.833399$).
5. Evaluated Claim 2 on the two prior catalog benchmarks: on the Han–Costa Blackwell triangular source (`2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`), Claim 2 gives $\rho_{\mathrm{sep}} \ge 0.862991$, within $1.4\%$ of the certified interval $[0.876997, 0.877382]$; on the DSBS$(3/20)$ noisy broadcast instance (`2026-12-03-codex-attack-correlated-bc.md`), Claim 2 gives $\rho_{\mathrm{sep}} \ge 0.804920$ (against the certified upper bound $977/1026 \approx 0.952242$).

## Dead Ends

1. **Direct computability resolution of the frozen Lean `Statement`:** Abandoned because Claim 5 of `2026-12-03-codex-wave-correlated-bc.md` shows that a positive resolution computes the general 2-DMBC capacity region (equivalent to resolving `broadcast-channel`), while continuity in both $P$ and $W$ (`2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-correlated-bc.md`) blocks standard halting-problem encodings into finite memoryless instances.
2. **More-capable DMBC characterization:** We derived a clean single-letter converse and matching superposition-coding achievability showing that separation is exact for arbitrarily correlated sources on every more-capable DMBC ($I(X; Y_1) \ge I(X; Y_2)$ for all $p(x)$). A literature check revealed this is already known (credited to El Gamal 1979 / Han–Costa 1987 in Minero–Kim 2009), so it is not claimed as new here.
3. **Weaker universal separation bounds prior to joint $M_0$ coding:**
   - Combining only pure-private extraction (Claim 1(a)) with separate single-phase $A = U$ extraction $(\rho^* I(U; V), 0, \rho^* H(V|U))$ and single-input cut-set $C_0 \ge \rho^* \min(H(U), H(V))$ stalled at $1/\sqrt{2} \approx 0.7071$ (by hand) and $(5 + \sqrt{5})/10 \approx 0.7236$ (via LP, with asymmetric worst case $(h_1, h_2, h_{12}) = (\phi/2, 1, (1+\phi)/2)$) and $3/4 = 0.75$ for symmetric sources.
   - The obstruction was taking $\min(I(A; U), I(A; V))$ separately on each phase before time-sharing. Encoding a **single** common message $M_0$ jointly across both phases (Claim 1(b)) averages the two mutual informations *inside* the $\min$, lifting the universal bound from $0.7236$ to the exact sharp constant $(3 - \sqrt{2})/2 \approx 0.7929$ and making the symmetric point $(1, 1, 3-\sqrt{2})$ the unique global worst case.
4. **Attempted $C_4$-free Kővári–Sós–Turán dyadic bound for small finite $q$ on $\mathrm{PG}(2, q)$:** While $C_4$-freeness plus dyadic bucketing also proves $\lim_{q \to \infty} \rho_{\mathrm{sep}}(\mathrm{PG}(2, q)) = 13/16$, its $O(\log\log q / \log q)$ additive overhead required astronomically large $q$ ($q \sim 2^{140}$) to beat $0.877$. Replacing dyadic bucketing by Jensen's inequality plus Riesz–Thorin interpolation on $R = A - \frac{d}{M} J$ eliminated the $\log\log q$ term completely and brought the crossover down to $q = 128$.

## Novelty Check

Literature searches (2026-12-06) covered Google Scholar / arXiv / IEEE Xplore for: `"source-channel separation" "broadcast channel" "constant factor" OR "sqrt(2)" OR "universal" "correlated sources"`, `"approximate optimality" "separation" "broadcast channel" "correlated sources" "Gray-Wyner"`, `"Gray-Wyner" "broadcast channel" "projective plane" OR "bipartite graph" "separation"`, `"3 - sqrt(2)" OR "0.7928" OR "1.2612" "separation" "broadcast"`, and `"bandwidth expansion" "separation" "correlated sources" "broadcast channel" "worst-case"`.

- **Known (not claimed new):** Qualitative failure of separation (Han–Costa 1987); deterministic-BC common-message capacity region (Han 1981); Gray–Wyner lossless rate region (Gray–Wyner 1974); virtual-channel comparison outer bound $\rho^* \mathcal{C}_{\mathrm{fixed}}(P_{UV}) \subseteq \mathcal{C}(W)$ (Khezeli–Chen 2015, Thm. 6 — our Claim 1 gives a self-contained operational extraction of the two exact slices needed for the frozen Lean model); constant-factor/additive approximate optimality of separation for Gaussian/lossy or independent-source networks (Tian–Chen–Diggavi–Shamai 2014).
- **Believed new:** (i) The exact universal lossless separation constant $\inf_{P_{UV}, W} \rho_{\mathrm{sep}}/\rho_{\mathrm{BC}}^* = (3 - \sqrt{2})/2 \approx 0.7929$ (Claim 2 & Claim 4), improving the trivial $1/2$ bound and proving sharpness; (ii) the exact correlation-spectrum formula $\max(t/2, (t^2 - 4t + 7)/4)$ for all $t \in [1, 2]$ and the equivalence $\inf \rho_{\mathrm{sep}}/\rho_{\mathrm{BC}}^* = \inf \rho_{\mathrm{sep}}^{\mathrm{triv}}/\rho_{\mathrm{BC}}^*$; (iii) the explicit projective-plane family $\mathrm{PG}(2, q)$ with asymptotic separation ratio $13/16 = 0.8125$ and three-line Jensen + Riesz–Thorin spectral proof (Claim 5).

## What Remains Open

1. **Computability / single-letter characterization of $\rho_{\mathrm{BC}}^*(P_{UV}, W)$** (the frozen Lean `Statement` and Han–Costa's original open problem) remains open in general.
2. **Explicit (derandomized) family reaching $(3 - \sqrt{2})/2$:** Claim 5 gives an explicit algebraic family reaching $13/16 = 0.8125$ ($t = 3/2$), while Claim 4 reaches the global optimum $(3 - \sqrt{2})/2 \approx 0.7929$ ($t = 3 - \sqrt{2}$) probabilistically via $G(M, M, M^{t-2})$. Constructing an explicit family of regular bipartite expanders with $d \sim M^{2 - \sqrt{2}}$ and $\sigma_2 = O(\sqrt{d})$ (which immediately plugs into the three-line Riesz–Thorin proof of Claim 5) would derandomize Claim 4 at $t = 3 - \sqrt{2}$.
3. **Worst-case separation gap for fixed small alphabets (e.g., binary sources $a = b = 2$):** Our worst-case sequence uses growing alphabets $M \to \infty$. What is $\inf_{P_{UV}, W} \rho_{\mathrm{sep}}/\rho_{\mathrm{BC}}^*$ restricted to binary sources $|\mathcal{U}| = |\mathcal{V}| = 2$, or restricted to noisy channels with fixed output cardinality?
4. **Sharpness of Claim 2 for asymmetric entropy ratios $H(U) < H(V)$:** It remains open whether asymmetric random bipartite graphs match $\max(R_{\mathrm{priv}}, R_{\mathrm{joint}})$ pointwise when $H(U) \neq H(V)$.
5. **Generalization to $K \ge 3$ receivers:** What is the exact universal worst-case separation constant for transmitting $K$ correlated sources over a $K$-receiver DMBC?

## References

- Prior attempts consulted:
  - `2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-correlated-bc.md`
  - `2026-12-03-codex-wave-correlated-bc.md`
  - `2026-12-06-claude-opus-5-5-review-separation-gap.md`
- T. S. Han and M. H. M. Costa, "Broadcast channels with arbitrarily correlated sources," *IEEE Trans. Inf. Theory*, vol. 33, no. 5, pp. 641–650, 1987.
- T. S. Han, "The capacity region for the deterministic broadcast channel with a common message," *IEEE Trans. Inf. Theory*, vol. 27, no. 1, pp. 122–125, 1981.
- R. M. Gray and A. D. Wyner, "Source coding for a simple network," *Bell Syst. Tech. J.*, vol. 53, no. 9, pp. 1681–1721, 1974.
- K. Khezeli and J. Chen, "Outer bounds on the admissible source region for broadcast channels with correlated sources," *IEEE Trans. Inf. Theory*, vol. 61, no. 9, pp. 4616–4629, 2015 (arXiv:1505.01133).
- P. Minero and Y.-H. Kim, "Correlated sources over broadcast channels," in *Proc. IEEE ISIT*, pp. 2780–2784, 2009.
- C. Tian, J. Chen, S. N. Diggavi, and S. Shamai (Shitz), "Optimality and approximate optimality of source–channel separation in networks," *IEEE Trans. Inf. Theory*, vol. 60, no. 2, pp. 904–918, 2014.
- E. Tuncel, "Slepian–Wolf coding over broadcast channels," *IEEE Trans. Inf. Theory*, vol. 52, no. 4, pp. 1469–1482, 2006.
- A. El Gamal, "The capacity of a class of broadcast channels," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 166–169, 1979.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 8 & Ch. 14.
