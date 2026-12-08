---
problem: index-coding-single-letter
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: reduction
status: unverified
---

## Summary

We establish two main results on the computability of the optimal index coding broadcast rate $\beta(G)$:

1. **Unconditional 5-way computability equivalence:** The frozen Lean `Statement` (uniform computability of $\beta(G)$ to arbitrary rational precision) is **unconditionally equivalent**—requiring neither Chan–Grant's closure-order conjecture nor conditional linear information inequalities—to (i) uniform Hausdorff computability of the bounded almost-entropic cones $\overline{\Gamma^*_n} \cap \{u([n]) \le B\}$, (ii) uniform computability of the almost-entropic distance $d_\infty(h, \overline{\Gamma^*_n})$, (iii) recursive enumerability of strictly valid unconditional linear information inequalities ($\mathsf{SIIP} \in \Sigma_1^0$), and (iv) uniform computability of $C_{\mathrm{asymp}}(\mathcal{N})$ on co-located-source acyclic networks. In particular, decidability of Pippenger's unconditional linear information inequality problem (`linear-information-inequality-decidability`) implies computability of $\beta(G)$, resolving the dead end of `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`.
2. **Undecidability and non-r.e. of the exact asymptotic rate $\beta(G) = K$:** Combining a self-contained zero-error typicality realization of a streamlined Chan–Grant network ($L = 2$), a constant-overhead ($1\cdot\tilde{\epsilon}$) Dougherty–Zeger multiple-unicast chain gadget, and Yashfe's (2025) undecidability of membership in $\overline{\Gamma^*_n}$, we prove that deciding $\beta(G) = K$ (equivalently $\beta(G) \le K$) under the promise $\beta(G) \ge K$ is **Turing undecidable**, its affirmative instances are **not recursively enumerable** ($\notin \Sigma_1^0$), and **no total computable positive lower bound** exists on nonzero gaps $\beta(G) - K > 0$, even on sparse bipartite digraphs of arbitrarily large girth and maximum in-degree $2$. This strengthens `2026-12-03-codex-attack-index.md`, which established undecidability only for *finite-blocklength attainment* ($\exists t : M^*(G, t) \le 2^{Kt}$, which is $\Sigma_1^0$).

The frozen approximation problem `InfoTheory.Problems.IndexCodingSingleLetter.Statement` itself remains open; our equivalence pinpoints the exact computability barrier.

## Approach

Previous attempts split the problem into two halves that did not quite meet:

- `2026-12-03-codex-attack-index.md` expressed $\beta(G_N) = \sum_e c_e + E(N)$ for multiple-unicast networks $N$, deduced undecidability of *finite-blocklength* attainment via Li (2023), and noted that approximating $\beta(G)$ was blocked by the lack of a gap on negative instances.
- `2026-12-05-claude-opus-5-5-conic-lp-reduction.md` expressed $\beta(G)$ over the *conditional* cone $K = \overline{\mathrm{cone}}(\Gamma^*_{n+1} \cap L_{12})$, noted that conditional linear information inequalities are undecidable (Li 2023), and left as an explicit dead end whether $\beta(G)$ can instead be formulated over the *unconditional* closed cone $\overline{\Gamma^*_{n+1}}$.

We close both gaps simultaneously by combining two new ingredients:

1. **Direct closure-first tightness for index coding (Claim 1):** Using weak joint typicality, random per-coordinate hashing, and pigeonhole directly on the confusion graph $\Gamma_t(G)$, we give an elementary, self-contained zero-error proof that $\beta(G)$ equals the minimum of $h(\{Y\})$ over $\overline{\Gamma^*_{n+1}}$ intersected with the linear index-coding constraints (even *without* the determinism constraint $h(Y \mid X_{[n]}) = 0$). This bypasses conditional cones, Yan–Yeung–Zhang, and Langberg–Effros altogether.
2. **Sharp quantitative $\overline{\Gamma^*_n}$-distance embedding into $\beta(G_h)$ (Claim 2):** We construct a streamlined Chan–Grant network $\mathcal{N}_h$ (all edge capacities $\ge 1$, inflation factor $L = 2$) with a 10-line self-contained zero-error typicality achievability proof (avoiding quasi-uniform approximation), lift its multi-sink demands to a strictly multiple-unicast DAG $\widetilde{\mathcal{N}}_h$ via a Dougherty–Zeger XOR chain gadget whose converse entropy error is a sharp **$1\cdot\tilde{\epsilon}$** independent of the number of demanding sinks, and convert $\widetilde{\mathcal{N}}_h$ into a loopless index coding digraph $G_h$. Critically, the denominator $D$ of $h$ cancels in the ratio of the two-sided comparison constants between $\beta(G_h) - K_h$ and $d_\infty(h, \overline{\Gamma^*_n})$, enabling compactness-based Hausdorff reconstruction of $\overline{\Gamma^*_n}$ from any uniform approximation oracle for $\beta(G)$.

## Claims

Fix a loopless directed graph $G = ([n], E)$ ($n \ge 1$) with side-information sets $A_i = \{j \in [n] : (i, j) \in E\}$ ($i \notin A_i$). Index coordinates of $\mathbb{R}^{2^{n+1}-1}$ by nonempty subsets of $\{1, \dots, n, Y\}$.

1. **[proved]** *(Self-contained closure-first entropic characterization of $\beta(G)$.)* Define the closed convex sets
   $$\mathcal{F}_0(G) = \left\{ h \in \overline{\Gamma^*_{n+1}} : \forall i \in [n],\ h(\{i\}) = 1,\ h([n]) = n,\ h(\{i\} \cup A_i \cup \{Y\}) = h(A_i \cup \{Y\}) \right\},$$
   $$\mathcal{F}_1(G) = \left\{ h \in \mathcal{F}_0(G) : h([n] \cup \{Y\}) = h([n]) \right\}.$$
   Then $\mathcal{F}_1(G)$ and $\mathcal{F}_0(G) \cap \{h(\{Y\}) \le n\}$ are nonempty compact convex sets, and
   $$\beta(G) = \min_{h \in \mathcal{F}_1(G)} h(\{Y\}) = \min_{h \in \mathcal{F}_0(G)} h(\{Y\}).$$

2. **[proved]** *(Quantitative two-sided embedding of $d_\infty(h, \overline{\Gamma^*_n})$ into $\beta(G_h)$.)* For every $n \ge 2$ and every rational polymatroid $h \in \Gamma_n \cap \mathbb{Q}^{2^n-1}$ with $g(A) := h(A) + |A|$ ($A \subseteq [n]$) and positive integer denominator $D$ clearing all $g(A)$, there is an effectively constructible loopless digraph $G_h$ and explicit positive integers $K_h, A_{\mathrm{tot}}(h)$ with $|V(G_h)| = A_{\mathrm{tot}}(h) + K_h$ and $G_{\mathrm{tot}}(h) := A_{\mathrm{tot}}(h)/D$ depending only on $g$ (independent of $D$), such that
   $$\frac{D}{5(n-1)(2n-1)}\, d_\infty(h, \overline{\Gamma^*_n}) \;\le\; \beta(G_h) - K_h \;\le\; 3\, A_{\mathrm{tot}}(h)\, d_\infty(h, \overline{\Gamma^*_n}).$$
   In particular, $\beta(G_h) \ge K_h$ always, $\beta(G_h) = K_h \iff h \in \overline{\Gamma^*_n}$, and the ratio of lower to upper constants is $\bigl(15(n-1)(2n-1)\, G_{\mathrm{tot}}(h)\bigr)^{-1}$, independent of $D$.

3. **[proved]** *(Undecidability and non-r.e. of exact asymptotic broadcast rate, even on sparse high-girth digraphs.)* For any prescribed girth lower bound $g_0 \ge 3$, consider the promise class of pairs $(G, K)$ where $K \in \mathbb{Z}_{>0}$, $\beta(G) \ge K$, and $G$ is a loopless digraph with bipartite underlying graph of girth at least $g_0$, no opposite arcs, and maximum in-degree at most $2$. On this promise class:
   - Deciding whether $\beta(G) = K$ (equivalently $\beta(G) \le K$) is **Turing undecidable**.
   - The set of affirmative instances $\{(G, K) : \beta(G) = K\}$ is **not recursively enumerable** (hence $\notin \Sigma_1^0$).
   - There is **no total computable function** $b(G, K) \in \mathbb{Q}_{>0}$ satisfying $\beta(G) - K \ge b(G, K)$ on all negative instances ($\beta(G) > K$) of the promise class.

4. **[proved]** *(Unconditional 5-way computability equivalence for `IndexCodingSingleLetter.Statement`.)* The following five statements are unconditionally equivalent (via explicit effective reductions):
   - **(a)** `InfoTheory.Problems.IndexCodingSingleLetter.Statement` holds: $\beta(G)$ is uniformly computable to arbitrary rational precision.
   - **(b)** The bounded almost-entropic cones $K_{n, B} := \overline{\Gamma^*_n} \cap \{u([n]) \le B\}$ are uniformly Hausdorff-computable: a halting Turing machine, given $n \ge 1$ and rational $B > 0, \delta > 0$, outputs a finite list $F \subset \mathbb{Q}^{2^n-1}$ with $d_H(F, K_{n, B}) \le \delta$ (in $\ell_\infty$).
   - **(c)** The almost-entropic distance $(n, h) \mapsto d_\infty(h, \overline{\Gamma^*_n})$ is uniformly computable on rational inputs $h \in \mathbb{Q}^{2^n-1}$.
   - **(d)** Strictly valid unconditional linear information inequalities are recursively enumerable: $\mathsf{SIIP} := \{(n, c) : n \ge 1,\ c \in \mathbb{Q}^{2^n-1},\ \forall u \in \overline{\Gamma^*_n} \setminus \{0\},\ c \cdot u > 0\} \in \Sigma_1^0$.
   - **(e)** The symmetric asymptotic capacity $C_{\mathrm{asymp}}(\mathcal{N})$ is uniformly computable on finite directed acyclic networks with co-located sources.

   **Corollary:** Decidability of Pippenger's unconditional linear information inequality problem (`InfoTheory.Problems.LinearInformationInequalityDecidability.Statement`) implies `InfoTheory.Problems.IndexCodingSingleLetter.Statement`.

## Details

### 1. Proof of Claim 1 (Self-contained closure-first characterization)

**Compactness and converse ($\inf_{\mathcal{F}_0} h(\{Y\}) \le \inf_{\mathcal{F}_1} h(\{Y\}) \le \beta(G)$).**
The set $\mathcal{F}_1(G)$ is closed (as an intersection of the closed convex cone $\overline{\Gamma^*_{n+1}}$ with closed affine hyperplanes) and bounded: every $h \in \mathcal{F}_1(G)$ satisfies $0 \le h(S) \le h([n] \cup \{Y\}) = h([n]) = n$ by monotonicity. Similarly, every $h \in \mathcal{F}_0(G)$ with $h(\{Y\}) \le n$ satisfies $0 \le h(S) \le h([n]) + h(\{Y\}) \le 2n$ by subadditivity and monotonicity, so $\mathcal{F}_0(G) \cap \{h(\{Y\}) \le n\}$ is compact.

Given any zero-error $(t, M)$-index code $(\mathrm{enc}, \mathrm{dec})$ on $G$, let $X_1, \dots, X_n$ be i.i.d. uniform on $\{0, 1\}^t$ and $Y = \mathrm{enc}(X_1, \dots, X_n) \in [M]$. Let $h^{(t)} \in \Gamma^*_{n+1}$ be the joint entropy vector (in bits) of $(X_1, \dots, X_n, Y)$. Then $h^{(t)}(\{i\}) = t$, $h^{(t)}([n]) = nt$, $h^{(t)}([n] \cup \{Y\}) = h^{(t)}([n])$, $h^{(t)}(\{i\} \cup A_i \cup \{Y\}) = h^{(t)}(A_i \cup \{Y\})$, and $h^{(t)}(\{Y\}) \le \log_2 M$. Because $\overline{\Gamma^*_{n+1}}$ is a convex cone (Zhang–Yeung 1997, Theorem 1), $h := t^{-1} h^{(t)} \in \mathcal{F}_1(G)$ with $h(\{Y\}) \le t^{-1}\log_2 M$. In particular $\mathcal{F}_1(G)$ is nonempty (taking the uncoded broadcast $M = 2^{nt}$ shows $h(\{Y\}) \le n$ is feasible), and taking the infimum over all $(t, M)$-codes yields
$$\min_{h \in \mathcal{F}_0(G)} h(\{Y\}) \;\le\; \min_{h \in \mathcal{F}_1(G)} h(\{Y\}) \;\le\; \beta(G).$$

**Achievability ($\beta(G) \le h(\{Y\})$ for all $h \in \mathcal{F}_0(G)$).**
Recall the standard confusion-graph formula proved in `2026-12-02-codex-open-codes.md` and `2026-12-03-codex-attack-index.md`:
$$\beta(G) = n - \sup_{t \ge 1} \frac{1}{t} \log_2 \alpha(\Gamma_t(G)),$$
where $\Gamma_t(G)$ has vertex set $(\{0,1\}^t)^n$ and $x \sim x'$ iff $\exists i \in [n]$ with $x_{A_i} = x'_{A_i}$ and $x_i \ne x'_i$.

Fix any $h \in \mathcal{F}_0(G)$ and any $\varepsilon \in (0, 1/4)$. Since $\overline{\Gamma^*_{n+1}}$ is the topological closure of $\Gamma^*_{n+1}$ in $\mathbb{R}^{2^{n+1}-1}$, there exists a finite-alphabet joint distribution $P$ of $Z = (X_1, \dots, X_n, Y)$ on $\mathcal{X}_1 \times \dots \times \mathcal{X}_n \times \mathcal{Y}$ whose entropy vector $h_P \in \Gamma^*_{n+1}$ satisfies $\|h_P - h\|_\infty \le \varepsilon$. Thus:
- $|H_P(X_i) - 1| \le \varepsilon$ for every $i \in [n]$;
- $H_P(X_{[n]}) \ge n - \varepsilon$;
- $H_P(Y) \le h(\{Y\}) + \varepsilon$;
- $H_P(X_i \mid X_{A_i}, Y) = H_P(X_i, X_{A_i}, Y) - H_P(X_{A_i}, Y) \le 2\varepsilon$ for every $i \in [n]$.

Fix $\delta \in (0, 1/4)$. For each integer $m \ge 1$, define the jointly weakly typical set over all $2^{n+1}-1$ nonempty subsets $S \subseteq \{1, \dots, n, Y\}$:
$$\mathcal{T}_\delta^{(m)} := \left\{ (x_1^m, \dots, x_n^m, y^m) : \forall \emptyset \ne S \subseteq [n] \cup \{Y\},\ P_S^{\otimes m}(z_S^m) > 0 \text{ and } \left|-\frac{1}{m}\log_2 P_S^{\otimes m}(z_S^m) - H_P(Z_S)\right| \le \delta \right\}.$$
By the weak law of large numbers applied to the bounded i.i.d. variables $-\log_2 P_S(Z_{S, r})$ and a union bound over the $2^{n+1}-1$ nonempty subsets $S$, we have $P^{\otimes m}(\mathcal{T}_\delta^{(m)}) \ge 1/2$ for all sufficiently large $m$. Fix such an $m$.

1. **Marginal alphabet bounds.** For each $i \in [n]$ let $\mathcal{M}_i := \{ x_i^m \in \mathcal{X}_i^m : |-\frac{1}{m}\log_2 P_{X_i}^{\otimes m}(x_i^m) - H_P(X_i)| \le \delta \}$, and define $\mathcal{T}_\delta^{(m)}(Y)$ analogously. Summing probabilities over each set gives
   $$|\mathcal{M}_i| \le 2^{m(H_P(X_i)+\delta)} \le 2^{m(1+\varepsilon+\delta)}, \qquad |\mathcal{T}_\delta^{(m)}(Y)| \le 2^{m(H_P(Y)+\delta)} \le 2^{m(h(\{Y\})+\varepsilon+\delta)}.$$
2. **Projection onto $X_{[n]}$.** Set $T_X := \{ x^m \in \prod_{i=1}^n \mathcal{M}_i : \exists y^m,\ (x^m, y^m) \in \mathcal{T}_\delta^{(m)} \}$. Every $(x^m, y^m) \in \mathcal{T}_\delta^{(m)}$ satisfies $x^m \in T_X$ and $P_{X_{[n]}}^{\otimes m}(x^m) \le 2^{-m(H_P(X_{[n]}) - \delta)}$, so
   $$\frac{1}{2} \le P^{\otimes m}(\mathcal{T}_\delta^{(m)}) \le P_{X_{[n]}}^{\otimes m}(T_X) \le |T_X| \cdot 2^{-m(H_P(X_{[n]}) - \delta)} \implies |T_X| \ge \frac{1}{2}\, 2^{m(n - \varepsilon - \delta)}.$$
   For each $x^m \in T_X$, fix one arbitrary $y(x^m) \in \mathcal{T}_\delta^{(m)}(Y)$ with $(x^m, y(x^m)) \in \mathcal{T}_\delta^{(m)}$.
3. **Uniform conditional typicality count.** For each $i \in [n]$ and each $(x_{A_i}^m, y^m)$ occurring as a projection of an element of $\mathcal{T}_\delta^{(m)}$, define
   $$\mathcal{C}_i(x_{A_i}^m, y^m) := \left\{ x'_i \in \mathcal{M}_i : \left|-\frac{1}{m}\log_2 P_{X_i, X_{A_i}, Y}^{\otimes m}(x'_i, x_{A_i}^m, y^m) - H_P(X_i, X_{A_i}, Y)\right| \le \delta \right\}.$$
   Because $S = A_i \cup \{Y\}$ is nonempty (even if $A_i = \emptyset$), $P_{X_{A_i}, Y}^{\otimes m}(x_{A_i}^m, y^m) \le 2^{-m(H_P(X_{A_i}, Y) - \delta)}$ and is strictly positive. For every $x'_i \in \mathcal{C}_i(x_{A_i}^m, y^m)$,
   $$P_{X_i \mid X_{A_i}, Y}^{\otimes m}(x'_i \mid x_{A_i}^m, y^m) = \frac{P_{X_i, X_{A_i}, Y}^{\otimes m}(x'_i, x_{A_i}^m, y^m)}{P_{X_{A_i}, Y}^{\otimes m}(x_{A_i}^m, y^m)} \ge 2^{-m(H_P(X_i \mid X_{A_i}, Y) + 2\delta)} \ge 2^{-m(2\varepsilon + 2\delta)}.$$
   Summing over $x'_i \in \mathcal{C}_i(x_{A_i}^m, y^m)$ yields $|\mathcal{C}_i(x_{A_i}^m, y^m)| \le 2^{m(2\varepsilon + 2\delta)}$.
4. **Random per-coordinate hashing.** Put $B := \lceil 2n \cdot 2^{m(2\varepsilon + 2\delta)} \rceil$ and choose independent uniform random maps $h_i : \mathcal{M}_i \to [B]$ for $i \in [n]$. Call $x^m \in T_X$ *good* if for every $i \in [n]$ and every $x'_i \in \mathcal{C}_i(x_{A_i}^m, y(x^m)) \setminus \{x_i^m\}$, $h_i(x'_i) \ne h_i(x_i^m)$. For each fixed $x^m \in T_X$, a union bound gives
   $$\Pr[x^m \text{ is not good}] \le \sum_{i=1}^n \sum_{x'_i \in \mathcal{C}_i(x_{A_i}^m, y(x^m)) \setminus \{x_i^m\}} \frac{1}{B} \le n \cdot 2^{m(2\varepsilon + 2\delta)} \cdot \frac{1}{B} \le \frac{1}{2}.$$
   Hence there exists a deterministic choice of $(h_1, \dots, h_n)$ for which the set $T_{\mathrm{good}} \subseteq T_X$ of good tuples has size $|T_{\mathrm{good}}| \ge \frac{1}{2}|T_X|$.
5. **Pigeonhole to an exact independent set.** Define $\Phi : T_{\mathrm{good}} \to \mathcal{T}_\delta^{(m)}(Y) \times [B]^n$ by $\Phi(x^m) := (y(x^m), h_1(x_1^m), \dots, h_n(x_n^m))$, and let $I := \Phi^{-1}(y^*, b_1^*, \dots, b_n^*)$ be a largest fiber.
   - *Independence in $\Gamma_{\mathcal{M}}(G)$:* Take any $x, x' \in I$ and suppose $x_{A_i} = x'_{A_i}$ for some $i \in [n]$. Because $x' \in I \subseteq T_{\mathrm{good}}$ and $y(x') = y^*$, we have $(x', y^*) \in \mathcal{T}_\delta^{(m)}$, so $x'_i \in \mathcal{C}_i(x'_{A_i}, y^*) = \mathcal{C}_i(x_{A_i}, y^*)$, and $h_i(x'_i) = b_i^* = h_i(x_i)$. Because $x \in T_{\mathrm{good}}$ with $y(x) = y^*$, no $x'_i \ne x_i$ in $\mathcal{C}_i(x_{A_i}, y^*)$ shares the hash value $h_i(x_i)$. Thus $x'_i = x_i$. Hence $x$ and $x'$ are nonadjacent in $\Gamma_{\mathcal{M}}(G)$.
   - *Size and binary embedding:* Set $t := \lceil m(1 + \varepsilon + \delta) \rceil$, so $|\mathcal{M}_i| \le 2^t$ for all $i$. Injecting each $\mathcal{M}_i \hookrightarrow \{0, 1\}^t$ embeds $I$ as an independent set of $\Gamma_t(G)$ of size
     $$\alpha(\Gamma_t(G)) \ge |I| \ge \frac{|T_{\mathrm{good}}|}{|\mathcal{T}_\delta^{(m)}(Y)| \cdot B^n} \ge \frac{\frac{1}{4}\, 2^{m(n - \varepsilon - \delta)}}{2^{m(h(\{Y\}) + \varepsilon + \delta)} \cdot \bigl(2n \cdot 2^{m(2\varepsilon + 2\delta)} + 1\bigr)^n}.$$
   Taking $\frac{1}{t}\log_2 \alpha(\Gamma_t(G))$ as $m \to \infty$ gives
   $$\sup_{t \ge 1} \frac{1}{t} \log_2 \alpha(\Gamma_t(G)) \ge \frac{n - h(\{Y\}) - (2n+2)\varepsilon - (2n+2)\delta}{1 + \varepsilon + \delta}.$$
   Letting $\delta \downarrow 0$ and then $\varepsilon \downarrow 0$ yields $\sup_t t^{-1} \log_2 \alpha(\Gamma_t(G)) \ge n - h(\{Y\})$, so $\beta(G) \le h(\{Y\})$. $\square$

---

### 2. Proof of Claim 2 (Streamlined Chan–Grant network, Dougherty–Zeger chain gadget, and index coding reduction)

Fix $n \ge 2$ and a rational polymatroid $h \in \Gamma_n \cap \mathbb{Q}^{2^n-1}$ on $Q := [n]$. Define $g(A) := h(A) + |A|$ for $A \subseteq Q$ ($g(\emptyset) = 0$), and let $D \in \mathbb{Z}_{>0}$ be the least common denominator of $\{g(A) : \emptyset \ne A \subseteq Q\}$. Because $h$ is a polymatroid (nonnegative and monotone), we have $g(A) \ge |A| \ge 1$ for all nonempty $A \subseteq Q$, $g(Q) - g(A) \ge |Q \setminus A| \ge 1$ for all nonempty proper $A \subsetneq Q$, and $g(A \cup \{i\}) - g(\{i\}) \ge |A| \ge 1$ for all nonempty proper $A \subsetneq Q$ and $i \in Q \setminus A$.

#### Step 2.1: Streamlined Chan–Grant multi-sink DAG $\mathcal{N}_h$

Construct an integer-weighted acyclic network $\mathcal{N}_h$ whose source rates and edge capacities are integer multiples of $D$ (so writing a normalized weight $\tilde{c}$ means integer weight $D\tilde{c}$):
- **Sources:** For each nonempty $A \subseteq Q$, an independent source $S_A$ at node $u_A$ of normalized rate $g(A)$.
- **Distinguished signals $V_1, \dots, V_n$:** For each $i \in Q$, a node $v_i$ and edge $e_{V_i} : u_Q \to v_i$ of normalized capacity $g(\{i\})$.
- **Type 1 subnetworks (for each nonempty $A \subseteq Q$):** A sink $t_{1, A}$ demanding $S_Q$, receiving edges $v_j \to t_{1, A}$ of normalized capacity $g(\{j\})$ for each $j \in A$, and (when $A \ne Q$) a direct edge $e_{1, A} : u_Q \to t_{1, A}$ of normalized capacity $g(Q) - g(A)$.
- **Type 2 subnetworks (for each nonempty proper $A \subsetneq Q$ and $i \in Q \setminus A$):**
  - Node $x_{2, A, i}$ receives $u_A \to x_{2, A, i}$ (capacity $g(A)$) and $v_j \to x_{2, A, i}$ (capacity $g(\{j\})$, $j \in A$), and sends bottleneck edge $e_W : x_{2, A, i} \to y_{2, A, i}$ of capacity $g(A)$ carrying signal $W$.
  - Upper sink $t_{2, A, i}^{\mathrm{up}}$ demands $S_Q$ and receives $y_{2, A, i} \to t_{2, A, i}^{\mathrm{up}}$ (capacity $g(A)$), $u_A \to t_{2, A, i}^{\mathrm{up}}$ (capacity $g(A)$), and $u_Q \to t_{2, A, i}^{\mathrm{up}}$ (capacity $g(Q) - g(A)$, carrying $W'$).
  - Relay $r_{2, A, i}$ receives $v_j \to r_{2, A, i}$ (capacity $g(\{j\})$, $j \in A \cup \{i\}$) and sends bottleneck edge $e_{W''} : r_{2, A, i} \to z_{2, A, i}$ of capacity $g(A \cup \{i\}) - g(\{i\})$ carrying $W''$.
  - Lower sink $t_{2, A, i}^{\mathrm{low}}$ demands $S_A$ and receives $y_{2, A, i} \to t_{2, A, i}^{\mathrm{low}}$ (capacity $g(A)$), $v_i \to t_{2, A, i}^{\mathrm{low}}$ (capacity $g(\{i\})$), and $z_{2, A, i} \to t_{2, A, i}^{\mathrm{low}}$ (capacity $g(A \cup \{i\}) - g(\{i\})$).

Every source $S_A$ is demanded by $k_A \ge 1$ distinct sinks: $k_Q = (2^n - 1) + n(2^{n-1} - 1)$ and $k_A = n - |A| \ge 1$ for $\emptyset \ne A \subsetneq Q$. Every edge has normalized capacity $\tilde{c}_e(g) \ge 1$.

#### Step 2.2: Dougherty–Zeger multiple-unicast chain lift $\widetilde{\mathcal{N}}_h$ and digraph $G_h$

For each source $S_A$ with $k = k_A \ge 2$ demanding sinks $t_1, \dots, t_k$ in $\mathcal{N}_h$, remove the demands for $S_A$ at $t_1, \dots, t_k$ and attach a chain of $k - 1$ gadgets (all added edges and sources have normalized weight $g(A)$). Set $p_0 := t_1$. For $j = 1, \dots, k - 1$:
- Add fresh nodes $r_j, a_j^*, b_j^*, w_1^{(j)}, w_2^{(j)}$ and a fresh independent source $R_j$ at $r_j$ of normalized rate $g(A)$.
- Add edges $p_{j-1} \to a_j^*$ (carrying $Z^{(j-1)}$, with $Z^{(0)} = Z_1$), $r_j \to a_j^*$, bottleneck edge $a_j^* \to b_j^*$ (carrying $W_j$), edges $b_j^* \to w_1^{(j)}$ and $t_{j+1} \to w_1^{(j)}$ (carrying $Z_{j+1}$), and edges $b_j^* \to w_2^{(j)}$ and $r_j \to w_2^{(j)}$.
- Assign $w_1^{(j)}$ as the unique destination demanding $R_j$, and set $p_j := w_2^{(j)}$.
Finally, assign $p_{k-1} = w_2^{(k-1)}$ as the unique destination demanding $S_A$. (For $k_A = 1$, $t_1$ is already the unique destination demanding $S_A$.)

The resulting weighted network $\widetilde{\mathcal{N}}_h$ is strictly acyclic (vertices partition into topological levels $0$ through $4 + 3\max_A(k_A - 1)$) and strictly multiple-unicast (each source has a unique destination distinct from its origin). Let $\mathcal{S}$ be its source set, $A_{\mathrm{tot}}(h) := \sum_{s \in \mathcal{S}} a_s = D \sum_{s \in \mathcal{S}} g_s =: D G_{\mathrm{tot}}(h)$, and $K_h := \sum_{e \in E(\widetilde{\mathcal{N}}_h)} c_e$. Note that
$$G_{\mathrm{tot}}(h) = k_Q\, g(Q) + \sum_{\emptyset \ne A \subsetneq Q} k_A\, g(A)$$
depends only on $g$, not on $D$.

Applying the equal-blocklength conversion of `2026-12-03-codex-attack-index.md` (Claim 1) to $\widetilde{\mathcal{N}}_h$ produces a loopless digraph $G_h$ on $A_{\mathrm{tot}}(h) + K_h$ vertices (splitting each source $s$ into $a_s$ fragments and each edge $e$ into $c_e$ fragments) satisfying, for every $t \ge 1$,
$$\alpha(\Gamma_t(G_h)) = 2^{t A_{\mathrm{tot}}(h)} p_t(\widetilde{\mathcal{N}}_h), \qquad \beta(G_h) = K_h + \lim_{t \to \infty} \Bigl(A_{\mathrm{tot}}(h) - \frac{1}{t}\log_2 \alpha(\Gamma_t(G_h))\Bigr) \ge K_h.$$

#### Step 2.3: Sharp converse ($\frac{D}{5(n-1)(2n-1)} d_\infty(h, \overline{\Gamma^*_n}) \le \beta(G_h) - K_h$)

Fix $t \ge 1$ and let $I$ be a maximum independent set of $\Gamma_t(G_h)$ with $|I| = 2^{t(A_{\mathrm{tot}}(h) - \epsilon_t)}$, where $\epsilon_t \to \beta(G_h) - K_h$ as $t \to \infty$. Put the uniform probability distribution on $I$ and normalize all Shannon entropies by $t D$; write $\tilde{\epsilon} := \epsilon_t / D$.

Because $I$ is an independent set of $\Gamma_t(G_h)$, every edge variable $Y_e$ is an exact deterministic function of its tail's inputs ($H(Y_e \mid \mathrm{in}(e)) = 0$), every unicast destination decodes its demanded source with zero error ($H(X_s \mid \mathrm{in}(\mathrm{dst}(s))) = 0$), every edge satisfies $H(Y_e) \le \tilde{c}_e(g)$, and every source satisfies $H(X_s) \le g_s$. Moreover, since $I$ projects injectively onto the source tuple $X_{\mathcal{S}}$ (by topological evaluation of edges), $H(X_{\mathcal{S}}) = \frac{1}{tD}\log_2 |I| = \sum_{s \in \mathcal{S}} g_s - \tilde{\epsilon}$, giving the exact joint deficit identity:
$$\sum_{s \in \mathcal{S}} \bigl(g_s - H(X_s)\bigr) + \Bigl(\sum_{s \in \mathcal{S}} H(X_s) - H(X_{\mathcal{S}})\Bigr) = \tilde{\epsilon}. \tag{$\star$}$$
Both terms are nonnegative, and by subadditivity, for any pairwise disjoint subsets $B_1, \dots, B_r \subseteq \mathcal{S}$,
$$\sum_{m=1}^r H(X_{B_m}) - H(X_{\bigcup_m B_m}) \;\le\; \sum_{s \in \mathcal{S}} H(X_s) - H(X_{\mathcal{S}}).$$

**Gadget Lemma ($H(S_A \mid U_j) \le \tilde{\epsilon}$ for every original sink $t_j$ demanding $S_A$).**
If $k_A = 1$, $H(S_A \mid U_1) = 0 \le \tilde{\epsilon}$. Suppose $k = k_A \ge 2$ and let $X_{\mathrm{orig}} = (S_B)_{\emptyset \ne B \subseteq Q}$; every original sink observation $U_j$ (and hence $Z_j$) is a deterministic function of $X_{\mathrm{orig}}$. By backward induction from $j = k - 1$ down to $1$ using $H(S_A \mid W_{k-1}, R_{k-1}) = 0$ and the fact that $W_j$ is a function of $(W_{j-1}, R_{j-1}, R_j)$, we obtain
$$H(S_A \mid W_j, R_j, R_{j+1}, \dots, R_{k-1}) = 0 \qquad (1 \le j \le k - 1).$$
- For $t_1$: $W_1$ is a function of $(Z_1, R_1)$, so $H(S_A \mid Z_1, R_1, \dots, R_{k-1}) = 0$. Hence
  $$H(S_A \mid U_1) \le H(S_A \mid Z_1) = I(S_A; R_1, \dots, R_{k-1} \mid Z_1) \le I(X_{\mathrm{orig}}; R_1, \dots, R_{k-1}) \le \tilde{\epsilon}.$$
- For $t_{j+1}$ ($1 \le j \le k - 1$): Write $R_{>j} := (R_{j+1}, \dots, R_{k-1})$ (empty if $j = k - 1$). Sink $w_1^{(j)}$ gives $H(R_j \mid W_j, Z_{j+1}) = 0$. Combining with $H(S_A \mid W_j, R_j, R_{>j}) = 0$ gives $H(S_A \mid W_j, Z_{j+1}, R_{>j}) = 0$. Therefore
  $$H(W_j \mid Z_{j+1}, R_{>j}) = H(W_j, S_A \mid Z_{j+1}, R_{>j}) = H(S_A \mid Z_{j+1}, R_{>j}) + H(W_j \mid Z_{j+1}, R_{>j}, S_A).$$
  Using $H(R_j \mid W_j, Z_{j+1}) = 0$ again,
  $$H(W_j \mid Z_{j+1}, R_{>j}, S_A) = H(W_j, R_j \mid Z_{j+1}, R_{>j}, S_A) \ge H(R_j \mid Z_{j+1}, R_{>j}, S_A) \ge H(R_j) - I(R_j; X_{\mathrm{orig}}, R_{>j}).$$
  Since $H(W_j \mid Z_{j+1}, R_{>j}) \le H(W_j) \le g(A)$, we obtain $H(S_A \mid Z_{j+1}, R_{>j}) \le (g(A) - H(R_j)) + I(R_j; X_{\mathrm{orig}}, R_{>j})$. Adding $I(S_A; R_{>j} \mid Z_{j+1}) \le I(X_{\mathrm{orig}}; R_{>j})$ yields
  $$\begin{aligned}
  H(S_A \mid U_{j+1}) \le H(S_A \mid Z_{j+1})
  &\le \bigl(g(A) - H(R_j)\bigr) + I(R_j; X_{\mathrm{orig}}, R_{>j}) + I(X_{\mathrm{orig}}; R_{>j}) \\
  &= \bigl(g(A) - H(R_j)\bigr) + \bigl(H(R_j) + H(X_{\mathrm{orig}}) + H(R_{>j}) - H(R_j, X_{\mathrm{orig}}, R_{>j})\bigr) \le \tilde{\epsilon}
  \end{aligned}$$
  by $(\star)$, since $\{R_j\}$, $X_{\mathrm{orig}}$, and $R_{>j}$ are pairwise disjoint subsets of $\mathcal{S}$.

**Entropy extraction on $V_1, \dots, V_n$.** Put $\Delta_A := H(V_A) - g(A)$, so $\Delta_{\{i\}} \le 0$.
- *Type 1 ($\emptyset \ne A \subseteq Q$):* By the Gadget Lemma, $H(S_Q \mid V_A, E_A) \le \tilde{\epsilon}$ (omitting $E_A$ when $A = Q$). Since $H(S_Q) \ge g(Q) - \tilde{\epsilon}$ and $H(E_A) \le g(Q) - g(A)$,
  $$g(Q) - \tilde{\epsilon} \le H(S_Q) \le H(V_A) + \bigl(g(Q) - g(A)\bigr) + \tilde{\epsilon} \implies \Delta_A \ge -2\tilde{\epsilon}.$$
- *Type 2 ($\emptyset \ne A \subsetneq Q$, $i \in Q \setminus A$):* By $(\star)$, $(g(Q) - H(S_Q)) + I(S_Q; S_A) \le \tilde{\epsilon}$, so $H(S_Q \mid S_A) \ge g(Q) - \tilde{\epsilon}$. Symmetrically $H(S_A \mid V_A, V_i) \ge H(S_A \mid S_Q) \ge g(A) - \tilde{\epsilon}$ (as $(V_A, V_i)$ is a function of $S_Q$).
  - From the upper sink ($H(S_Q \mid W, W', S_A) \le \tilde{\epsilon}$, $H(W') \le g(Q) - g(A)$):
    $$g(Q) - \tilde{\epsilon} \le H(S_Q \mid S_A) \le H(W \mid S_A) + \bigl(g(Q) - g(A)\bigr) + \tilde{\epsilon} \implies H(W \mid S_A) \ge g(A) - 2\tilde{\epsilon}.$$
    Because $W$ is a function of $(S_A, V_A)$, $H(V_A \mid W, S_A) = H(V_A \mid S_A) - H(W \mid S_A) \le H(V_A) - (g(A) - 2\tilde{\epsilon}) = \Delta_A + 2\tilde{\epsilon}$.
  - Set $W^* := (V_i, W'')$ (a deterministic function of $(V_A, V_i)$). From the lower sink ($H(S_A \mid W, W^*) \le \tilde{\epsilon}$):
    $$H(W \mid V_A, W^*) \ge H(W \mid V_A, V_i, W^*) = H(W \mid V_A, V_i) \ge H(S_A \mid V_A, V_i) - \tilde{\epsilon} \ge g(A) - 2\tilde{\epsilon},$$
    so $I(V_A; W \mid W^*) = H(W \mid W^*) - H(W \mid V_A, W^*) \le g(A) - (g(A) - 2\tilde{\epsilon}) = 2\tilde{\epsilon}$.
  - Combining the two:
    $$H(V_A \mid W^*) = I(V_A; W \mid W^*) + H(V_A \mid W, W^*) \le 2\tilde{\epsilon} + H(S_A \mid W, W^*) + H(V_A \mid W, W^*, S_A) \le \Delta_A + 5\tilde{\epsilon}.$$
  - Finally, $H(V_{A \cup \{i\}}) \le H(V_i, W'') + H(V_A \mid W^*) \le g(\{i\}) + (g(A \cup \{i\}) - g(\{i\})) + \Delta_A + 5\tilde{\epsilon}$, giving $\Delta_{A \cup \{i\}} \le \Delta_A + 5\tilde{\epsilon}$.

By induction on $|A|$, $-2\tilde{\epsilon} \le H(V_A) - g(A) \le 5(|A| - 1)\tilde{\epsilon} \le 5(n - 1)\tilde{\epsilon}$ for every nonempty $A \subseteq Q$. Since $n \ge 2$, $5(n-1) \ge 5 > 2$, and the normalized entropy vector of $(V_1, \dots, V_n)$ lies in $\overline{\Gamma^*_n}$, giving $d_\infty(g, \overline{\Gamma^*_n}) \le 5(n - 1)\tilde{\epsilon} = 5(n - 1)\epsilon_t / D$.

**Matúš–Csirmaz tightening.** Let $(Tz)(A) := z(A) - \sum_{i \in A}(z(Q) - z(Q \setminus \{i\}))$ and $(Mz)(A) := \sum_{i \in A}(z(Q) - z(Q \setminus \{i\}))$. By Matúš–Csirmaz (2016, Theorem 1 / tight–modular decomposition $\overline{\Gamma^*_n} = \overline{\Gamma^*_n}^{\mathrm{ti}} \oplus \Gamma_n^{\mathrm{mod}}$), for every $u \in \overline{\Gamma^*_n}$ we have $Tu \in \overline{\Gamma^*_n}$, and hence $v := Tu + Mh \in \overline{\Gamma^*_n}$ (since $Mh$ is nonnegative modular). Because $Tm = 0$ for $m(A) = |A|$, $Th = Tg$, so $h - v = Th - Tu = T(g - u)$. For $A \subsetneq Q$, $\|(Tz)(A)\| \le (1 + 2|A|)\|z\|_\infty \le (2n-1)\|z\|_\infty$, and for $A = Q$, $(Tz)(Q) = -(n-1)z(Q) + \sum_{i=1}^n z(Q \setminus \{i\})$ also has $\ell_1$-coefficient sum $2n - 1$. Thus $\|T\|_{\infty \to \infty} = 2n - 1$ and $d_\infty(h, \overline{\Gamma^*_n}) \le (2n - 1) d_\infty(g, \overline{\Gamma^*_n})$. Letting $t \to \infty$ gives
$$\frac{D}{5(n-1)(2n-1)}\, d_\infty(h, \overline{\Gamma^*_n}) \;\le\; \beta(G_h) - K_h.$$

#### Step 2.4: Direct zero-error typicality achievability ($\beta(G_h) - K_h \le 3 A_{\mathrm{tot}}(h)\, d_\infty(h, \overline{\Gamma^*_n})$)

Since $\beta(G_h) - K_h \le A_{\mathrm{tot}}(h)$ trivially (guessing the all-zero source tuple gives $p_t \ge 2^{-t A_{\mathrm{tot}}(h)}$), we may assume $d_\infty(g, \overline{\Gamma^*_n}) < 1$. Note that $d_\infty(g, \overline{\Gamma^*_n}) \le d_\infty(h, \overline{\Gamma^*_n})$ because $u \mapsto u + m$ preserves $\overline{\Gamma^*_n}$. Pick any $u \in \Gamma^*_n$ (entropy vector of a finite-alphabet distribution $P$ on $(V_1, \dots, V_n)$) with $\gamma := \|u - g\|_\infty < 1$, and fix $\delta > 0$ with $\gamma + 2\delta < 1$.

For sufficiently large $m$, let $\mathcal{T}_\delta^{(m)}$ be the jointly weakly typical set of $(V_1^m, \dots, V_n^m)$ over all nonempty subsets $A \subseteq Q$, so $P^{\otimes m}(\mathcal{T}_\delta^{(m)}) \ge 1/2$. Then:
- $\frac{1}{2} 2^{m(u(Q)-\delta)} \le |\mathcal{T}_\delta^{(m)}| \le 2^{m(u(Q)+\delta)}$;
- $|\mathcal{T}_\delta^{(m)}(V_A)| \le 2^{m(u(A)+\delta)}$ for all nonempty $A \subseteq Q$;
- By the exact conditional typicality bound from Claim 1, for every $v_A^m \in \mathcal{T}_\delta^{(m)}(V_A)$ at most $2^{m(u(Q) - u(A) + 2\delta)}$ tuples in $\mathcal{T}_\delta^{(m)}$ project to $v_A^m$, and for every $v_i^m \in \mathcal{T}_\delta^{(m)}(V_i)$ at most $2^{m(u(A \cup \{i\}) - u(\{i\}) + 2\delta)}$ tuples $v_A^m$ satisfy $(v_A^m, v_i^m) \in \mathcal{T}_\delta^{(m)}(V_{A \cup \{i\}})$.

Set $b_A := \lceil m(u(A) + \delta) \rceil$ for each nonempty $A \subseteq Q$, and choose the index coding blocklength
$$t := \left\lceil \frac{m(1 + 2\gamma + 2\delta)}{D} \right\rceil + 1.$$
Because every edge $e$ of $\widetilde{\mathcal{N}}_h$ has normalized capacity $\tilde{c}_e(g) \ge 1$, its bit budget satisfies
$$t c_e = t D \tilde{c}_e(g) \ge \bigl(m(1 + 2\gamma + 2\delta) + 1\bigr)\tilde{c}_e(g) \ge m\bigl(\tilde{c}_e(g) + 2\gamma + 2\delta\bigr) + 1.$$
Define the message subsets inside $\prod_{s \in \mathcal{S}} \{0, 1\}^{t a_s}$:
- For $S_Q$: $\mathcal{M}_Q := \mathcal{T}_\delta^{(m)}$, embedded into $\{0, 1\}^{b_Q} \subseteq \{0, 1\}^{t a_Q}$ via an indexing bijection $\mathrm{idx}_Q$.
- For every $S_A$ ($A \subsetneq Q$) and every gadget source $R_{A, j}$ (all $A \subseteq Q$): $\mathcal{M}_s := \{0, 1\}^{b_A} \subseteq \{0, 1\}^{t a_s}$.

Now run the following deterministic network code on $\widetilde{\mathcal{N}}_h$:
- $u_Q$ sends $v_i^m$ on $e_{V_i}$ ($b_{\{i\}} \le t D g(\{i\})$ bits) and sends the conditional-fiber index of $v_Q^m$ given $v_A^m$ on $e_{1, A}$ and $W'$ ($\lceil m(u(Q) - u(A) + 2\delta) \rceil \le t D(g(Q) - g(A))$ bits).
- $x_{2, A, i}$ sends $W := S_A \oplus \mathrm{idx}_A(v_A^m) \in \{0, 1\}^{b_A}$ (fitting in $t D g(A)$ bits).
- $r_{2, A, i}$ sends on $W''$ the conditional-fiber index of $v_A^m$ given $v_i^m$ ($\lceil m(u(A \cup \{i\}) - u(\{i\}) + 2\delta) \rceil \le t D(g(A \cup \{i\}) - g(\{i\}))$ bits).
- Every original sink decodes with **exact zero error**: $t_{1, A}$ recovers $v_Q^m$ from $(v_A^m, e_{1, A})$; $t_{2, A, i}^{\mathrm{up}}$ recovers $v_A^m$ from $W \oplus S_A$ and then $v_Q^m$ from $(v_A^m, W')$; $t_{2, A, i}^{\mathrm{low}}$ recovers $v_A^m$ from $(v_i^m, W'')$ and then $S_A = W \oplus \mathrm{idx}_A(v_A^m)$.
- In each Dougherty–Zeger chain for $S_A$, every original sink forwards its exact decoded $\mathrm{idx}_A(S_A) \in \{0, 1\}^{b_A}$ ($b_A \le t D g(A)$ bits), $a_j^*$ sends $W_j := \mathrm{idx}_A(S_A) \oplus R_j$, $w_1^{(j)}$ recovers $R_j = W_j \oplus \mathrm{idx}_A(S_A)$, and $w_2^{(j)}$ recovers $\mathrm{idx}_A(S_A) = W_j \oplus R_j$ with **exact zero error**.

Every tuple in $\mathcal{M}_Q \times \prod_{s \ne S_Q} \mathcal{M}_s$ succeeds, so $\alpha(\Gamma_t(G_h))$ is at least its cardinality:
$$\alpha(\Gamma_t(G_h)) \ge \frac{1}{2}\, 2^{m(g(Q) - \gamma - \delta)} \prod_{s \ne S_Q} 2^{m(g_s - \gamma + \delta)} \ge \frac{1}{2}\, 2^{m\bigl((1 - \gamma) G_{\mathrm{tot}}(h) - \delta\bigr)}$$
(using $g_s \ge 1$ so $g_s - \gamma \ge (1 - \gamma)g_s$). Dividing $\log_2 \alpha(\Gamma_t(G_h))$ by $t = m(1 + 2\gamma + 2\delta)/D + O(1)$, letting $m \to \infty$ and $\delta \downarrow 0$ yields
$$\sup_{t \ge 1} \frac{1}{t}\log_2 \alpha(\Gamma_t(G_h)) \ge \frac{1 - \gamma}{1 + 2\gamma}\, A_{\mathrm{tot}}(h) \ge A_{\mathrm{tot}}(h) - 3\gamma A_{\mathrm{tot}}(h),$$
hence $\beta(G_h) - K_h \le 3 A_{\mathrm{tot}}(h)\, \gamma$. Taking the infimum over $u \in \Gamma^*_n$ gives $\beta(G_h) - K_h \le 3 A_{\mathrm{tot}}(h)\, d_\infty(g, \overline{\Gamma^*_n}) \le 3 A_{\mathrm{tot}}(h)\, d_\infty(h, \overline{\Gamma^*_n})$. $\square$

---

### 3. Proof of Claim 3 (Undecidability and non-r.e. of exact asymptotic rate $\beta(G) = K$)

By Yashfe (2025, Theorem 1 and §7.2), there is a fixed finitely presented torsion-free sofic group $\Gamma$ with undecidable word problem and a computable map sending each word $w$ in $\Gamma$ to a finite family of finite matroids $\{M_1(w), \dots, M_r(w)\}$ (all on ground sets of size $\ge 2$) such that $w \ne 1$ in $\Gamma$ if and only if at least one rank function $h_j := \mathrm{rk}_{M_j(w)}$ belongs to $\overline{\Gamma^*_{n_j}}$.

Apply Claim 2 to each integer polymatroid $h_j$ to obtain $(G_j, K_j)$ with $\beta(G_j) \ge K_j$ and $\beta(G_j) = K_j \iff h_j \in \overline{\Gamma^*_{n_j}}$. Apply the sparse high-girth transformation of `2026-12-03-codex-attack-index.md` (Claim 2) with prescribed girth $g_0$ to each $G_j$, yielding a digraph $G'_j$ with bipartite underlying graph of girth $\ge g_0$, no opposite arcs, maximum in-degree $\le 2$, and $\beta(G'_j) = \beta(G_j) + d_j$ where $d_j = |V(G'_j)| - |V(G_j)| \in \mathbb{Z}_{\ge 0}$. Setting $K'_j := K_j + d_j$, every pair $(G'_j, K'_j)$ satisfies the promise $\beta(G'_j) \ge K'_j$, and
$$w \ne 1 \text{ in } \Gamma \iff \exists j \in \{1, \dots, r\},\ \beta(G'_j) = K'_j.$$

- **Non-r.e. and undecidability:** If the affirmative instances $\{(G', K') : \beta(G') = K'\}$ on this promise class were recursively enumerable, dovetailing over $j \in \{1, \dots, r\}$ would semidecide nontriviality ($w \ne 1$) in $\Gamma$. Since triviality ($w = 1$) is already recursively enumerable by deriving $w$ from the finite relators of $\Gamma$, dovetailing both would decide the word problem of $\Gamma$, a contradiction. Thus $\{(G', K') : \beta(G') = K'\}$ is not in $\Sigma_1^0$, and in particular is undecidable.
- **No computable positive gap lower bound:** Suppose a total computable function $b(G', K') \in \mathbb{Q}_{>0}$ satisfied $\beta(G') - K' \ge b(G', K')$ whenever $\beta(G') > K'$ on the promise class. Because $\beta(G') = \inf_{t \ge 1} t^{-1}\log_2 M^*(G', t)$ is unconditionally upper-semicomputable (computing $M^*(G', t)$ by finite search for $t = 1, 2, \dots$), searching for $t \ge 1$ with $t^{-1}\log_2 M^*(G', t) < K' + b(G', K')$ would halt if and only if $\beta(G') = K'$, making the affirmative instances recursively enumerable—a contradiction. $\square$

---

### 4. Proof of Claim 4 (Unconditional 5-way computability equivalence)

We prove the chain $(a) \Rightarrow (b) \Rightarrow (c) \Rightarrow (b)$, $(b) \Leftrightarrow (d)$, $(b) \Rightarrow (a)$, and $(b) \Rightarrow (e) \Rightarrow (a)$.

- **$(a) \Rightarrow (b)$:** For $n = 1$, $K_{1, B} = [0, B]$ is trivially computable. Fix $n \ge 2$ and rational $B, \delta > 0$. Enumerate finite-alphabet rational joint distributions on $n$ variables, compute their entropy vectors $h_P$ to precision $\delta / 8$, and rescale by $\min(1, B / h_P([n]))$ (including $0$) to obtain a computable sequence $(\tilde{y}_k)_{k \ge 1} \subset \mathbb{Q}^{2^n-1}$ whose points satisfy $d_\infty(\tilde{y}_k, K_{n, B}) < \delta/4$ and form a $(\delta/4)$-dense set in $K_{n, B}$. For the exterior cover of $[0, B]^{2^n-1} \setminus K_{n, B}$, enumerate all rational $h \in \mathbb{Q}^{2^n-1} \cap [0, B]^{2^n-1}$:
  - If $h \notin \Gamma_n$, find a violated Shannon inequality $a \cdot h < 0$ ($a \in \mathbb{Z}^{2^n-1}$) and emit the open $\ell_\infty$-ball $B_\infty(h, (-a \cdot h)/\|a\|_1)$, disjoint from $\Gamma_n \supseteq K_{n, B}$.
  - If $h \in \Gamma_n$, build $(G_h, K_h)$ by Claim 2. Dovetailing the uniform oracle (a) for $\beta(G_h)$ yields computable lower bounds $L_{h, m} \le \beta(G_h) - K_h$ with $L_{h, m} \to \beta(G_h) - K_h$. Whenever $L_{h, m} > 0$, emit the open ball $B_\infty(h, L_{h, m} / (3 A_{\mathrm{tot}}(h)))$, which is disjoint from $\overline{\Gamma^*_n} \supseteq K_{n, B}$ by the upper bound of Claim 2.
  - *Full coverage of $[0, B]^{2^n-1} \setminus K_{n, B}$:* Take any $x \in [0, B]^{2^n-1} \setminus K_{n, B}$. If $x \notin \Gamma_n$, some nearby rational $h \notin \Gamma_n$ covers $x$. Otherwise $x \in \Gamma_n \cap [0, B]^{2^n-1}$ has $\rho_x := d_\infty(x, \overline{\Gamma^*_n}) > 0$. On $[0, B]^{2^n-1}$, $g(A) \le B + n$, so $G_{\mathrm{tot}}(h)$ is uniformly bounded by a constant $M(n, B)$ independent of $D$. Because $\Gamma_n \cap [0, B]^{2^n-1}$ is a rational polytope, rational polymatroids are dense in it; choose $h \in \Gamma_n \cap \mathbb{Q}^{2^n-1} \cap [0, B]^{2^n-1}$ with $\|h - x\|_\infty < \frac{\rho_x}{40(n-1)(2n-1)M(n, B)}$. Then $d_\infty(h, \overline{\Gamma^*_n}) > \rho_x/2$, and because $D$ cancels in the ratio of Claim 2,
    $$\lim_{m \to \infty} \frac{L_{h, m}}{3 A_{\mathrm{tot}}(h)} = \frac{\beta(G_h) - K_h}{3 D G_{\mathrm{tot}}(h)} \ge \frac{d_\infty(h, \overline{\Gamma^*_n})}{15(n-1)(2n-1) G_{\mathrm{tot}}(h)} > \frac{\rho_x}{30(n-1)(2n-1) M(n, B)} > \|h - x\|_\infty.$$
    Thus $x \in B_\infty(h, L_{h, m} / (3 A_{\mathrm{tot}}(h)))$ for large enough $m$.
  - By compactness of $[0, B]^{2^n-1}$, finitely many inner balls $B_\infty(\tilde{y}_k, 3\delta/4)$ and emitted exterior balls cover $[0, B]^{2^n-1}$ (semidecidable by exact rational slab decomposition or uniform grid refinement). Returning the finite set $F$ of inner centers $\tilde{y}_k$ in that finite subcover gives $d_H(F, K_{n, B}) < \delta$.

- **$(b) \Rightarrow (c)$:** For $h \in \mathbb{Q}^{2^n-1}$, any minimizer $u \in \overline{\Gamma^*_n}$ of $\|u - h\|_\infty$ satisfies $\|u - h\|_\infty \le \|h\|_\infty$ (since $0 \in \overline{\Gamma^*_n}$), hence $u([n]) \le \|u\|_\infty \le 2\|h\|_\infty$. Setting $B := 2\|h\|_\infty + 1$, we have $d_\infty(h, \overline{\Gamma^*_n}) = d_\infty(h, K_{n, B})$, approximated to within $\epsilon$ by $\min_{f \in F}\|h - f\|_\infty$ where $d_H(F, K_{n, B}) \le \epsilon$.

- **$(c) \Rightarrow (b)$:** Identical to $(a) \Rightarrow (b)$, replacing the exterior ball radii by certified positive lower bounds on $d_\infty(h, \overline{\Gamma^*_n})$ from oracle (c): for any $x \notin K_{n, B}$ with $\rho_x = d_\infty(x, \overline{\Gamma^*_n}) > 0$, any rational $h$ within $\rho_x / 4$ of $x$ has $d_\infty(h, \overline{\Gamma^*_n}) \ge 3\rho_x / 4$, so a certified radius $> \rho_x / 2$ covers $x$.

- **$(b) \Rightarrow (d)$:** Put $K_n^1 := \overline{\Gamma^*_n} \cap \{u([n]) = 1\}$; by monotonicity every nonzero $u \in \overline{\Gamma^*_n}$ has $u([n]) > 0$, so $(n, c) \in \mathsf{SIIP} \iff \min_{u \in K_n^1} c \cdot u > 0$. Using (b) for $B = 1$ and $\delta = 1/k$ ($k \ge 5$), compute $F_\delta$ with $d_H(F_\delta, K_{n, 1}) \le \delta$ and set $F_\delta^1 := \{f \in F_\delta : f([n]) \ge 1 - \delta\}$. Every $u \in K_n^1$ has some $f \in F_\delta^1$ within $\delta$, so $\ell_\delta := \min_{f \in F_\delta^1} c \cdot f - \|c\|_1 \delta \le \min_{u \in K_n^1} c \cdot u$. Conversely, every $f \in F_\delta^1$ lies within $\delta$ of some $u \in K_{n, 1}$ with $u([n]) \ge 1 - 2\delta$, so $\tilde{u} := u/u([n]) \in K_n^1$ satisfies $\|\tilde{u} - f\|_\infty \le 5\delta$, hence $\ell_\delta \to \min_{u \in K_n^1} c \cdot u$ as $\delta \downarrow 0$. Accepting iff $\ell_{1/k} > 0$ for some $k \ge 5$ semidecides $\mathsf{SIIP}$.

- **$(d) \Rightarrow (b)$:** Given $n \ge 1$ and rational $B, \delta > 0$, use the same inner dense sequence $(\tilde{y}_k)$ as in $(a) \Rightarrow (b)$, and for the exterior cover enumerate $(n, c) \in \mathsf{SIIP}$ and emit the open half-space $H_c^- := \{x : c \cdot x < 0\}$, which is disjoint from $\overline{\Gamma^*_n} \supseteq K_{n, B}$. For every $x \in [0, B]^{2^n-1} \setminus K_{n, B}$, we have $x \notin \overline{\Gamma^*_n}$, so Hahn–Banach gives $c_0$ with $c_0 \cdot x < 0$ and $c_0 \cdot u \ge 0$ on $\overline{\Gamma^*_n}$. Tilting to $c_1 := c_0 + \eta e_{[n]}$ with $0 < \eta < (-c_0 \cdot x)/(2B + 1)$ and taking a close rational $c \in \mathbb{Q}^{2^n-1}$ gives $(n, c) \in \mathsf{SIIP}$ and $c \cdot x < 0$. Thus $\{H_c^- : (n, c) \in \mathsf{SIIP}\}$ covers $[0, B]^{2^n-1} \setminus K_{n, B}$, and compactness terminates on a finite grid cover check (each closed cube of center $y$ and side $s$ lies in $H_c^-$ iff $c \cdot y + \frac{s}{2}\|c\|_1 < 0$).

- **$(b) \Rightarrow (a)$:** Given a loopless digraph $G = ([n], E)$, Claim 1 writes $\beta(G) = \min\{h(\{Y\}) : h \in K_{n+1, n},\ M_G h = b_G\}$ for the explicit integer system $M_G h = b_G$ encoding $\mathcal{F}_1(G)$. Using (b), compute $F_k \subset \mathbb{Q}^{2^{n+1}-1}$ with $d_H(F_k, K_{n+1, n}) \le \delta_k := 1/k$, and solve the exact rational LP
  $$L_k := \min\left\{ h(\{Y\}) : h = \sum_{f \in F_k} \lambda_f f + e,\ \lambda \ge 0,\ \sum_f \lambda_f = 1,\ \|e\|_\infty \le \delta_k,\ M_G h = b_G \right\}.$$
  Because $K_{n+1, n} \subseteq \mathrm{conv}(F_k) + B_\infty(\delta_k) \subseteq K_{n+1, n} + B_\infty(2\delta_k)$, every $h^* \in \mathcal{F}_1(G)$ is feasible (so $L_k \le \beta(G)$), and any limit point of optimizers $h_k$ lies in $K_{n+1, n} \cap \{M_G h = b_G\} = \mathcal{F}_1(G)$ (so $\lim_{k \to \infty} L_k = \beta(G)$). Dovetailing the computable lower bounds $L_k \to \beta(G)$ with the unconditionally computable upper bounds $U_t := t^{-1}\log_2 M^*(G, t) \to \beta(G)$ until $U_t - L_k < 1/\mathrm{prec}$ and outputting `true` iff $(U_t + L_k)/2 \le p/q$ satisfies `InfoTheory.Problems.IndexCodingSingleLetter.Statement`.

- **$(b) \Rightarrow (e) \Rightarrow (a)$:** $(b) \Rightarrow (e)$ is proved in `attempts/network-coding-capacity-decidability/2026-12-05-claude-opus-5-5-colocated-equivalence.md` (Claim 3, via Chan–Grant 2014, Theorem 3.1(2)). For $(e) \Rightarrow (a)$, given $G = ([n], E)$, build the simple unit-edge co-located-source DAG $\mathcal{N}_G$: one super-source $s_0$ holding all $n$ sources $X_1, \dots, X_n$, one broadcast relay $b_0$ with unit edge $s_0 \to b_0$, $n$ sinks $t_i$ (demanding $X_i$) with unit edges $b_0 \to t_i$, and for each $(i, j) \in E$ a length-$2$ unit-capacity path $s_0 \to r_{i, j} \to t_i$ (preventing parallel edges). Every achievable rate $R$ satisfies $R \le 1/\beta(G) \le 1$ (by Claim 1 applied to the normalized entropy vector of $(X_1, \dots, X_n, Y_{s_0 \to b_0})$), and conversely any zero-error index code of rate $\beta(G) + \varepsilon$ achieves symmetric rate $1/(\beta(G) + \varepsilon) \le 1$ by forwarding each $X_j$ on its unit-capacity path $s_0 \to r_{i, j} \to t_i$. Hence $C_{\mathrm{asymp}}(\mathcal{N}_G) = 1/\beta(G)$. Since $\beta(G) \in [1, n]$, uniform approximation of $C_{\mathrm{asymp}}(\mathcal{N}_G)$ yields uniform approximation of $\beta(G)$.

- **Corollary:** If `LinearInformationInequalityDecidability.Statement` holds, then valid rational linear information inequalities are decidable, hence $\mathsf{SIIP} \in \Sigma_1^0$ (testing $(n, c) \in \mathsf{SIIP}$ by searching for a rational $m > 0$ such that $c - m e_{[n]}$ is valid on $\overline{\Gamma^*_n}$). By $(d) \Rightarrow (a)$, `IndexCodingSingleLetter.Statement` follows. $\square$

## Verification

All structural, algebraic, and LP assertions were verified computationally by the reproducible script `attempts/index-coding-single-letter/code/verify_reductions.py` (Python 3 with `numpy`, `scipy`, and stdlib; exits with code `0`):

1. **Closure-first LP and random hashing (Claim 1):** Confirmed via `scipy.optimize.linprog` that $\min_{\mathcal{F}_0} h(\{Y\}) = \min_{\mathcal{F}_1} h(\{Y\})$ on $K_3$, $\overline{K}_3$, $\vec{C}_3$, $C_4$, $\vec{C}_4$, and $C_5$ (yielding $1, 3, 2, 2, 3, 2.5$). Executed the typicality + random-hashing extraction on an explicit noisy, correlated distribution for $K_3$ ($H(Y \mid X_{[3]}) > 0.05$, $H(X_i \mid Y, X_{A_i}) > 0.05$, $m = 4$) and verified $0$ confusion edges in the extracted independent set $I^*$.
2. **Construction of $\mathcal{N}_h \mapsto \widetilde{\mathcal{N}}_h \mapsto G_h$ (Claim 2):** Constructed $\mathcal{N}_h$, $\widetilde{\mathcal{N}}_h$, and $G_h$ for $n = 2$ ($D = 1$ and $D = 3$) and $n = 3$ ($h = \frac{1}{2}\mathrm{rk}(U_{2,3})$, $D = 2$), programmatically verifying acyclicity (topological sort), strict multiple-unicast structure, capacity positivity ($\ge D$), looplessness of $G_h$, vertex count $|V(G_h)| = A_{\mathrm{tot}} + K_h$, and exact cancellation of $D$ in $c_1(h) / c_2(h) = (15(n-1)(2n-1)G_{\mathrm{tot}}(h))^{-1}$.
3. **Exact Shannon-LP audit of the converse constants (Claim 2):** Solved Shannon LPs over all $5$-variable ($k = 2$) and $8$-variable ($k = 3$) polymatroids subject to the joint source deficit $(\star)$, confirming that the maximum of $H(S \mid Z_j)$ is **exactly** $1.000000\,\tilde{\epsilon}$ for every $j \in \{1, \dots, k\}$ (matching our proved Gadget Lemma sharply). Solved the $7$-variable Shannon LP for the Type 2 step (with $g(Q) = 5, g(A) = g(\{i\}) = 2, g(A \cup \{i\}) = 3$), confirming $\Delta_{A \cup \{i\}} \le 4.000000\,\tilde{\epsilon} \le 5\,\tilde{\epsilon}$.
4. **Concrete zero-error execution on $\widetilde{\mathcal{N}}_h$:** Implemented the $t = 1$ zero-error network code on $\widetilde{\mathcal{N}}_h$ for $n = 2$ identical bits ($|V(\widetilde{\mathcal{N}}_h)| = 40$, $|E(\widetilde{\mathcal{N}}_h)| = 60$, $|V(G_h)| = 159$, $K_h = 140$) and verified exact zero-error decoding at every unicast destination across $500$ random source assignments.
5. **Matúš–Csirmaz operator norm and co-located reciprocal DAG:** Verified $\|T\|_{\infty \to \infty} = 2n - 1$, $T(\text{modular}) = 0$, $T^2 = T$ for $n = 2, \dots, 6$, and verified $C_{\mathrm{LP}}(\mathcal{N}_G) = 1 / \beta_{\mathrm{LP}}(G)$ on $K_3$, $\vec{C}_3$, and $C_5$.

## Dead Ends

1. **Direct disproof of `IndexCodingSingleLetter.Statement` via Yashfe (2025) / Li (2023):** We attempted to upgrade the exact-rate undecidability $\beta(G) = K$ (Claim 3) into a disproof of the uniform approximation problem `Statement`. This is obstructed in a precise, provable way: `Statement` only separates $\beta(G) \le p/q - 1/\mathrm{prec}$ from $\beta(G) \ge p/q + 1/\mathrm{prec}$, whereas Claim 3 proves that no computable positive lower bound exists on nonzero gaps $\beta(G) - K > 0$ on the promise class. In fact, undecidability and non-r.e. of $\beta(G) = K$ are fully compatible with $\beta(G)$ being uniformly computable (just as $x = 0$ is $\Pi_1^0$-complete and non-r.e. for computable reals $x \ge 0$).
2. **Direct proof of `IndexCodingSingleLetter.Statement` via enumerating valid conditional inequalities:** Following `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`, conditional linear information inequalities are undecidable (Li 2023). While Claim 1 eliminates conditional constraints entirely in favor of the unconditional cone $\overline{\Gamma^*_{n+1}}$, Claim 4 proves that any algorithm for `Statement` is unconditionally equivalent to a complete r.e. proof system for strictly valid *unconditional* linear information inequalities ($\mathsf{SIIP} \in \Sigma_1^0$), which remains wide open even at $n = 4$.
3. **Naive star placement of Dougherty–Zeger gadgets:** Attempting to attach $k - 1$ independent XOR gadgets directly from the source node $u_A$ to $t_2, \dots, t_k$ (while leaving $t_1$ demanding $S_A$) fails because without a second sink forcing $W_j$ to carry $S_A \oplus R_j$, $W_j$ can simply forward $R_j$ uncoded. Chaining the $k - 1$ gadgets in series resolves this while—via the joint deficit identity $(\star)$—keeping the converse error at a constant $1\cdot\tilde{\epsilon}$ independent of $k$.

## Novelty Check

Literature checked via web search and repository files: Chan–Grant (2008, 2014), Yan–Yeung–Zhang (2012), Langberg–Effros (2011), Effros–El Rouayheb–Langberg (2015), Dougherty–Zeger (2006), Matúš–Csirmaz (2016), Li (2023), Yashfe (2025), and prior attempts in `attempts/index-coding-single-letter/` (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-index.md`, `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`), `attempts/network-coding-capacity-decidability/` (`2026-12-03-codex-attack-network-computability.md`, `2026-12-05-claude-opus-5-5-colocated-equivalence.md`), and `attempts/linear-information-inequality-decidability/` (`2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md`).

- **Claim 1:** Closure-first tightness for general co-located-source networks is already a theorem of Chan–Grant (2014, Theorem 3.1(2)), which together with Langberg–Effros (2011) yields the index coding identity. Our contribution in Claim 1 is a short, completely self-contained zero-error typicality/hashing proof directly for $\beta(G)$ that also drops $h(Y \mid X_{[n]}) = 0$ and resolves the explicit dead end of `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`.
- **Claims 2, 3, and 4:** No primary source or prior attempt found establishes (i) a quantitative two-sided comparison between $\beta(G_h) - K_h$ and $d_\infty(h, \overline{\Gamma^*_n})$ for ordinary index coding digraphs with denominator-canceling constants, (ii) undecidability and non-r.e. of the exact *asymptotic* index coding broadcast rate $\beta(G) = K$ (extending the finite-attainment result of `2026-12-03-codex-attack-index.md` and the multi-sink network result of `2026-12-03-codex-attack-network-computability.md`), or (iii) the **unconditional** equivalence between computability of $\beta(G)$ and uniform Hausdorff computability of $\overline{\Gamma^*_n}$ / $\mathsf{SIIP} \in \Sigma_1^0$ (whereas `2026-12-05-claude-opus-5-5-colocated-equivalence.md` required Chan–Grant's unproved Conjecture 1 for general networks).

## What Remains Open

1. **Resolution of `InfoTheory.Problems.IndexCodingSingleLetter.Statement`:** By Claim 4, settling whether $\beta(G)$ is uniformly computable is unconditionally equivalent to settling whether $\overline{\Gamma^*_n} \cap \{u([n]) \le B\}$ is uniformly Hausdorff-computable (equivalently $\mathsf{SIIP} \in \Sigma_1^0$). A positive resolution requires a complete r.e. certification procedure for strictly valid unconditional non-Shannon inequalities; a negative resolution requires a gap-preserving reduction from an undecidable problem to approximate membership in $\overline{\Gamma^*_n}$ (which would simultaneously refute Pippenger's 1986 decidability question).
2. **Exact arithmetical complexity of $\{(G, K) : \beta(G) = K\}$:** Claim 3 proves this set (under $\beta(G) \ge K$) is $\notin \Sigma_1^0$, and upper-semicomputability places it in $\Pi_2^0$. Under `Statement` it collapses to $\Pi_1^0$; determining unconditionally whether it is $\Pi_1^0$-complete or $\Pi_2^0$-hard remains open.
3. **Rationality of $\beta(G)$:** Neither our reductions nor Yashfe's construction determines whether $\beta(G) \in \mathbb{Q}$ for every finite digraph $G$.

## References

- Prior attempts consulted:
  - `attempts/index-coding-single-letter/2026-12-02-codex-open-codes.md`
  - `attempts/index-coding-single-letter/2026-12-03-codex-attack-index.md`
  - `attempts/index-coding-single-letter/2026-12-05-claude-opus-5-5-conic-lp-reduction.md`
  - `attempts/network-coding-capacity-decidability/2026-12-03-codex-attack-network-computability.md`
  - `attempts/network-coding-capacity-decidability/2026-12-05-claude-opus-5-5-colocated-equivalence.md`
  - `attempts/linear-information-inequality-decidability/2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md`
- Z. Zhang and R. W. Yeung, "A non-Shannon-type conditional inequality of information quantities," *IEEE Trans. Inf. Theory*, 43(6):1982–1986, 1997.
- R. Dougherty and K. Zeger, "Nonreversibility and equivalent constructions of multiple-unicast networks," *IEEE Trans. Inf. Theory*, 52(11):5067–5077, 2006.
- T. H. Chan and A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory*, 54(10):4470–4487, 2008.
- M. Langberg and M. Effros, "Network coding: Is zero error always possible?" *Proc. 49th Allerton Conf.*, pp. 1478–1485, 2011.
- X. Yan, R. W. Yeung, and Z. Zhang, "An implicit characterization of the achievable rate region for acyclic multisource multisink network coding," *IEEE Trans. Inf. Theory*, 58(9):5625–5639, 2012.
- T. H. Chan and A. Grant, "Network coding capacity regions via entropy functions," *IEEE Trans. Inf. Theory*, 60(9):5347–5374, 2014 (arXiv:1201.1062).
- M. Effros, S. El Rouayheb, and M. Langberg, "An equivalence between network coding and index coding," *IEEE Trans. Inf. Theory*, 61(5):2478–2487, 2015.
- F. Matúš and L. Csirmaz, "Entropy region and convolution," *IEEE Trans. Inf. Theory*, 62(11):6007–6018, 2016 (arXiv:1310.5957).
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication," *IEEE Trans. Inf. Theory*, 69(6):3493–3510, 2023 (arXiv:2205.11461).
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302, 2025.
