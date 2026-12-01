---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We introduce a **split-noise height-ordered greedy peeling** method for arbitrary fan-out directed acyclic graph (DAG) circuits of $\delta$-noisy Boolean gates. By factoring each gate's $\mathsf{BSC}(\delta)$ noise into $\mathsf{BSC}(d_1) \circ \mathsf{BSC}(d_2)$, tracking a bipartite wire state $(A, B, I)$ of half-noised gates, post-noised gates, and primary inputs, and resolving fan-out at maximum height via an atomic merge-or-fresh dichotomy, we strictly beat Evans and Schulman's (1999) 27-year-old upper bound $\delta^*(K) \le \frac{1}{2} - \frac{1}{2\sqrt{K}}$ across four major arbitrary-fan-out circuit classes:

1. **All general (unlayered, arbitrary fan-out) $2$-input circuits (all $16$ gates):** $\delta^*(2) \le \frac{354581}{2500000} = 0.1418324 < \frac{1}{2} - \frac{1}{2\sqrt{2}} \approx 0.1464466$ (pure closed-form proof; sharp closed-form root $\approx 0.1417949$).
2. **All general (unlayered, arbitrary fan-out) $3$-input circuits over $10$ of the $14$ NPN classes ($112/256$ gates, including all $16$ symmetric $3$-input functions such as $\mathrm{MAJ}_3, \mathrm{AND}_3, \mathrm{NAND}_3, \mathrm{OR}_3, \mathrm{NOR}_3, \mathrm{XOR}_3, \mathrm{XNOR}_3$, and all $0/1/2$-input gates):** $\delta^*_{\mathcal{G}_{112}}(3) \le \frac{521297}{2500000} = 0.2085188 < \frac{1}{2} - \frac{1}{2\sqrt{3}} \approx 0.2113249$ (pure closed-form 3-term identity for $\mathrm{MAJ}_3$ giving $\le 0.2084972$, plus exact rational / 50-digit `mpmath.iv` certificates for the other $9$ NPN classes).
3. **All layered (synchronous, arbitrary fan-out) $3$-input circuits using all $256$ gates:** $\delta^*_{\mathrm{layered}}(3) \le \frac{61}{320} = 0.190625$, closing **$46.35\%$** of the gap between $1/6$ and $\frac{1}{2} - \frac{1}{2\sqrt{3}}$.
4. **All layered (synchronous, arbitrary fan-out) $\mathrm{MAJ}_3$ circuits:** $\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \le \frac{37187}{200000} = 0.185935$, via a 5-line closed-form Cauchy–Schwarz identity $\bigl(\frac{3}{2}\rho(1-\rho^2) + \sqrt{3}\rho^3\bigr)^2 \le 1$, closing **$56.85\%$** of the gap to $1/6$.

We also prove two exact **No-Go Obstruction Propositions** pinpointing why single-gate output-noise-only mutual-information bounds cannot beat Evans–Schulman and why `1-fresh` unlayered peeling is blocked specifically by the asymmetric skip-connection gate $\phi_{28}(x_0, x_1, x_2) = (\neg x_2 \land x_1) \lor (x_2 \land \neg x_1 \land \neg x_0)$ (NPN class `tt=25`).

## Approach

Evans and Schulman (1999) (and its Bayesian-network site-percolation formulation in Polyanskiy–Wu 2017, 2024 Ch. 33) peel a general DAG circuit one gate at a time in reverse topological order: at gate $v$, applying the strong data processing inequality (SDPI) for $\mathsf{BSC}(\delta)$ ($\eta = (1-2\delta)^2$) replaces $v$ by all $K$ parents with probability $\eta$, yielding a site-percolation branching factor $K\eta \le 1 \iff \delta \ge \frac{1}{2} - \frac{1}{2\sqrt{K}}$. That argument treats each gate purely through its output noise $\eta_v$, ignoring both (i) the actual Boolean function $\phi_v$ and the input noises on parent wires, and (ii) wire merges created by fan-out $> 1$.

Our key insight is a **merge-or-fresh dichotomy at maximum DAG height** combined with **noise splitting**:

1. **Noise splitting:** Factor each gate's independent $\mathsf{BSC}(\delta)$ noise as $\eta_v = \eta_v^{(1)} \oplus \eta_v^{(2)}$ with $\eta_v^{(1)} \sim \mathrm{Bern}(d_1)$ and $\eta_v^{(2)} \sim \mathrm{Bern}(d_2)$, where $(1-2d_1)(1-2d_2) = 1-2\delta$. Define the half-noised wire $\widehat{W}_v = \phi_v(W_{\mathrm{pa}(v)}) \oplus \eta_v^{(1)}$ and post-noised wire $W_v = \widehat{W}_v \oplus \eta_v^{(2)}$.
2. **Bipartite state $(A, B, I)$ with structural invariant:** Track active wire sets $A$ (half-noised gates), $B$ (post-noised gates), and $I$ (primary inputs), maintaining the invariant that $A \cap B = \emptyset$ and no vertex in $A$ has any proper descendant in $A \cup B$. Weight the state by the potential $\Phi(A, B, I) = |A| + \eta_2 |B| + \eta_2 |I|$, where $\eta_2 = (1-2d_2)^2$.
3. **Height-$H$ greedy peeling:** Let $H = \max_{v \in A \cup B} h(v)$ be the maximum DAG height (longest path length from primary inputs). After moving height-$H$ vertices from $B$ into $A$ (preserving $\mathbb{E}[\Phi]$ exactly), every active vertex $v \in V_H \subseteq A$ has at least one parent $u$ at height $H-1$ (and in a layered circuit, all $K$ parents at height $H-1$). Crucially, a height-$(H-1)$ parent $u$ can have a proper descendant in $(A \cup B) \setminus \{v\}$ **if and only if** $u$ is a direct parent of another vertex $w \in V_H \setminus \{v\}$. Thus, greedy peeling on $V_H$ faces only three mutually exclusive cases:
   - **($E_1$: Direct merge / duplicate input):** Some $v \in V_H$ has duplicate inputs or a parent already in $B \cup I$. Peeling $v$ adds at most $K-1$ new parents, costing $\le (K-1)\eta$.
   - **($E_2$: Fresh parent(s)):** Some $v \in V_H$ has no parent in $B \cup I$ and has a fresh height-$(H-1)$ parent $u$ (or all $K$ parents in a layered circuit) with no other descendants in $A \cup B$. Then $\eta_u^{(2)}$ is completely independent of $(X, Z(A \setminus \{v\}, B, I), U_{\mathrm{pa}(v)})$, so $v$'s effective channel absorbs $\mathsf{BSC}(d_2)$ on the fresh input(s) and can be decomposed into a convex mixture of subset channels $T = \sum_m p_m L_m$ with strictly smaller weighted KL-SDPI cost $\beta < 1$.
   - **($E_3$: Shared height-$(H-1)$ parent — atomic pair step):** Every $v \in V_H$ shares a height-$(H-1)$ parent $u$ with some $w \in V_H \setminus \{v\}$. Peel $v$ (standard $\eta_1$ into $B$); if $v$ closes (prob $1-\eta_1$), we remove $1$ vertex at cost $0$; if $v$ opens (prob $\eta_1$), $u$ enters $B$ and we **immediately** peel $w$ via $E_1$ (cost $\le (K-1)\eta$), removing $2$ vertices at total cost $\le K\eta_2 + (K-1)\eta$. The amortized potential cost per vertex removed from $V_H$ is $\frac{K\eta + (K-1)\eta\eta_1}{1 + \eta_1} < K\eta$.

Thus fan-out either supplies fresh parent noise ($E_2$) or forces an immediate merge discount ($E_1, E_3$).

## Claims

1. **[proved]** **Binary-Output KL-SDPI Formula (Lemma 1).** For any channel $L : \mathcal{X} \to \{0,1\}$ with $a = \min_x L(1|x)$ and $b = \max_x L(1|x)$ ($0 \le a \le b \le 1$), its KL-divergence / mutual-information contraction coefficient satisfies
   $$\eta_{\mathrm{KL}}(L) \;\le\; \eta_{\mathrm{bin}}(a, b) \;:=\; \bigl(\sqrt{b(1-a)} - \sqrt{a(1-b)}\bigr)^2.$$
2. **[proved]** **Master Split-Noise Height-$H$ Greedy Peeling Theorem (Theorem 0).** Let $\mathcal{G}$ be a class of $K$-input Boolean functions ($K \ge 2$), and let $\delta_0 = d_1 + d_2 - 2d_1 d_2 \in (0, 1/2)$ with $d_1, d_2 \in [0, 1/2)$, $\eta_1 = (1-2d_1)^2$, $\eta_2 = (1-2d_2)^2$, $\eta = \eta_1 \eta_2 = (1-2\delta_0)^2$.
   - *(Unlayered DAGs):* If every $\phi \in \mathcal{G}$ and every fresh-coordinate choice $j \in \{0,\dots,K-1\}$ admits a convex mixture decomposition $T_{\phi, d_1, d_2}^{(1\text{-fresh}, j)} = \sum_m p_m L_m$ (with $L_m$ depending on $A_m \subseteq [K]$) satisfying
     $$\sum_m p_m \, \eta_{\mathrm{KL}}(L_m) \bigl(\mathbf{1}_{j \in A_m} + \eta_2 |A_m \setminus \{j\}|\bigr) \;\le\; \gamma$$
     and $\max\bigl((K-1)\eta, \, \frac{K\eta + (K-1)\eta\eta_1}{1+\eta_1}\bigr) \le \gamma$ for some $\gamma \le 1$, then reliable computation by general (unlayered, arbitrary fan-out) circuits over $\mathcal{G}$ is impossible for all $\delta \in [\delta_0, 1/2)$, i.e. $\delta^*_{\mathcal{G}}(K) \le \delta_0$.
   - *(Layered DAGs):* If every $\phi \in \mathcal{G}$ admits a convex mixture decomposition $T_{\phi, d_1, d_2}^{(K\text{-fresh})} = \sum_m p_m L_m$ satisfying $\sum_m p_m \, \eta_{\mathrm{KL}}(L_m) |A_m| \le \gamma$ and $\max\bigl((K-1)\eta, \, \frac{K\eta + (K-1)\eta\eta_1}{1+\eta_1}\bigr) \le \gamma \le 1$, then reliable computation by layered (synchronous, arbitrary fan-out) circuits over $\mathcal{G}$ is impossible for all $\delta \in [\delta_0, 1/2)$, i.e. $\delta^*_{\mathrm{layered}, \mathcal{G}}(K) \le \delta_0$.
3. **[proved]** **Theorem 1 (All General Unlayered $2$-Input Circuits).** For general (unlayered, arbitrary fan-out) circuits of all $16$ Boolean $2$-input gates,
   $$\delta^*(2) \;\le\; \frac{354581}{2500000} \;=\; 0.1418324 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{2}} \;\approx\; 0.1464466.$$
   (The closed-form algebraic root of the same 2-term identity gives $\delta^*(2) \le 0.14179493$.)
4. **[proved]** **Theorem 2 (General Unlayered $3$-Input Circuits over $10$ NPN Classes = $112/256$ Gates, Including All Symmetric Gates).** Let $\mathcal{G}_{112}$ be the union of the $10$ NPN equivalence classes with representatives `0, 1, 3, 6, 15, 22, 23, 24, 60, 105` (which contains all $16$ symmetric $3$-input Boolean functions — including $\mathrm{MAJ}_3, \mathrm{AND}_3, \mathrm{NAND}_3, \mathrm{OR}_3, \mathrm{NOR}_3, \mathrm{XOR}_3, \mathrm{XNOR}_3$ — as well as all $0$-, $1$-, and $2$-input gates). For general (unlayered, arbitrary fan-out) circuits over $\mathcal{G}_{112}$,
   $$\delta^*_{\mathcal{G}_{112}}(3) \;\le\; \frac{521297}{2500000} \;=\; 0.2085188 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.2113249.$$
   For $\{\mathrm{MAJ}_3, \mathrm{NOT}\}$ (and negations), the proof is completely closed-form (zero LP) and optimizes to $\delta^*_{\mathrm{MAJ}_3}(3) \le 0.20849723$.
5. **[proved]** **Theorem 3 (All Layered General $3$-Input Circuits — All $256$ Gates).** For layered (synchronous, arbitrary fan-out) circuits using arbitrary $3$-input Boolean gates (all $256$ functions),
   $$\delta^*_{\mathrm{layered}}(3) \;\le\; \frac{61}{320} \;=\; 0.190625 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.2113249,$$
   closing $46.35\%$ of the gap between $1/6$ and the Evans–Schulman bound.
6. **[proved]** **Theorem 4 (Layered General $\mathrm{MAJ}_3$ Circuits — Closed-Form).** For layered (synchronous, arbitrary fan-out) circuits of $3$-input majority gates (and negations), reliable computation is impossible whenever $\frac{3}{2}\rho(1-\rho^2) + \sqrt{3}\rho^3 \le 1$ ($\rho = 1-2\delta$). In particular,
   $$\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \;\le\; \frac{37187}{200000} \;=\; 0.185935 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.2113249,$$
   closing $56.85\%$ of the gap to $1/6$.
7. **[proved]** **Proposition 5 (Exact No-Go Obstructions for Single-Gate Output-Noise and Unlayered `1-fresh` Peeling).**
   - *(5a)* For any $K$-input Boolean gate $\phi$ depending nontrivially on all $K$ coordinates with output noise $\mathsf{BSC}(\delta)$ only, any universal inequality $I(X; \phi(U) \oplus \eta) \le \sum_{A \subseteq [K]} \alpha_A I(X; U_A)$ forces $\sum_A |A|\alpha_A \ge K(1-2\delta)^2$.
   - *(5b)* For $\phi_{28}(x_0, x_1, x_2) = (\neg x_2 \land x_1) \lor (x_2 \land \neg x_1 \land \neg x_0)$ (truth table `00011100`, NPN class `tt=25`) with fresh $\mathsf{BSC}(d_2)$ only on $x_0$, any universal inequality $I(X; T_{\phi_{28}, d_1, d_2}^{(1\text{-fresh})}(U)) \le \sum_A \alpha_A I(X; U_A)$ forces $\sum_A \alpha_A (\mathbf{1}_{0 \in A} + \eta_2 |A \setminus \{0\}|) \ge 3(1-2\delta)^2$ for every split $(d_1, d_2)$. Moreover, an explicit 2-cycle skip-connection DAG ensures every sink vertex in $S$ has only its weak coordinate $x_0$ fresh.
8. **[heuristic]** **Numerical Lower-Bound Exploration (Observation 6).** Exact $32 \times 32$ transition-matrix spectral computations on width-$5$ general layered DAGs at $\delta = 1/6$ and $\delta = 0.17$ show no mixed-gate or rewired $3$-input layer improves upon majority's decay rate, supporting the conjecture $\delta^*(3) = 1/6$.

### Novelty check

We checked Evans & Schulman (1999, *IEEE TIT* 45(7):2367–2373), Evans & Schulman (2003, *IEEE TIT* 49(11):3094–3098), Evans & Pippenger (1998, *IEEE TIT* 44(3):1299–1305), Unger (2007/2008, *IEEE TIT* 54(8):3693–3698, `arXiv:0711.0351`, and his 2008 PhD thesis), Kempe–Regev–Unger–de Wolf (2008/2010, `arXiv:0802.1464`, quantum circuits), Polyanskiy & Wu (2017, *Strong data-processing inequalities for channels and Bayesian networks*, and *Information Theory: From Coding to Learning*, 2024, Ch. 33), and Makur–Mossel–Polyanskiy (*Broadcasting on Random DAGs* / *Bounded Degree DAGs*). In all of these references:
- Unger (2008) settled $\delta^*_{\mathrm{formula}}(2) = (3-\sqrt{7})/4$ for *formulas* (fan-out $1$) and explicitly left general circuits (arbitrary fan-out) open.
- Makur–Mossel–Polyanskiy analyzed broadcasting on *random* DAGs and 2D grids with edge noise rather than arbitrary worst-case fan-out circuits with gate noise.
- For general (arbitrary fan-out) Boolean circuits of $K=2$ or $K=3$ noisy gates, Evans & Schulman's (1999) bound $\frac{1}{2} - \frac{1}{2\sqrt{K}}$ has remained the best published upper bound. To the best of our knowledge, the split-noise $(A, B, I)$ height-$H$ greedy peeling mechanism and Theorems 1–4 are new.

## Details

### Proof of Claim 1 (Lemma 1: Elementary Binary-Output KL-SDPI)

Let $L : \mathcal{X} \to \{0,1\}$ have $a = \min_x L(1|x)$ and $b = \max_x L(1|x)$. If $a = b$, $L$ is constant and $\eta_{\mathrm{KL}}(L) = 0$. Suppose $0 \le a < b \le 1$. Define the stochastic kernel $M : \mathcal{X} \to \{0,1\}$ by $M(1|x) = \frac{L(1|x) - a}{b - a} \in [0,1]$, and the binary channel $W_{a,b} : \{0,1\} \to \{0,1\}$ by $W_{a,b}(1|0) = a$, $W_{a,b}(1|1) = b$. Then $L = W_{a,b} \circ M$, so by the data processing inequality it suffices to prove that for all $p, q \in [0,1]$,
$$D_{\mathrm{KL}}\bigl(\mathrm{Bern}(W(p)) \,\big\|\, \mathrm{Bern}(W(q))\bigr) \;\le\; \bigl(\sqrt{b(1-a)} - \sqrt{a(1-b)}\bigr)^2 \, D_{\mathrm{KL}}\bigl(\mathrm{Bern}(p) \,\big\|\, \mathrm{Bern}(q)\bigr),$$
where $W(t) := a + (b-a)t$.

For $p, q \in (0,1)$, differentiating $q \mapsto D_{\mathrm{KL}}(\mathrm{Bern}(p) \| \mathrm{Bern}(q))$ gives $\frac{\partial}{\partial q} D_{\mathrm{KL}}(p \| q) = \frac{q - p}{q(1-q)}$, so integrating along $t(s) = q + s(p-q)$ ($s \in [0,1]$) yields the exact integral identity
$$D_{\mathrm{KL}}(p \| q) \;=\; \int_q^p \frac{p - t}{t(1-t)}\,dt \;=\; \int_0^1 \frac{(p-q)^2 (1-s)}{t(s)(1-t(s))}\,ds.$$
Applying the same identity to $W(p), W(q) \in (0,1)$ with $W(p) - W(q) = (b-a)(p-q)$ gives
$$D_{\mathrm{KL}}(W(p) \| W(q)) \;=\; \int_0^1 \frac{(p-q)^2(1-s)}{t(s)(1-t(s))} \cdot \frac{(b-a)^2 t(s)(1-t(s))}{W(t(s))(1-W(t(s)))}\,ds.$$
For every $t \in (0,1)$, expanding $W(t) = a(1-t) + bt$ and $1-W(t) = (1-a)(1-t) + (1-b)t$ and applying AM–GM yields
$$\frac{W(t)(1-W(t))}{t(1-t)} \;=\; a(1-a)\frac{1-t}{t} + b(1-b)\frac{t}{1-t} + a(1-b) + b(1-a)$$
$$\ge\; 2\sqrt{a(1-a)b(1-b)} + a(1-b) + b(1-a) \;=\; \bigl(\sqrt{b(1-a)} + \sqrt{a(1-b)}\bigr)^2.$$
Since $\frac{b-a}{\sqrt{b(1-a)} + \sqrt{a(1-b)}} = \sqrt{b(1-a)} - \sqrt{a(1-b)}$, we have $\frac{(b-a)^2 t(1-t)}{W(t)(1-W(t))} \le (\sqrt{b(1-a)} - \sqrt{a(1-b)})^2$ pointwise for all $t \in (0,1)$. Substituting into the integral proves the inequality for $p, q \in (0,1)$, and continuity extends it to $p, q \in [0,1]$. Finally, for any Markov chain $X \to U \xrightarrow{M} V \xrightarrow{W_{a,b}} Y$, averaging $D_{\mathrm{KL}}(P_{Y|X=x} \| P_Y) \le \eta_{\mathrm{bin}}(a,b) D_{\mathrm{KL}}(P_{V|X=x} \| P_V)$ over $x$ and applying data processing $I(X; V) \le I(X; U)$ gives $I(X; Y) \le \eta_{\mathrm{bin}}(a,b) I(X; U)$. $\square$

---

### Proof of Claim 2 (Theorem 0: Split-Noise Height-$H$ Greedy Peeling)

**Step 1 (Monotonicity from $\delta_0$ to $[\delta_0, 1/2)$).** Fix any $\delta \in [\delta_0, 1/2)$. Keep $d_2$ (and hence $\eta_2 = (1-2d_2)^2$) fixed, and define $d_1(\delta) \in [d_1, 1/2)$ by $(1-2d_1(\delta))(1-2d_2) = 1-2\delta$. Then $\mathsf{BSC}(d_1(\delta)) = \mathsf{BSC}(\delta') \circ \mathsf{BSC}(d_1)$ where $1-2\delta' = \frac{1-2\delta}{1-2\delta_0} \in (0,1]$. Composing any valid convex decomposition $T_{\phi, d_1, d_2} = \sum_m p_m L_m$ on the left with $\mathsf{BSC}(\delta')$ produces a valid convex decomposition $T_{\phi, d_1(\delta), d_2} = \sum_m p_m (\mathsf{BSC}(\delta') \circ L_m)$ with the exact same weights $p_m$ and subsets $A_m$, and by data processing $\eta_{\mathrm{KL}}(\mathsf{BSC}(\delta') \circ L_m) \le (1-2\delta')^2 \eta_{\mathrm{KL}}(L_m) \le \eta_{\mathrm{KL}}(L_m)$. Meanwhile, writing $u = \eta_1(\delta) = (1-2d_1(\delta))^2 \le \eta_1$, the merge expression
$$g(u) \;:=\; \frac{K \eta_2 u + (K-1) \eta_2 u^2}{1 + u} \;=\; \eta_2\!\left((K-1)u + 1 - \frac{1}{1+u}\right)$$
has derivative $g'(u) = \eta_2\bigl(K-1 + \frac{1}{(1+u)^2}\bigr) > 0$, so $g(\eta_1(\delta)) \le g(\eta_1) \le \gamma \le 1$, and $(K-1)\eta(\delta) \le (K-1)\eta \le \gamma \le 1$. Thus it suffices to prove impossibility at any single $\delta \in [\delta_0, 1/2)$ assuming the hypotheses hold at $(d_1, d_2)$ for that $\delta$.

**Step 2 (Noise-splitting coupling and input-flip distributions).** Let $C$ be any $n$-input, $G$-gate fan-in $K$ circuit over $\mathcal{G}$ computing $n$-bit parity $f(x) = x_0 \oplus \dots \oplus x_{n-1}$ with uniform margin $\varepsilon_0 > 0$:
$$\bigl|p_C(\delta, x) - \mathbf{1}_{f(x)=1}\bigr| \;\le\; \frac{1}{2} - \varepsilon_0 \qquad \forall x \in \{0,1\}^n.$$
If $w_{\mathrm{out}} < n$, then $C$ outputs a single input bit and cannot compute $n$-bit parity for $n \ge 2$. Thus assume $w_{\mathrm{out}} \ge n$.

Couple the independent gate noises $\eta_v \sim \mathrm{Bern}(\delta)$ ($v = n, \dots, n+G-1$) by setting $\eta_v = \eta_v^{(1)} \oplus \eta_v^{(2)}$, where $\{\eta_v^{(1)}\}$ are i.i.d. $\mathrm{Bern}(d_1)$ and $\{\eta_v^{(2)}\}$ are i.i.d. $\mathrm{Bern}(d_2)$, all $2G$ bits mutually independent. Since $d_1(1-d_2) + (1-d_1)d_2 = \delta$, the wire distribution is unchanged. Define $\widehat{W}_v := \phi_g(W_{\mathrm{pa}(v)}) \oplus \eta_v^{(1)}$ and $W_v := \widehat{W}_v \oplus \eta_v^{(2)}$ for each gate $v = n+g$.

For each $i \in \{0, \dots, n-1\}$, let $X^{(i)}$ be the random input with $X_i^{(i)} \sim \mathrm{Bern}(1/2)$ and $X_j^{(i)} = 0$ for all $j \ne i$. Because $f(0^n) \ne f(e_i)$, we have $|p_C(\delta, 0^n) - p_C(\delta, e_i)| \ge 2\varepsilon_0$. Writing $P_0, P_1$ for the output laws under $0^n, e_i$ and $\bar{P} = \frac{1}{2}(P_0 + P_1)$, Pinsker's inequality (in nats) yields
$$I\bigl(X_i^{(i)}; W_{\mathrm{out}}\bigr) \;=\; \frac{1}{2} D_{\mathrm{KL}}(P_0 \| \bar{P}) + \frac{1}{2} D_{\mathrm{KL}}(P_1 \| \bar{P}) \;\ge\; \|P_0 - \bar{P}\|_{\mathrm{TV}}^2 + \|P_1 - \bar{P}\|_{\mathrm{TV}}^2 \;=\; \frac{1}{2}\bigl(p_C(\delta, 0^n) - p_C(\delta, e_i)\bigr)^2 \;\ge\; 2\varepsilon_0^2.$$

**Step 3 (Height, states, invariant, and potential).** Define the DAG height $h(w)$ inductively by $h(i) = 0$ for primary inputs $i < n$ and $h(v) = 1 + \max_{u \in \mathrm{pa}(v)} h(u)$ for gates $v \ge n$. (In a layered circuit, every edge $u \to v$ satisfies $h(u) = h(v) - 1$.)

A *state* is a triple $\sigma = (A, B, I)$ with $A, B \subseteq \{n, \dots, n+G-1\}$ and $I \subseteq \{0, \dots, n-1\}$ satisfying the **Invariant $\mathcal{I}$**:
1. $A \cap B = \emptyset$.
2. No vertex $a \in A$ has any proper descendant in $A \cup B$.

Set $Z(\sigma) := (\widehat{W}_A, W_B, X_I)$, $M_i(\sigma) := I(X_i^{(i)}; Z(\sigma))$ (in nats), and define the potential
$$\Phi(A, B, I) \;:=\; |A| + \eta_2 |B| + \eta_2 |I|.$$
We construct a finite sequence of random states $\sigma_0, \sigma_1, \dots, \sigma_T$ whose transition probabilities depend **only** on the DAG $C$, the gate functions $\{\phi_g\}$, and $(d_1, d_2)$ — **independent of $i$** — such that $\mathcal{I}(\sigma_t)$ holds almost surely for all $t$, $\mathbb{E}[M_i(\sigma_t)]$ is non-decreasing in $t$ for every $i \in \{0, \dots, n-1\}$, and $\sigma_T = (\emptyset, \emptyset, I_{\mathrm{final}})$.

Start at $\sigma_0 = (\emptyset, \{w_{\mathrm{out}}\}, \emptyset)$: $\mathcal{I}(\sigma_0)$ holds, $M_i(\sigma_0) = I(X_i^{(i)}; W_{\mathrm{out}})$, and $\Phi(\sigma_0) = \eta_2$.

We process heights $H = h(w_{\mathrm{out}}), h(w_{\mathrm{out}}) - 1, \dots, 2$ in strictly decreasing order. Suppose all vertices currently in $A \cup B$ have height $\le H$.

- **Phase 1 (Move height-$H$ vertices from $B$ to $A$).** While there exists $v \in B$ with $h(v) = H$: since $v$ has maximum height in $A \cup B$ and $v \notin A$, the noise bit $\eta_v^{(2)}$ is independent of $(X^{(i)}, Z(A, B \setminus \{v\}, I), \widehat{W}_v)$. Hence $(X^{(i)}, Z(A, B \setminus \{v\}, I)) \to \widehat{W}_v \xrightarrow{\mathsf{BSC}(d_2)} W_v$ is a Markov chain. By the chain rule and Lemma 1 ($\eta_{\mathrm{KL}}(\mathsf{BSC}(d_2)) = \eta_2$):
  $$M_i(A, B, I) \;=\; M_i(A, B \setminus \{v\}, I) + I\bigl(X_i^{(i)}; W_v \mid Z(A, B \setminus \{v\}, I)\bigr)$$
  $$\le\; (1 - \eta_2) M_i(A, B \setminus \{v\}, I) + \eta_2 M_i(A \cup \{v\}, B \setminus \{v\}, I).$$
  Transition from $(A, B, I)$ to $(A, B \setminus \{v\}, I)$ w.p. $1-\eta_2$ and to $(A \cup \{v\}, B \setminus \{v\}, I)$ w.p. $\eta_2$. Both successor states satisfy $\mathcal{I}$ (since $v$ has height $H = \max h(A \cup B)$ and hence no proper descendants in $A \cup B$), and $\mathbb{E}[\Delta \Phi] = (1-\eta_2)(-\eta_2) + \eta_2(1 - \eta_2) = 0$.

- **Phase 2 (Greedy peeling of $V_H := \{v \in A : h(v) = H\}$).** After Phase 1, all height-$H$ vertices in $A \cup B$ belong to $A$. Write $\Phi_{<H} := |A \setminus V_H| + \eta_2 |B| + \eta_2 |I|$ and define the layer-$H$ potential $\Psi_H := \gamma |V_H| + \Phi_{<H}$. While $V_H \ne \emptyset$, apply the first applicable rule:

  - **Rule $E_1$ (Merge or duplicate input):** Some $v \in V_H$ has either fewer than $K$ distinct parent wires or at least one parent wire already in $B \cup I$. Set $A' = A \setminus \{v\}$. Since $v$ has height $H$ and $v \notin B$, $\eta_v^{(1)}$ is independent of $(X^{(i)}, Z(A', B, I), W_{\mathrm{pa}(v)})$, so $(X^{(i)}, Z(A', B, I)) \to W_{\mathrm{pa}(v)} \xrightarrow{\mathsf{BSC}(d_1) \circ \phi_v} \widehat{W}_v$ is a Markov chain. By Lemma 1 ($\eta_{\mathrm{KL}}(\mathsf{BSC}(d_1)) = \eta_1$),
    $$M_i(A, B, I) \;\le\; (1 - \eta_1) M_i(A', B, I) + \eta_1 M_i\bigl(A', \, B \cup (\mathrm{pa}(v) \cap \mathrm{Gates}), \, I \cup (\mathrm{pa}(v) \cap \mathrm{Inputs})\bigr).$$
    *Invariant check:* For every $u \in \mathrm{pa}(v)$, $u \notin A'$ (otherwise $u \in A$ would have proper descendant $v \in A$, violating $\mathcal{I}$), and no $a \in A'$ can have $u$ as a proper descendant (otherwise $a$ would have $v$ as a proper descendant, violating $\mathcal{I}$). Thus $\mathcal{I}$ is preserved.
    *Potential check:* Since at least one parent of $v$ is duplicate or already in $B \cup I$, opening $v$ increases $|B| + |I|$ by at most $K-1$. Hence $\mathbb{E}[\Delta \Psi_H] \le -\gamma + \eta_1 (K-1)\eta_2 = (K-1)\eta - \gamma \le 0$.

  - **Rule $E_2$ (Fresh parent(s)):** Rule $E_1$ does not apply, and there exists $v \in V_H$ with a nonempty subset $F \subseteq \{0,\dots,K-1\}$ of parent indices (specifically $|F| = 1$ with $h(u_j) = H-1$ in the unlayered theorem; $F = \{0,\dots,K-1\}$ with all $h(u_j) = H-1$ in the layered theorem) such that for every $j \in F$, $u_j$ is a gate (automatic since $h(u_j) = H-1 \ge 1$), $u_j \notin A' \cup B$, and $u_j$ has no proper descendants in $A' \cup B$ (where $A' = A \setminus \{v\}$).
    *Independence check:* Let $U_j = \widehat{W}_{u_j}$ for $j \in F$ and $U_j = W_{u_j}$ (or $X_{u_j}$) for $j \notin F$. Since $v$ has all $K$ parents distinct (not $E_1$), and every $u_j$ ($j \in F$) has height $H-1 \ge h(u_{j'})$ for all $j' \ne j$, no $u_j$ ($j \in F$) can be a proper ancestor of any other parent $u_{j'}$ of $v$. Furthermore $u_j \notin B$ and $u_j$ has no proper descendants in $A' \cup B$. Therefore, the noise bits $\{\eta_{u_j}^{(2)} : j \in F\}$ together with $\eta_v^{(1)}$ are mutually independent and jointly independent of $(X^{(i)}, Z(A', B, I), U_0, \dots, U_{K-1})$.
    *Convex-mixture SDPI step:* Consequently, conditioned on $(X^{(i)}, Z(A', B, I), U_0, \dots, U_{K-1})$, $\widehat{W}_v$ follows the channel $T(y \mid u) = T_{\phi_v, d_1, d_2}^{(F)}(y \mid u) = \sum_{m=1}^M p_m L_m(y \mid u_{A_m})$. Introducing an independent selector $J \in \{1,\dots,M\}$ with $\mathbb{P}(J=m) = p_m$ (so $I(X_i^{(i)}; J \mid Z(A',B,I)) = 0$),
    $$I\bigl(X_i^{(i)}; \widehat{W}_v \mid Z(A', B, I)\bigr) \;\le\; I\bigl(X_i^{(i)}; \widehat{W}_v, J \mid Z(A', B, I)\bigr) \;=\; \sum_{m=1}^M p_m \, I\bigl(X_i^{(i)}; \widehat{W}_v \mid Z(A', B, I), J=m\bigr)$$
    $$\le\; \sum_{m=1}^M p_m \eta_m \, I\bigl(X_i^{(i)}; U_{A_m} \mid Z(A', B, I)\bigr),$$
    where $\eta_m = \eta_{\mathrm{KL}}(L_m) \in [0,1]$. Adding $M_i(A', B, I)$ to both sides and noting $\sum_m p_m \eta_m \le 1$, we transition to $(A', B, I)$ with probability $1 - \sum_m p_m \eta_m$, and for each $m$ to $\sigma^{(m)} = \bigl(A' \cup u_{A_m \cap F}, \, B \cup (u_{A_m \setminus F} \cap \mathrm{Gates}), \, I \cup (u_{A_m \setminus F} \cap \mathrm{Inputs})\bigr)$ with probability $p_m \eta_m$.
    *Invariant check:* Every $u_j$ ($j \in A_m \cap F$) added to $A'$ is not in $B_{\mathrm{new}}$ and has no proper descendants in $A' \cup B$ or among $\{u_0,\dots,u_{K-1}\}$ (since $h(u_j) = H-1 \ge h(u_{j'})$). Every $u_j$ ($j \in A_m \setminus F$) added to $B$ is not in $A' \cup u_{A_m \cap F}$ and is not a proper descendant of any vertex in $A' \cup u_{A_m \cap F}$. Hence $\mathcal{I}$ is preserved.
    *Potential check:* $\mathbb{E}[\Delta \Psi_H] \le -\gamma + \sum_m p_m \eta_m \bigl(|A_m \cap F| + \eta_2 |A_m \setminus F|\bigr) \le 0$.

  - **Rule $E_3$ (Shared height-$(H-1)$ parent — atomic pair step):** Neither $E_1$ nor $E_2$ holds. Pick any $v \in V_H$. Since $h(v) = H \ge 2$, $v$ has a parent $u$ with $h(u) = H-1$ (and in the layered case, all $K$ parents have height $H-1$). Because $v \notin E_1$ and by $\mathcal{I}$, $u \notin A \cup B$. Because $v \notin E_2$, $u$ must have a proper descendant $w \in (A \setminus \{v\}) \cup B$. Since $h(u) = H-1$ and every vertex in $A \cup B$ has height $\le H$, we must have $h(w) = H$ (hence $w \in V_H \setminus \{v\}$) and $u \in \mathrm{pa}(w)$.
    First peel $v$ using standard $\mathsf{BSC}(d_1)$ into $B \cup I$ (preserving $\mathcal{I}$ and non-decreasing $\mathbb{E}[M_i]$ as in Rule $E_1$):
    - With probability $1 - \eta_1$, $v$ closes: $|V_H|$ decreases by $1$, $\Phi_{<H}$ changes by $0$.
    - With probability $\eta_1$, $v$ opens: $v$ is removed from $V_H$ and its $\le K$ parents (including $u$) enter $B \cup I$, increasing $\Phi_{<H}$ by at most $K\eta_2$. In this branch, $u$ is now in $B$ and $w \in V_H \setminus \{v\}$ has $u \in \mathrm{pa}(w) \cap B$, so we **immediately** apply Rule $E_1$ to $w$: $w$ is removed from $V_H$ and $\Phi_{<H}$ increases in expectation by at most $(K-1)\eta_1 \eta_2 = (K-1)\eta$.
    Combining the two branches gives
    $$\mathbb{E}[\Delta \Psi_H] \;\le\; (1 - \eta_1)(-\gamma) + \eta_1\bigl(-2\gamma + K\eta_2 + (K-1)\eta\bigr) \;=\; -(1+\eta_1)\gamma + K\eta + (K-1)\eta\eta_1 \;\le\; 0.$$

Because every rule strictly decreases $|V_H|$, Phase 2 terminates with $V_H = \emptyset$. At the start of Phase 2, $\Psi_H^{\mathrm{start}} = \gamma |V_H| + \Phi_{<H} \le |V_H| + \Phi_{<H} = \Phi^{\mathrm{start}}$ (since $\gamma \le 1$), while at termination $\Psi_H^{\mathrm{end}} = \Phi_{<H}^{\mathrm{end}} = \Phi^{\mathrm{end}}$. Therefore $\mathbb{E}[\Phi^{\mathrm{end}}] \le \mathbb{E}[\Phi^{\mathrm{start}}]$ across every height $H \ge 2$.

**Step 4 (Height $H = 1$ termination and contradiction).** After all heights $H \ge 2$ have been peeled, every remaining gate in $A \cup B$ has height $1$ (all its parents are primary inputs), and $\mathbb{E}[|A_1| + \eta_2 |B_1| + \eta_2 |I_1|] \le \Phi(\sigma_0) = \eta_2$. Run Phase 1 at height $1$ to move $B_1$ into $A_1$, giving $\mathbb{E}[|V_1| + \eta_2 |I_1|] \le \eta_2$. Finally, peel every gate $v \in V_1$ using standard $\mathsf{BSC}(d_1)$ into $I$: each $v \in V_1$ adds at most $K$ primary inputs with probability $\eta_1$, yielding $\sigma_T = (\emptyset, \emptyset, I_{\mathrm{final}})$ with
$$\mathbb{E}\bigl[|I_{\mathrm{final}}|\bigr] \;\le\; \mathbb{E}[|I_1|] + K\eta_1 \mathbb{E}[|V_1|] \;=\; \frac{1}{\eta_2}\,\mathbb{E}\bigl[\eta_2 |I_1| + K\eta |V_1|\bigr] \;\le\; \frac{\max(1, K\eta)}{\eta_2} \cdot \eta_2 \;=\; \max(1, K\eta) \;\le\; K.$$
At $\sigma_T = (\emptyset, \emptyset, I_{\mathrm{final}})$, $M_i(\sigma_T) = I(X_i^{(i)}; X_{I_{\mathrm{final}}}^{(i)}) = \mathbf{1}_{i \in I_{\mathrm{final}}} \cdot \ln 2$. Since the law of $I_{\mathrm{final}}$ is independent of $i$, summing over all $i = 0, \dots, n-1$ gives
$$2n\varepsilon_0^2 \;\le\; \sum_{i=0}^{n-1} I\bigl(X_i^{(i)}; W_{\mathrm{out}}\bigr) \;\le\; \sum_{i=0}^{n-1} \mathbb{E}\bigl[M_i(\sigma_T)\bigr] \;=\; (\ln 2)\,\mathbb{E}\bigl[|I_{\mathrm{final}}|\bigr] \;\le\; K \ln 2,$$
a contradiction for any $n > \frac{K \ln 2}{2\varepsilon_0^2}$. Thus reliable computation is impossible at $\delta$. $\square$

---

### Proof of Claim 3 (Theorem 1: All General Unlayered $2$-Input Circuits)

Set $d_1 = \frac{403}{5000} = 0.0806$, $d_2 = \frac{73}{1000} = 0.073$, so $\delta_0 = d_1 + d_2 - 2d_1 d_2 = \frac{354581}{2500000} = 0.1418324$, $\rho_1 = \frac{4194}{5000}$, $\rho_2 = \frac{427}{500}$, $\eta_1 = \rho_1^2 \approx 0.703586$, $\eta_2 = \rho_2^2 = 0.729316$, $\eta = \eta_1 \eta_2 \approx 0.513136$.

Up to input/output negation (which leaves $\eta_{\mathrm{KL}}$ invariant) and fixing $x_0$ as the fresh input (the case where $x_1$ is fresh just swaps inputs), every $2$-input Boolean function falls into one of four classes:
1. **Constant ($2$ functions):** $\beta_1 = 0$.
2. **Unary ($4$ functions):** depends on $x_0$ only ($\beta_1 = \eta \cdot 1 = \eta$) or $x_1$ only ($\beta_1 = \eta_1 \cdot \eta_2 = \eta$).
3. **$\mathrm{XOR}_2 / \mathrm{XNOR}_2$ ($2$ functions):** $T_{\mathrm{XOR}_2, d_1, d_2}^{(1\text{-fresh})} = \mathsf{BSC}(\delta_0) \circ \mathrm{XOR}_2$, giving $\beta_1 = \eta(1 + \eta_2) \approx 0.887374 < 1$.
4. **$\mathrm{AND}_2$-type ($8$ functions, odd popcount $1$ or $3$):** WLOG $\phi(x_0, x_1) = x_0 \land x_1$. Its `1-fresh` channel vector over $(x_0, x_1) \in \{(0,0), (1,0), (0,1), (1,1)\}$ is $(d_1, d_1, \delta_0, 1-\delta_0)$. Let $\Delta := \delta_0 - d_1 = \frac{1}{2}\rho_1(1-\rho_2) = \frac{306162}{5000000} = 0.0612324$, $a := \frac{d_1}{1-\Delta}$, $b := \frac{1-\delta_0-\Delta}{1-\Delta}$. Then for all $(x_0, x_1) \in \{0,1\}^2$, we have the **exact 2-term identity**:
   $$T_{\mathrm{AND}_2, d_1, d_2}^{(1\text{-fresh})}(1 \mid x_0, x_1) \;=\; \Delta \cdot x_1 \;+\; (1 - \Delta) \cdot W_{a,b}\bigl(x_0 \land x_1\bigr).$$
   Verification: at $(0,0)$ and $(1,0)$ it equals $0 + d_1 = d_1$; at $(0,1)$ it equals $\Delta + d_1 = \delta_0$; at $(1,1)$ it equals $\Delta + (1 - \delta_0 - \Delta) = 1 - \delta_0$. By Theorem 0 and Lemma 1,
   $$\beta_1(\mathrm{AND}_2) \;=\; \Delta \eta_2 + (1-\Delta)\,\eta_{\mathrm{bin}}(a, b)\,(1 + \eta_2) \;\le\; 0.99978364 \;<\; 1.$$

Finally, the $E_1$ and $E_3$ bounds satisfy $\eta \le 0.513137 < 1$ and $\frac{2\eta + \eta\eta_1}{1+\eta_1} \le 0.814346 < 1$. Applying Theorem 0 proves $\delta^*(2) \le \frac{354581}{2500000} = 0.1418324$. (Optimizing $\rho_2$ continuously in the exact formula gives the sharp root $0.14179493$.) $\square$

---

### Proof of Claim 4 (Theorem 2: Unlayered $3$-Input Circuits over $\mathcal{G}_{112}$)

Set $d_1 = \frac{727}{5000} = 0.1454$, $d_2 = \frac{89}{1000} = 0.089$, so $\delta_0 = \frac{521297}{2500000} = 0.2085188$, $\rho_1 = \frac{3546}{5000}$, $\rho_2 = \frac{411}{500}$, $\eta_1 = \rho_1^2 \approx 0.502965$, $\eta_2 = \rho_2^2 = 0.675684$, $\eta = \eta_1 \eta_2 \approx 0.339845$.

For **$\mathrm{MAJ}_3$** (NPN class `tt=23`, $\neg\mathrm{MAJ}_3$, symmetric in all $3$ inputs), let $\Delta := \delta_0 - d_1 = \frac{1}{2}\rho_1(1-\rho_2)$ and $\tilde{d} := \frac{d_1}{1-2\Delta}$, so $1 - 2\tilde{d} = \frac{1-2\delta_0}{1-2\Delta} = \frac{\rho}{1-2\Delta}$. We have the **exact 3-term closed-form identity** for all $(x_0, x_1, x_2) \in \{0,1\}^3$:
$$T_{\mathrm{MAJ}_3, d_1, d_2}^{(1\text{-fresh})}(1 \mid x_0, x_1, x_2) \;=\; \Delta \cdot x_1 \;+\; \Delta \cdot x_2 \;+\; (1-2\Delta) \cdot \mathsf{BSC}(\tilde{d})\bigl(\mathrm{MAJ}_3(x_0, x_1, x_2)\bigr).$$
Verification:
- If $x_1 = x_2 = 0$: $0 + 0 + (1-2\Delta)\tilde{d} = d_1$.
- If $x_1 = x_2 = 1$: $2\Delta + (1-2\Delta)(1-\tilde{d}) = 1 - d_1$.
- If $x_1 \ne x_2$: $\Delta + (1-2\Delta)\bigl(\tilde{d} + (1-2\tilde{d})x_0\bigr) = (\Delta + d_1) + (1-2\delta_0)x_0 = \delta_0 + (1-2\delta_0)x_0$.

Hence
$$\beta_1(\mathrm{MAJ}_3) \;=\; 2\Delta \eta_2 + \frac{\eta}{1-2\Delta}(1 + 2\eta_2) \;\le\; 0.99984860 \;<\; 1.$$
(Optimizing $\rho_2$ continuously in this closed form gives $\delta^*_{\mathrm{MAJ}_3}(3) \le 0.20849723$.)

For the remaining $9$ NPN classes in $\mathcal{G}_{112}$ (`0, 1, 3, 6, 15, 22, 24, 60, 105`) and all $3$ fresh-coordinate choices, exact rational decompositions (each with $\le 4$ atoms) are given in `code/certificates.json` and certified in `code/verify_certificates.py`, yielding $\max \beta_1 \le 0.942179$ for all $9$ other NPN classes. Moreover, $E_1$ gives $2\eta \le 0.679691 < 1$ and $E_3$ gives $\frac{3\eta + 2\eta\eta_1}{1+\eta_1} \le 0.905807 < 1$. Exhaustive orbit verification confirms these $10$ NPN classes cover $112/256$ functions, including all $16$ symmetric $3$-input Boolean functions. Theorem 0 concludes the proof. $\square$

---

### Proof of Claim 5 (Theorem 3: All Layered General $3$-Input Circuits — All $256$ Gates)

Set $d_1 = \frac{1}{200} = 0.005$ and $d_2 = \frac{3}{16} = 0.1875$, giving $\delta_0 = \frac{61}{320} = 0.190625$, $\rho_1 = \frac{99}{100}$, $\rho_2 = \frac{5}{8}$, $\eta_1 = \frac{9801}{10000} = 0.9801$, $\eta_2 = \frac{25}{64} = 0.390625$, $\eta = \frac{245025}{640000} \approx 0.382852$.

For each of the $14$ NPN equivalence classes of $3$-input Boolean functions (`0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105`), `code/certificates.json` provides an explicit exact-rational convex decomposition of $T_{\phi, d_1, d_2}^{(3\text{-fresh})}$ with at most $9$ atoms. Because input permutations, input negations, and output negation leave both $T_{\phi, d_1, d_2}^{(3\text{-fresh})}$ (up to corresponding domain/range relabeling) and the uniform subset weights $|A_m|$ invariant, certifying all $14$ representatives certifies all $256$ Boolean functions. Exact rational + 50-digit interval verification in `code/verify_certificates.py` yields:
- $\max_{\phi \in \{0,1\}^{\{0,1\}^3}} \beta_3(\phi) \le 0.99992817 < 1$ (attained at NPN class `tt=7`, $\phi(x_0,x_1,x_2) = \neg x_2 \land \neg(x_0 \land x_1)$, followed by `tt=1` ($\mathrm{AND}_3$) at $0.98847711$ and `tt=23` ($\mathrm{MAJ}_3$) at $0.96867342$);
- $E_1$: $2\eta \le 0.76570313 < 1$;
- $E_3$: $\frac{3\eta + 2\eta\eta_1}{1+\eta_1} \le 0.95905274 < 1$.

Applying the layered case of Theorem 0 proves $\delta^*_{\mathrm{layered}}(3) \le \frac{61}{320} = 0.190625$. $\square$

---

### Proof of Claim 6 (Theorem 4: Layered General $\mathrm{MAJ}_3$ Circuits — Closed-Form)

Take $d_1 = 0$ and $d_2 = \delta$ ($\rho_1 = 1$, $\eta_1 = 1$, $\rho_2 = \rho = 1-2\delta$, $\eta_2 = \eta = \rho^2$). For $\phi = \mathrm{MAJ}_3$, the `3-fresh` channel $T_{\mathrm{MAJ}_3, 0, \delta}^{(3\text{-fresh})}(1 \mid x)$ depends only on Hamming weight $w = x_0 + x_1 + x_2$:
$$q_0 = 3\delta^2 - 2\delta^3, \qquad q_1 = 2\delta - 3\delta^2 + 2\delta^3, \qquad q_2 = 1 - q_1, \qquad q_3 = 1 - q_0.$$
Note that $q_1 - q_0 = 2\delta(1-\delta)(1-2\delta) = \frac{1}{2}\rho(1-\rho^2)$. Set $p := 3(q_1 - q_0) = \frac{3}{2}\rho(1-\rho^2)$, and observe that $(1 - 2q_0) - p = \rho(1 + 2\delta - 2\delta^2) - \rho(6\delta - 6\delta^2) = \rho(1-2\delta)^2 = \rho^3$.

For any $s \in [p, 1-\rho^3]$, define $q := \frac{1 - p/s}{2} \in [0, 1/2]$ and $\tilde{\delta} := \frac{1 - \rho^3/(1-s)}{2} \in [0, 1/2]$. Then for all $(x_0, x_1, x_2) \in \{0,1\}^3$, we have the **exact 4-term symmetric identity**:
$$T_{\mathrm{MAJ}_3, 0, \delta}^{(3\text{-fresh})}(1 \mid x) \;=\; \frac{s}{3}\sum_{j=0}^2 \mathsf{BSC}(q)(x_j) \;+\; (1-s)\,\mathsf{BSC}(\tilde{\delta})\bigl(\mathrm{MAJ}_3(x)\bigr).$$
*Verification:* At weight $0$: $sq + (1-s)\tilde{\delta} = \frac{s - p + (1-s) - \rho^3}{2} = \frac{1 - (p + \rho^3)}{2} = \frac{1 - (1 - 2q_0)}{2} = q_0$. At weight $1$: $\frac{s}{3}(1-q) + \frac{2s}{3}q + (1-s)\tilde{\delta} = q_0 + \frac{s(1-2q)}{3} = q_0 + \frac{p}{3} = q_1$. Weights $2$ and $3$ follow by $x \mapsto 1-x$ symmetry.

By Lemma 1, the weighted KL-SDPI cost is
$$\beta_3(s) \;=\; 3 \cdot \frac{s}{3} (1-2q)^2 \cdot 1 \;+\; (1-s)(1-2\tilde{\delta})^2 \cdot 3 \;=\; \frac{p^2}{s} + \frac{3\rho^6}{1-s}.$$
Setting $s^* = \frac{p}{p + \sqrt{3}\rho^3}$ (which satisfies $s^* \in [p, 1-\rho^3]$ whenever $p + \sqrt{3}\rho^3 \le 1$) achieves the Cauchy–Schwarz minimum
$$\beta_3(s^*) \;=\; \bigl(p + \sqrt{3}\rho^3\bigr)^2 \;=\; \left(\frac{3}{2}\rho(1-\rho^2) + \sqrt{3}\rho^3\right)^2.$$
Meanwhile, $E_1$ gives $2\eta = 2\rho^2$, and $E_3$ (with $\eta_1 = 1$) gives $\frac{3\eta + 2\eta}{2} = \frac{5}{2}\rho^2$. At $\delta_0 = \frac{37187}{200000} = 0.185935$ (and rational $s = \frac{28531}{50000}$), `verify_certificates.py` certifies $\beta_3(s) \le 0.999407 < 1$ and $\frac{5}{2}\rho^2 \le 0.986369 < 1$. Theorem 0 concludes $\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \le 0.185935$. $\square$

---

### Proof of Claim 7 (Proposition 5: No-Go Obstructions)

- **Proof of (5a):** Since $\phi : \{0,1\}^K \to \{0,1\}$ depends on coordinate $j$, there exists $u_{-j}^* \in \{0,1\}^{K-1}$ with $\phi(0, u_{-j}^*) \ne \phi(1, u_{-j}^*)$. Set $U_{-j} = u_{-j}^*$ deterministically and $U_j = X_\epsilon$ (where $X \sim \mathrm{Bern}(1/2)$ and $X_\epsilon = X \oplus \mathrm{Bern}(1/2-\epsilon)$). Then $I(X; U_A) = \mathbf{1}_{j \in A} I(X; X_\epsilon)$ while $I(X; \phi(U) \oplus \eta) = I(X; X_\epsilon \oplus \mathrm{Bern}(\delta))$. Taking $\epsilon \to 0^+$ yields $\frac{I(X; \phi(U) \oplus \eta)}{I(X; X_\epsilon)} \to (1-2\delta)^2$, forcing $\sum_{A \ni j} \alpha_A \ge (1-2\delta)^2$. Summing over $j = 0, \dots, K-1$ yields $\sum_A |A| \alpha_A \ge K(1-2\delta)^2$. $\square$

- **Proof of (5b):** Recall $\phi_{28}(x_0, x_1, x_2) = (\neg x_2 \land x_1) \lor (x_2 \land \neg x_1 \land \neg x_0)$:
  1. Setting $(U_1, U_2) = (0, 1)$ deterministically and $U_0 = X_\epsilon$ yields output $\neg X_\epsilon \oplus \eta_0^{(2)} \oplus \eta_v^{(1)} = \neg X_\epsilon \oplus \mathrm{Bern}(\delta)$, forcing $\sum_{A \ni 0} \alpha_A \ge \eta_1 \eta_2 = \eta$.
  2. Setting $U_2 = 0$ deterministically and $U_1 = X_\epsilon$ yields $\phi_{28}(U_0 \oplus \eta_0^{(2)}, U_1, 0) = U_1$ (independent of $U_0$ and $\eta_0^{(2)}$!), so output is $X_\epsilon \oplus \eta_v^{(1)}$, forcing $\sum_{A \ni 1} \alpha_A \ge \eta_1$.
  3. Setting $U_1 = 1$ deterministically and $U_2 = X_\epsilon$ yields $\phi_{28}(U_0 \oplus \eta_0^{(2)}, 1, U_2) = \neg U_2$ (again independent of $U_0$ and $\eta_0^{(2)}$!), forcing $\sum_{A \ni 2} \alpha_A \ge \eta_1$.
  Multiplying by weights $(1, \eta_2, \eta_2)$ and summing yields $\sum_A \alpha_A (\mathbf{1}_{0 \in A} + \eta_2 |A \setminus \{0\}|) \ge 1 \cdot \eta + \eta_2 \cdot \eta_1 + \eta_2 \cdot \eta_1 = 3\eta = 3(1-2\delta)^2$.

  *Explicit 2-cycle skip-connection poisoning gadget:* Take layer $0$ gates $u_1, u_1', u_2, u_2'$; layer $1$ gates $z_1$ (child of $u_2, u_2'$) and $z_2$ (child of $u_1, u_1'$); and layer $2$ gates $v_1 = \phi_{28}(z_1, u_1, u_1')$ and $v_2 = \phi_{28}(z_2, u_2, u_2')$. On $S = \{v_1, v_2\}$, both $v_1$ and $v_2$ are sinks, neither is an ancestor of the other, and for each $v_k$, its only fresh parent is its height-$1$ weak input $z_k$, while both strong inputs are poisoned by the other sink (and can be pushed arbitrarily many layers down by replacing $z_1, z_2$ with depth-$L$ subtrees above $u_2, u_2'$ and $u_1, u_1'$). $\square$

---

### Details for Claim 8 (Observation 6: Small-Width DAG Markov Chain Tests)

In [small_dag_markov_test.py](code/small_dag_markov_test.py), we build the exact $2^5 \times 2^5$ Markov transition matrix $M(\delta)$ for a width-$5$ layered general DAG of $3$-input $\delta$-noisy gates at $\delta = 1/6$ and $\delta = 0.17$:
- At $\delta = 1/6$: cyclic $\mathrm{MAJ}_3$ gives $|\lambda_2| = 0.860910$ ($\mathrm{TV}_1 = 0.929012$, $\mathrm{TV}_2 = 0.817419$); best over $100$ random $\mathrm{MAJ}_3$ wirings gives $|\lambda_2| = 0.870414$; best over $400$ uniformly random $3$-input gate layers gives $|\lambda_2| = 0.729998$.
- At $\delta = 0.17$: cyclic $\mathrm{MAJ}_3$ gives $|\lambda_2| = 0.855297$; best random $\mathrm{MAJ}_3$ wiring gives $|\lambda_2| = 0.868245$; best random mixed $3$-input gate layer gives $|\lambda_2| = 0.704696$.

This does *not* prove $\delta^*(3) = 1/6$ (finite-width Markov chains always have $|\lambda_2| < 1$), but shows no small-width correlation gadget using mixed gates (such as XOR/MUX/AND negative error correlations) beats $\mathrm{MAJ}_3$.

## Verification

All numerical certificates in Theorems 1–4 are generated by [generate_certificates.py](code/generate_certificates.py) into [certificates.json](code/certificates.json), and **independently verified from scratch** (with zero dependency on `scipy` or floating-point LP solvers) by [verify_certificates.py](code/verify_certificates.py) using Python's exact `fractions.Fraction` for every convex combination identity $\sum_m w_m L_m(1|x) = T(1|x)$ and $\sum_m w_m = 1$, and 50-digit `mpmath.iv` interval arithmetic for every $\eta_{\mathrm{bin}}(a_m, b_m)$ and threshold inequality.

Reproducible commands (all passed with exit code `0`):
```bash
/opt/homebrew/bin/python3 attempts/von-neumann-noisy-circuit-threshold/code/generate_certificates.py
.venv/bin/python attempts/von-neumann-noisy-circuit-threshold/code/verify_certificates.py
/opt/homebrew/bin/python3 attempts/von-neumann-noisy-circuit-threshold/code/small_dag_markov_test.py
```

Verified certified upper bounds from `verify_certificates.py`:
- **Theorem 1 ($K=2$, unlayered, all $16$ gates):** $\delta_0 = \frac{354581}{2500000} = 0.1418324$, $\gamma \le 0.9997836400 < 1$ (all $16$ truth tables verified explicitly).
- **Theorem 2 ($K=3$, unlayered, $10$ NPN classes = $112/256$ gates):** $\delta_0 = \frac{521297}{2500000} = 0.2085188$, $\gamma \le 0.9998485930 < 1$ (all $112 \times 3 = 336$ pairs mapped and verified).
- **Theorem 3 ($K=3$, layered, all $256$ gates):** $\delta_0 = \frac{61}{320} = 0.190625$, $\gamma \le 0.9999281653 < 1$ (all $14$ NPN classes covering all $256/256$ truth tables verified).
- **Theorem 4 ($K=3$, layered $\mathrm{MAJ}_3$):** $\delta_0 = \frac{37187}{200000} = 0.185935$, $\gamma \le 0.9994069960 < 1$ (exact rational 4-term identity verified on all $8$ inputs).

Additionally, Lemma 1 ($\eta_{\mathrm{KL}}(W_{a,b}) = \eta_{\mathrm{bin}}(a,b)$) was stress-tested numerically across $100$ asymmetric channels $\times 181^2$ input pairs $(p, q)$ including boundary values $p, q \in \{0, 10^{-8}, \dots, 1\}$, matching the closed form to $1.45 \times 10^{-8}$ (exact proof given above).

## Dead ends

1. **Single-gate output-noise-only subset-mixture SDPI:** Attempting to write $\mathsf{BSC}(\delta) \circ \phi = \sum_m p_m L_m$ and beat $3(1-2\delta)^2$ fails identically for every non-degenerate $3$-input gate $\phi$ (proved in Proposition 5a).
2. **Unlayered all-$256$-gate `1-fresh` peeling:** Four of the $14$ NPN classes (`tt=7, 25, 27, 30`) fail `1-fresh` subset-mixture LP in at least one coordinate. For `tt=7, 27, 30`, the No-Go lower bound is strictly below $1$ ($\approx 0.9525$ at $\delta_{\mathrm{ES}}$), so a sharper non-convex-mixture SDPI might rescue them; however, for `tt=25` (represented by $\phi_{28}$ with $x_0$ fresh), Proposition 5b proves that *no* universal `1-fresh` mutual-information inequality can beat $3(1-2\delta)^2$.
3. **Height-weighted potential $\Phi_\lambda(A,B,I) = \sum_{v \in A} \lambda^{h(v)} + \eta_2 \sum_{v \in B} \lambda^{h(v)} + \eta_2 |I|$:** Trying $\lambda > 1$ to penalize skip-connections ($h(u) \le H-2$) causes the starting potential $\Phi_\lambda(\sigma_0) = \eta_2 \lambda^{h(w_{\mathrm{out}})}$ to grow exponentially in circuit depth $D$, destroying the $O(1)$ upper bound on $\mathbb{E}[|I_{\mathrm{final}}|]$. Taking $\lambda < 1$ goes in the wrong direction and rewards skip-connections.
4. **Reverse-KL $D_{\mathrm{KL}}(Q_{W_S} \| P^{(i)}_{W_S})$ with realization-dependent branching $\alpha_A(\mu_{w'})$:** Because the outer expectation in $D_{\mathrm{KL}}(Q \| P^{(i)})$ is under the $i$-independent distribution $Q = P^{(0^n)}$, one step of peeling with $\mu_{w'}$-dependent $\alpha_A(\mu_{w'})$ breaks the $\phi_{28}$ simultaneous-distribution obstruction. However, on the *next* peeling step, the surviving weight $c(w'') = 1 - \sum_A \alpha_A(\mu_{w'})$ depends on the realization $w_{v_2}$ of the next vertex to be peeled, breaking the KL-divergence functional into $\sum_{w_{v_2}} c(w'', w_{v_2}) q \log(q/p)$ (which does not obey data processing).
5. **Leakage-or-merge dichotomy via $D_\infty$ vs percolation probability:** Attempting to show that if $\mathbb{P}_{\mathrm{perc}}(S' \rightsquigarrow u) \le \epsilon_0$ is small then $\eta_u^{(2)}$ remains nearly fresh pointwise given $W_{S'}$ fails: $m = 1/\epsilon$ parallel depth-$L$ noisy chains from $u$ to $S'$ (where $\epsilon = (1-2\delta)^L$) have total percolation hit probability $m \eta^L = m\epsilon^2 = \epsilon \ll 1$, yet on the rare event where all $m$ chains agree, the pointwise likelihood ratio of $\eta_u^{(2)}$ is $\exp(\Theta(m\epsilon)) = \exp(\Theta(1))$, large enough to spoil pointwise freshness on the rare event carrying $I(X; \widehat{W}_v \mid W_{S'})$.
6. **Backward Walsh–Fourier $\ell_2$ and $\ell_1$ potentials:** For the exact backward observable recursion $F_t = A + \rho \phi_t B$, any $\ell_2$ Fourier potential blows up by a factor of $M$ when $M$ parallel gates compute the same function $\phi_t$ (averaging $M$ independent copies drops $\|F\|_2^2$ by $1/M$ before peeling, then interferes constructively to $\rho^2 \|\phi_t\|_2^2$ after peeling). The $\ell_1$ Fourier potential avoids fan-out blowup via triangle inequality, but gives only $\rho \|\widehat{\mathrm{MAJ}_3}\|_1 = 2\rho \le 1 \iff \delta \ge 1/4$ (worse than Evans–Schulman's $0.211325$), and weighting gate wires by $\lambda < 1$ fails due to fan-out cancellation $W_u^2 = 1$.

## References

- W. S. Evans and L. J. Schulman, "Signal propagation and noisy circuits," *IEEE Trans. Inform. Theory* 45(7):2367–2373, 1999.
- W. S. Evans and N. Pippenger, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Trans. Inform. Theory* 44(3):1299–1305, 1998.
- W. S. Evans and L. J. Schulman, "On the maximum tolerable noise of $k$-input gates for reliable computation by formulas," *IEEE Trans. Inform. Theory* 49(11):3094–3098, 2003.
- B. Hajek and T. Weller, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Trans. Inform. Theory* 37(2):388–391, 1991.
- N. Pippenger, "Reliable computation by formulas in the presence of noise," *IEEE Trans. Inform. Theory* 34(2):194–197, 1988.
- Y. Polyanskiy and Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks," in *Convexity and Concentration*, IMA Vol. Math. Appl. 161, Springer, pp. 211–249, 2017.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 33, Theorems 33.1–33.2.
- F. Unger, "Noise threshold for universality of 2-input gates," *IEEE Trans. Inform. Theory* 54(8):3693–3698, 2008 (`arXiv:0711.0351`).
- J. von Neumann, "Probabilistic logics and the synthesis of reliable organisms from unreliable components," in *Automata Studies*, Princeton Univ. Press, pp. 43–98, 1956.
