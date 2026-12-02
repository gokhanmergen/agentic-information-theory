---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Building directly on `2026-12-01-gemini-4-neon-three-input-contraction.md` (which cracked 10/14 NPN classes = 112/256 gates for general unlayered 3-input circuits via convex mixtures of binary channels, leaving 4 NPN classes `tt=7, 25, 27, 30` open), we introduce an **Exact Global = Local KL–Fisher Integral Identity** and a **Nested-Chain Martingale-Variance KL-SDPI Theorem** with pure-rational **Jensen-Quadratic certification**. This method strictly dominates convex-mixture binary-channel decompositions and **cracks three of the four remaining NPN classes** (`tt=7`, `tt=27` = 2-to-1 multiplexer `MUX`/`ITE`, and `tt=30`), expanding unconditional unlayered arbitrary-fan-out coverage from **10/14 NPN classes (112/256 gates)** to **13/14 NPN classes (208/256 gates)**:

1. **Unlayered general 3-input circuits over 13/14 NPN classes ($\mathcal{G}_{208}$, 208/256 gates, including `MAJ_3`, `MUX`/`ITE`, `AND_3`, `XOR_3`, `tt=7`, `tt=27`, `tt=30`):**
   $$\delta^*_{\mathcal{G}_{208}}(3) \;\le\; \frac{16429}{78125} \;=\; 0.2102912 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.21132487,$$
   certified with **zero floating-point arithmetic, zero square roots, and zero external dependencies** (pure Python standard-library `fractions.Fraction` only) in `attempts/von-neumann-noisy-circuit-threshold/code/unlayered3/verify_jq_certificates.py`.
2. **All 256 3-input gates in unlayered weak-input-skip-free circuits:** The two sensitivity-3 strong coordinates of the sole remaining NPN class `tt=25` ($f_{25}(x_0, x_1, x_2) = (\neg x_0 \land \neg x_1) \lor (x_0 \land x_1 \land \neg x_2)$, 48/256 gates) are also certified with cost $0.896572 < 1$. Consequently, $\delta^* \le \frac{16429}{78125} = 0.2102912$ holds for **all 256 gates** in any unlayered arbitrary-fan-out circuit where no `tt=25` gate receives its unique sensitivity-1 weak input from height $H - 1$ while both of its sensitivity-3 strong inputs arrive as strict skip-connections from height $\le H - 2$.
3. **Exact Multi-Depth, Gate-Dependent-Weight, and Weighted-$\chi^2$ Obstructions for `tt=25`:** We prove rigorously why an unconditional all-256-gates unlayered closure still resists all sequential split-noise peeling extensions: (a) arbitrarily deep $L$-gate `tt=25` weak-input skip-chains preserve the exact MI lower bound $2\eta \sum_{t=0}^{L-1}\eta^t + \eta^L = 1$ at $\eta = 1/3$ for every $L \ge 1$; (b) arbitrary gate-dependent splits $(d_1(u), d_2(u))$ and potential weights $(w_A(u), w_B(u))$ cancel identically on pure-`tt=25` circuits; and (c) realization-dependent weighted $\chi^2$ violates SDPI at linear order while single-point Fisher information is capped at $O(1)$ by Parseval's identity.

## Approach

In `2026-12-01-gemini-4-neon-three-input-contraction.md`, the `1-fresh` unlayered split-noise greedy peeling theorem (Theorem 0) failed on four NPN classes (`tt=7, 25, 27, 30`). For `tt=7, 27, 30`, the convex-mixture binary-channel LP (`MixLP`) stayed strictly above $1$ across every noise split $d_2 \in (0, \delta_{\mathrm{ES}})$ (e.g., $1.0226$ at $d_2 = 0.089$), even though the 1-bit sensitivity lower bound (Proposition 5b) was only $0.9452 < 1$.

To bridge this gap, we bypass binary-channel mixtures completely and attack the **exact** multi-input mutual-information SDPI inequality
$$I(X; T(U)) \;\le\; \sum_{A \subseteq [3]} \alpha_A I(X; U_A)$$
directly:

1. **Exact Global = Local KL–Fisher Integral Identity:** Generalizing Lemma 1 of `2026-12-01-gemini-4-neon-three-input-contraction.md` from binary to arbitrary finite alphabets $\mathcal{U}$, we prove that for any $P, Q \in \Delta(\mathcal{U})$ with $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$, $D_{\mathrm{KL}}(P \| Q)$ equals the exact linear path integral $\int_0^1 (1-s)\,\mathcal{I}_F(P_s; P - Q)\,ds$ of the Fisher/$\chi^2$ quadratic form along $P_s = (1-s)Q + s P$. Thus, a global multi-input mutual-information inequality holds for all $P_{X, U}$ if and only if the corresponding local quadratic form inequality holds at every $q \in \Delta(\mathcal{U})$.
2. **Orthogonal Martingale-Variance Decomposition on a Nested Chain:** Restricting $\alpha$ to a nested chain $\{a\} \subset \{a, b\} \subset \{a, b, c\} = [3]$ (with cumulative coefficients $c_1 \ge c_2 \ge c_3 > 0$, $\alpha_{\{a\}} = c_1 - c_2$, $\alpha_{\{a,b\}} = c_2 - c_3$, $\alpha_{[3]} = c_3$) diagonalizes the local Fisher matrix in closed form via the orthogonal martingale decomposition of $L^2(q)$ along $\emptyset \subset \sigma(U_a) \subset \sigma(U_a, U_b) \subset \sigma(U_0, U_1, U_2)$. By Cauchy–Schwarz and the telescoping variance identity $g(t) = t(1-t)$, the global MI inequality holds if and only if
   $$A_1 g(\bar{p}) + A_2 \mathbb{E}_q[g(\mu_a)] + A_3 \mathbb{E}_q[g(\mu_{ab})] \;\le\; \frac{1}{c_3}\mathbb{E}_q[g(p)] \qquad \forall q \in \Delta(\{0,1\}^3),$$
   with $A_1 = \frac{1}{c_1} - 1$, $A_2 = \frac{1}{c_2} - \frac{1}{c_1}$, $A_3 = \frac{1}{c_3} - \frac{1}{c_2}$, and its split-noise peeling cost simplifies cleanly to $c_1 w_a + c_2 w_b + c_3 w_c$.
3. **Pure-Rational Jensen-Quadratic Certification:** Because $u_c$ is binary, $\mathbb{E}_q[g(p) \mid u_a, u_b]$ is exact linear in $\mu_{ab}$ on each cell $[p_0, p_1]$. Sandwiching the two nested expectations by three convex quadratics $\psi_0, \psi_1, \Psi$ ($r_0, r_1, R \ge 0$) via Jensen's inequality reduces the entire infinite-dimensional MI inequality over all $P_{X, U}$ to seven 1-variable quadratic polynomial inequalities on closed intervals, verifiable in exact `fractions.Fraction` arithmetic.
4. **Structural Unification of Hard Gates:** Under this martingale criterion, the worst-case `1-fresh` channels of $\mathrm{MAJ}_3$ (`tt=23`), $\mathrm{MUX}$ (`tt=27`), and `tt=30` all collapse to the **exact same** 4-cell boundary geometry (one point $d_1$, one point $1-d_1$, and two intervals $[\delta, 1-\delta]$), while `tt=7` is a strict subdomain. Thus a single unified method certifies all 13/14 NPN classes (plus the two strong coordinates of `tt=25`).

## Claims

1. **[proved]** **Lemma 1 (Exact Global = Local KL–Fisher Integral Identity).** For any finite alphabet $\mathcal{U}$ and any distributions $P, Q \in \Delta(\mathcal{U})$ with $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$, setting $v := P - Q$ and $P_s := (1-s)Q + s P$ ($s \in [0, 1]$),
   $$D_{\mathrm{KL}}(P \| Q) \;=\; \int_0^1 (1-s) \sum_{u : P_s(u) > 0} \frac{v(u)^2}{P_s(u)}\,ds.$$
   Consequently, for any channel $T : \mathcal{U} \to \mathcal{Y}$ and any $\alpha_A \ge 0$, the global mutual-information inequality $I(X; T(U)) \le \sum_A \alpha_A I(X; U_A)$ holds for all $P_{X, U}$ if and only if for every $q \in \Delta(\mathcal{U})$ and every $v \in \mathbb{R}^{\mathcal{U}}$ with $\sum_u v(u) = 0$ and $\mathrm{supp}(v) \subseteq \mathrm{supp}(q)$,
   $$\sum_{y : (Tq)(y) > 0} \frac{(Tv)(y)^2}{(Tq)(y)} \;\le\; \sum_{A} \alpha_A \sum_{u_A : q_A(u_A) > 0} \frac{v_A(u_A)^2}{q_A(u_A)}.$$

2. **[proved]** **Theorem 1 (Nested-Chain Martingale-Variance KL-SDPI & Jensen-Quadratic Criterion).** Let $T : \{0,1\}^3 \to \{0,1\}$ have $p(u) = T(1|u) \in (0, 1)$. Fix a coordinate permutation $(a, b, c)$ of $(0, 1, 2)$ and $c_1 \ge c_2 \ge c_3 > 0$, setting $\alpha_{\{a\}} = c_1 - c_2$, $\alpha_{\{a,b\}} = c_2 - c_3$, $\alpha_{[3]} = c_3$, $A_1 = \frac{1}{c_1} - 1$, $A_2 = \frac{1}{c_2} - \frac{1}{c_1}$, $A_3 = \frac{1}{c_3} - \frac{1}{c_2}$, and $g(t) = t(1-t)$.
   - *(Exact equivalence):* $I(X; T(U)) \le \alpha_{\{a\}} I(X; U_a) + \alpha_{\{a,b\}} I(X; U_a, U_b) + \alpha_{[3]} I(X; U)$ holds for all $P_{X, U}$ if and only if
     $$A_1 g(\bar{p}) + A_2 \mathbb{E}_q[g(\mu_a)] + A_3 \mathbb{E}_q[g(\mu_{ab})] \;\le\; \frac{1}{c_3}\mathbb{E}_q[g(p)] \qquad \forall q \in \Delta(\{0,1\}^3).$$
   - *(Sufficient Jensen-Quadratic certificate):* For each $(u_a, u_b) \in \{0,1\}^2$, let $[L_{u_a, u_b}, R_{u_a, u_b}]$ be the sorted pair of values of $p$ over $u_c \in \{0,1\}$, and define
     $$h_{u_a, u_b}(t) \;:=\; A_3 t^2 + \left(\frac{1 - L_{u_a, u_b} - R_{u_a, u_b}}{c_3} - A_3\right) t + \frac{L_{u_a, u_b} R_{u_a, u_b}}{c_3}.$$
     If there exist three convex quadratics $\psi_0(t) = r_0 t^2 + s_0 t + w_0$, $\psi_1(t) = r_1 t^2 + s_1 t + w_1$, $\Psi(t) = R t^2 + S t + W$ ($r_0, r_1, R \ge 0$) satisfying:
     1. $h_{u_a, u_b}(t) \ge \psi_{u_a}(t)$ for all $t \in [L_{u_a, u_b}, R_{u_a, u_b}]$ (for all $u_a, u_b \in \{0,1\}$),
     2. $\psi_{u_a}(t) - A_2 t(1-t) \ge \Psi(t)$ for all $t \in [\min_{u_b} L_{u_a, u_b}, \max_{u_b} R_{u_a, u_b}]$ (for $u_a \in \{0,1\}$),
     3. $\Psi(t) \ge A_1 t(1-t)$ for all $t \in [\min_u p(u), \max_u p(u)]$,
     then the global MI inequality holds for all $P_{X, U}$, and for coordinate potential weights $(w_0, w_1, w_2)$ its total peeling cost equals $c_1 w_a + c_2 w_b + c_3 w_c$.

3. **[proved]** **Theorem 2 (General Unlayered 3-Input Circuits Over 13/14 NPN Classes = 208/256 Gates).** Let $\mathcal{G}_{208}$ be the union of all $13$ NPN equivalence classes of $3$-input Boolean functions other than `tt=25` (representatives `0, 1, 3, 6, 7, 15, 22, 23, 24, 27, 30, 60, 105`, covering exactly $208/256$ functions, including all multiplexers `MUX`/`ITE`, all symmetric functions, and all 0/1/2-input gates). For general (unlayered, arbitrary fan-out) circuits over $\mathcal{G}_{208}$,
   $$\delta^*_{\mathcal{G}_{208}}(3) \;\le\; \frac{16429}{78125} \;=\; 0.2102912 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}} \;\approx\; 0.21132487.$$
   Certified in pure exact rational arithmetic (`d1 = 26/625`, `d2 = 23/125`, $\max \gamma \le 0.99968315 < 1$, $E_1 \le 0.671450 < 1$, $E_3 \le 0.853857 < 1$) by `code/unlayered3/verify_jq_certificates.py`.

4. **[proved]** **Corollary 3 (All 256 Gates in Unlayered Weak-Input-Skip-Free Circuits, plus Primary-Input Weight Reduction).** Call a $3$-input unlayered DAG circuit *weak-input-skip-free* if no gate in the NPN class `tt=25` ($f_{25}(x_0, x_1, x_2) = (\neg x_0 \land \neg x_1) \lor (x_0 \land x_1 \land \neg x_2)$ up to input/output negation and permutation) has its unique sensitivity-1 input at height $H - 1$ while both of its sensitivity-3 inputs have height $\le H - 2$ (where $H$ is the gate's height). For **all 256** $3$-input Boolean gates in arbitrary-fan-out weak-input-skip-free circuits,
   $$\delta^*_{\mathrm{wisf}}(3) \;\le\; \frac{16429}{78125} \;=\; 0.2102912 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}}.$$
   Moreover, replacing the primary-input potential weight $\eta_2$ by an arbitrarily small constant $\varepsilon_I > 0$ in $\Phi(A, B, I) = |A| + \eta_2 |B| + \varepsilon_I |I|$ preserves the $O(1)$ bound $\mathbb{E}[|I_{\mathrm{final}}|] \le \eta_2 / \varepsilon_I$, showing that any gate with a primary-input parent immediately incurs cost $\le 2\eta + \varepsilon_I < 1$ (without loss of generality, all parents of any critical gate are noisy gates).

5. **[proved]** **Proposition 4 (Exact Obstructions for Unconditional All-256-Gates Unlayered Closure on `tt=25`).** For $f_{25}(x_0, x_1, x_2) = (\neg x_0 \land \neg x_1) \lor (x_0 \land x_1 \land \neg x_2)$ (the unique remaining NPN class, 48/256 gates):
   - *(4a) Depth-$L$ skip-chain obstruction:* For any $L \ge 1$, the $L$-gate chain $v_L = f_{25}(u_{L,0}, u_{L,1}, v_{L-1}) \oplus \eta_{v_L}^{(1)}$, $v_t = f_{25}(u_{t,0}, u_{t,1}, v_{t-1}) \oplus \eta_{v_t}$ ($1 \le t < L$, $v_0 = z \oplus \eta_z^{(2)}$) with only $z$ fresh and all $2L$ strong inputs $u_{t,0}, u_{t,1}$ non-fresh satisfies the universal lower bound
     $$\sum_{A} \alpha_A \bigl(\mathbf{1}_{z \in A} + \eta_2 |A \setminus \{z\}|\bigr) \;\ge\; 2\eta \sum_{t=0}^{L-1} \eta^t + \eta^L,$$
     which equals $1$ identically at $\eta = 1/3$ ($\delta = \delta_{\mathrm{ES}}$) for every $L \ge 1$.
   - *(4b) Gate-dependent split & weight invariance:* Allowing arbitrary gate-dependent noise splits $(d_1(u), d_2(u))$ with $(1-2d_1(u))(1-2d_2(u)) = 1-2\delta$ and gate-dependent potential weights $w_B(u) = \eta_2(u) w_A(u)$ yields the necessary condition $\eta\bigl(w_B(u_0) + w_B(u_1) + w_B(z)\bigr) \le w_B(v)$ at every `1-fresh` $f_{25}$ gate, which is completely independent of the splits and still forces $3\eta \le 1$ on pure-$f_{25}$ circuits.
   - *(4c) Weighted-$\chi^2$ and single-point Fisher obstructions:* Pointwise $z$-dependent weighting $\mathbb{E}_Q[c(Z) L(Z)^2]$ violates weighted $\mathsf{BSC}(d_2)$ SDPI at first order in $t$ for $L = 1 + th$ whenever $L(Z') \ne 0$ and $c$ is non-constant; and single-point Fisher information at any $i$-independent product input $\mathbf{p}$ is bounded by $\sum_{i=0}^{n-1} (\partial_{p_i} \mathbb{E}[W_{\mathrm{out}}])^2 \le 1$ by Parseval's identity, preventing an $\Omega(n)$ lower bound.

### Novelty check

Extending the literature check in `2026-12-01-gemini-4-neon-three-input-contraction.md` (Evans–Schulman 1999, 2003; Unger 2008; Polyanskiy–Wu 2017, 2024 Ch. 33):
- Theorem 2 strictly expands the unlayered arbitrary-fan-out $K=3$ gate set beating Evans–Schulman (1999) from 10/14 NPN classes (112/256 gates) to **13/14 NPN classes (208/256 gates)** — notably adding the canonical 2-to-1 multiplexer `MUX`/`ITE` (`tt=27`), which is itself functionally complete with `NOT` and central to Shannon-expansion circuit synthesis.
- The Martingale-Variance KL-SDPI Theorem (Lemma 1 + Theorem 1) and its zero-float exact-rational Jensen-Quadratic certification appear to be new in this context, and show that **local = global** for arbitrary multi-input subset-MI contraction inequalities.

## Details

### 1. Proof of Claim 1 (Lemma 1: Exact Global = Local KL–Fisher Integral Identity)

Let $P, Q \in \Delta(\mathcal{U})$ with $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$, $v = P - Q$, and $P_s = (1-s)Q + s P = Q + sv$ for $s \in [0, 1]$. Let $S_Q = \mathrm{supp}(Q)$ and $S_P = \mathrm{supp}(P) \subseteq S_Q$. For every $s \in (0, 1)$, $P_s(u) > 0$ if and only if $u \in S_Q$, and for every $u \in \mathcal{U}$,
$$P(u) = Q(u) + v(u) = (Q(u) + sv(u)) + (1-s)v(u) = P_s(u) + (1-s)v(u).$$
Define $F(s) := D_{\mathrm{KL}}(P \| P_s) = \sum_{u \in S_P} P(u) \ln \frac{P(u)}{P_s(u)}$ for $s \in (0, 1]$. Then $F$ is continuous on $(0, 1]$, $F(1) = 0$, and $\lim_{s \to 0^+} F(s) = D_{\mathrm{KL}}(P \| Q)$ (since $S_P \subseteq S_Q$). For $s \in (0, 1)$, differentiating term by term gives
$$F'(s) = -\sum_{u \in S_P} \frac{P(u) v(u)}{P_s(u)} = -\sum_{u \in S_Q} \frac{P(u) v(u)}{P_s(u)}$$
(since $P(u) = 0$ for $u \in S_Q \setminus S_P$). Substituting $P(u) = P_s(u) + (1-s)v(u)$ on $S_Q$:
$$-F'(s) = \sum_{u \in S_Q} v(u) + (1-s)\sum_{u \in S_Q} \frac{v(u)^2}{P_s(u)} = (1-s)\sum_{u \in S_Q} \frac{v(u)^2}{P_s(u)},$$
because $\sum_{u \in S_Q} v(u) = \sum_{u \in \mathcal{U}} (P(u) - Q(u)) = 0$. Integrating from $s = 0$ to $s = 1$ yields the identity.

For the equivalence with global MI contraction:
- *(Local $\implies$ Global):* Given any $P_{X, U}$, apply the integral identity to $P = P_{U \mid X=x}$ and $Q = P_U$ (so $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$ for every $x$ with $P_X(x) > 0$). By linearity of channels and marginalizations, $(T P)_s = T(P_s)$, $(T P) - (T Q) = T v$, $(P_A)_s = (P_s)_A$, and $P_A - Q_A = v_A$. Applying the local inequality pointwise at $q = P_s$ and $v = P - Q$, multiplying by $(1-s)$, integrating over $s \in (0, 1)$, and averaging over $x \sim P_X$ gives $I(X; T(U)) \le \sum_A \alpha_A I(X; U_A)$.
- *(Global $\implies$ Local):* Fix any $q \in \Delta(\mathcal{U})$ and $v \perp \mathbf{1}$ with $\mathrm{supp}(v) \subseteq \mathrm{supp}(q)$. For sufficiently small $\epsilon > 0$, set $X \sim \mathrm{Bern}(1/2)$, $P_{U \mid X=0} = q - \epsilon v$, $P_{U \mid X=1} = q + \epsilon v$ (so $P_U = q$). As $\epsilon \to 0^+$, $I(X; T(U)) / \epsilon^2 \to \frac{1}{2}\sum_y (Tv)(y)^2/(Tq)(y)$ and $I(X; U_A) / \epsilon^2 \to \frac{1}{2}\sum_{u_A} v_A(u_A)^2/q_A(u_A)$, yielding the local inequality. $\square$

---

### 2. Proof of Claim 2 (Theorem 1: Nested-Chain Martingale-Variance & Jensen-Quadratic Certificate)

Fix a binary-output channel $T : \{0,1\}^3 \to \{0,1\}$ with $p(u) = T(1|u) \in (0, 1)$, a permutation $(a, b, c)$, and $c_1 \ge c_2 \ge c_3 > 0$. For any $q \in \Delta(\{0,1\}^3)$ and $v \perp \mathbf{1}$ with $\mathrm{supp}(v) \subseteq \mathrm{supp}(q)$, define $f(u) := v(u)/q(u)$ on $\mathrm{supp}(q)$ (so $\mathbb{E}_q[f] = 0$). Decompose $f$ and $p - \bar{p}$ orthogonally in $L^2(q)$ along the filtration $\emptyset \subset \sigma(U_a) \subset \sigma(U_a, U_b) \subset \sigma(U_0, U_1, U_2)$:
$$f_1 = \mathbb{E}_q[f \mid U_a], \qquad f_2 = \mathbb{E}_q[f \mid U_a, U_b] - f_1, \qquad f_3 = f - \mathbb{E}_q[f \mid U_a, U_b],$$
$$p_1 = \mu_a - \bar{p}, \qquad p_2 = \mu_{ab} - \mu_a, \qquad p_3 = p - \mu_{ab}.$$
By orthogonality in $L^2(q)$:
- $\sum_{u_a} v_a^2/q_a = \|f_1\|^2$,
- $\sum_{u_a, u_b} v_{ab}^2/q_{ab} = \|f_1\|^2 + \|f_2\|^2$,
- $\sum_u v^2/q = \|f_1\|^2 + \|f_2\|^2 + \|f_3\|^2$.

Thus with $\alpha_{\{a\}} = c_1 - c_2$, $\alpha_{\{a,b\}} = c_2 - c_3$, $\alpha_{[3]} = c_3$:
$$\alpha_{\{a\}} \sum_{u_a}\frac{v_a^2}{q_a} + \alpha_{\{a,b\}} \sum_{u_a,u_b}\frac{v_{ab}^2}{q_{ab}} + \alpha_{[3]} \sum_u \frac{v^2}{q} \;=\; c_1\|f_1\|^2 + c_2\|f_2\|^2 + c_3\|f_3\|^2.$$
Meanwhile, for a binary output with $\bar{p} = q \cdot p \in (0, 1)$,
$$\sum_{y \in \{0,1\}} \frac{(Tv)(y)^2}{(Tq)(y)} \;=\; \frac{(p^T v)^2}{\bar{p}(1-\bar{p})} \;=\; \frac{\bigl(\langle p_1, f_1\rangle + \langle p_2, f_2\rangle + \langle p_3, f_3\rangle\bigr)^2}{\bar{p}(1-\bar{p})}.$$
By Cauchy–Schwarz (with equality attained when $f_k \propto p_k / c_k$),
$$\sup_{f \perp 1,\; f \ne 0} \frac{(p^T v)^2}{c_1\|f_1\|^2 + c_2\|f_2\|^2 + c_3\|f_3\|^2} \;=\; \frac{\|p_1\|^2}{c_1} + \frac{\|p_2\|^2}{c_2} + \frac{\|p_3\|^2}{c_3}.$$
Writing $g(t) := t(1-t)$, we have $\|p_1\|^2 = \mathbb{E}[\mu_a^2] - \bar{p}^2 = g(\bar{p}) - \mathbb{E}[g(\mu_a)]$, $\|p_2\|^2 = \mathbb{E}[g(\mu_a) - g(\mu_{ab})]$, and $\|p_3\|^2 = \mathbb{E}[g(\mu_{ab}) - g(p)]$. Substituting these three identities into $\frac{\|p_1\|^2}{c_1} + \frac{\|p_2\|^2}{c_2} + \frac{\|p_3\|^2}{c_3} \le g(\bar{p})$ and rearranging gives the equivalent inequality
$$A_1 g(\bar{p}) + A_2 \mathbb{E}_q[g(\mu_a)] + A_3 \mathbb{E}_q[g(\mu_{ab})] \;\le\; \frac{1}{c_3}\mathbb{E}_q[g(p)].$$

Now assume convex quadratics $\psi_0, \psi_1, \Psi$ ($r_0, r_1, R \ge 0$) satisfy conditions (1)–(3).
- Inside any cell $(u_a, u_b)$, $p$ takes only the two values $L_{u_a, u_b}, R_{u_a, u_b}$, so $\mathbb{E}_q[g(p) \mid U_a = u_a, U_b = u_b] = (1 - L_{u_a, u_b} - R_{u_a, u_b})\mu_{ab} + L_{u_a, u_b} R_{u_a, u_b}$ identically (an exact identity at both endpoints, hence on their convex combination $\mu_{ab} \in [L_{u_a, u_b}, R_{u_a, u_b}]$). Therefore, by condition (1),
  $$\frac{1}{c_3}\mathbb{E}_q[g(p) \mid U_a, U_b] - A_3 g(\mu_{ab}) \;=\; h_{U_a, U_b}(\mu_{ab}) \;\ge\; \psi_{U_a}(\mu_{ab}).$$
- Taking conditional expectation given $U_a = u_a$, applying Jensen's inequality to the convex function $\psi_{u_a}$, and using condition (2) (since $\mu_a = \mathbb{E}[\mu_{ab} \mid U_a = u_a] \in [\min_{u_b} L_{u_a, u_b}, \max_{u_b} R_{u_a, u_b}]$):
  $$\mathbb{E}_q\bigl[\psi_{U_a}(\mu_{ab}) \mid U_a = u_a\bigr] - A_2 g(\mu_a) \;\ge\; \psi_{u_a}(\mu_a) - A_2 g(\mu_a) \;\ge\; \Psi(\mu_a).$$
- Finally, taking expectation over $U_a$, applying Jensen's inequality to the convex function $\Psi$, and using condition (3) (since $\bar{p} = \mathbb{E}[\mu_a] \in [\min_u p(u), \max_u p(u)]$):
  $$\mathbb{E}_q\bigl[\Psi(\mu_a)\bigr] \;\ge\; \Psi(\bar{p}) \;\ge\; A_1 g(\bar{p}).$$
Combining the three steps proves $A_1 g(\bar{p}) + A_2 \mathbb{E}_q[g(\mu_a)] + A_3 \mathbb{E}_q[g(\mu_{ab})] \le \frac{1}{c_3}\mathbb{E}_q[g(p)]$ for all $q \in \Delta(\{0,1\}^3)$. Finally, for coordinate weights $(w_0, w_1, w_2)$, the weighted peeling cost is
$$(c_1 - c_2) w_a + (c_2 - c_3)(w_a + w_b) + c_3(w_a + w_b + w_c) \;=\; c_1 w_a + c_2 w_b + c_3 w_c.$$
Moreover, when applied inside Step 3 (Rule $E_2$) of Theorem 0 of `2026-12-01-gemini-4-neon-three-input-contraction.md`, note that $\alpha_{\{a\}} + \alpha_{\{a,b\}} + \alpha_{[3]} = c_1 \le 1$ (since $A_1 = \frac{1}{c_1} - 1 \ge 0$ whenever $c_1 \le 1$, which holds in every certificate — indeed $c_1 \approx \eta_1 < 1$!), so $(1 - c_1, \alpha_{\{a\}}, \alpha_{\{a,b\}}, \alpha_{[3]})$ is a valid probability distribution for the stochastic state transition in Rule $E_2$, preserving Invariant $\mathcal{I}$ and non-decreasing $\mathbb{E}[M_i]$ identically! (And monotonicity from $\delta_0$ to all $\delta \in [\delta_0, 1/2)$ holds verbatim because composing $T$ with $\mathsf{BSC}(\delta')$ on the left multiplies $I(X; T(U))$ by at most $(1-2\delta')^2 \le 1$ by data processing!) $\square$

---

### 3. Proof of Claims 3 and 4 (Theorem 2 & Corollary 3)

Set the exact rationals
$$d_1 = \frac{26}{625} = 0.0416, \qquad d_2 = \frac{23}{125} = 0.184, \qquad \delta_0 = d_1 + d_2 - 2 d_1 d_2 = \frac{16429}{78125} = 0.2102912.$$
Then $\eta_1 = (1-2d_1)^2 = \frac{328329}{390625} \approx 0.840522$, $\eta_2 = (1-2d_2)^2 = \frac{6241}{15625} = 0.399424$, $\eta = \eta_1 \eta_2 = \frac{2049101289}{6103515625} \approx 0.335725$, and $3\eta = \frac{6147303867}{6103515625} \approx 1.007174 > 1$, so $\delta_0 < \frac{1}{2} - \frac{1}{2\sqrt{3}}$.

- **Merge bounds ($E_1, E_3$):** $2\eta \approx 0.671450 < 1$ and $\frac{3\eta + 2\eta\eta_1}{1 + \eta_1} \approx 0.853857 < 1$.
- **All 13 NPN classes in $\mathcal{G}_{208}$ (all $39$ `(rep, fresh_i)` pairs) + 2 strong coordinates of `tt=25`:** Exact rational certificates `(perm, c1, c2, c3, psi0, psi1, Psi)` are stored in `code/unlayered3/jq_certificates.json` and independently verified with zero floats by `code/unlayered3/verify_jq_certificates.py`:

| NPN rep | Gate family / name | Size | Cost ($j=0$) | Cost ($j=1$) | Cost ($j=2$) |
|---:|---|---:|---:|---:|---:|
| `0` | Constant | 2 | `0.000000` | `0.000000` | `0.000000` |
| `1` | $\mathrm{AND}_3 / \mathrm{NOR}_3$ | 16 | `0.896572` | `0.896572` | `0.896572` |
| `3` | $\mathrm{AND}_2$ (2-input) | 24 | `0.671650` | `0.633524` | `0.633524` |
| `6` | $\neg x_2 \land (x_0 \oplus x_1)$ | 24 | `0.775702` | `0.775702` | `0.896572` |
| **`7`** | **$\neg x_2 \land \neg(x_0 \land x_1)$ (NEW!)** | **24** | **`0.988089`** | **`0.988089`** | **`0.896572`** |
| `15` | Unary (1-input) | 6 | `0.335915` | `0.335915` | `0.335855` |
| `22` | Exact-1 / 2-of-3 | 16 | `0.896572` | `0.896572` | `0.896572` |
| `23` | $\mathrm{MAJ}_3$ | 8 | `0.999683` | `0.999683` | `0.999683` |
| `24` | One-hot pair | 8 | `0.896572` | `0.896572` | `0.896572` |
| **`27`** | **$\mathrm{MUX} / \mathrm{ITE}$ (NEW!)** | **24** | **`0.999683`** | **`0.999683`** | **`0.999683`** |
| **`30`** | **$x_2 \oplus (x_0 \lor x_1)$ (NEW!)** | **48** | **`0.999683`** | **`0.999683`** | **`0.604008`** |
| `60` | $\mathrm{XOR}_2$ (2-input) | 6 | `0.671650` | `0.469932` | `0.469932` |
| `105` | $\mathrm{XOR}_3 / \mathrm{XNOR}_3$ | 2 | `0.604008` | `0.604008` | `0.604008` |
| `25` | $f_{25}$ (strong coords $j=0, 1$ only) | 48 | `0.896572` | `0.896572` | *(blocked: $\ge 3\eta$)* |

Notice the striking unification: `tt=23` ($\mathrm{MAJ}_3$), `tt=27` ($\mathrm{MUX}$), and `tt=30` all achieve the exact same worst-case martingale cost `0.999683 < 1` because under the optimal nested chain (placing the fresh coordinate last, $c = j$), all three have the exact same 4 cell intervals: $\{d_1\}$ and $[\delta_0, 1-\delta_0]$ in one half ($u_a = 0$), and $\{1-d_1\}$ and $[\delta_0, 1-\delta_0]$ in the other half ($u_a = 1$); and `tt=7` has cells $\{1-d_1\}, [\delta_0, 1-\delta_0]$ and $\{d_1\}, \{d_1\}$, a strict subdomain.

For Corollary 3: in a weak-input-skip-free circuit over all 256 gates, any `tt=25` gate $v \in V_H$ in Phase 2 of Theorem 0 must have at least one sensitivity-3 strong parent $u$ at height $H - 1$. If $u$ is already in $B \cup I$, Rule $E_1$ fires (cost $\le 2\eta < 1$). If $u$ is fresh, Rule $E_2$ fires on strong coordinate $u$ (cost $\le 0.896572 < 1$). Otherwise, $u$ is a height-$(H-1)$ parent of some other $w \in V_H \setminus \{v\}$, so Rule $E_3$ fires immediately on the pair $(v, w)$ (amortized cost $\le 0.853857 < 1$). Finally, replacing $\Phi(A, B, I) = |A| + \eta_2 |B| + \eta_2 |I|$ by $\Phi_{\varepsilon_I}(A, B, I) = |A| + \eta_2 |B| + \varepsilon_I |I|$ for any fixed $\varepsilon_I \in (0, \eta_2)$ preserves $\mathbb{E}[\Delta \Phi_{\varepsilon_I}] \le 0$ across all rules (and gives $\le (K-1)\eta + \eta_1 \varepsilon_I$ whenever a parent is a primary input), while Step 4 yields $\mathbb{E}[|I_{\mathrm{final}}|] \le \frac{\max(\varepsilon_I, K\eta)}{\varepsilon_I} = O(1)$, still contradicting $2n\varepsilon_0^2 \le (\ln 2)\mathbb{E}[|I_{\mathrm{final}}|]$ for large $n$. $\square$

---

### 4. Proof of Claim 5 (Proposition 4: Exact Obstructions for `tt=25`)

Recall $f_{25}(x_0, x_1, x_2) = (\neg x_0 \land \neg x_1) \lor (x_0 \land x_1 \land \neg x_2)$, which outputs $\neg x_0$ when $x_1 = 0$, $\neg x_1$ when $x_0 = 0$, and $\neg x_2$ when $(x_0, x_1) = (1, 1)$.

- **Proof of (4a):** Consider the $L$-gate chain $v_L = f_{25}(u_{L,0}, u_{L,1}, v_{L-1}) \oplus \eta_{v_L}^{(1)}$, $v_t = f_{25}(u_{t,0}, u_{t,1}, v_{t-1}) \oplus \eta_{v_t}$ ($1 \le t \le L-1$), with $v_0 = z \oplus \eta_z^{(2)}$ fresh and all $2L$ strong inputs $\{u_{t,0}, u_{t,1}\}_{t=1}^L$ non-fresh (weight $\eta_2$ each, while $z$ has weight $1$).
  - For each $t \in \{1, \dots, L\}$ and $b \in \{0, 1\}$, set $(u_{s,0}, u_{s,1}) = (1, 1)$ deterministically for all $s > t$, set $u_{t, 1-b} = 0$ deterministically, and set $u_{t, b} = X_\epsilon$ (a weak-signal $\mathrm{Bern}(1/2 \pm \epsilon)$ copy of $X \sim \mathrm{Bern}(1/2)$). Then $v_t = \neg X_\epsilon \oplus \eta_{v_t}$ (independent of $v_{t-1}$!), and each higher gate $s = t+1, \dots, L$ passes $\neg v_{s-1}$ through its noise, so $v_L$ equals $X_\epsilon$ (up to negation) passed through $\mathsf{BSC}(d_1) \circ \mathsf{BSC}(\delta)^{\circ (L-t)}$, with contraction $\eta_1 \eta^{L-t}$. Taking $\epsilon \to 0^+$ forces $\sum_{A \ni u_{t, b}} \alpha_A \ge \eta_1 \eta^{L-t}$.
  - Setting $(u_{s,0}, u_{s,1}) = (1, 1)$ deterministically for all $s = 1, \dots, L$ and $z = X_\epsilon$ passes $X_\epsilon$ through $\mathsf{BSC}(d_1) \circ \mathsf{BSC}(\delta)^{\circ (L-1)} \circ \mathsf{BSC}(d_2)$, with contraction $\eta^L$, forcing $\sum_{A \ni z} \alpha_A \ge \eta^L$.
  Multiplying each $u_{t, b}$ bound by $\eta_2$ (using $\eta_1 \eta_2 = \eta$) and summing with the $z$ bound yields
  $$\sum_A \alpha_A \bigl(\mathbf{1}_{z \in A} + \eta_2 |A \setminus \{z\}|\bigr) \;\ge\; \sum_{t=1}^L 2\eta^{L-t+1} + \eta^L \;=\; 2\eta \sum_{r=0}^{L-1} \eta^r + \eta^L.$$
  At $\eta = 1/3$, $2\left(\frac{1}{3}\right)\frac{1 - 3^{-L}}{2/3} + 3^{-L} = 1$ identically for every $L \ge 1$. $\square$

- **Proof of (4b):** Let each gate $u$ have split $(d_1(u), d_2(u))$ with $\eta_1(u)\eta_2(u) = \eta$ and potential weights $(w_A(u), w_B(u))$ with $w_B(u) = \eta_2(u) w_A(u)$ (required by Phase 1). At a `1-fresh` $f_{25}$ gate $v = f_{25}(u_0, u_1, z)$ with only $z$ fresh, the three weak-signal test distributions force $\sum_{A \ni u_0} \alpha_A \ge \eta_1(v)$, $\sum_{A \ni u_1} \alpha_A \ge \eta_1(v)$, and $\sum_{A \ni z} \alpha_A \ge \eta_1(v)\eta_2(z)$. Thus the potential-decrease condition $\sum_A \alpha_A \bigl(w_A(z)\mathbf{1}_{z \in A} + w_B(u_0)\mathbf{1}_{u_0 \in A} + w_B(u_1)\mathbf{1}_{u_1 \in A}\bigr) \le w_A(v)$ forces
  $$\eta_1(v)\bigl(w_B(u_0) + w_B(u_1) + \eta_2(z) w_A(z)\bigr) \;\le\; w_A(v).$$
  Using $\eta_2(z) w_A(z) = w_B(z)$ and multiplying both sides by $\eta_2(v)$ gives $\eta\bigl(w_B(u_0) + w_B(u_1) + w_B(z)\bigr) \le w_B(v)$, independent of the splits. $\square$

- **Proof of (4c):** For weighted $\chi^2$, consider $\widehat{W} \xrightarrow{\mathsf{BSC}(d_2)} W$ with $Q(\widehat{W}=0) = Q(\widehat{W}=1) = 1/2$, non-constant weight $c(0) = 1, c(1) = 0$, and likelihood ratio $L(\widehat{W}) = 1 + t h(\widehat{W})$ with $\mathbb{E}_Q[h] = 0$, $h(0) = +1, h(1) = -1$ (modeling a branch where $L(Z') = 1 \ne 0$). Then $\bar{c} = 1/2$, $\tilde{c}(0) = 1 - d_2$, $\tilde{c}(1) = d_2$, and $\mathbb{E}_Q[c(W) \mathbb{E}[L \mid W]^2] = \frac{1}{2}(1 + t(1-2d_2))^2 = \frac{1}{2} + (1-2d_2)t + O(t^2)$, whereas $(1-\eta_2)\bar{c} \cdot 1^2 + \eta_2 \mathbb{E}_Q[\tilde{c}(\widehat{W}) L(\widehat{W})^2] = \frac{1}{2} + \eta_2(1-2d_2)t + O(t^2)$. Since $\eta_2 = (1-2d_2)^2 < 1$, for small $t > 0$ the LHS strictly exceeds the RHS, refuting weighted SDPI. For single-point Fisher information at any $i$-independent product input $X \sim \mathrm{Bern}(1/2)^{\otimes n}$, letting $g(x) = p_C(\delta, x) - \frac{1}{2} \in [-1/2, 1/2]$, Parseval's identity gives $\sum_{i=0}^{n-1} (\partial_{p_i}\mathbb{E}[W_{\mathrm{out}}])^2 = 4\sum_{i=0}^{n-1} \widehat{g}(\{i\})^2 \le 4\|g\|_2^2 \le 1$, which is $O(1)$ rather than $\Omega(n)$. $\square$

## Verification

All computational certificates are generated by `attempts/von-neumann-noisy-circuit-threshold/code/unlayered3/generate_jq_certificates.py` into `code/unlayered3/jq_certificates.json` and independently verified with **zero external dependencies and zero floating-point arithmetic** (`fractions.Fraction` only) by:
```bash
python3 attempts/von-neumann-noisy-circuit-threshold/code/unlayered3/verify_jq_certificates.py
```
Exact verified output (exit code `0`):
- `d1 = 26/625` (`0.0416`), `d2 = 23/125` (`0.184`), `delta = 16429/78125` (`0.2102912 < 0.21132487`),
- `3*eta = 6147303867/6103515625` (`1.0071742656 > 1`),
- `E1 = 0.6714495104 < 1`, `E3 = 0.8538568445 < 1`,
- **13/14 NPN classes (208/256 gates)** + 2 strong coordinates of `tt=25` (**41 `(NPN_rep, fresh_coord)` pairs total**): max exact rational cost $\gamma = 0.9996831481 < 1$ (margin $3.169 \times 10^{-4}$).

## Dead ends

1. **Multi-step / depth-$L$ split-noise peeling on `tt=25` skip-chains:** Proved in Proposition 4a to retain the exact lower bound $2\eta \sum_{t=0}^{L-1}\eta^t + \eta^L = 1$ at $\delta_{\mathrm{ES}}$ for every $L \ge 1$.
2. **Gate-dependent noise splitting $(d_1(u), d_2(u))$ and gate-type potential weights $(w_A(u), w_B(u))$:** Proved in Proposition 4b to cancel identically on pure-`tt=25` circuits, reducing back to $3\eta \le 1$.
3. **Realization-dependent weighted $\chi^2$-divergence $\mathbb{E}_Q[c(Z)L(Z)^2]$ and single-point product-input Fisher information:** Proved in Proposition 4c to fail weighted SDPI at linear order whenever $L(Z') \ne 0$, while single-point Fisher information is capped at $O(1)$ by Parseval's identity.
4. **Smooth $f$-divergences / Mrs. Gerber's Lemma on `1-fresh` `tt=25`:** Every smooth $f$-divergence and nonlinear entropy functional linearizes to Fisher/$\chi^2$ information in the weak-signal ($\epsilon \to 0^+$) regime of the three Proposition 5b test distributions, inheriting the exact same $3\eta$ lower bound.
5. **Unlayered all-256-gates closure remains open solely on `tt=25` with both strong inputs skip-connected:** Closing the final 48/256 gates (`tt=25`) in completely unrestricted unlayered DAGs will require a genuinely global argument (not sequential conditioning on $Z(A', B, I)$) that exploits the fact that the non-fresh strong parents $u_0, u_1$ are themselves $\delta$-noisy gates rather than arbitrary noiseless conditioning variables.

## References

- W. S. Evans and L. J. Schulman, "Signal propagation and noisy circuits," *IEEE Trans. Inform. Theory* 45(7):2367–2373, 1999.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 33, Theorems 33.1–33.2.
- Earlier attempt in this repository: `attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-three-input-contraction.md`.
