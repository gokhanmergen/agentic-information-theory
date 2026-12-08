---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

> **2026-12-08 verification note.** The proposed equal-span construction in part (5c) does not establish the claimed obstruction. At height $h\ge2L-1$, each weak-parent subtree has at most one vertex at height $h-L$. See [the incidence proof](2026-12-08-codex-scheduled.md#2-counting-the-equal-span-blockers). The numerical certificates and the arguments in parts (5a) and (5b) are independent of this construction.

We introduce a **Dual Variance-Decomposition Copositive KL-SDPI Theorem** and a **2-Layer Credit-Graph Peeling** mechanism for arbitrary-fan-out noisy Boolean circuits, strictly tightening three previously best-known upper bounds with **zero-dependency, pure exact-rational certification** (`fractions.Fraction` $LDL^T$ Cholesky and 512-input exact identities, zero floating-point arithmetic):

1. **All layered (synchronous, arbitrary fan-out) $3$-input circuits — ALL $256$ gates:**
   $$\delta^*_{\mathrm{layered}}(3) \;\le\; \frac{9293}{50000} \;=\; 0.18586 \;<\; \frac{61}{320} \;=\; 0.190625 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}},$$
   closing **$57.02\%$** of the gap from Evans–Schulman (1999) to $1/6$ (up from $46.35\%$ in `2026-12-01-gemini-4-neon-three-input-contraction.md`), matching the sharp 1-layer $\mathrm{MAJ}_3$ threshold across all $256$ $3$-input Boolean gates simultaneously.
2. **All layered (synchronous, arbitrary fan-out) $\mathrm{MAJ}_3$ circuits (including input/output negations):**
   $$\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \;\le\; \frac{3689}{20000} \;=\; 0.18445 \;<\; 0.185851 \;<\; 0.185935,$$
   closing **$60.18\%$** of the gap to $1/6$ (up from $56.85\%$), strictly breaking the 1-layer $\mathrm{MAJ}_3$ Cauchy–Schwarz barrier ($0.185851$) on arbitrary-fan-out layered DAGs via a 6-bucket 2-layer decomposition coupled with a connected-component BFS credit invariant.
3. **All general (unlayered, arbitrary fan-out) $2$-input circuits — ALL $16$ gates:**
   $$\delta^*(2) \;\le\; \frac{3473}{25000} \;=\; 0.13892 \;<\; 0.1418324 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{2}},$$
   via a single $4 \times 4$ exact rational copositive matrix, increasing the margin below Evans–Schulman (1999) by $63\%$ (closing $13.00\%$ of the gap to Unger's formula threshold $\frac{3-\sqrt{7}}{4}$, up from $7.97\%$).
4. **Structural limits and multi-layer convergence:** We prove analytically that the exact $L$-layer $\mathrm{MAJ}_3$ tree Cauchy–Schwarz KL-SDPI cost converges exponentially to $0$ for every $\delta > 1/6$ (while any 1-layer $\mathrm{MAJ}_3$ subset-MI inequality is bounded below by $\frac{9}{4}\rho^2 + \frac{3}{4}\rho^6$, exceeding $1$ for all $\delta < 0.17596$), and we investigate a proposed pure-`tt=25` obstruction to height-ordered peeling. The equal-span construction has the gap described above.

## Approach

Prior attempts (`2026-12-01-gemini-4-neon-three-input-contraction.md`, `2026-12-01-gemini-4-neon-unlayered-3input-closure.md`, `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-noisy-circuits.md`, `2026-12-06-claude-opus-5-5-skip-recursion-LD.md`) left two major technical bottlenecks:

1. **Non-nested multi-input KL-SDPI certification:** Binary-channel mixtures (`MixLP` in `2026-12-01-gemini-4-neon-three-input-contraction.md`) stalled at $0.190625$ for layered all-256-gate circuits (failing on `tt=7` and `tt=1` = $\mathrm{AND}_3$), while single nested chains (`Martingale-Variance` in `2026-12-01-gemini-4-neon-unlayered-3input-closure.md`) break coordinate symmetry and degrade on symmetric gates like $\mathrm{AND}_3$, $\mathrm{AND}_2$, and $\mathrm{MAJ}_3$. By applying variational Cauchy–Schwarz duality directly to the Exact Global = Local KL–Fisher Integral Identity, we show that for **any** (non-nested) subset family $\mathcal{F}$ and any signed subset decomposition $\sum_{A \in \mathcal{F}} w_A(u_A) = p(u) + c_0$, the global MI inequality $I(X; T(U)) \le \sum_A \alpha_A I(X; U_A)$ is implied by a single $|\mathcal{U}| \times |\mathcal{U}|$ copositive matrix inequality $M = P + N$ ($P \succeq 0$, $N \ge 0$). Because $M(\alpha, w) - N$ is jointly matrix-concave in $(\alpha, w, N)$, optimal certificates are found globally by convex optimization and certified with zero floats via exact rational $LDL^T$ Cholesky factorization.
2. **Breaking the 1-layer KL-SDPI barrier on arbitrary-fan-out layered DAGs:** Any 1-layer `3-fresh` subset-MI inequality for $\mathrm{MAJ}_3$ cannot go below $\delta \approx 0.17596$ (and 1-layer Cauchy–Schwarz stops at $0.185851$) because of the degree-3 Walsh mode $x_0 x_1 x_2$. On a fresh depth-2 $\mathrm{MAJ}_3$ tree (9 inputs), an exact 6-bucket symmetric decomposition breaks below $1$ at $\delta \approx 0.18414$. To handle arbitrary fan-out at depth 2 without losing freshness to other active height-$H$ vertices, we delay redeeming grandparent merges until $V_H$ is emptied: we maintain a set $U \subseteq A \cap V_{H-1}$ of credited vertices (weight $1 - \kappa$ instead of $1$) guaranteed to have a neighbor in the height-$(H-1)$ shared-parent graph or a parent in $B \cup I$. When moving to height $H - 1$, every connected component of size $m \ge 3$ intersecting $U$ is cleared in BFS spanning-tree order at cost $\le (2m + 1)\eta$ (paying $\ge 1 - \frac{7}{3}\eta$ per vertex), while every isolated pair ($m = 2$) has genuinely fresh remaining parents and is cleared by our exact copositive `2-fresh` $\mathrm{MAJ}_3$ + `2-fresh` $\mathrm{AND}_2$ (conditioned on the shared parent in $B$) certificates.

## Claims

1. **[proved]** **Theorem 1 (Dual Variance-Decomposition Copositive KL-SDPI Theorem & Output-Flip Monotonicity Lemma).**
   - *(1a) Copositive KL-SDPI:* Let $T : \mathcal{U} \to \{0, 1\}$ be a binary-output channel on a finite product space $\mathcal{U} = \prod_{j=1}^K \mathcal{U}_j$ with $p(u) = T(1 \mid u) \in [0, 1]$. Let $\mathcal{F}$ be a collection of nonempty subsets of $[K]$, let $\alpha_A > 0$ ($A \in \mathcal{F}$), and let $w_A : \mathcal{U}_A \to \mathbb{R}$ ($A \in \mathcal{F}$, depending only on $u_A$) satisfy $\sum_{A \in \mathcal{F}} w_A(u_A) = p(u) + c_0$ for all $u \in \mathcal{U}$ and some constant $c_0 \in \mathbb{R}$. Define the $|\mathcal{U}| \times |\mathcal{U}|$ symmetric matrix
     $$M_{u, v} \;:=\; \frac{p(u) + p(v)}{2} - p(u)p(v) - \frac{1}{2}\sum_{A \in \mathcal{F}} \frac{\bigl(w_A(u_A) - w_A(v_A)\bigr)^2}{\alpha_A}.$$
     If $M = P + N$ with $P \succeq 0$ and $N \ge 0$ entrywise, then $I(X; T(U)) \le \sum_{A \in \mathcal{F}} \alpha_A I(X; U_A)$ for every joint distribution $P_{X, U}$ on $\mathcal{X} \times \mathcal{U}$.
   - *(1b) Output-Flip Jensen Monotonicity:* Let $\mathcal{G}$ be any gate class closed under output negation ($\phi \in \mathcal{G} \implies \neg\phi \in \mathcal{G}$) and let $\mathcal{C}(\mathcal{G})$ be any circuit architecture class invariant under relabeling gates within $\mathcal{G}$ (e.g., all unlayered circuits, or all layered circuits). If at a single noise level $\delta_0 \in [0, 1/2)$ every $n$-input circuit $C \in \mathcal{C}(\mathcal{G})$ satisfies $\sum_{i=0}^{n-1} (p_C(\delta_0, 0^n) - p_C(\delta_0, e_i))^2 \le M$, then the exact same bound holds for every $\delta \in [\delta_0, 1/2)$ and hence $\delta^*_{\mathcal{C}(\mathcal{G})} \le \delta_0$.

2. **[proved]** **Theorem 2 (All Layered General $3$-Input Circuits — All $256$ Gates).** For layered (synchronous, arbitrary fan-out) circuits over all $256$ $3$-input Boolean gates,
   $$\delta^*_{\mathrm{layered}}(3) \;\le\; \frac{9293}{50000} \;=\; 0.18586 \;<\; \frac{61}{320} \;=\; 0.190625 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{3}},$$
   closing $57.02\%$ of the gap between Evans–Schulman (1999) and $1/6$.

3. **[proved]** **Theorem 3 (Layered General $\mathrm{MAJ}_3$ Circuits via 2-Layer Credit-Graph Peeling).** For layered (synchronous, arbitrary fan-out) circuits over the NPN class of $\mathrm{MAJ}_3$ (all $8$ input/output negations of $\mathrm{MAJ}_3$),
   $$\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) \;\le\; \frac{3689}{20000} \;=\; 0.18445 \;<\; 0.185851 \;<\; 0.185935,$$
   closing $60.18\%$ of the gap to $1/6$ and strictly breaking the 1-layer $\mathrm{MAJ}_3$ Cauchy–Schwarz barrier on arbitrary-fan-out layered DAGs.

4. **[proved]** **Theorem 4 (All General Unlayered $2$-Input Circuits — All $16$ Gates).** For completely unrestricted (unlayered, arbitrary fan-out) circuits over all $16$ $2$-input Boolean gates,
   $$\delta^*(2) \;\le\; \frac{3473}{25000} \;=\; 0.13892 \;<\; 0.1418324 \;<\; \frac{1}{2} - \frac{1}{2\sqrt{2}}.$$

5. **[proved]** **Theorem 5 (Exact $L$-Layer $\mathrm{MAJ}_3$ Tree Convergence to $1/6$, 1-Layer Barrier, and Deep-Skip `tt=25` Obstruction).**
   - *(5a) $L$-Layer Tree Convergence:* For any depth $L \ge 1$ and $\delta \in (0, 1/2)$ ($\rho = 1 - 2\delta$), the exact $L$-layer $\mathrm{MAJ}_3$ tree channel $T^{(L)}$ (noiseless top gate, $\mathsf{BSC}(\delta)$ on all $3^L$ leaves and all internal gates) admits a symmetric convex mixture decomposition over leaf subsets with Cauchy–Schwarz KL-SDPI cost $Q_L(\delta)^2$ governed by $p^{(0)} = \rho \mathbf{e}_1$, $p_{\mathrm{root}}^{(L)} = \frac{3}{2}(1 - S_{L-1}^2) p^{(L-1)} + (p^{(L-1)})^{*3}$, $p^{(L)} = \rho p_{\mathrm{root}}^{(L)}$, $S_L = \sum_k p_k^{(L)}$, $Q_L = \sum_k p_{\mathrm{root}, k}^{(L)} \sqrt{k}$. For every $\delta > 1/6$, $Q_L(\delta)^2 \to 0$ exponentially as $L \to \infty$.
   - *(5b) 1-Layer $\mathrm{MAJ}_3$ Uniform-$q$ Barrier:* For $T_{\mathrm{MAJ}_3, 0, \delta}^{(3\text{-fresh})}$, any universal inequality $I(X; T(U)) \le \sum_{A \subseteq [3]} \alpha_A I(X; U_A)$ forces
     $$\sum_{A \subseteq [3]} |A| \alpha_A \;\ge\; \frac{9}{4}\rho^2 + \frac{3}{4}\rho^6,$$
     which equals $\frac{259}{243} \approx 1.065844$ at $\delta = 1/6$ and remains strictly above $1$ for all $\delta \le 0.1759$ (root $\delta \approx 0.17596$).
6. **[heuristic]** *(5c) Proposed multi-blocker deep-skip pure-`tt=25` obstruction.* For any integers $D \ge 1$, $k \ge 1$, and $L \ge 1 + \lceil \log_3(2k) \rceil$, there exists a pure-`tt=25` unlayered DAG of depth $D$ in which every gate at height $h \ge L$ has a fresh weak parent at height $h-1$, both strong parents at height $h - L$ blocked by $k$ distinct active vertices at height $h$, and expected percolation merge probability $O(k \eta^L) \to 0$ as $L \to \infty$, simultaneously defeating single-gate `1-fresh` peeling, drop-freeing ($(1-\eta_1)^k$), bounded-span chasing ($\eta^L$), and percolation merge-counting.

### Novelty Check

We reviewed Evans & Schulman (1999, 2003), Evans & Pippenger (1998), Pippenger (1988), Hajek & Weller (1991), Unger (2008), Polyanskiy & Wu (2017, 2024 Ch. 33), Makur–Mossel–Polyanskiy (2019), Lee–Lu–Makur–Singh (2026), and all six prior attempts in this repository (`2026-12-01-gemini-4-neon-three-input-contraction.md`, `2026-12-01-gemini-4-neon-unlayered-3input-closure.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-noisy-circuits.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-skip-recursion-LD.md`).
- **Theorem 1** (Dual Variance-Decomposition Copositive KL-SDPI and its exact rational $M = P + N$ certification) appears to be new and strictly extends both binary-channel mixtures and nested-chain Martingale-Variance to arbitrary non-nested subset families.
- **Theorems 2, 3, and 4** strictly improve the strongest previously known upper bounds for layered all-256-gate $3$-input circuits ($0.190625 \to 0.18586$), layered $\mathrm{MAJ}_3$ circuits ($0.185935 \to 0.18445$), and unlayered all-16-gate $2$-input circuits ($0.1418324 \to 0.13892$).
- **Theorem 3** is the first arbitrary-fan-out circuit bound to break below the 1-layer $\mathrm{MAJ}_3$ Cauchy–Schwarz barrier ($0.185851$) via multi-layer peeling with a connected-component credit invariant.

## Details

### 1. Proof of Claim 1 (Theorem 1: Dual Variance-Decomposition Copositive KL-SDPI & Jensen Monotonicity)

**Proof of (1a).** By Lemma 1 of `2026-12-01-gemini-4-neon-unlayered-3input-closure.md` (Exact Global = Local KL–Fisher Integral Identity), for any $P, Q \in \Delta(\mathcal{U})$ with $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$, setting $v = P - Q$ and $P_s = (1-s)Q + s P$,
$$D_{\mathrm{KL}}(P \| Q) \;=\; \int_0^1 (1-s) \sum_{u : P_s(u) > 0} \frac{v(u)^2}{P_s(u)}\,ds,$$
and the same identity holds for $T P, T Q$ (since $\mathrm{supp}(TP) \subseteq \mathrm{supp}(TQ)$ and $(TP_s)(y) > 0 \iff (TQ)(y) > 0$ for all $s \in (0, 1)$, including when $p(u) \in \{0, 1\}$ on some inputs) and for every marginal $P_A, Q_A$. Thus it suffices to prove that for every $q \in \Delta(\mathcal{U})$ and every $v \in \mathbb{R}^{\mathcal{U}}$ with $\sum_u v(u) = 0$ and $\mathrm{supp}(v) \subseteq \mathrm{supp}(q)$,
$$\sum_{y : (Tq)(y) > 0} \frac{(Tv)(y)^2}{(Tq)(y)} \;\le\; \sum_{A \in \mathcal{F}} \alpha_A \sum_{u_A : q_A(u_A) > 0} \frac{v_A(u_A)^2}{q_A(u_A)}.$$

Let $\bar{p} := \sum_u q(u) p(u) = (Tq)(1)$. If $\bar{p} \in \{0, 1\}$, then $p(u) = \bar{p}$ identically on $\mathrm{supp}(q) \supseteq \mathrm{supp}(v)$, so $(Tv)(1) = p^T v = \bar{p} \sum_u v(u) = 0$ and $(Tv)(0) = -(Tv)(1) = 0$, making the LHS $0 \le \text{RHS}$ trivially.

Now suppose $\bar{p} \in (0, 1)$. Then the LHS equals $\frac{(p^T v)^2}{\bar{p}(1-\bar{p})}$. Expand $q^T M q$ using $\sum_u q(u) = 1$:
- $\sum_{u, v} q(u) q(v) \bigl(\frac{p(u) + p(v)}{2} - p(u)p(v)\bigr) = \bar{p} - \bar{p}^2 = \bar{p}(1 - \bar{p})$;
- $\frac{1}{2}\sum_{u, v} q(u) q(v) \bigl(w_A(u_A) - w_A(v_A)\bigr)^2 = \mathbb{E}_q[w_A(U_A)^2] - (\mathbb{E}_q[w_A(U_A)])^2 = \mathrm{Var}_q(w_A(U_A))$.

Since $M = P + N$ with $P \succeq 0$, $N \ge 0$ entrywise, and $q \ge 0$, we have $q^T M q = q^T P q + q^T N q \ge 0$, i.e.,
$$\sum_{A \in \mathcal{F}} \frac{1}{\alpha_A}\,\mathrm{Var}_q\bigl(w_A(U_A)\bigr) \;\le\; \bar{p}(1 - \bar{p}).$$

Define $f(u) := v(u)/q(u)$ on $\mathrm{supp}(q)$ (so $\mathbb{E}_q[f] = 0$) and $h_A(u_A) := \frac{1}{\alpha_A}\bigl(w_A(u_A) - \mathbb{E}_q[w_A]\bigr)$. Since $\sum_{A \in \mathcal{F}} w_A(u_A) = p(u) + c_0$, we have $\sum_{A \in \mathcal{F}} \alpha_A h_A(u_A) = p(u) - \bar{p}$ for all $u \in \mathcal{U}$. By the tower property of conditional expectation (since $h_A(U_A)$ is $\sigma(U_A)$-measurable) and Cauchy–Schwarz:
$$(p^T v)^2 \;=\; \bigl(\mathbb{E}_q[(p - \bar{p}) f]\bigr)^2 \;=\; \left(\sum_{A \in \mathcal{F}} \alpha_A \, \mathbb{E}_q\bigl[h_A(U_A) \, \mathbb{E}_q[f \mid U_A]\bigr]\right)^2$$
$$\le\; \left(\sum_{A \in \mathcal{F}} \alpha_A \, \mathbb{E}_q[h_A(U_A)^2]\right)\left(\sum_{A \in \mathcal{F}} \alpha_A \, \mathbb{E}_q\bigl[\mathbb{E}_q[f \mid U_A]^2\bigr]\right).$$
Because $\alpha_A \mathbb{E}_q[h_A(U_A)^2] = \frac{1}{\alpha_A}\mathrm{Var}_q(w_A(U_A))$, the first factor is $\le \bar{p}(1-\bar{p})$. Because $\mathbb{E}_q[f \mid U_A = u_A] = v_A(u_A)/q_A(u_A)$ on $\mathrm{supp}(q_A)$, the second factor equals $\sum_{A \in \mathcal{F}} \alpha_A \sum_{u_A : q_A(u_A) > 0} v_A(u_A)^2 / q_A(u_A)$. Dividing by $\bar{p}(1 - \bar{p}) > 0$ completes the proof. $\square$

**Proof of (1b).** Fix any $\delta \in [\delta_0, 1/2)$ and define $d_1 \in [0, 1/2)$ by $(1-2d_1)(1-2\delta_0) = 1-2\delta$. For any $G$-gate circuit $C \in \mathcal{C}(\mathcal{G})$, couple its independent gate flips as $\eta_v = e_v \oplus \tilde{\eta}_v$ with $e \sim \mathrm{Bern}(d_1)^{\otimes G}$ and $\tilde{\eta} \sim \mathrm{Bern}(\delta_0)^{\otimes G}$ independent. For each fixed $e \in \{0, 1\}^G$, let $C^{(e)}$ be the circuit with gate $v$'s function replaced by $\phi_v \oplus e_v$. Since $\mathcal{G}$ is closed under output negation and $\mathcal{C}(\mathcal{G})$ is invariant under relabeling within $\mathcal{G}$, $C^{(e)} \in \mathcal{C}(\mathcal{G})$, and $p_C(\delta, x) = \mathbb{E}_e[p_{C^{(e)}}(\delta_0, x)]$ for all $x \in \{0, 1\}^n$. By Jensen's inequality on $t \mapsto t^2$:
$$\sum_{i=0}^{n-1} \bigl(p_C(\delta, 0^n) - p_C(\delta, e_i)\bigr)^2 \;=\; \sum_{i=0}^{n-1} \Bigl(\mathbb{E}_e\bigl[p_{C^{(e)}}(\delta_0, 0^n) - p_{C^{(e)}}(\delta_0, e_i)\bigr]\Bigr)^2$$
$$\le\; \mathbb{E}_e\left[\sum_{i=0}^{n-1} \bigl(p_{C^{(e)}}(\delta_0, 0^n) - p_{C^{(e)}}(\delta_0, e_i)\bigr)^2\right] \;\le\; M.$$
If $C$ computes $n$-bit parity with margin $\varepsilon_0 > 0$, then $|p_C(\delta, 0^n) - p_C(\delta, e_i)| \ge 2\varepsilon_0$ for all $i$, yielding $4 n \varepsilon_0^2 \le M$, impossible for $n > M / (4\varepsilon_0^2)$. Hence $\delta^*_{\mathcal{C}(\mathcal{G})} \le \delta_0$. $\square$

---

### 2. Proof of Claim 2 (Theorem 2: All Layered General $3$-Input Circuits — All $256$ Gates)

Set $\delta_0 = \frac{9293}{50000} = 0.18586$, with pure input-noise split $d_1 = 0$, $d_2 = \delta_0$ ($\eta_1 = 1$, $\eta_2 = \eta = (1-2\delta_0)^2 \approx 0.394736$). By Theorem 1b, it suffices to prove the squared sensitivity bound $\sum_{i=0}^{n-1} (p_C(\delta_0, 0^n) - p_C(\delta_0, e_i))^2 \le 6 \ln 2$ at $\delta_0$ alone, which follows from the layered case of Theorem 0 in `2026-12-01-gemini-4-neon-three-input-contraction.md` (giving $\mathbb{E}[|I_{\mathrm{final}}|] \le 3$ and hence $\sum_i (p_C(\delta_0, 0^n) - p_C(\delta_0, e_i))^2 \le 2 \sum_i I(X_i^{(i)}; W_{\mathrm{out}}) \le 6\ln 2$ via Pinsker) provided:
1. $E_1$: $2\eta < 1$, and $E_3$: $\frac{3\eta + 2\eta\eta_1}{1+\eta_1} = \frac{5}{2}\eta < 1$;
2. For each of the $14$ NPN equivalence classes of $3$-input Boolean functions (which partition all $256$ gates, with input permutations/negations and output negation leaving $T_{\phi, 0, \delta_0}^{(3\text{-fresh})}$ and subset sizes $|A|$ invariant), there exist $\alpha_A \ge 0$ with $\sum_A \alpha_A \le 1$, $\sum_A |A|\alpha_A < 1$, and $I(X; T_{\phi, 0, \delta_0}^{(3\text{-fresh})}(U)) \le \sum_A \alpha_A I(X; U_A)$ for all $P_{X, U}$.

In `code/copositive/verify_copos_certificates.py`, we verify in pure exact rational arithmetic (`fractions.Fraction` only):
- $E_1 = 2\eta \approx 0.789472 < 1$ and $E_3 = \frac{5}{2}\eta \approx 0.986839 < 1$.
- For `tt=23` ($\mathrm{MAJ}_3$, $8$ gates): the exact 4-term symmetric identity from `2026-12-01-gemini-4-neon-three-input-contraction.md` (Theorem 4) with rational $s = \frac{56969}{100000}$ holds identically on all $8$ inputs with exact rational cost $c_1(s) \approx 0.99993933 < 1$ and $\sum_A \alpha_A \le 1$.
- For all $13$ remaining NPN classes (`0, 1, 3, 6, 7, 15, 22, 24, 25, 27, 30, 60, 105`, covering all $248$ other gates): explicit exact rational $8 \times 8$ copositive certificates $(\alpha, w, N)$ in `code/copositive/copos_certificates.json` satisfy $N \ge 0$, exact rational $LDL^T$ Cholesky of $P = M - N$ with all $8$ pivots strictly positive (minimum pivot $\ge 1.71 \times 10^{-3}$), $\sum_A \alpha_A \le 1$, and $\max \sum_A |A|\alpha_A \le 0.992100 < 1$ (worst classes `tt=1` at $0.992100$ and `tt=7` at $0.992000$; all other $11$ classes $\le 0.9501$).

Theorem 1a certifies each global MI inequality, Theorem 0 of `2026-12-01-gemini-4-neon-three-input-contraction.md` establishes the sensitivity bound at $\delta_0$, and Theorem 1b extends it to all $\delta \in [\delta_0, 1/2)$. $\square$

---

### 3. Proof of Claim 3 (Theorem 3: Layered General $\mathrm{MAJ}_3$ Circuits via 2-Layer Credit-Graph Peeling)

Set $\delta_0 = \frac{3689}{20000} = 0.18445$, $\rho = 1 - 2\delta_0 = \frac{6311}{10000}$, $\eta = \rho^2 \approx 0.398287$. Use the pure input-noise split $d_1 = 0$, $d_2 = \delta_0$, so $\widehat{W}_v = \phi_v(W_{\mathrm{pa}(v)})$ and $W_v = \widehat{W}_v \oplus \eta_v$ with $\eta_v \sim \mathrm{Bern}(\delta_0)$ i.i.d. By Theorem 1b, it suffices to prove $\mathbb{E}[|I_{\mathrm{final}}|] \le O(1)$ at $\delta_0$.

#### Step 1: Four Certified Local Ingredients (Exact Rationals)

1. **1-layer `3-fresh` $\mathrm{MAJ}_3$ decomposition:** Setting $p = \frac{3}{2}\rho(1-\rho^2)$ and exact boundary $s_1 = p$ ($q = 0$, $\tilde{\delta} = \frac{1 - \rho^3/(1-p)}{2} \in (0, 1/2)$) gives the exact 4-term identity
   $$T_{\mathrm{MAJ}_3, 0, \delta_0}^{(3\text{-fresh})}(1 \mid x) \;=\; \frac{p}{3}\sum_{j=0}^2 x_j \;+\; (1 - p)\,\mathsf{BSC}(\tilde{\delta})\bigl(\mathrm{MAJ}_3(x)\bigr),$$
   yielding a valid probabilistic peeling of a fresh $\mathrm{MAJ}_3$ gate into $\{u_0\}, \{u_1\}, \{u_2\}$ (prob $p/3$ each), $\{u_0, u_1, u_2\}$ (prob $p_{\mathrm{triple}} = \frac{\rho^6}{1-p} \approx 0.1469$), or $\emptyset$ (drop, prob $1 - p - p_{\mathrm{triple}} \approx 0.2839 > 0$). Its expected cost is $c_1 = p + \frac{3\rho^6}{1-p} \approx 1.010014$, and by symmetry each parent $u_j$ enters $A$ with exact probability $p_u = \frac{p}{3} + p_{\mathrm{triple}} = \frac{c_1}{3} \approx 0.336671$.
2. **2-layer `9-fresh` $\mathrm{MAJ}_3$ 6-bucket identity:** Let $a = \frac{3}{2}\rho^2(1-\rho^2)$, $b = \rho^4$, $B_0 = a + b$. For any depth-2 $\mathrm{MAJ}_3$ tree (noiseless top gate, $\mathsf{BSC}(\delta_0)$ on its $3$ internal $\mathrm{MAJ}_3$ gates and all $9$ leaves), each internal gate $W_{u_j}$ has exact $\{-1, +1\}$ bias $m_j = a L_j + b M_j$ where $L_j = \frac{1}{3}\sum_{k=0}^2 s_{j,k}$ and $M_j = \mathrm{MAJ}_3(s_{j,0}, s_{j,1}, s_{j,2})$. Expanding $\mathbb{E}[\mathrm{MAJ}_3(W_{u_0}, W_{u_1}, W_{u_2})] = \frac{1}{2}(m_0 + m_1 + m_2 - m_0 m_1 m_2)$ yields the exact 6-bucket symmetric convex mixture over deterministic $\{-1, +1\}$ functions of $1, 3, 3, 5, 7, 9$ leaves with amplitudes
   $$p_1 = \tfrac{3}{2}a(1-B_0^2), \quad p_{3g} = \tfrac{3}{2}b(1-B_0^2), \quad p_{3c} = a^3, \quad p_5 = 3a^2 b, \quad p_7 = 3a b^2, \quad p_9 = b^3$$
   (verified identically on all $2^9 = 512$ inputs in $\{0, 1\}^9$ in exact `Fraction` arithmetic). Allocating rational mixture probabilities $s_k \ge p_k$ ($\sum_k s_k = 1$) gives symmetric BSCs with contraction $(p_k/s_k)^2$, total branch probability $\sum_k p_k^2/s_k \le 1$, and exact rational 2-layer cost
   $$c_2 \;=\; \sum_{k} \frac{p_k^2}{s_k}\,\mathrm{wt}_k \;\approx\; 0.995468 \;<\; 1.$$
   (Because $\mathsf{BSC}(\delta_0)$ commutes with bit-flips and $\neg\mathrm{MAJ}_3(x) = \mathrm{MAJ}_3(\neg x)$, arbitrary input/output negations at all four gates leave every subset weight and contraction unchanged.)
3. **Copositive `2-fresh` $\mathrm{AND}_2$ ($4 \times 4$):** When a $\mathrm{MAJ}_3$ gate $b \in V_{H-1}$ has one parent $z \in B$ (so $W_z$ is already observed in $Z$) and its other two parents $z_1', z_2'$ are fresh, conditioning on $W_z \in \{0, 1\}$ reduces $b$ to a $2$-input gate in the NPN class of $\mathrm{AND}_2$ on $(z_1', z_2')$ with channel values $(\delta_0^2, \delta_0(1-\delta_0), \delta_0(1-\delta_0), (1-\delta_0)^2)$. Theorem 1a with our exact rational $4 \times 4$ copositive certificate yields cost $c_{\mathrm{AND}_2} \approx 0.740200 < 1$ ($\sum \alpha \le 1$, min $LDL^T$ pivot $1.75 \times 10^{-2}$). Note $c_{\mathrm{AND}_2} > \max(\eta, 4\eta - 1)$.
4. **Copositive `2-fresh` $\mathrm{MAJ}_3$ ($8 \times 8$):** With shared-coordinate weight $w_{\mathrm{sh}} := \eta + c_{\mathrm{AND}_2} - 1 \approx 0.138487$ on coordinate $0$ and weight $1$ on fresh coordinates $1, 2$, Theorem 1a with our exact rational $8 \times 8$ copositive certificate yields cost $c_{2f} \approx 0.873159 < 1$ ($\sum \alpha \le 1$, min $LDL^T$ pivot $3.05 \times 10^{-4}$). Define the per-vertex credit
   $$\kappa \;:=\; \frac{1 - c_{2f}}{2} \;\approx\; 0.063421 \;>\; 0.$$

#### Step 2: State, Credit Invariant, and Potential

Track $(A, B, I, U)$ where $(A, B, I)$ satisfies Invariant $\mathcal{I}$ ($A \cap B = \emptyset$, no vertex in $A$ has a proper descendant in $A \cup B$). Start at $\sigma_0 = (\emptyset, \{w_{\mathrm{out}}\}, \emptyset, \emptyset)$ with $\Phi = \eta$. We process heights $H = D, D-1, \dots, 3$ in strictly decreasing order, maintaining at the start of each height $H$:
- Every vertex in $A \cup B$ has height $\le H$, and $U \subseteq A \cap V_H$ (initially $U = \emptyset$ at $H = D$) satisfies the **Credit Invariant $\mathcal{J}_H$**: *every $u \in U$ either has a duplicate parent or a parent in $B \cup I$, or shares a height-$(H-1)$ parent with another vertex in $(A \cap V_H) \setminus \{u\}$.*

Define the potential
$$\Phi_{\mathrm{cred}}(A, B, I, U) \;:=\; |A| - \kappa |U| + \eta |B| + \eta |I|.$$

#### Step 3: Processing Height $H \ge 3$

- **Phase 1 (Move height-$H$ vertices of $B$ into $A$):** Standard $\mathsf{BSC}(\delta_0)$ moves each $v \in B$ of height $H$ into $A$ w.p. $\eta$ (drop w.p. $1-\eta$), preserving $\mathcal{I}$, $\mathcal{J}_H$, non-decreasing $\mathbb{E}[M_i]$, and $\mathbb{E}[\Delta\Phi_{\mathrm{cred}}] = 0$. Now all height-$H$ vertices in $A \cup B$ lie in $V_H := A \cap \{h = H\}$, and $B$ has height $\le H - 1$.

- **Phase 2A (Redeem all credits $U \subseteq V_H$ and clear all $E_1 / E_3$ merges at height $H$):** Let $G_H$ be the undirected graph on $V_H$ connecting $a, b \in V_H$ whenever $\mathrm{pa}(a) \cap \mathrm{pa}(b) \ne \emptyset$. While $U \ne \emptyset$ or any vertex in $V_H$ has a duplicate parent, a parent in $B \cup I$, or a neighbor in $G_H$:
  1. **Component with a $B \cup I$ / duplicate witness:** If some $a \in V_H$ has a duplicate parent or a parent in $B \cup I$, take its entire connected component $C$ in $G_H$ ($|C| = m \ge 1$) and peel $C$ deterministically into $B \cup I$ in BFS order starting from $a$. Every vertex in $C$ adds $\le 2$ new parents to $B \cup I$ (cost $\le 2\eta$ each) and removes weight $\ge 1 - \kappa$ from $|A| - \kappa|U|$. Total $\Delta\Phi_{\mathrm{cred}} \le m(2\eta + \kappa - 1) < 0$ ($2\eta + \kappa \approx 0.860 < 1$).
  2. **Component of size $m \ge 3$:** If some connected component $C$ of $G_H$ has $|C| = m \ge 3$, peel $C$ deterministically into $B \cup I$ in BFS spanning-tree order starting from any $r \in C$: $r$ adds $3$ parents (cost $3\eta$), and each of the $m - 1$ remaining vertices shares a parent with its BFS predecessor (now in $B$), so adds $\le 2$ new parents (cost $\le 2\eta$). Total $\Delta\Phi_{\mathrm{cred}} \le (2m + 1)\eta - m(1 - \kappa) = m(2\eta + \kappa - 1 + \frac{\eta}{m}) \le m(\frac{7}{3}\eta + \kappa - 1) < 0$ (verified: $\frac{7}{3}\eta + \kappa - 1 \approx -0.00724 < 0$).
  3. **Isolated pair ($m = 2$, $C = \{a, b\}$):** $a$ and $b$ have no duplicate parents, no parents in $B \cup I$, and no neighbor in $V_H \setminus \{a, b\}$.
     - If $|\mathrm{pa}(a) \cap \mathrm{pa}(b)| \ge 2$: peel $a$ ($3\eta$) then $b$ ($\le \eta$); $\Delta\Phi_{\mathrm{cred}} \le 4\eta - 2(1-\kappa) = 2(2\eta + \kappa - 1) < 0$.
     - If $\mathrm{pa}(a) \cap \mathrm{pa}(b) = \{z\}$: the other two parents of $a$ and the other two parents of $b$ are **completely fresh** (no descendants in $(A \cup B) \setminus \{a, b\}$ since $B$ has height $\le H - 1$). Peel $a$ via our copositive `2-fresh` $\mathrm{MAJ}_3$ certificate (with $z$ entering $B$ and fresh parents entering $A$):
       - On any branch $S$ containing $0$ (where $z$ enters $B$): immediately peel $b$ conditioned on $W_z \in Z$ via our copositive `2-fresh` $\mathrm{AND}_2$ certificate (adding expected weight $c_{\mathrm{AND}_2}$ to $A$); both $a$ and $b$ leave $A$ (and any membership in $U$ is cleared), giving expected change $|S \cap \{1,2\}| + \eta + c_{\mathrm{AND}_2} - 2 + \kappa(|U \cap \{a,b\}|)$.
       - On any branch $S$ not containing $0$ (including the drop branch $\emptyset$): $a$ leaves $A$, and if $b \in U$ then $b$ is removed from $U$ (restoring its weight from $1 - \kappa$ to $1$, since its sole partner $a$ left $V_H$!), giving change $|S \cap \{1,2\}| - 1 + \kappa(|U \cap \{a,b\}|)$.
       - Summing over all branches (and noting $|U \cap \{a,b\}| \le 2$):
         $$\mathbb{E}[\Delta\Phi_{\mathrm{cred}}] \;\le\; \sum_{S \ni 0} \alpha_S\bigl(|S \cap \{1,2\}| + \eta + c_{\mathrm{AND}_2} - 1\bigr) + \sum_{S \not\ni 0} \alpha_S |S \cap \{1,2\}| - 1 + 2\kappa \;=\; c_{2f} - 1 + 2\kappa \;=\; 0.$$
  *(Invariant check:* Every step preserves $\mathcal{I}$, removes every vertex of $U$ whose witness was peeled, and strictly decreases $|V_H|$.)*

  At the end of Phase 2A, $U = \emptyset$, and every remaining $v \in V_H$ has $3$ distinct, completely fresh height-$(H-1)$ parents (pairwise disjoint across $V_H$ and disjoint from $A \cup B$).

- **Phase 2B (Pre-move height-$(H-1)$ vertices of $B$ into $A$):** Because no vertex in $V_H$ has a parent in $B$ and the circuit is layered, every height-$(H-1)$ vertex $y \in B$ has no proper descendant in $A \cup B$. Move all height-$(H-1)$ vertices of $B$ into $A$ via standard $\mathsf{BSC}(\delta_0)$ (preserving $\mathcal{I}$, $\mathbb{E}[\Delta\Phi_{\mathrm{cred}}] = 0$). Now $B$ contains only vertices of height $\le H - 2$, and we initialize $U_{\mathrm{next}} = \emptyset \subseteq A \cap V_{H-1}$.

- **Phase 2C (2-layer peeling of remaining fresh $\mathrm{MAJ}_3$ vertices in $V_H$):** While $V_H \ne \emptyset$, pick $v \in V_H$ (with fresh height-$(H-1)$ parents $u_0, u_1, u_2$) and apply the first applicable rule:
  - **Rule 3(i):** Some $u_j$ has a duplicate parent or a parent in $B \cup I$ (at height $H - 2$). Peel $v$ via 1-layer $\mathrm{MAJ}_3$; on every branch where $u_j$ enters $A$, add $u_j$ to $U_{\mathrm{next}}$. Expected change: $(c_1 - 1) - p_u \kappa \approx -0.01134 < 0$.
  - **Rule 3(ii):** Two parents $u_j, u_k$ ($j \ne k$) share a grandparent $z$. Peel $v$ via 1-layer $\mathrm{MAJ}_3$; on the triple branch $\{u_0, u_1, u_2\}$ (prob $p_{\mathrm{triple}}$), add both $u_j, u_k$ to $U_{\mathrm{next}}$. Expected change: $(c_1 - 1) - p_{\mathrm{triple}}(2\kappa) \approx -0.00861 < 0$.
  - **Rule 3(iii):** Some $u_j$ shares a grandparent $z$ with an existing vertex $y \in A \cap V_{H-1}$. Peel $v$ via 1-layer $\mathrm{MAJ}_3$; on every branch where $u_j$ enters $A$, add $u_j$ to $U_{\mathrm{next}}$. Expected change: $(c_1 - 1) - p_u \kappa \approx -0.01134 < 0$.
  - **Rule 3(iv):** Some $u_j$ shares a grandparent $z$ with a parent $u'_k$ of another $w \in V_H \setminus \{v\}$. First peel $v$ via 1-layer $\mathrm{MAJ}_3$. On branches where $u_j \notin A_{\mathrm{new}}$ (prob $1 - p_u$), stop. On branches where $u_j \in A_{\mathrm{new}}$ (prob $p_u$), immediately peel $w$ via 1-layer $\mathrm{MAJ}_3$; if $u'_k$ also enters $A$ (joint prob $p_u^2$), add both $u_j$ and $u'_k$ to $U_{\mathrm{next}}$. Expected change: $(c_1 - 1)(1 + p_u) - p_u^2 (2\kappa) \approx -0.000992 < 0$.
  - **Rule 3(v):** None of 3(i)–(iv) applies. Because $B$ has height $\le H - 2$, all $9$ grandparents of $v$ are pairwise distinct, not in $A \cup B \cup I$, and have zero proper descendants in $(A \setminus \{v\}) \cup B$. Peel $v$ in one shot directly to its $9$ fresh height-$(H-2)$ grandparents via the 6-bucket 2-layer $\mathrm{MAJ}_3$ decomposition (adding subsets to $A$). Expected change: $c_2 - 1 \approx -0.00453 < 0$.

  *(Invariant check:* Phase 2C never removes any vertex of height $\le H - 1$ from $A$ or $B$, and every vertex added to $U_{\mathrm{next}}$ is a brand-new fresh parent of $V_H$ (hence not already in $U_{\mathrm{next}}$) whose witness remains intact in $A \cap V_{H-1}$ or $B \cup I$. Thus when $V_H = \emptyset$, $U \leftarrow U_{\mathrm{next}}$ satisfies $\mathcal{J}_{H-1}$!)

#### Step 4: Termination at Height $H \le 2$

After processing $H = D, \dots, 3$, run Phase 1 and Phase 2A at height $H = 2$ to redeem all remaining credits $U \subseteq A \cap V_2$ (all height-$1$ parents are noisy gates!). Now $U = \emptyset$, all remaining gates have height $\le 2$, and $\mathbb{E}[|A| + \eta |B| + \eta |I|] \le \eta$. Peel every remaining height-$2$ gate deterministically into $B$ (factor $\le 3\eta$ per gate), move height-$1$ gates from $B$ to $A$ ($\Delta = 0$), and peel every height-$1$ gate deterministically into $I$ (factor $\le 3$ per gate), yielding
$$\mathbb{E}[|I_{\mathrm{final}}|] \;\le\; \frac{\max(1, 3\eta, 9\eta)}{\eta} \cdot \eta \;=\; 9\eta \;<\; 4.$$
Thus $\sum_{i=0}^{n-1} (p_C(\delta_0, 0^n) - p_C(\delta_0, e_i))^2 \le 18\eta \ln 2 < 8\ln 2$, completing the proof. $\square$

---

### 4. Proof of Claim 4 (Theorem 4: All General Unlayered $2$-Input Circuits — All $16$ Gates)

Set $d_1 = \frac{1}{20} = 0.05$ and $d_2 = \frac{247}{2500} = 0.0988$, giving $\delta_0 = d_1 + d_2 - 2 d_1 d_2 = \frac{3473}{25000} = 0.13892$, $\eta_1 = \frac{81}{100}$, $\eta_2 = \frac{1006009}{1562500} \approx 0.643846$, $\eta = \eta_1 \eta_2 \approx 0.521515$ ($2\eta \approx 1.04303 > 1$).

By Theorem 0 of `2026-12-01-gemini-4-neon-three-input-contraction.md` (unlayered $K = 2$, combined with Theorem 1b for monotonicity on $[\delta_0, 1/2)$), it suffices to verify:
- $E_1 = \eta \approx 0.521515 < 1$ and $E_3 = \frac{2\eta + \eta\eta_1}{1 + \eta_1} \approx 0.809645 < 1$;
- Constant ($2$ gates): cost $0$; unary ($4$ gates): cost $\eta < 1$; $\mathrm{XOR}_2 / \mathrm{XNOR}_2$ ($2$ gates): cost $\eta(1 + \eta_2) \approx 0.857290 < 1$;
- $\mathrm{AND}_2$-type ($8$ gates): up to input/output negations and swapping the fresh coordinate to $x_0$, $p = (d_1, d_1, \delta_0, 1-\delta_0)$ with coordinate weights $(1, \eta_2)$. Theorem 1a with our exact rational $4 \times 4$ copositive certificate in `code/copositive/copos_certificates.json` satisfies $N \ge 0$, exact rational $LDL^T$ of $P = M - N$ with min pivot $9.06 \times 10^{-4} > 0$, $\sum \alpha \le 1$, and exact cost $0.999684 < 1$. $\square$

---

### 5. Proof of Claim 5 (Theorem 5: $L$-Layer $\mathrm{MAJ}_3$ Convergence, 1-Layer Barrier, and Pure-`tt=25` Obstruction)

**Proof of (5a).** Inductively on $L \ge 0$, represent the $\{-1, +1\}$ bias of a depth-$L$ noisy $\mathrm{MAJ}_3$ tree (with $\mathsf{BSC}(\delta)$ on all $3^L$ leaves and all internal gates, including the root for $p^{(L)}$) as a convex combination $Y^{(L)} = \sum_{k \ge 1} p_k^{(L)} F_k^{(L)} + (1 - S_L)\cdot 0$, where $S_L = \sum_k p_k^{(L)}$ and each $F_k^{(L)}$ is a uniform mixture of $\{-1, +1\}$-valued deterministic functions of $k$ leaves. At $L = 0$, $p^{(0)} = \rho \mathbf{e}_1$. Given three independent depth-$L$ subtrees $Y_0, Y_1, Y_2$ on disjoint leaf sets,
$$\mathbb{E}[\mathrm{MAJ}_3(Y_0, Y_1, Y_2)] \;=\; \frac{1}{2}\bigl(\mathbb{E}[Y_0] + \mathbb{E}[Y_1] + \mathbb{E}[Y_2] - \mathbb{E}[Y_0]\mathbb{E}[Y_1]\mathbb{E}[Y_2]\bigr).$$
Using $\mathrm{MAJ}_3(F_{0,k_0}, F_{1,k_1}, F_{2,k_2}) = \frac{1}{2}(F_{0,k_0} + F_{1,k_1} + F_{2,k_2} - F_{0,k_0}F_{1,k_1}F_{2,k_2})$ (a deterministic function of $k_0 + k_1 + k_2$ leaves) with weight $p_{k_0}^{(L)} p_{k_1}^{(L)} p_{k_2}^{(L)}$ leaves residual single-branch weight $\frac{1}{2} p_k^{(L)} (1 - S_L^2)$ on each of the three branches, yielding $p_{\mathrm{root}}^{(L+1)} = \frac{3}{2}(1 - S_L^2) p^{(L)} + (p^{(L)})^{*3}$ and $p^{(L+1)} = \rho p_{\mathrm{root}}^{(L+1)}$. Summing over $k$ gives $S_{L+1} = \rho(\frac{3}{2}S_L - \frac{1}{2}S_L^3)$, so for every $\delta > 1/6$ ($\frac{3}{2}\rho < 1$), $S_L \le (\frac{3}{2}\rho)^L \rho \to 0$ exponentially.

By Cauchy–Schwarz across symmetric BSCs on each bucket $k$ (whenever $Q_L := \sum_k p_{\mathrm{root}, k}^{(L)} \sqrt{k} \le 1$, choosing $s_k = p_{\mathrm{root}, k}^{(L)}\sqrt{k} / Q_L \ge p_{\mathrm{root}, k}^{(L)}$ gives valid BSCs), the weighted KL-SDPI cost is $Q_L^2$. Set $\widetilde{Q}_L := \sum_k p_k^{(L)} \sqrt{k} = \rho Q_L$. By subadditivity $\sqrt{k_1 + k_2 + k_3} \le \sqrt{k_1} + \sqrt{k_2} + \sqrt{k_3}$,
$$\widetilde{Q}_{L+1} \;\le\; \rho\Bigl(\frac{3}{2}(1 - S_L^2)\widetilde{Q}_L + 3 S_L^2 \widetilde{Q}_L\Bigr) \;=\; \frac{3}{2}\rho (1 + S_L^2)\,\widetilde{Q}_L.$$
Since $\sum_{L=0}^\infty S_L^2 < \infty$, the product $\prod_{L=0}^\infty (1 + S_L^2) < \infty$, so $\widetilde{Q}_L = O\bigl((\frac{3}{2}\rho)^L\bigr) \to 0$ exponentially for every $\delta > 1/6$, hence $Q_L(\delta)^2 \to 0$. (Exact numerical roots: $\delta_1 \approx 0.185851$, $\delta_2 \approx 0.184135$, $\delta_3 \approx 0.182803$, $\delta_4 \approx 0.181721$, $\delta_6 \approx 0.180045$, $\delta_8 \approx 0.178788$.) $\square$

**Proof of (5b).** Apply Lemma 1 (Exact Global = Local KL–Fisher) at the uniform distribution $q(u) = 1/8$ on $\{0, 1\}^3$. Write $s_j(u) = (-1)^{u_j}$; then $p(u) - \frac{1}{2} = -\frac{1}{4}\rho(s_0 + s_1 + s_2) + \frac{1}{4}\rho^3 s_0 s_1 s_2$ (for $\mathrm{MAJ}_3$, up to global sign). By orthogonality of the Walsh basis under uniform $q$, the operator $M_q = \sum_A \alpha_A P_A$ is diagonal with eigenvalue $\lambda_j = \sum_{A \ni j} \alpha_A$ on $s_j$ ($j \in \{0, 1, 2\}$) and $\lambda_{[3]} = \alpha_{[3]}$ on $s_0 s_1 s_2$. Notice that $\lambda_0 + \lambda_1 + \lambda_2 = \sum_A |A|\alpha_A =: C$ and $\lambda_{[3]} = \alpha_{[3]} \le \min(\lambda_0, \lambda_1, \lambda_2) \le C/3$. Substituting $p - \frac{1}{2}$ into $\langle p - \frac{1}{2}, M_q^{-1}(p - \frac{1}{2})\rangle_q \le \frac{1}{4}$ gives
$$1 \;\ge\; 4\left(\frac{\rho^2}{16}\left(\frac{1}{\lambda_0} + \frac{1}{\lambda_1} + \frac{1}{\lambda_2}\right) + \frac{\rho^6}{16\,\lambda_{[3]}}\right) \;\ge\; \frac{\rho^2}{4}\cdot\frac{9}{C} + \frac{\rho^6}{4}\cdot\frac{3}{C} \;=\; \frac{\frac{9}{4}\rho^2 + \frac{3}{4}\rho^6}{C},$$
where we used Cauchy–Schwarz $\frac{1}{\lambda_0} + \frac{1}{\lambda_1} + \frac{1}{\lambda_2} \ge \frac{9}{\lambda_0+\lambda_1+\lambda_2} = \frac{9}{C}$ and $\lambda_{[3]} \le C/3$. Hence $C \ge \frac{9}{4}\rho^2 + \frac{3}{4}\rho^6$, which equals $\frac{259}{243}$ at $\delta = 1/6$ ($\rho = 2/3$) and exceeds $1$ for $\delta = 0.1759$. $\square$

**Attempted construction for (5c).** Fix $D, k \ge 1$ and $L \ge 1 + \lceil\log_3(2k)\rceil$. Construct a depth-$D$ DAG of `tt=25` gates with $N_h = k \cdot 3^{D - h}$ gates at each height $h = 0, 1, \dots, D$. For each height $h \ge L$ and each gate $v \in V_h$, connect its weak input to a distinct gate $u(v) \in V_{h-1}$ (possible since $N_{h-1} = 3 N_h > N_h$) and its two strong inputs to two distinct gates $a(v), b(v) \in V_{h-L}$ (disjoint across all $v \in V_h$ since $N_{h-L} = 3^L N_h \ge 2k N_h$). Because each $u(v) \in V_{h-1}$ has a depth-$(L-1)$ ternary ancestor tree with $3^{L-1} \ge 2k$ leaves in $V_{h-L}$ and $N_{h-L} / N_h = 3^L$, we can route the internal edges of those $N_h$ trees so that every $a(v), b(v) \in V_{h-L}$ appears as a leaf in at least $k$ distinct subtrees $\{u(w) : w \in V_h \setminus \{v\}\}$ (total incidences needed: $2k N_h \le 3^{L-1} N_h$). Then at every height $h \ge L$:
- Every gate $v \in V_h$ has a fresh weak parent $u(v)$ at height $h-1$, while both strong parents $a(v), b(v)$ at height $h-L$ have $\ge k$ blockers in $V_h \setminus \{v\}$ (so dropping blockers frees $a(v)$ with probability at most $(1-\eta_1)^k$).
- Chasing any blocker from height $h$ down to height $h - L$ succeeds with probability at most $\eta^L$ (cf. the super-exponential decay of $L_D$ in `2026-12-06-claude-opus-5-5-skip-recursion-LD.md`).
- Even under full site percolation from $V_h$ down $L$ steps to $V_{h-L}$, each gate $v$'s strong parents occupy only $2$ out of $3^L$ leaves per blocker tree, so the expected number of merges onto $\{a(v), b(v)\}$ per gate is $O(k (3\eta)^L / 3^L) = O(k \eta^L) \to 0$ as $L \to \infty$. $\square$

## Verification

All certificates for Theorems 2, 3, and 4 are generated by `attempts/von-neumann-noisy-circuit-threshold/code/copositive/generate_copos_certificates.py` into `code/copositive/copos_certificates.json`, and **independently verified from scratch with zero external dependencies and zero floating-point arithmetic** (`fractions.Fraction` only) by:

```bash
python3 attempts/von-neumann-noisy-circuit-threshold/code/copositive/verify_copos_certificates.py
```

Exact verified output (exit code `0`):
- **Theorem 2 (Layered all $256$ $3$-input gates):** $\delta_0 = \frac{9293}{50000} = 0.185860$; $\mathrm{MAJ}_3$ exact 4-term cost $= 0.99993933 < 1$; all $13$ other NPN classes ($248/256$ gates) exact $8 \times 8$ copositive max cost $= 0.99210000 < 1$ (min exact rational $LDL^T$ pivot $= 1.71 \times 10^{-3} > 0$); $E_1 = 0.789472 < 1$, $E_3 = 0.986839 < 1$.
- **Theorem 3 (Layered $\mathrm{MAJ}_3$, 2-layer credit-graph):** $\delta_0 = \frac{3689}{20000} = 0.184450$; 1-layer $c_1 = 1.010014$; 2-layer 6-bucket identity verified identically on all $512/512$ inputs with $c_2 = 0.995468 < 1$; `2-fresh` $\mathrm{AND}_2$ ($4 \times 4$ copositive) $= 0.740200$ (min pivot $1.75 \times 10^{-2}$); `2-fresh` $\mathrm{MAJ}_3$ ($8 \times 8$ copositive) $= 0.873159$ (min pivot $3.05 \times 10^{-4}$); $\kappa = 0.063421$; $\frac{7}{3}\eta + \kappa - 1 = -0.007243 < 0$; Rule 3(i)/(iii) $= -0.011338 < 0$; Rule 3(ii) $= -0.008607 < 0$; Rule 3(iv) $= -0.000992 < 0$.
- **Theorem 4 (Unlayered all $16$ $2$-input gates):** $d_1 = \frac{1}{20}$, $d_2 = \frac{247}{2500}$, $\delta_0 = \frac{3473}{25000} = 0.1389200$; `1-fresh` $\mathrm{AND}_2$ ($4 \times 4$ copositive) $= 0.999684 < 1$ (min pivot $9.06 \times 10^{-4}$); $\mathrm{XOR}_2 = 0.857290 < 1$; $E_1 = 0.521515 < 1$, $E_3 = 0.809645 < 1$, $2\eta = 1.043030 > 1$.
- **Theorem 5b:** Exact rational barrier $\frac{9}{4}\rho^2 + \frac{3}{4}\rho^6 = \frac{259}{243}$ at $\delta = 1/6$ and $1.000998 > 1$ at $\delta = 0.1759$.

## Dead Ends

1. **Unconditional all-256-gate unlayered closure via height-ordered peeling on `tt=25`:** We tested (i) conditioning on strong parents $(W_a, W_b)$ via the chain rule $I(X; \widehat{W}_v, Z) \le I(X; W_a, W_b, Z) + \eta\,\mathbb{P}(W_a=1, W_b=1) I(X; \widehat{W}_u \mid W_a=1, W_b=1, Z)$ (which fails to preserve the $(1-\delta)^2$ factor when $u$ depends on $a, b$ or when $Z$ determines $(W_a, W_b)$ on a conditioning realization), (ii) peeling blockers first to free strong parents on the drop branch (works on the 2-cycle gadget, fails for $k$ blockers with probability $(1-\eta_1)^k$), and (iii) percolation merge-counting at depth $L$. Part (5c) was an attempt to realize all three obstructions in a single DAG.
2. **2-layer peeling on all-256-gate layered circuits at $\delta = 0.18445$:** When a fresh $\mathrm{MAJ}_3$ gate at height $H$ has three fresh `tt=1` ($\mathrm{AND}_3$) parents at height $H-1$, our single-matrix copositive cost for $\mathrm{AND}_3$ ($0.994$ at $0.18445$) gives a 2-step product $1.010 \times 0.994 > 1$, so breaking $0.18586$ for all $256$ gates requires either a tighter (e.g. $q$-dependent) $\mathrm{AND}_3$ certificate (the exact cutting-plane LP value is $\approx 0.950$ at $0.18445$, which would yield $1.010 \times 0.950 < 1$) or mixed 2-layer channels $\mathrm{MAJ}_3(\mathrm{AND}_3, \dots)$.
3. **Unconstrained Cauchy–Schwarz $s^*$ in 1-layer $\mathrm{MAJ}_3$ when $c_1 > 1$:** For $\delta < 0.185851$, $p + \sqrt{3}\rho^3 > 1$ pushes the unconstrained $s^* = p/(p+\sqrt{3}\rho^3)$ below $p$, making $q = (1-p/s^*)/2 < 0$. Our exact verifier caught this immediately; clamping to the exact boundary $s_1 = p$ ($q = 0$) incurs a quadratic cost of only $3.3 \times 10^{-5}$ while preserving exact validity.

## What Remains Open

1. **The main conjecture $\delta^*(3) = 1/6$** (both for general unlayered circuits and even for layered $\mathrm{MAJ}_3$ circuits, where the remaining gap is $[1/6, 0.18445]$). Extending the credit-graph peeling of Theorem 3 from depth $L = 2$ to arbitrary depth $L(\delta)$ (using Theorem 5a) is an enticing route toward $\delta^*_{\mathrm{layered}, \mathrm{MAJ}_3}(3) = 1/6$, provided depth-$L$ shared-ancestor collisions can be redeemed without exponential $L$-dependence.
2. **Unconditional beating of Evans–Schulman ($\delta^*(3) < \frac{1}{2} - \frac{1}{2\sqrt{3}}$) for all $256$ gates in unlayered circuits:** Still blocked solely by `tt=25` with deep skip-connected strong parents (part (5c) discusses a candidate). Closing it will require a genuinely global (non-sequential-conditioning) information measure.
3. **Bridging the small gap between fixed-$w$ copositive certificates and the exact local Fisher LP:** On $\mathrm{AND}_3$ (`tt=1`), fixed-$w$ copositive gives $0.992$ at $\delta = 0.18586$ whereas the exact cutting-plane LP gives $\approx 0.937$ (and drops below $1$ all the way to $\delta \approx 0.1778$). Allowing $w_A$ to depend affinely on $\bar{p}$ (or using a small convex combination of copositive matrices) could close this gap and push layered all-256-gate circuits below $0.18445$ as well.

## References

- W. S. Evans and L. J. Schulman, "Signal propagation and noisy circuits," *IEEE Trans. Inform. Theory* 45(7):2367–2373, 1999.
- W. S. Evans and L. J. Schulman, "On the maximum tolerable noise of $k$-input gates for reliable computation by formulas," *IEEE Trans. Inform. Theory* 49(11):3094–3098, 2003.
- W. S. Evans and N. Pippenger, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Trans. Inform. Theory* 44(3):1299–1305, 1998.
- B. Hajek and T. Weller, "On the maximum tolerable noise for reliable computation by formulas," *IEEE Trans. Inform. Theory* 37(2):388–391, 1991.
- N. Pippenger, "Reliable computation by formulas in the presence of noise," *IEEE Trans. Inform. Theory* 34(2):194–197, 1988.
- Y. Polyanskiy and Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks," in *Convexity and Concentration*, IMA Vol. Math. Appl. 161, Springer, pp. 211–249, 2017; and *Information Theory: From Coding to Learning*, Cambridge Univ. Press, 2024, Ch. 33.
- F. Unger, "Noise threshold for universality of 2-input gates," *IEEE Trans. Inform. Theory* 54(8):3693–3698, 2008.
- A. Makur, E. Mossel, and Y. Polyanskiy, "Broadcasting on random directed acyclic graphs," *arXiv:1811.03946*, 2019.
- D. Lee, W. Lu, A. Makur, and J. Singh, "Doeblin curves," *IEEE Trans. Inform. Theory* 72(6):3556–3596, 2026.
- Prior attempts consulted:
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-three-input-contraction.md`
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-unlayered-3input-closure.md`
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-02-codex-open-network.md`
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-03-codex-attack-noisy-circuits.md`
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-03-codex-scheduled.md`
  - `attempts/von-neumann-noisy-circuit-threshold/2026-12-06-claude-opus-5-5-skip-recursion-LD.md`
