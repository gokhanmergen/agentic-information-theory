---
problem: lossless-source-coding-two-helpers
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove a general single-letter auxiliary-channel outer bound for the weighted minimum rate $R^*(P; \alpha_0, \alpha_1, \alpha_2)$ of lossless source coding with two coded side-information helpers, parameterized by any coupling $W$ satisfying $Y_1 \perp Y_2 \mid W$ and two nonnegative relaxation scalars $(\beta, \gamma)$. This single bound yields four consequences: (1) an exact single-letter Berger–Tung characterization (and computability of $R^*$) for every 3-DMS admitting a variable $W$ with $Y_1 \perp Y_2 \mid W$ and $W - X - (Y_1, Y_2)$ — strictly generalizing both independent helpers ($W = \emptyset$) and the Courtade–Weissman lossless 2-CEO theorem ($W = X$) via a six-line elementary chain-rule proof, and covering correlated binary modulo-sum targets such as $X = (W, Y_1 \oplus Y_2)$; (2) an improved uncoded-helper genie outer bound for every 3-DMS; (3) a purely analytic proof that the nested-helper outer bound $\mathcal{R}_{\mathrm{nested}}$ of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) is strictly loose for stochastically degraded Markov chains $X - Y_1 - Y_2$, resolving the caveat flagged in [2026-12-05-claude-opus-5-5-helper-sees-source.md](2026-12-05-claude-opus-5-5-helper-sees-source.md) and refuting the catalog folklore that stochastically degraded helpers are solved by Ahlswede–Körner–Wyner; and (4) a purely analytic proof on a four-atom uniform source with $Y_2 = f(Y_1)$ at integer weights $(14, 10, 3)$ that single-letter Berger–Tung is strictly suboptimal even for deterministically degraded helpers with no algebraic/Körner–Marton structure. The unrestricted computability statement remains open.

## Approach

Our first goal was to examine whether the frozen Lean computability statement could be resolved directly. By Claim 1 of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md), the binary Körner–Marton modulo-two sum-rate promise problem reduces computably to the two-helper promise problem at fixed weights $(2, 1, 1)$; thus a positive resolution requires resolving the computability of general asymmetric binary Körner–Marton coding (open since 1979), while a negative resolution would require establishing Turing-undecidability of a finite-alphabet i.i.d. multiterminal source-coding rate region.

Turning to the structure of the open cone $\alpha_0 > \max(\alpha_1, \alpha_2) > 0$ (the only regime left open after [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md)), we noticed two connected openings:

1. **Decoupling correlated helper messages via an auxiliary common variable $W$.** In the multi-letter block objective $\alpha_0 H(X^n \mid M_1, M_2) + \alpha_1 H(M_1 \mid M_2) + \alpha_2 H(M_2)$ (for $\alpha_0 \ge \alpha_1 \ge \alpha_2 > 0$), introducing any i.i.d. auxiliary $W^n$ with $Y_1 \perp Y_2 \mid W$ makes $M_1 \perp M_2 \mid W^n$. Conditioning single-letter auxiliaries on $Q_t = W^{\neq t}$ restores both Berger–Tung Markov chains simultaneously, while a two-parameter relaxation $(\beta, \gamma)$ controls the trade-off between $I(M_1, M_2; W^n)$ and $H(X^n \mid M_1, M_2)$.
2. **Sharp anatomy of degraded helpers ($X - Y_1 - Y_2$).** Specializing the outer bound to $W = Y_2$ yields an uncoded-helper genie bound that is exact on the slice $R_2 \ge H(Y_2)$ and forces $V - Y_1 - (X, Y_2)$, whereas the nested outer bound $\mathcal{R}_{\mathrm{nested}}$ allows $V$ to depend on $(U, Y_1)$. Comparing those two constraints exposes both a strict outer-bound gap for stochastic degradation (via a posterior odds-ratio impossibility) and a non-algebraic strict Berger–Tung suboptimality for deterministic degradation $Y_2 = f(Y_1)$ (via an exact power-series and Hessian lower bound).

All entropies and mutual informations below are measured in bits ($\log_2$), $h_2(p) = -p\log_2 p - (1-p)\log_2(1-p)$ denotes binary entropy, $p * q = p(1-q) + (1-p)q$ denotes binary convolution, and $R^*(P; \alpha_0, \alpha_1, \alpha_2)$ denotes the operational weighted minimum rate defined in `LosslessSourceCodingTwoHelpers.lean`.

## Claims

1. **[proved]** *(Master auxiliary-channel outer bound.)* Let $(X, Y_1, Y_2) \sim P$ be any finite-alphabet 3-DMS, let $\alpha_0 \ge \alpha_1 \ge \alpha_2 > 0$, let $W$ be any finite-alphabet random variable jointly distributed with $(X, Y_1, Y_2)$ such that $Y_1 \perp Y_2 \mid W$, and let $0 \le \gamma \le \beta \le \alpha_1$ with $\gamma \le \alpha_2$. Then
   $$R^*(P; \alpha_0, \alpha_1, \alpha_2) \ge \gamma H(W) - \beta H(W \mid X) + \inf_{\substack{U_1 - Y_1 - (X, Y_2, W, U_2) \\ U_2 - Y_2 - (X, Y_1, W, U_1)}} \Big[ (\alpha_0 - \beta) H(X \mid U_1, U_2) + \beta H(X \mid U_1, U_2, W) + (\beta - \gamma) H(W \mid U_2) + \alpha_1 I(Y_1; U_1 \mid W) + \alpha_2 I(Y_2; U_2 \mid W) \Big].$$
   The symmetric bound holds when $\alpha_0 \ge \alpha_2 \ge \alpha_1 > 0$ by swapping helpers $1$ and $2$.

2. **[proved]** *(New exact single-letter and computable class unifying independent helpers and lossless 2-CEO.)* Suppose a 3-DMS $(X, Y_1, Y_2) \sim P$ admits a finite-alphabet random variable $W$ jointly distributed with $(X, Y_1, Y_2)$ satisfying both
   $$Y_1 \perp Y_2 \mid W \qquad \text{and} \qquad W - X - (Y_1, Y_2)$$
   (in particular, whenever $Y_1 \perp Y_2 \mid f(X)$ for some deterministic function $f$ of $X$). Then the operational rate region $\mathcal{R}(P)$ equals the single-letter Berger–Tung inner bound $\mathcal{R}_{\mathrm{BT}}(P)$ — the convex upward closure of all $(R_0, R_1, R_2)$ satisfying $R_0 \ge H(X \mid U_1, U_2)$, $R_1 \ge I(Y_1; U_1 \mid U_2)$, $R_2 \ge I(Y_2; U_2 \mid U_1)$, and $R_1 + R_2 \ge I(Y_1, Y_2; U_1, U_2)$ for $U_1 - Y_1 - (X, Y_2, U_2)$ and $U_2 - Y_2 - (X, Y_1, U_1)$, with cardinality bounds $|\mathcal{U}_i| \le |\mathcal{Y}_i| + 2$ (and $|\mathcal{U}_i| \le |\mathcal{Y}_i| + 1$ for any fixed positive weight vector $\alpha$). Consequently, $R^*(P; \alpha_0, \alpha_1, \alpha_2)$ is algorithmically computable for all positive weights on this class. This class strictly contains both independent helpers ($W = \emptyset$) and conditionally independent helpers given $X$ ($W = X$, Courtade–Weissman 2014); for example, $X = (W, Y_1 \oplus Y_2)$ with $W \sim \mathrm{Bern}(1/2)$ and $Y_1, Y_2$ conditionally independent given $W$ satisfies $Y_1 \not\perp Y_2$ and $Y_1 \not\perp Y_2 \mid X$, yet $\mathcal{R}(P) = \mathcal{R}_{\mathrm{BT}}(P)$.

3. **[proved]** *(Improved uncoded-helper genie bound and strict looseness of $\mathcal{R}_{\mathrm{nested}}$ for stochastically degraded helpers $X - Y_1 - Y_2$.)*
   - (a) For every 3-DMS $P$ and every $\alpha_0 \ge \alpha_1 \ge \alpha_2 > 0$, specializing Claim 1 to $W = Y_2$ and $\beta = \gamma = \alpha_2$ yields
     $$R^*(P; \alpha_0, \alpha_1, \alpha_2) \ge \alpha_2 I(X; Y_2) + F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1), \qquad F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) := \min_{\substack{V - Y_1 - (X, Y_2) \\ |\mathcal{V}| \le |\mathcal{Y}_1| + 1}} \Big[ \alpha_0 H(X \mid V, Y_2) + \alpha_1 I(Y_1; V \mid Y_2) \Big],$$
     and $\lim_{\alpha_2 \to 0^+} R^*(P; \alpha_0, \alpha_1, \alpha_2) = F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1)$ exactly.
   - (b) Let $P$ be the binary symmetric Markov chain $X \xleftarrow{\mathrm{BSC}(p_0)} Y_1 \xrightarrow{\mathrm{BSC}(p_2)} Y_2$ with $Y_1 \sim \mathrm{Bern}(1/2)$ and $p_0, p_2 \in (0, 1/2)$. Whenever $\alpha_0 (1 - 2p_0)^2 > \alpha_1 > 0$, the function $\phi(q) := \alpha_0 h_2(p_0 * q) - \alpha_1 h_2(q)$ has a unique minimizer $q^* \in (0, 1/2)$ on $[0, 1/2]$, and whenever $q^* < p_2 < 1/2$ we have the strict inequality
     $$\alpha_1 h_2(p_2) + \phi(q^*) < F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1).$$
     Hence for all $0 < \alpha_2 < \bigl(F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) - \alpha_1 h_2(p_2) - \phi(q^*)\bigr) / \bigl(1 - I(X; Y_2)\bigr)$, the nested-helper outer bound $F_{\mathrm{nested}}(P; \alpha)$ of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) (Claim 3) satisfies
     $$F_{\mathrm{nested}}(P; \alpha_0, \alpha_1, \alpha_2) < \alpha_2 I(X; Y_2) + F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) \le R^*(P; \alpha_0, \alpha_1, \alpha_2).$$
     In particular, $\mathcal{R}(P) \subsetneq \mathcal{R}_{\mathrm{nested}}(P)$ for stochastically degraded chains $X - Y_1 - Y_2$.

4. **[proved]** *(Purely analytic non-algebraic suboptimality of single-letter Berger–Tung for deterministically degraded helpers $Y_2 = f(Y_1)$.)* Let $P$ be the four-atom uniform 3-DMS on $\{0,1\} \times \{0,1,2\} \times \{0,1\}$ defined by
   $$P(X, Y_1, Y_2) = \frac{1}{4}\delta_{(0,0,0)} + \frac{1}{4}\delta_{(1,1,0)} + \frac{1}{4}\delta_{(0,2,1)} + \frac{1}{4}\delta_{(1,2,1)},$$
   so $Y_2 = \mathbf{1}_{Y_1 = 2} = f(Y_1)$ is a deterministic function of $Y_1$ and $X \perp Y_2$. At integer weights $(\alpha_0, \alpha_1, \alpha_2) = (14, 10, 3)$:
   - (a) Every point $(R_0, R_1, R_2)$ in the single-letter Berger–Tung inner bound $\mathcal{R}_{\mathrm{BT}}(P)$ satisfies $14 R_0 + 10 R_1 + 3 R_2 \ge 14 = \alpha_0 H(X)$, so $F_{\mathrm{BT}}(P; 14, 10, 3) = 14$.
   - (b) The explicit rate triple $(R_0, R_1, R_2) = \bigl(\frac{3}{4},\, \frac{1}{4},\, \frac{3}{2} - \frac{3}{4}\log_2 3\bigr)$ is operationally achievable (via nested conditional covering), yielding
     $$R^*(P; 14, 10, 3) \le \frac{35}{2} - \frac{9}{4}\log_2 3 \approx 13.933834 < 14 = F_{\mathrm{BT}}(P; 14, 10, 3),$$
     where the strict inequality is equivalent to $2^{14} = 16384 < 19683 = 3^9$. Thus $\mathcal{R}_{\mathrm{BT}}(P) \subsetneq \mathcal{R}(P)$ even for deterministically degraded helpers with no algebraic or modulo-sum structure.

## Details

### 1. Proof of Claim 1 (Master auxiliary-channel outer bound)

Let $(R_0, R_1, R_2) \in \mathcal{R}(P)$ be operationally achievable and let $\varepsilon > 0$. For all sufficiently large $n$, there exist deterministic encoders $M_0 = \mathrm{enc}_0(X^n)$, $M_1 = \mathrm{enc}_1(Y_1^n)$, $M_2 = \mathrm{enc}_2(Y_2^n)$ with alphabet sizes $|\mathcal{M}_i| = \max(1, \lfloor 2^{n(R_i + \varepsilon)} \rfloor)$ (hence $\log_2 |\mathcal{M}_i| \le n(R_i + \varepsilon)$) and a decoder $\hat{X}^n = \mathrm{dec}(M_0, M_1, M_2)$ with block error probability $P_e \le \varepsilon$. By Fano's inequality,
$$H(X^n \mid M_1, M_2) \le H(X^n \mid M_0, M_1, M_2) + H(M_0 \mid M_1, M_2) \le 1 + n P_e \log_2 |\mathcal{X}| + \log_2 |\mathcal{M}_0|.$$
Since $\alpha_1 \ge \alpha_2 > 0$, subadditivity of entropy and conditioning give
$$\begin{aligned}
\alpha_1 \log_2 |\mathcal{M}_1| + \alpha_2 \log_2 |\mathcal{M}_2|
&\ge \alpha_1 H(M_1) + \alpha_2 H(M_2) \\
&= \alpha_2 \bigl(H(M_1) + H(M_2)\bigr) + (\alpha_1 - \alpha_2) H(M_1) \\
&\ge \alpha_2 H(M_1, M_2) + (\alpha_1 - \alpha_2) H(M_1 \mid M_2) \\
&= \alpha_1 H(M_1 \mid M_2) + \alpha_2 H(M_2).
\end{aligned}$$
Let $J_n(M_1, M_2) := \alpha_0 H(X^n \mid M_1, M_2) + \alpha_1 H(M_1 \mid M_2) + \alpha_2 H(M_2)$. Then
$$\alpha_0 (R_0 + \varepsilon) + \alpha_1 (R_1 + \varepsilon) + \alpha_2 (R_2 + \varepsilon) + \alpha_0 \Bigl(\frac{1}{n} + \varepsilon \log_2 |\mathcal{X}|\Bigr) \ge \frac{1}{n} J_n(M_1, M_2).$$

Now draw $W^n$ conditionally i.i.d. given $(X^n, Y_1^n, Y_2^n)$ from $P_{W \mid X, Y_1, Y_2}^{\otimes n}$. Because $Y_1 \perp Y_2 \mid W$ and $(X^n, Y_1^n, Y_2^n, W^n)$ is i.i.d., we have $Y_1^n \perp Y_2^n \mid W^n$. Since $M_1 = \mathrm{enc}_1(Y_1^n)$ and $M_2 = \mathrm{enc}_2(Y_2^n)$, it follows that $M_1 \perp M_2 \mid W^n$, $H(M_1 \mid Y_1^n, W^n) = 0$, and $H(M_2 \mid Y_2^n, W^n) = 0$. Therefore:
$$H(M_1 \mid M_2) = I(M_1; W^n \mid M_2) + H(M_1 \mid M_2, W^n) = I(M_1; W^n \mid M_2) + I(M_1; Y_1^n \mid W^n),$$
$$H(M_2) = I(M_2; W^n) + H(M_2 \mid W^n) = I(M_2; W^n) + I(M_2; Y_2^n \mid W^n).$$
Since $0 \le \gamma \le \alpha_2$ and $0 \le \beta \le \alpha_1$ and mutual informations are nonnegative,
$$\begin{aligned}
\alpha_2 I(M_2; W^n) + \alpha_1 I(M_1; W^n \mid M_2)
&\ge \gamma I(M_2; W^n) + \beta I(M_1; W^n \mid M_2) \\
&= \gamma \bigl(H(W^n) - H(W^n \mid M_2)\bigr) + \beta \bigl(H(W^n \mid M_2) - H(W^n \mid M_1, M_2)\bigr) \\
&= \gamma H(W^n) + (\beta - \gamma) H(W^n \mid M_2) - \beta H(W^n \mid M_1, M_2).
\end{aligned}$$
Next, since $\beta \le \alpha_1 \le \alpha_0$,
$$\begin{aligned}
\alpha_0 H(X^n \mid M_1, M_2) - \beta H(W^n \mid M_1, M_2)
&= (\alpha_0 - \beta) H(X^n \mid M_1, M_2) + \beta \bigl(H(X^n \mid M_1, M_2) - H(W^n \mid M_1, M_2)\bigr) \\
&= (\alpha_0 - \beta) H(X^n \mid M_1, M_2) + \beta \bigl(H(X^n \mid M_1, M_2, W^n) - H(W^n \mid X^n, M_1, M_2)\bigr) \\
&\ge (\alpha_0 - \beta) H(X^n \mid M_1, M_2) + \beta H(X^n \mid M_1, M_2, W^n) - \beta H(W^n \mid X^n),
\end{aligned}$$
where the last inequality uses $H(W^n \mid X^n, M_1, M_2) \le H(W^n \mid X^n) = n H(W \mid X)$. Combining all terms gives
$$\begin{aligned}
J_n(M_1, M_2) &\ge n\bigl(\gamma H(W) - \beta H(W \mid X)\bigr) + (\alpha_0 - \beta) H(X^n \mid M_1, M_2) + \beta H(X^n \mid M_1, M_2, W^n) \\
&\quad + (\beta - \gamma) H(W^n \mid M_2) + \alpha_1 I(M_1; Y_1^n \mid W^n) + \alpha_2 I(M_2; Y_2^n \mid W^n),
\end{aligned}$$
where every coefficient $\alpha_0 - \beta, \beta, \beta - \gamma, \alpha_1, \alpha_2$ is nonnegative.

Now define for each $t \in \{1, \dots, n\}$:
$$Q_t := W^{\neq t}, \qquad U_{1,t} := (M_1, Y_1^{<t}), \qquad U_{2,t} := (M_2, Y_2^{<t}).$$
We verify the single-letter bounds and Markov chains:

1. **Conditional mutual information terms:** Since $(Y_{1,t}, W_t) \perp (Y_1^{<t}, W^{\neq t})$,
   $$I(M_1; Y_1^n \mid W^n) = \sum_{t=1}^n I(M_1; Y_{1,t} \mid Y_1^{<t}, W^n) = \sum_{t=1}^n I(M_1, Y_1^{<t}; Y_{1,t} \mid W_t, W^{\neq t}) = \sum_{t=1}^n I(Y_{1,t}; U_{1,t} \mid W_t, Q_t),$$
   and symmetrically $I(M_2; Y_2^n \mid W^n) = \sum_{t=1}^n I(Y_{2,t}; U_{2,t} \mid W_t, Q_t)$.
2. **$H(W^n \mid M_2)$:** Since $W^{<t}$ is part of $Q_t = W^{\neq t}$, conditioning reduces entropy:
   $$H(W^n \mid M_2) = \sum_{t=1}^n H(W_t \mid M_2, W^{<t}) \ge \sum_{t=1}^n H(W_t \mid M_2, Y_2^{<t}, W^{\neq t}) = \sum_{t=1}^n H(W_t \mid U_{2,t}, Q_t).$$
3. **$H(X^n \mid M_1, M_2)$ and $H(X^n \mid M_1, M_2, W^n)$:** By memorylessness, $(X^{<t}, Y_1^{<t}, Y_2^{<t}, W^{<t})$ is independent of $(X_t, Y_1^{\ge t}, Y_2^{\ge t}, W_t, W^{>t})$, so
   $$X^{<t} \perp (X_t, Y_1^{\ge t}, Y_2^{\ge t}, W_t, W^{>t}) \mid (Y_1^{<t}, Y_2^{<t}, W^{<t}).$$
   Because $(M_1, M_2)$ is a deterministic function of $(Y_1^{<t}, Y_2^{<t}, Y_1^{\ge t}, Y_2^{\ge t})$, weak union gives
   $$X^{<t} \perp (X_t, W_t) \mid (M_1, M_2, Y_1^{<t}, Y_2^{<t}, W^{\neq t}).$$
   Hence, conditioning first on $(Y_1^{<t}, Y_2^{<t}, W^{\neq t})$ and then dropping $X^{<t}$,
   $$H(X^n \mid M_1, M_2) = \sum_{t=1}^n H(X_t \mid M_1, M_2, X^{<t}) \ge \sum_{t=1}^n H(X_t \mid M_1, M_2, X^{<t}, Y_1^{<t}, Y_2^{<t}, W^{\neq t}) = \sum_{t=1}^n H(X_t \mid U_{1,t}, U_{2,t}, Q_t),$$
   and identically $H(X^n \mid M_1, M_2, W^n) \ge \sum_{t=1}^n H(X_t \mid U_{1,t}, U_{2,t}, W_t, Q_t)$.
4. **Joint factorization given $Q_t = q$:** By memorylessness, $Q_t = W^{\neq t}$ is independent of $(X_t, Y_{1,t}, Y_{2,t}, W_t)$, so the conditional law of $(X_t, Y_{1,t}, Y_{2,t}, W_t)$ given $Q_t = q$ is $P_{X, Y_1, Y_2, W}$. Moreover, since $Y_1^{\neq t} \perp Y_2^{\neq t} \mid W^{\neq t}$, conditional on $Q_t = q$ the three tuples $Y_1^{\neq t}$, $Y_2^{\neq t}$, and $(X_t, Y_{1,t}, Y_{2,t}, W_t)$ are mutually independent. Because $U_{1,t} = (M_1, Y_1^{<t})$ is a function of $(Y_{1,t}, Y_1^{\neq t})$ and $U_{2,t} = (M_2, Y_2^{<t})$ is a function of $(Y_{2,t}, Y_2^{\neq t})$, it follows that
   $$U_{1,t} \perp (X_t, Y_{2,t}, W_t, U_{2,t}) \mid (Y_{1,t}, Q_t), \qquad U_{2,t} \perp (X_t, Y_{1,t}, W_t, U_{1,t}) \mid (Y_{2,t}, Q_t).$$
   Thus, for every $t$ and every $q$ with $P(Q_t = q) > 0$, the conditional law of $(X_t, Y_{1,t}, Y_{2,t}, W_t, U_{1,t}, U_{2,t})$ given $Q_t = q$ factors as $P_{X,Y_1,Y_2,W} \cdot P_{U_{1,t}\mid Y_{1,t}, Q_t=q} \cdot P_{U_{2,t}\mid Y_{2,t}, Q_t=q}$, so the inner sum evaluated at $(t, q)$ is bounded below by the infimum in Claim 1. Averaging over $(t, q)$, letting $n \to \infty$ and $\varepsilon \to 0^+$, and taking the infimum over $(R_0, R_1, R_2) \in \mathcal{R}(P)$ completes the proof. $\square$

### 2. Proof of Claim 2 (Exact Berger–Tung class and computability)

Assume there exists $W$ jointly distributed with $(X, Y_1, Y_2)$ such that $Y_1 \perp Y_2 \mid W$ and $W - X - (Y_1, Y_2)$. Since $\mathcal{R}(P)$ and $\mathcal{R}_{\mathrm{BT}}(P)$ are closed, convex, upward-closed subsets of $\mathbb{R}_{\ge 0}^3$ with $\mathcal{R}_{\mathrm{BT}}(P) \subseteq \mathcal{R}(P)$ (by standard Berger–Tung quantize-and-bin achievability for $(Y_1, Y_2)$ followed by Slepian–Wolf binning of $X^n$ given $(U_1^n, U_2^n)$ and time-sharing; El Gamal–Kim 2011, Ch. 12), by hyperplane separation it suffices to prove that for every positive weight vector $(\alpha_0, \alpha_1, \alpha_2) \in \mathbb{R}_{>0}^3$,
$$R^*(P; \alpha_0, \alpha_1, \alpha_2) \ge F_{\mathrm{BT}}(P; \alpha_0, \alpha_1, \alpha_2) := \inf_{(R_0, R_1, R_2) \in \mathcal{R}_{\mathrm{BT}}(P)} (\alpha_0 R_0 + \alpha_1 R_1 + \alpha_2 R_2).$$

- If $\alpha_1 \ge \alpha_0$ or $\alpha_2 \ge \alpha_0$, Claim 2 of [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) proves that $R^*(P; \alpha)$ equals the one-helper Ahlswede–Körner–Wyner optimum with the cheaper helper (or $\alpha_0 H(X)$), which is already contained in $\mathcal{R}_{\mathrm{BT}}(P)$ (setting the other auxiliary to a constant).
- Otherwise $\alpha_0 > \max(\alpha_1, \alpha_2) > 0$. By symmetry, assume $\alpha_0 > \alpha_1 \ge \alpha_2 > 0$. Apply Claim 1 with this $W$ and $(\beta, \gamma) = (\alpha_1, \alpha_2)$. For any channels $P_{U_1 \mid Y_1}$ and $P_{U_2 \mid Y_2}$ forming the joint distribution $P_{X, Y_1, Y_2, W} P_{U_1 \mid Y_1} P_{U_2 \mid Y_2}$:
  1. Because $W - X - (Y_1, Y_2)$ and $(U_1, U_2) - (Y_1, Y_2) - (X, W)$, we have $W - X - (Y_1, Y_2, U_1, U_2)$, hence $H(W \mid X) = H(W \mid X, U_1, U_2)$. Therefore
     $$H(X \mid U_1, U_2, W) - H(W \mid X) = H(X \mid U_1, U_2, W) - H(W \mid X, U_1, U_2) = H(X \mid U_1, U_2) - H(W \mid U_1, U_2).$$
  2. Because $Y_1 \perp Y_2 \mid W$, $U_1 - Y_1 - (Y_2, W)$, and $U_2 - Y_2 - (Y_1, W)$, we have $(Y_1, U_1) \perp (Y_2, U_2) \mid W$, whence:
     $$I(Y_2; U_2) = I(W, Y_2; U_2) = H(W) - H(W \mid U_2) + I(Y_2; U_2 \mid W),$$
     $$I(Y_1; U_1 \mid U_2) = I(W, Y_1; U_1 \mid U_2) = H(W \mid U_2) - H(W \mid U_1, U_2) + I(Y_1; U_1 \mid W).$$
  3. Substituting (1) and (2) into the objective of Claim 1 at $(\beta, \gamma) = (\alpha_1, \alpha_2)$ gives the exact identity
     $$\begin{aligned}
     &\alpha_2 H(W) - \alpha_1 H(W \mid X) + (\alpha_0 - \alpha_1) H(X \mid U_1, U_2) + \alpha_1 H(X \mid U_1, U_2, W) \\
     &\quad + (\alpha_1 - \alpha_2) H(W \mid U_2) + \alpha_1 I(Y_1; U_1 \mid W) + \alpha_2 I(Y_2; U_2 \mid W) \\
     &= \alpha_0 H(X \mid U_1, U_2) + \alpha_1 I(Y_1; U_1 \mid U_2) + \alpha_2 I(Y_2; U_2).
     \end{aligned}$$
  Since the triple $\bigl(H(X \mid U_1, U_2),\, I(Y_1; U_1 \mid U_2),\, I(Y_2; U_2)\bigr)$ lies in $\mathcal{R}_{\mathrm{BT}}(P)$ (as $I(Y_1, Y_2; U_1, U_2) = I(Y_2; U_2) + I(Y_1; U_1 \mid U_2)$), taking the infimum over $(U_1, U_2)$ proves $R^*(P; \alpha) \ge F_{\mathrm{BT}}(P; \alpha)$. Thus $\mathcal{R}(P) = \mathcal{R}_{\mathrm{BT}}(P)$.

**Cardinality bounds and computability.** For fixed $P_{U_2 \mid Y_2}$, the weighted objective $G(P_{U_1 \mid Y_1}, P_{U_2 \mid Y_2}) = \alpha_0 H(X \mid U_1, U_2) + \alpha_1 I(Y_1; U_1 \mid U_2) + \alpha_2 I(Y_2; U_2)$ is a linear mixture over $u_1$ of a single scalar function of the posterior $P_{Y_1 \mid U_1 = u_1}$ (since $P_{X, Y_2, U_2 \mid Y_1}$ is fixed), subject to $|\mathcal{Y}_1| - 1$ marginal constraints on $P_{Y_1}$. By the Carathéodory–Fenchel–Eggleston support lemma, $|\mathcal{U}_1| \le |\mathcal{Y}_1| + 1$ suffices (and $|\mathcal{U}_1| \le |\mathcal{Y}_1| + 2$ suffices to preserve all three independent rate functionals $H(X \mid U_1, U_2)$, $I(Y_1; U_1 \mid U_2)$, $I(Y_2; U_2)$ simultaneously for the full region $\mathcal{R}_{\mathrm{BT}}(P)$). Fixing $P_{U_1 \mid Y_1}$ and repeating for $U_2$ gives $|\mathcal{U}_2| \le |\mathcal{Y}_2| + 1$ for $F_{\mathrm{BT}}(P; \alpha)$ (and $|\mathcal{Y}_2| + 2$ for $\mathcal{R}_{\mathrm{BT}}(P)$). Perturbing every entry of $(P_{U_1 \mid Y_1}, P_{U_2 \mid Y_2})$ by at most $\eta$ changes every joint distribution in total variation distance by at most $d \le |\mathcal{U}_1| \eta + |\mathcal{U}_2| \eta$, and each finite-alphabet entropy on an alphabet of size $m$ changes by at most $h_2(d) + d \log_2(m - 1)$ (for $d \le 1/2$). Evaluating $G$ on a rational grid of sufficiently fine mesh $\eta$ using outward-rounded interval arithmetic decides every rational threshold query with promise gap $1/\mathrm{prec}$ in finite time.

**Strict novelty example.** Let $W \sim \mathrm{Bern}(1/2)$; conditional on $W = 0$, let $Y_1, Y_2 \sim \mathrm{Bern}(1/10)$ independently; conditional on $W = 1$, let $Y_1, Y_2 \sim \mathrm{Bern}(9/10)$ independently; and set $X = (W, Y_1 \oplus Y_2) \in \{0,1\}^2$. Then $W$ is a deterministic function of $X$ (so $W - X - (Y_1, Y_2)$ holds) and $Y_1 \perp Y_2 \mid W$ by construction, so $\mathcal{R}(P) = \mathcal{R}_{\mathrm{BT}}(P)$. Yet $I(Y_1; Y_2) \approx 0.3199 > 0$ (helpers are correlated) and $I(Y_1; Y_2 \mid X) \approx 0.2579 > 0$ (since knowing $Y_1 \oplus Y_2$ makes $Y_2$ deterministic given $(X, Y_1)$, so Courtade–Weissman's $Y_1 - X - Y_2$ fails), and $H(X \mid Y_1) \approx 0.9380 > 0$, $H(Y_2 \mid Y_1) \approx 0.6801 > 0$ (none of the earlier deterministic-function classes apply). $\square$

### 3. Proof of Claim 3 (Genie bound and strict looseness of $\mathcal{R}_{\mathrm{nested}}$ for stochastic $X - Y_1 - Y_2$)

**Part (a).** Take $W = Y_2$ (which satisfies $Y_1 \perp Y_2 \mid W$ trivially for every 3-DMS $P$) and $\beta = \gamma = \alpha_2$ in Claim 1. Then $\gamma H(W) - \beta H(W \mid X) = \alpha_2 I(X; Y_2)$, $I(Y_2; U_2 \mid Y_2) = 0$, and $(\beta - \gamma) H(Y_2 \mid U_2) = 0$. For every $(U_1, U_2)$ with $U_1 - Y_1 - (X, Y_2, U_2)$ and $U_2 - Y_2 - (X, Y_1, U_1)$, we have $H(X \mid U_1, U_2, Y_2) = H(X \mid U_1, Y_2)$ and $H(X \mid U_1, U_2) \ge H(X \mid U_1, U_2, Y_2) = H(X \mid U_1, Y_2)$, with equality when $U_2 = Y_2$. Hence Claim 1 reduces to
$$R^*(P; \alpha_0, \alpha_1, \alpha_2) \ge \alpha_2 I(X; Y_2) + \inf_{V - Y_1 - (X, Y_2)} \Big[ \alpha_0 H(X \mid V, Y_2) + \alpha_1 I(Y_1; V \mid Y_2) \Big].$$
By the support lemma (preserving $P_{Y_1}$ and one objective functional), $|\mathcal{V}| \le |\mathcal{Y}_1| + 1$ suffices, so the infimum is attained by a minimum $F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1)$. On the other hand, setting $U_2 = Y_2$ in the Berger–Tung inner bound achieves $(H(X \mid V, Y_2),\, I(Y_1; V \mid Y_2),\, H(Y_2))$ for every $V - Y_1 - (X, Y_2)$, so
$$F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) + \alpha_2 I(X; Y_2) \le R^*(P; \alpha_0, \alpha_1, \alpha_2) \le F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) + \alpha_2 H(Y_2).$$
Letting $\alpha_2 \to 0^+$ yields $\lim_{\alpha_2 \to 0^+} R^*(P; \alpha_0, \alpha_1, \alpha_2) = F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1)$.

**Part (b).** Consider the binary symmetric Markov chain $X \xleftarrow{\mathrm{BSC}(p_0)} Y_1 \xrightarrow{\mathrm{BSC}(p_2)} Y_2$ with $Y_1 \sim \mathrm{Bern}(1/2)$, $p_0, p_2 \in (0, 1/2)$, and $\alpha_0 (1 - 2p_0)^2 > \alpha_1 > 0$.

1. *Uniqueness of the global minimizer $q^*$ of $\phi$ on $[0, 1/2]$.* Differentiating $\phi(q) = \alpha_0 h_2(p_0 * q) - \alpha_1 h_2(q)$ twice on $(0, 1)$ gives
   $$\phi''(q) = \frac{1}{\ln 2}\left(\frac{\alpha_1}{q(1-q)} - \frac{\alpha_0 (1 - 2p_0)^2}{(p_0 * q)(1 - p_0 * q)}\right).$$
   Using the exact identity $(p_0 * q)(1 - p_0 * q) = p_0(1 - p_0) + (1 - 2p_0)^2 q(1 - q)$, the ratio
   $$g(q) := \frac{(p_0 * q)(1 - p_0 * q)}{q(1 - q)} = \frac{p_0(1 - p_0)}{q(1 - q)} + (1 - 2p_0)^2$$
   is strictly decreasing on $q \in (0, 1/2]$, with $\lim_{q \to 0^+} g(q) = +\infty$ and $g(1/2) = 4 p_0(1 - p_0) + (1 - 2p_0)^2 = 1$. Since $\alpha_0 (1 - 2p_0)^2 / \alpha_1 > 1$, $\phi''(q)$ has a unique root $q_{\mathrm{inf}} \in (0, 1/2)$, with $\phi'' > 0$ on $(0, q_{\mathrm{inf}})$ and $\phi'' < 0$ on $(q_{\mathrm{inf}}, 1/2)$. Because $\lim_{q \to 0^+} \phi'(q) = -\infty$ and $\phi'(1/2) = 0$ (by symmetry $\phi(q) = \phi(1 - q)$), $\phi'$ vanishes at a unique point $q^* \in (0, q_{\mathrm{inf}}) \subset (0, 1/2)$, which is the unique minimizer of $\phi$ on $[0, 1/2]$. Consequently, for all $q \in [0, 1]$, $\phi(q) \ge \phi(q^*)$ with equality if and only if $q \in \{q^*, 1 - q^*\}$.

2. *Upper bound on $F_{\mathrm{nested}}$.* Assume $q^* < p_2 < 1/2$. In the nested outer bound $\mathcal{R}_{\mathrm{nested}}$ of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) (Claim 3), choose $U = Y_2$ (rate $I(Y_2; U) = 1$) and choose $V \in \{0, 1\}$ conditioned on $(U, Y_1)$ as follows: when $U = 0$, the prior is $P(Y_1 = 1 \mid U = 0) = p_2 \in (q^*, 1 - q^*)$, so writing $p_2 = \theta q^* + (1 - \theta)(1 - q^*)$ with $\theta = (1 - q^* - p_2)/(1 - 2q^*) \in (0, 1)$ and setting $P(V = 0 \mid U = 0, Y_1 = 1) = \theta q^* / p_2 \in (0, 1)$, $P(V = 0 \mid U = 0, Y_1 = 0) = \theta(1 - q^*) / (1 - p_2) \in (0, 1)$ produces posteriors $P(Y_1 = 1 \mid U = 0, V = 0) = q^*$ and $P(Y_1 = 1 \mid U = 0, V = 1) = 1 - q^*$; define $P(V \mid U = 1, Y_1)$ symmetrically. This admissible pair $(U, V)$ achieves
   $$F_{\mathrm{nested}}(P; \alpha_0, \alpha_1, \alpha_2) \le \alpha_2 + \alpha_1 h_2(p_2) + \phi(q^*).$$

3. *Strict lower bound on $F_{\mathrm{genie}, 2}$ via posterior odds-ratio impossibility.* Let $V^*$ attain the minimum in $F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1)$ with $|\mathcal{V}| \le 3$ and $V^* - Y_1 - (X, Y_2)$. For every $(y_2, v)$ with $P(y_2, v) > 0$, write $q_{y_2, v} := P(Y_1 = 1 \mid Y_2 = y_2, V^* = v)$. Then
   $$F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) = \alpha_1 h_2(p_2) + \sum_{y_2, v : P(y_2, v) > 0} P(y_2, v)\, \phi(q_{y_2, v}) \ge \alpha_1 h_2(p_2) + \phi(q^*).$$
   Suppose for contradiction that equality holds. Then $q_{y_2, v} \in \{q^*, 1 - q^*\}$ for every $(y_2, v)$ with $P(y_2, v) > 0$. Choose any $v$ with $P(V^* = v) > 0$. If $P(V^* = v \mid Y_1 = 0) = 0$, then $P(V^* = v \mid Y_1 = 1) > 0$, which forces $P(Y_2 = 0, V^* = v) = \frac{p_2}{2} P(V^* = v \mid Y_1 = 1) > 0$ and $q_{0, v} = 1 \notin \{q^*, 1 - q^*\}$, a contradiction; similarly $P(V^* = v \mid Y_1 = 1) = 0$ forces $q_{0, v} = 0 \notin \{q^*, 1 - q^*\}$, a contradiction. Thus $\lambda_v := P(V^* = v \mid Y_1 = 1) / P(V^* = v \mid Y_1 = 0) \in (0, \infty)$ is finite and positive, and both $P(Y_2 = 0, V^* = v) > 0$ and $P(Y_2 = 1, V^* = v) > 0$. By Bayes' rule and $V^* \perp Y_2 \mid Y_1$,
   $$\frac{q_{0, v}}{1 - q_{0, v}} = \frac{p_2}{1 - p_2} \lambda_v, \qquad \frac{q_{1, v}}{1 - q_{1, v}} = \frac{1 - p_2}{p_2} \lambda_v.$$
   Dividing these two identities gives
   $$\frac{q_{1, v} / (1 - q_{1, v})}{q_{0, v} / (1 - q_{0, v})} = \left(\frac{1 - p_2}{p_2}\right)^2 > 1.$$
   Yet $q_{0, v}, q_{1, v} \in \{q^*, 1 - q^*\}$ restricts the left-hand side to $\{1,\, ((1 - q^*)/q^*)^2,\, (q^*/(1 - q^*))^2\}$, forcing $(1 - p_2)/p_2 = (1 - q^*)/q^*$, i.e., $p_2 = q^*$, contradicting $q^* < p_2 < 1/2$. Therefore $\Delta := F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) - \alpha_1 h_2(p_2) - \phi(q^*) > 0$. Finally, whenever $0 < \alpha_2 < \Delta / (1 - I(X; Y_2))$,
   $$F_{\mathrm{nested}}(P; \alpha_0, \alpha_1, \alpha_2) \le \alpha_2 + \alpha_1 h_2(p_2) + \phi(q^*) < \alpha_2 I(X; Y_2) + F_{\mathrm{genie}, 2}(P; \alpha_0, \alpha_1) \le R^*(P; \alpha_0, \alpha_1, \alpha_2). \quad \square$$

### 4. Proof of Claim 4 (Purely analytic non-algebraic suboptimality of Berger–Tung for $Y_2 = f(Y_1)$)

Let $P = \frac{1}{4}(\delta_{(0,0,0)} + \delta_{(1,1,0)} + \delta_{(0,2,1)} + \delta_{(1,2,1)})$ and $(\alpha_0, \alpha_1, \alpha_2) = (14, 10, 3)$. Here $Y_2 = \mathbf{1}_{Y_1 = 2}$, $X \sim \mathrm{Bern}(1/2)$, $Y_2 \sim \mathrm{Bern}(1/2)$, and $X \perp Y_2$.

**Part (b) (Operational achievability via nested conditional covering).** Since $Y_2 = f(Y_1)$, Claim 3 of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) establishes that every triple $\bigl(H(X \mid U, V),\, I(Y_1; V \mid U),\, I(Y_2; U)\bigr)$ with $U - Y_2 - Y_1 - X$ and $V - (U, Y_1) - (X, Y_2)$ is operationally achievable. Choose $U \in \{0, 1\}$ with $P(U = 0 \mid Y_2 = 0) = P(U = 1 \mid Y_2 = 0) = 1/2$ and $P(U = 1 \mid Y_2 = 1) = 1$, so $P(U = 0) = 1/4$ and $P(U = 1) = 3/4$. Set $V = Y_1$ when $U = 0$ (where $Y_2 = 0$ deterministically and $X = Y_1 \sim \mathrm{Bern}(1/2)$), and set $V = 0$ (constant) when $U = 1$. Then:
- $R_0 = H(X \mid U, V) = \frac{1}{4}\cdot 0 + \frac{3}{4}\cdot 1 = \frac{3}{4}$;
- $R_1 = I(Y_1; V \mid U) = \frac{1}{4}\cdot H(Y_1 \mid U = 0) + \frac{3}{4}\cdot 0 = \frac{1}{4}$;
- $R_2 = I(Y_2; U) = H(U) - H(U \mid Y_2) = h_2(1/4) - \frac{1}{2} h_2(1/2) = \bigl(2 - \frac{3}{4}\log_2 3\bigr) - \frac{1}{2} = \frac{3}{2} - \frac{3}{4}\log_2 3$.

The weighted cost is
$$14 R_0 + 10 R_1 + 3 R_2 = \frac{21}{2} + \frac{5}{2} + \frac{9}{2} - \frac{9}{4}\log_2 3 = \frac{35}{2} - \frac{9}{4}\log_2 3.$$
This is strictly less than $14$ because $\frac{35}{2} - \frac{9}{4}\log_2 3 < 14 \iff 14 < 9 \log_2 3 \iff 2^{14} = 16384 < 19683 = 3^9$.

**Part (a) (Exact lower bound $F_{\mathrm{BT}}(P; 14, 10, 3) = 14$).** Since $(H(X), 0, 0) = (1, 0, 0) \in \mathcal{R}_{\mathrm{BT}}(P)$, we have $F_{\mathrm{BT}}(P; 14, 10, 3) \le 14$. For the reverse inequality, for any $(R_0, R_1, R_2)$ in a Berger–Tung polymatroid associated with $U - Y_2 - (X, Y_1, V)$ and $V - Y_1 - (X, Y_2, U)$, since $\alpha_1 = 10 > 3 = \alpha_2$ and $I(Y_1, Y_2; U, V) = I(Y_2; U) + I(Y_1; V \mid U)$,
$$14 R_0 + 10 R_1 + 3 R_2 \ge 14 H(X \mid U, V) + 10 I(Y_1; V \mid U) + 3 I(Y_2; U) =: B(U, V).$$
By linearity, it suffices to prove $B(U, V) \ge 14$ for every finite-alphabet pair $(U, V)$ with $U - Y_2 - (X, Y_1, V)$ and $V - Y_1 - (X, Y_2, U)$.

1. *Exact reduction to a single-prior inequality.* Define $c_V := I(Y_1; V \mid Y_2 = 0) \in [0, 1]$. Because $V \perp U \mid Y_1$ and $Y_2 = f(Y_1)$ with $Y_1 = 2$ deterministic when $Y_2 = 1$, for every $u$ with $P(u) > 0$ we have $I(Y_1; V \mid Y_2, U = u) = (1 - r_u) c_V$, where $r_u := P(Y_2 = 1 \mid U = u) \in [0, 1]$ and $\sum_u P(u) r_u = 1/2$. Since $X \perp (Y_2, U)$ (so $I(X; U) = 0$ and $I(X; Y_2 \mid U) = 0$) and $X = Y_1$ when $Y_2 = 0$ while $X \perp V$ when $Y_2 = 1$:
   $$I(X; U, V) = I(X; V \mid U) = I(X; V \mid Y_2, U) - I(X; Y_2 \mid U, V) = \frac{1}{2} c_V - I(X; Y_2 \mid U, V),$$
   $$I(Y_1; V \mid U) = I(Y_2; V \mid U) + I(Y_1; V \mid Y_2, U) = I(Y_2; V \mid U) + \frac{1}{2} c_V.$$
   Writing $I_r(\cdot)$ for mutual informations computed under the prior $P_r(Y_2 = 1) = r$ (with the same channels $P_{Y_1 \mid Y_2}$, $P_{X \mid Y_1}$, and $P_{V \mid Y_1}$), since $I(Y_2; U) = \sum_u P(u)(1 - h_2(r_u))$, we obtain the exact identity
   $$B(U, V) - 14 = \sum_{u : P(u) > 0} P(u) \Bigl[ 3\bigl(1 - h_2(r_u)\bigr) + 10 I_{r_u}(Y_2; V) + 14 I_{r_u}(X; Y_2 \mid V) - 2 c_V \Bigr].$$
   Thus it suffices to prove that for every $r \in [0, 1]$ and every channel $P_{V \mid Y_1}$,
   $$3\bigl(1 - h_2(r)\bigr) + 10 I_r(Y_2; V) + 14 I_r(X; Y_2 \mid V) \ge 2 c_V. \tag{$\star$}$$
   If $r \in \{0, 1\}$, the left-hand side of $(\star)$ is $3 \ge 2 \ge 2 c_V$, so assume $r \in (0, 1)$.

2. *Power-series lower bound on $I_r(X; Y_2 \mid V)$.* Let $\Delta(x) := 1 - h_2(x)$. Writing $x = (1 + t)/2$ with $t = 2x - 1 \in [-1, 1]$, the exact Taylor series of $\Delta$ is
   $$\Delta\!\left(\frac{1 + t}{2}\right) = \frac{1}{\ln 2} \sum_{k=1}^{\infty} \frac{t^{2k}}{2k(2k - 1)}.$$
   Since every coefficient is positive and $(1 - q)^{2k} \le (1 - q)^2$ for all $k \ge 1$ and $q \in [0, 1]$,
   $$\Delta\!\left((1 - q) a + \frac{q}{2}\right) = \Delta\!\left(\frac{1 + (1 - q)(2a - 1)}{2}\right) \le (1 - q)^2 \Delta(a),$$
   and subtracting from $(1 - q)\Delta(a)$ yields, for all $q, a \in [0, 1]$,
   $$h_2\!\left((1 - q) a + \frac{q}{2}\right) - (1 - q) h_2(a) - q = (1 - q)\Delta(a) - \Delta\!\left((1 - q) a + \frac{q}{2}\right) \ge q(1 - q)\Delta(a).$$
   For each $v \in \mathcal{V}$, put $m_v := \frac{1}{2}\bigl(P(v \mid Y_1 = 0) + P(v \mid Y_1 = 1)\bigr) = P(v \mid Y_2 = 0)$, $p_{2,v} := P(v \mid Y_2 = 1)$, $pv_v := (1 - r) m_v + r p_{2,v}$, $q_v := r p_{2,v} / pv_v$ (for $pv_v > 0$), and $a_v := P(v \mid Y_1 = 0) / (2 m_v)$ (for $m_v > 0$). Then $c_V = \sum_{m_v > 0} m_v \Delta(a_v)$ and $pv_v (1 - q_v) = (1 - r) m_v$, so
   $$I_r(X; Y_2 \mid V) = \sum_{pv_v > 0} pv_v \left[ h_2\!\left((1 - q_v) a_v + \frac{q_v}{2}\right) - (1 - q_v) h_2(a_v) - q_v \right] \ge (1 - r) \sum_{m_v > 0} m_v\, q_v\, \Delta(a_v).$$

3. *Atom-wise reduction to a two-variable inequality.* Since $I_r(Y_2; V) = \sum_{pv_v > 0} pv_v D_{\mathrm{KL}}(q_v \| r)$ (where $D_{\mathrm{KL}}(q \| r) := q \log_2(q/r) + (1-q)\log_2((1-q)/(1-r))$), and for every $v$ with $m_v > 0$ we have $pv_v \ge (1 - r) m_v$ and $\Delta(a_v) \in [0, 1]$,
   $$10 I_r(Y_2; V) + 14 I_r(X; Y_2 \mid V) \ge (1 - r) \sum_{m_v > 0} m_v\, \Delta(a_v) \bigl[10 D_{\mathrm{KL}}(q_v \| r) + 14 q_v\bigr].$$
   Since $c_V = \sum_{m_v > 0} m_v \Delta(a_v) \in [0, 1]$ gives $3(1 - h_2(r)) \ge 3(1 - h_2(r)) c_V$, inequality $(\star)$ follows once we show that for every $r \in (0, 1)$ and every $q \in [0, 1]$,
   $$L(r, q) := 3\bigl(1 - h_2(r)\bigr) + (1 - r)\bigl[10 D_{\mathrm{KL}}(q \| r) + 14 q\bigr] \ge 2.$$
   For $q > r$, $D_{\mathrm{KL}}(q \| r) \ge 0$ and $14 q > 14 r$, so $L(r, q) > L(r, r)$; hence we may assume $0 \le q \le r$.

4. *Elementary rational verification of $L(r, q) \ge 2$.* Note that $e^{7/10} > 1 + \frac{7}{10} + \frac{49}{200} + \frac{343}{6000} = \frac{12013}{6000} > 2$, so $\ln 2 < \frac{7}{10}$ and $\frac{1}{\ln 2} > \frac{10}{7}$. Retaining the $k = 1$ term of the power series for $\Delta(r)$ gives
   $$1 - h_2(r) \ge \frac{(2r - 1)^2}{2 \ln 2} = \frac{2}{\ln 2}\left(r - \frac{1}{2}\right)^2 > \frac{20}{7}\left(r - \frac{1}{2}\right)^2.$$
   Also, $f(t) := D_{\mathrm{KL}}(t \| r)$ satisfies $f(r) = f'(r) = 0$ and $f''(t) = \frac{1}{(\ln 2)\, t(1 - t)}$ on $(0, 1)$.
   - *Case 1: $0 < r \le 1/2$ and $0 \le q \le r$.* For $t \in (q, r] \subseteq (0, 1/2]$, $t(1 - t) \le r(1 - r)$, so $f''(t) > \frac{10}{7 r(1 - r)}$. Integrating twice from $r$ to $q$ (and extending continuously to $q = 0$) gives $D_{\mathrm{KL}}(q \| r) \ge \frac{5}{7 r(1 - r)}(r - q)^2$. Writing $u := r - q \ge 0$ and completing the square:
     $$10(1 - r) D_{\mathrm{KL}}(q \| r) + 14(1 - r) q \ge \frac{50}{7 r} u^2 + 14(1 - r)(r - u) = 14 r(1 - r) + \frac{50}{7 r}\left(u - \frac{49}{50} r(1 - r)\right)^2 - \frac{343}{50} r(1 - r)^2 \ge 14 r(1 - r) - \frac{343}{50} r(1 - r)^2.$$
     Since $3 \cdot \frac{20}{7}(r - \frac{1}{2})^2 = \frac{15}{7} - \frac{60}{7} r(1 - r)$ and $\frac{343}{50} < 7$,
     $$L(r, q) - 2 > \frac{1}{7} + r(1 - r)\left(\frac{38}{7} - \frac{343}{50}(1 - r)\right) > \frac{1}{7} + r(1 - r)\left(7 r - \frac{11}{7}\right).$$
     If $r \ge \frac{11}{49}$, the second term is nonnegative and $L(r, q) - 2 > \frac{1}{7} > 0$. If $0 < r < \frac{11}{49}$, then $1 - r < 1$ and AM–GM gives $r(1 - r)\bigl(\frac{11}{7} - 7r\bigr) < 7 r\bigl(\frac{11}{49} - r\bigr) \le 7\bigl(\frac{11}{98}\bigr)^2 = \frac{121}{1372} < \frac{196}{1372} = \frac{1}{7}$, so $L(r, q) - 2 > \frac{75}{1372} > 0$.
   - *Case 2: $1/2 \le r < 1$ and $0 \le q \le r$.* For all $t \in (0, 1)$, $t(1 - t) \le 1/4$, so $f''(t) > \frac{40}{7}$ and integrating twice gives $D_{\mathrm{KL}}(q \| r) \ge \frac{20}{7}(r - q)^2$. Completing the square in $u := r - q$ yields
     $$10 D_{\mathrm{KL}}(q \| r) + 14 q \ge \frac{200}{7} u^2 + 14(r - u) = 14 r + \frac{200}{7}\left(u - \frac{49}{200}\right)^2 - \frac{343}{200} \ge 14 r - \frac{343}{200}.$$
     Setting $s := 1 - r \in (0, 1/2]$,
     $$L(r, q) - 2 > \frac{60}{7}\left(\frac{1}{2} - s\right)^2 + s\left(14(1 - s) - \frac{343}{200}\right) - 2 = \frac{1}{7} + \frac{5199}{1400} s - \frac{38}{7} s^2.$$
     Because this quadratic is concave in $s$, its minimum on $[0, 1/2]$ occurs at an endpoint: at $s = 0$ it equals $\frac{1}{7} > 0$, and at $s = 1/2$ it equals $\frac{1}{7} + \frac{5199}{2800} - \frac{38}{28} = \frac{1799}{2800} > 0$.

Thus $L(r, q) > 2$ for all $r \in (0, 1)$ and $q \in [0, 1]$, proving $(\star)$ and $F_{\mathrm{BT}}(P; 14, 10, 3) = 14$. $\square$

## Verification

All four theorems and every algebraic, rational, and numerical claim were independently verified by the reproducible Python script [verify_two_helpers.py](code/verify_two_helpers.py), which exits with status `0` and checks:

- **Claims 1–2:** On $X = (W, Y_1 \oplus Y_2)$ with $W \sim \mathrm{Bern}(1/2)$ and $Y_1, Y_2 \mid W=0 \sim \mathrm{Bern}(0.1)$, $Y_1, Y_2 \mid W=1 \sim \mathrm{Bern}(0.9)$, verified $I(Y_1; Y_2) \approx 0.319923$, $I(Y_1; Y_2 \mid X) \approx 0.257914$, $I(Y_1; Y_2 \mid W) = 4.44 \times 10^{-16}$, $H(W \mid X) = 0$; verified exact equality between Claim 1's objective at $(\beta, \gamma) = (\alpha_1, \alpha_2)$ and the Berger–Tung objective to $\le 3.55 \times 10^{-15}$ across 30 random channel pairs and weight vectors; exhaustively enumerated all $15 \times 15 = 225$ pairs of $n=2$ deterministic helper maps at $\alpha = (6, 2, 1)$ and $\alpha = (2.5, 1.8, 1.0)$, confirming $F_2/2 = F_{\mathrm{BT}}(P; \alpha)$; and checked Claim 1's lower bound against exhaustive $n=2$ deterministic maps on a random general 3-DMS.
- **Claim 3:** On the binary symmetric Markov chain with $p_0 = 0.15, p_2 = 0.25, \alpha_0 = 5, \alpha_1 = 2$, verified $q^* \approx 0.095741 < p_2 = 0.25$, $F_{\mathrm{nested}}(U=Y_2, \alpha_2=0) \approx 4.485292 < F_{\mathrm{genie}, 2} \approx 4.529223$ (strict gap $\approx 0.043931$ bits), $I(X; Y_2) \approx 0.090264$, and strict looseness for all $0 < \alpha_2 < 0.048289$. At integer weights $(500, 200, 1)$, $F_{\mathrm{nested}} \le 449.5292 < 453.0126 \le R^*(P; 500, 200, 1) \le F_{\mathrm{BT}} \approx 453.9223$ (a strict gap of $> 3.48$ weighted bits).
- **Claim 4:** Checked all exact rational/integer assertions using Python's `fractions.Fraction` ($1 + 7/10 + 49/200 + 343/6000 = 12013/6000 > 2$, $2^{14} = 16384 < 19683 = 3^9$, Case 1 lower bound $75/1372 > 0$, Case 2 endpoint values $1/7 > 0$ and $1799/2800 > 0$); checked the power-series inequality on a $201 \times 201$ grid (minimum margin $0.0$); verified the explicit nested rate triple $(0.75, 0.25, 0.311278)$ has cost $\frac{35}{2} - \frac{9}{4}\log_2 3 \approx 13.933834 < 14$ (optimizing the Z-channel parameter reaches $13.905882$); and numerically optimized $F_{\mathrm{BT}}(P; 14, 10, 3)$ over channels up to $|\mathcal{U}| = 4, |\mathcal{V}| = 6$, confirming $F_{\mathrm{BT}} = 14.00000000$.

These are mathematical proofs verified computationally where applicable; no Lean proof file was created because the unrestricted frozen `Statement` remains open.

## Dead ends

1. **Closing the intermediate-$\alpha_2$ gap for stochastically degraded chains $X - Y_1 - Y_2$.** For the binary symmetric Markov chain $p_0 = 0.15, p_2 = 0.25, \alpha_0 = 5, \alpha_1 = 2$ at $\alpha_2 \in \{0.05, 0.10, 0.20\}$, we tested Claim 1 over intermediate binary Markov variables $X - Y_1 - W - Y_2$ (decomposing $\mathrm{BSC}(p_2)$ as $\mathrm{BSC}(q_1) \circ \mathrm{BSC}(q_2)$) and over $(\beta, \gamma)$. The best lower bound within that family occurred at $W = Y_2, \beta = \gamma = \alpha_2$, which beats $F_{\mathrm{nested}}$ for $\alpha_2 < 0.04829$ but drops below $F_{\mathrm{nested}}$ for $\alpha_2 \ge 0.05$, leaving a gap of $\approx 0.043$ bits between $F_{\mathrm{nested}}$ and $F_{\mathrm{BT}}$ at $\alpha_2 = 0.20$. Meanwhile, $n = 2$ Berger–Tung matched $n = 1$ Berger–Tung to $10^{-6}$ at $\alpha_2 \in \{0.05, 0.20, 0.35\}$, and random searches over binary Markov chains found no Körner–Marton linear code beating Berger–Tung. The fundamental obstruction to proving Berger–Tung tightness for general stochastically degraded $X - Y_1 - Y_2$ is that in Claim 1 with $Q_t = W^{\neq t}$, $I(M_2; W^n)$ cannot be lower-bounded by $\sum_t I(M_2; W_t \mid W^{\neq t})$ (as shown by $M_2 = \bigoplus_{t=1}^n W_t$, which has $H(M_2)/n = 1/n \to 0$ yet $I(M_2; W_t \mid W^{\neq t}) = 1$ for every $t$).
2. **Conditionally independent helpers given their Gács–Körner common part ($Y_1 \perp Y_2 \mid W$ with $W = g_1(Y_1) = g_2(Y_2)$).** This class generalizes both $Y_1 \perp Y_2$ and $Y_2 = f(Y_1)$. While $M_1 \perp M_2 \mid W^n$ holds and gives an exact decomposition of $H(M_1, M_2)$, attempting to single-letterize via $Q_t = W^{\neq t}$ encounters the same parity overcounting obstruction for $I(M_1, M_2; W^n)$ whenever both helpers have nontrivial private observations $Z_1, Z_2$ beyond $W$.
3. **Resolving the full computability statement.** Because [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) embedded the general binary Körner–Marton sum-rate promise problem into `LosslessSourceCodingTwoHelpers.Statement` at weights $(2, 1, 1)$, neither a general halting algorithm nor an undecidability proof is within reach of our auxiliary-channel outer bound.

## Novelty check

We searched the primary multiterminal source coding literature (Ahlswede–Körner 1975; Wyner 1975; Csiszár–Körner 1981; Wagner–Anantharam 2008; El Gamal–Kim 2011; Courtade–Weissman 2014; and web searches for `"two helpers" "Berger-Tung" "tight"`, `"Y1" "Y2" "f(X)" "Berger-Tung"`, `"degraded" "two helpers" "converse"`, and `"Berger-Tung" "Y2 = f(Y1)"`) and consulted all three prior attempts in this directory: [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md), and [2026-12-05-claude-opus-5-5-helper-sees-source.md](2026-12-05-claude-opus-5-5-helper-sees-source.md).

- **Claim 1** is inspired by the auxiliary-variable decoupling technique of Wagner–Anantharam (2008), adapted specifically to the weighted support function of the lossless two-helper problem with two relaxation parameters $(\beta, \gamma)$ and no auxiliary-receiver distortion step.
- **Claim 2** gives a new, unified sufficient condition ($Y_1 \perp Y_2 \mid W$ and $W - X - (Y_1, Y_2)$) for exact Berger–Tung tightness in lossless two-helper coding. While its extreme cases $W = \emptyset$ (independent helpers, [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md)) and $W = X$ (lossless 2-CEO, Courtade–Weissman 2014) are known, we did not find the general intermediate condition $Y_1 \perp Y_2 \mid W$ with $W - X - (Y_1, Y_2)$ (or the elementary chain-rule proof recovering Courtade–Weissman without logarithmic loss) in the consulted sources.
- **Claim 3(a)**'s limit $F_{\mathrm{genie}, 2}$ is the classical helper-with-decoder-side-information region (El Gamal–Kim 2011, Ch. 10), strengthened here by the $+\alpha_2 I(X; Y_2)$ term from Claim 1. **Claim 3(b)** is a new analytic proof that the nested outer bound $\mathcal{R}_{\mathrm{nested}}$ of [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md) is strictly loose for stochastically degraded Markov chains $X - Y_1 - Y_2$, resolving the open caveat in [2026-12-05-claude-opus-5-5-helper-sees-source.md](2026-12-05-claude-opus-5-5-helper-sees-source.md) (Claim 5).
- **Claim 4** provides a clean, completely analytic, non-algebraic separation $\mathcal{R}_{\mathrm{BT}}(P) \subsetneq \mathcal{R}(P)$ for deterministically degraded helpers $Y_2 = f(Y_1)$. While nested conditional covering is known to be achievable when $Y_2 = f(Y_1)$, we did not find an explicit proof that single-letter Berger–Tung fails even for deterministically degraded helpers with $X \perp Y_2$ and no modulo-sum structure.

## What remains open

1. **Exact rate region for stochastically degraded helpers $X - Y_1 - Y_2$ in the cone $\alpha_0 > \alpha_1 > \alpha_2 > 0$.** Claim 3 proves $\mathcal{R}(P) \subsetneq \mathcal{R}_{\mathrm{nested}}(P)$, while our $n = 2$ tests showed no improvement over single-letter Berger–Tung for binary symmetric chains $X - Y_1 - Y_2$. Determining whether $\mathcal{R}(P) = \mathcal{R}_{\mathrm{BT}}(P)$ holds for every stochastically degraded chain with no nontrivial deterministic factor of $Y_1$ in $Y_2$, or whether multi-letter coding can beat $\mathcal{R}_{\mathrm{BT}}(P)$ even under stochastic degradation, remains open.
2. **Conditionally independent helpers given a Gács–Körner common part ($Y_1 \perp Y_2 \mid W$, $W = g_1(Y_1) = g_2(Y_2)$).** Determining whether a single-letter characterization holds when both helpers also have private observations beyond $W$.
3. **The unrestricted problem and computability of $R^*(P; \alpha_0, \alpha_1, \alpha_2)$.** Resolving the frozen Lean `Statement` remains at least as hard as resolving the computability of the general binary Körner–Marton modulo-two sum-rate problem.

## References

- Prior attempts in this directory: [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), [2026-12-03-codex-attack-two-helpers.md](2026-12-03-codex-attack-two-helpers.md), and [2026-12-05-claude-opus-5-5-helper-sees-source.md](2026-12-05-claude-opus-5-5-helper-sees-source.md).
- Verification code: [verify_two_helpers.py](code/verify_two_helpers.py).
- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded broadcast channels," *IEEE Trans. Inf. Theory*, vol. 21, no. 6, pp. 629–637, 1975.
- A. D. Wyner, "On source coding with side information at the decoder," *IEEE Trans. Inf. Theory*, vol. 21, no. 3, pp. 294–300, 1975.
- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 219–221, 1979.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011).
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source coding," *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 10 and Ch. 12.
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss," *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 740–761, 2014.
