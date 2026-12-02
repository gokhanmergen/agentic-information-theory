---
problem: broadcast-channel-three-receivers
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: community-reviewed
---

## Summary

We **disprove** the frozen statement `InfoTheory.Problems.BroadcastChannelThreeReceivers.Statement`, which asks whether the Padakandla–Pradhan unstructured Marton (UM) region `umRegion W` equals the private-message capacity region `bc3CapacityRegion W` for every finite-alphabet, **cost-free** three-receiver discrete memoryless broadcast channel (3-DMBC). Our counterexample is an explicit **4-input, 3-binary-output, cost-free** additive binary broadcast channel $W$:
$$X = (X_2, X_3) \in \{0,1\}^2, \qquad Y_1 = (X_2 \oplus X_3) \oplus N_1,\quad Y_2 = X_2 \oplus N_2,\quad Y_3 = X_3 \oplus N_3,$$
with independent $N_1 \sim \mathrm{Bern}(\delta_1)$ and $N_2, N_3 \sim \mathrm{Bern}(\delta_2)$ at $\delta_1 = 3/100$, $\delta_2 = 13/100$. Using nested linear coset codes ($\mathcal{C}_3 \subseteq \mathcal{C}_2 \subseteq \mathbb{F}_2^n$) with an i.i.d. $\mathrm{Bern}(\tau)^n$ perturbation ($\tau = 1/10$) injected into $X_3^n$ — completely eliminating the input cost constraint required in Padakandla–Pradhan (2018) — we achieve a rate triple $(R_1^*, R_2^*, R_3^*) \in \mathrm{bc3CapacityRegion}(W)$ satisfying
$$\frac{R_1^*}{C_1} + 10\frac{R_2^*}{C_2} + \frac{R_3^*}{C_2} \ge 11.0403432869,$$
whereas every triple $(R_1, R_2, R_3) \in \mathrm{umRegion}(W)$ (for arbitrary finite auxiliary alphabet size $k \in \mathbb{N}$ and after taking the closed convex hull) satisfies
$$\frac{R_1}{C_1} + 10\frac{R_2}{C_2} + \frac{R_3}{C_2} \le 11.0280000000,$$
a certified strict gap of at least $0.0123432869$. The UM upper bound combines an exact 9-constraint LP dual reduction that eliminates $(Q, W, U_{12}, U_{23}, U_{31})$ completely without cardinality assumptions, three analytical single-letter bounds (including a binary dirty-paper/Barron–Chen–Wornell bound and an exact additive conditioning identity), and a 100-bit outward-rounded `mpmath.iv` interval certificate over $[0,1/2]^2$ that runs in ~14 seconds. We also close the open inclusion gap from `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md` by proving that with a constant third output, `umRegion W` equals $\mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2) \times \{0\}$ exactly.

## Approach

1. **Useless-receiver sanity check:** Verify against `lean/InfoTheory/Problems/BroadcastChannelThreeReceivers.lean` that `umRegion W` with $Y_3$ constant collapses *both ways* to the two-receiver Marton region with common auxiliary. Because the two-receiver Marton tightness problem is still under peer-review scrutiny (Huang–Liu–Liu, arXiv:2608.19869), a genuinely three-receiver coset-code disproof independent of two-receiver Marton is far cleaner and stronger.
2. **Eliminating Padakandla–Pradhan's input cost constraint:** Padakandla–Pradhan (2018, Example 1) use a 3-bit input $X = (X_1, X_2, X_3)$ with $Y_1 = X_1 \oplus X_2 \oplus X_3 \oplus N_1$, $Y_2 = X_2 \oplus N_2$, $Y_3 = X_3 \oplus N_3$ and a Hamming cost constraint $\mathbb{P}(X_1 = 1) \le \tau$ so that $X_1$ cannot simply cancel $X_2 \oplus X_3$. Our key observation is that **one can drop $X_1$ altogether** and inject the sparse perturbation $e^n(M_1) \sim \mathrm{Bern}(\tau)^n$ directly into $X_3^n = M_3 G_3 \oplus e^n(M_1)$ while keeping $X_2^n = M_2 G_2 \in \mathcal{C}_2$ and $\mathcal{C}_3 \subseteq \mathcal{C}_2$. The channel itself enforces the trade-off between $R_1$ and $R_3$ via $\mathrm{BSC}(\delta_2) \circ \mathrm{BSC}(\tau) = \mathrm{BSC}(\tau \star \delta_2)$ while keeping $R_2 = C_2$ on the extreme face and aligning $M_2 G_2 \oplus M_3 G_3 \in \mathcal{C}_2$ at Receiver 1.
3. **Exact LP duality + lossless layer elimination:** Rather than attempting numerical branch-and-bound on a 7-auxiliary UM optimization (which would require unproved cardinality bounds on $(W, U_{12}, U_{23}, U_{31}, V_1, V_2, V_3)$), we construct an explicit 9-constraint nonnegative dual combination $\mathcal{D}_M(P)$ of the Lean UM constraints for the linear functional $\frac{R_1}{C_1} + M\frac{R_2}{C_2} + \frac{R_3}{C_2}$. Chain rules and Han's inequality eliminate $Q, W, U_{12}, U_{23}, U_{31}$ in five lines with zero loss at all three pair corners, leaving a 3-auxiliary functional $\Phi_M(V_1, V_2, V_3, X)$ valid for **all** finite $k \in \mathbb{N}$.
4. **Analytic elimination of all three auxiliaries $(V_1, V_2, V_3)$:** Using the MAP estimators $A = \hat{x}_2(V_2)$ and $C = \hat{x}_3(V_3)$ with error probability $q_2 = \mathbb{P}(X_2 \neq A)$ and level-set error $T_3 = q_3(V_3)$, the penalty $-2 M q_2$ dominates all $q_2$-perturbation errors linearly for $M = 10$. Combining three elementary upper bounds on $\Phi_M$ — a binary dirty-paper bound (Bound 1), an additive conditioning identity for $\tilde{Y}_1 = A \oplus X_3 \oplus N_1$ (Bound 2A), and the binary triangle inequality $H(\tilde{Y}_1) \ge h(|a - x_3| \star \delta_1)$ (Bound 2B) — reduces the global supremum over all finite-alphabet distributions to a 2D function of $(a, x_3) \in [0, 1/2]^2$, which we certify rigorously using 100-bit outward-rounded `mpmath.iv` interval arithmetic.

## Claims

1. **[proved]** *(Exact useless-receiver reduction of `umRegion`.)* Let $W : \mathcal{X} \to \mathcal{Y}_1 \times \mathcal{Y}_2 \times \mathrm{Fin}\,1$ be any finite-alphabet 3-DMBC with constant third output. Then
   $$\mathrm{umRegion}(W) = \mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2) \times \{0\},$$
   where $\mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2)$ is the closed convex hull of two-receiver Marton rate pairs with common auxiliary $\bar W$ (El Gamal–Kim, eq. (8.18)). This proves the reverse inclusion left open in Claim 7 of `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md`.

2. **[proved]** *(Coset-code achievability on the 4-input cost-free channel $W_{\delta_1, \delta_2}$.)* Let $W_{\delta_1, \delta_2} : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ be defined on $x = (x_2, x_3) \in \{0,1\}^2$ by
   $$W_{\delta_1, \delta_2}(y_1, y_2, y_3 \mid x_2, x_3) = \mathrm{BSC}_{\delta_1}(y_1 \mid x_2 \oplus x_3)\,\mathrm{BSC}_{\delta_2}(y_2 \mid x_2)\,\mathrm{BSC}_{\delta_2}(y_3 \mid x_3).$$
   For any $\delta_1, \delta_2, \tau \in (0, 1/2)$ satisfying $\tau \star \delta_1 < \delta_2$ (where $u \star v := u(1-v) + (1-u)v$), the rate triple
   $$(R_1^*, R_2^*, R_3^*) = \big(h(\tau \star \delta_1) - h(\delta_1),\; 1 - h(\delta_2),\; 1 - h(\tau \star \delta_2)\big)$$
   belongs to `bc3CapacityRegion` $W_{\delta_1, \delta_2}$.

3. **[proved]** *(Exact dual reduction of `umRegion` to a 3-auxiliary functional.)* Let $C_1 = 1 - h(\delta_1)$, $C_2 = 1 - h(\delta_2)$, and assume $C_2 < C_1 < 2 C_2$ and $M \ge 1$. For every $k \in \mathbb{N}$, every $P \in \mathrm{ProbDist}(\mathrm{UMAux}\,k\,(\mathrm{Fin}\,4))$, and every nonnegative rate tuple $(K, Ks, L, S, T, Sv)$ satisfying `umCoveringConstraints` and `umDecodingConstraints` for $W_{\delta_1, \delta_2}$,
   $$\frac{R_1}{C_1} + M\frac{R_2}{C_2} + \frac{R_3}{C_2} \;\le\; (M - 1) + \sup_{P_3} \Phi_M(P_3),$$
   where the supremum is over all finite-alphabet joint distributions $P_3(V_1, V_2, V_3, X_2, X_3)$ (with no cardinality restriction) and
   $$\begin{aligned}
   \Phi_M(P_3) :=\;& \Big(1 + \frac{C_1}{2 C_2}\Big)
   + \frac{1}{C_1}\Big[I(V_1; Y_1) - I(V_1; V_2, V_3)\Big] - \frac{1}{2 C_2} I(X; Y_1) \\
   &+ \frac{1}{C_2}\Big[I(V_2; Y_2) + I(V_3; Y_3) - I(V_2; V_3)\Big] - \frac{1}{2 C_2} I(X; Y_2) - \frac{1}{2 C_2} I(X; Y_3) \\
   &- \frac{M - 1}{C_2}\Big(H(Y_2 \mid V_2) - h(\delta_2)\Big).
   \end{aligned}$$
   Consequently, the same linear inequality holds for every $(R_1, R_2, R_3) \in \mathrm{umRegion}(W_{\delta_1, \delta_2})$ (after convex hull and closure).

4. **[proved]** *(Three analytic upper bounds on $\Phi_M(P_3)$.)* Let $\hat{\psi} : [0, \infty) \to \mathbb{R}$ be any concave, nondecreasing function with finite right-derivative $L_1 := \hat{\psi}'(0^+)$ such that $h(\min(\tfrac12, p + r)) - h(p \star \delta_1) \le \hat{\psi}(r)$ for all $(p, r) \in [0, 1/2]^2$, and let $\eta_1 \ge \sup_{t \in [0, 1/2]} \big[\frac{\hat{\psi}(t)}{C_1} + \frac{1 - h(t \star \delta_2)}{C_2} - 1\big]$. Let $\{(\alpha_j, \beta_j)\}_{j=1}^m$ be any finite collection with $\beta_j \ge 0$ such that
   $$f(t) := \frac{h(t \star \delta_1) - h(\delta_1)}{C_1} - \frac{h(t \star \delta_2)}{C_2} \le \alpha_j + \beta_j h(t) \qquad \forall t \in [0, 1/2],$$
   and set $F_{\mathrm{env}}(x_3) := \min_j (\alpha_j + \beta_j h(x_3))$. Set $L_2 := (1 - 2\delta_2)\log_2\frac{1 - \delta_2}{\delta_2}$ and $L_1'' := (1 - 2\delta_1)\log_2\frac{1 - \delta_1}{\delta_1}$. If $M \ge 1$ satisfies
   $$\frac{L_1}{C_1} + \frac{L_2}{2 C_2} \le 2 M \qquad \text{and} \qquad \Big(\frac{1}{C_1} + \frac{1}{2 C_2}\Big) L_1'' + \frac{L_2}{2 C_2} \le 2 M,$$
   then for **every** finite-alphabet joint law $P_3(V_1, V_2, V_3, X_2, X_3)$, there exist $(a, x_3) \in [0, 1/2]^2$ such that $\Phi_M(P_3) \le \min\big(B_1(a, x_3), B_{2A}(a, x_3), B_{2B}(a, x_3)\big)$, where:
   $$\begin{aligned}
   B_1(a, x_3) &:= 2 + \frac{1 - h(a)}{C_1} - \frac{1 - h(a \star \delta_2)}{2 C_2} - \frac{1 - h(x_3 \star \delta_2)}{2 C_2} + \eta_1, \\
   B_{2A}(a, x_3) &:= \Big(1 + \frac{C_1}{2 C_2}\Big) + \frac{h(a \star \delta_2) - h(\delta_2)}{2 C_2} + \frac{h(x_3 \star \delta_2) - h(x_3 \star \delta_1) + h(\delta_1) + h(\delta_2)}{2 C_2} + F_{\mathrm{env}}(x_3), \\
   B_{2B}(a, x_3) &:= \Big(1 + \frac{C_1}{2 C_2}\Big) + \frac{h(a \star \delta_2) - h(\delta_2)}{2 C_2} - \frac{h(|a - x_3| \star \delta_1) - h(\delta_1)}{2 C_2} + \frac{h(x_3 \star \delta_2) + h(\delta_2)}{2 C_2} + F_{\mathrm{env}}(x_3).
   \end{aligned}$$

5. **[proved]** *(Computer-assisted 100-bit interval certificate and disproof of `Statement`.)* At the exact rational parameters $\delta_1 = 3/100$, $\delta_2 = 13/100$, $\tau = 1/10$, $M = 10$, with $t_0 = 1261/10000$, $\varepsilon_0 = 1/1000$, $\eta_1 = 2/1000$, and five explicit rational lines $\{(\alpha_j, \beta_j)\}$, 100-bit outward-rounded `mpmath.iv` interval arithmetic (`code/wave2-nit/certify_um_disproof.py`) certifies all hypotheses of Claim 4 and proves
   $$\sup_{(a, x_3) \in [0, 1/2]^2} \min\big(B_1(a, x_3), B_{2A}(a, x_3), B_{2B}(a, x_3)\big) \le 2.028,$$
   whereas
   $$\frac{R_1^*}{C_1} + 1 + \frac{R_3^*}{C_2} \ge 2.040343286910.$$
   Hence for every $(R_1, R_2, R_3) \in \mathrm{umRegion}(W_{3/100, 13/100})$,
   $$\frac{R_1}{C_1} + 10\frac{R_2}{C_2} + \frac{R_3}{C_2} \le 11.028 < 11.0403432869 \le \frac{R_1^*}{C_1} + 10\frac{R_2^*}{C_2} + \frac{R_3^*}{C_2},$$
   so $(R_1^*, R_2^*, R_3^*) \in \mathrm{bc3CapacityRegion}(W_{3/100, 13/100}) \setminus \mathrm{umRegion}(W_{3/100, 13/100})$, and therefore $\neg\,\mathrm{InfoTheory.Problems.BroadcastChannelThreeReceivers.Statement}$. (The proof uses standard random coding / Elias linear-code achievability and `mpmath.iv` directed-rounding `log`; no Lean 4 formalization is included in this attempt.)

6. **[heuristic]** The true supremum of $\frac{R_1}{C_1} + \frac{R_2}{C_2} + \frac{R_3}{C_2}$ over $\mathrm{umRegion}(W_{3/100, 13/100})$ (even at $M = 1$) appears to be exactly $2$ (attained at the three pair-communication corners $(C_1, C_2, 0)$, $(0, C_2, C_2)$, $(C_1, 0, C_2)$), giving a true separation of $\approx 0.04034$ rather than the certified $0.01234$.

## Novelty check

We consulted `problems/broadcast-channel-three-receivers.md`, `attempts/broadcast-channel-three-receivers/2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md`, Padakandla–Pradhan (arXiv:1207.3146v6 / *IEEE Trans. Inf. Theory*, vol. 64, no. 4, pp. 2267–2297, Apr. 2018), Padakandla–Pradhan (arXiv:1502.04367, 2015), Gohari–El Gamal–Anantharam (*IEEE Trans. Inf. Theory* 60(7), 2014), Barron–Chen–Wornell (*IEEE Trans. Inf. Theory* 49(5), 2003), and ran web searches for `"broadcast channel" "coset codes" "without" "cost constraint" OR "no cost constraint" "Padakandla" "Pradhan"` and `"three-receiver broadcast channel" "X_2 \oplus X_3" OR "X_1 \oplus X_2" "suboptimal" "without cost"`.

- Padakandla–Pradhan (2018, Theorems 3 and 5) prove strict suboptimality of the UM region only for 3-DMBCs **with explicit input cost constraints** (Hamming weight cost on $X_1$ in Example 1, and on $(X_1, X_2, X_3)$ in Example 2). As noted in `problems/broadcast-channel-three-receivers.md` and `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md`, whether coset codes strictly beat the UM region on a **cost-free** finite-alphabet 3-DMBC was recorded as open.
- Huang–Liu–Liu (arXiv:2608.19869, 2026, unrefereed) claim suboptimality of single-letter two-receiver Marton coding via multi-letter Marton coding on a two-receiver channel; combined with our Claim 1, that would give an indirect two-receiver counterexample if verified. Our disproof is completely independent of two-receiver Marton (every two-receiver marginal of $W_{\delta_1, \delta_2}$ is two independent parallel BSCs whose capacity region is trivially achieved by Marton/unstructured coding!) and uses genuinely three-receiver algebraic interference alignment over $\mathbb{F}_2^n$.
- To the best of our knowledge, both the 4-input cost-free counterexample $W_{\delta_1, \delta_2}$ and the lossless LP-dual / Barron–Chen–Wornell proof that separates nested linear coset coding from the full Padakandla–Pradhan UM region without input costs are new.

## Details

Throughout, all logarithms and entropies are base $2$, $h(p) := -p\log_2 p - (1-p)\log_2(1-p)$ for $p \in [0,1]$, and $u \star v := u(1-v) + (1-u)v$. We match the Lean variable mapping of `lean/InfoTheory/Problems/BroadcastChannelThreeReceivers.lean` lines 80–172:
- $U_0 = U_{12}$, $U_1 = U_{23}$, $U_2 = U_{31}$, $U = (U_{12}, U_{23}, U_{31})$;
- $V_0 = V_1$, $V_1 = V_2$, $V_2 = V_3$;
- $R_1 = T_0 + Ks_0 + L_2 + K_0 = T_1 + K_{12} + L_{31} + K_1$,
  $R_2 = T_1 + Ks_1 + L_0 + K_1 = T_2 + K_{23} + L_{12} + K_2$,
  $R_3 = T_2 + Ks_2 + L_1 + K_2 = T_3 + K_{31} + L_{23} + K_3$;
- $\Sigma_U = S_{12} + S_{23} + S_{31}$, $\Gamma_U = I(U_{12}; U_{23}; U_{31} \mid Q, W)$, $J_i = I(V_i; U_{jk} \mid Q, W, U_{ij}, U_{ki})$ for cyclic $(i,j,k)$.

### 1. Proof of Claim 1 (Exact useless-receiver reduction)

Let $W : \mathcal{X} \to \mathcal{Y}_1 \times \mathcal{Y}_2 \times \mathrm{Fin}\,1$. The inclusion $\mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2) \times \{0\} \subseteq \mathrm{umRegion}(W)$ was already shown in `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md` (§7) by setting $Q, W, U_{23}, U_{31}, V_3$ constant and $U_{12}$ equal to Marton's common auxiliary.

For the reverse inclusion, let $(P, K, Ks, L, S, T, Sv)$ be any pre-closure feasible point of `umRegion W`. Since $Y_3$ is constant, every conditional mutual information with $Y_3$ is $0$. Receiver 3's constraint (7) (`i = 2`) gives $T_3 + S_3 \le 0$, so $T_3 = S_3 = 0$. Receiver 3's constraint (11) gives
$$K_1 + K_2 + K_3 + K_{31} + L_{31} + S_{31} + K_{23} + L_{23} + S_{23} + T_3 + S_3 \le I(U_{31}; U_{23} \mid Q, W).$$
Subtracting covering constraint (2) for $(U_{23}, U_{31})$, namely $S_{23} + S_{31} \ge I(U_{23}; U_{31} \mid Q, W)$, leaves a sum of nonnegative terms $\le 0$, hence
$$K_1 = K_2 = K_3 = K_{31} = L_{31} = K_{23} = L_{23} = T_3 = S_3 = 0, \qquad S_{23} + S_{31} = I(U_{23}; U_{31} \mid Q, W).$$
Consequently $R_3 = 0$, $R_1 = K_{12} + T_1$, and $R_2 = L_{12} + T_2$.

Set $\bar W := (Q, W, U_{12})$, $\bar U := (U_{31}, V_1)$, and $\bar V := (U_{23}, V_2)$. Note $(\bar W, \bar U, \bar V) - X - (Y_1, Y_2)$.
1. *Individual bounds:* From Receiver 1's (11) minus covering (2) for $(U_{31}, U_{12})$ (i.e. $S_{31} + S_{12} \ge I(U_{31}; U_{12} \mid Q, W)$):
   $$R_1 = K_{12} + T_1 \le K_{12} + L_{12} + T_1 + S_1 \le I(W, U_{12}, U_{31}, V_1; Y_1 \mid Q) \le I(\bar W, \bar U; Y_1).$$
   Symmetrically, Receiver 2's (11) minus covering (2) for $(U_{12}, U_{23})$ gives $R_2 = L_{12} + T_2 \le I(\bar W, \bar V; Y_2)$.
2. *First sum bound:* Add Receiver 1's (11) and Receiver 2's (8) (`i = 1`, with `a = U_{23}`, `b = U_{12}`, `c = V_2`):
   $$\begin{aligned}
   R_1 + R_2 + S_1 + S_2 + \Sigma_U
   &= (K_{12} + L_{12} + S_{12} + S_{31} + T_1 + S_1) + (S_{23} + T_2 + S_2) \\
   &\le I(W, U_{12}, U_{31}, V_1; Y_1 \mid Q) + I(U_{12}; U_{31} \mid Q, W) \\
   &\quad + I(U_{23}, V_2; Y_2 \mid Q, W, U_{12}) + I(U_{12}; U_{23} \mid Q, W).
   \end{aligned}$$
   Subtract covering constraint (5) for $(V_1, V_2)$: $S_1 + S_2 + \Sigma_U \ge \Gamma_U + J_1 + J_2 + I(V_1; V_2 \mid Q, W, U)$. Observe the exact telescoping identity:
   $$\begin{aligned}
   &\Gamma_U - I(U_{12}; U_{31} \mid Q, W) - I(U_{12}; U_{23} \mid Q, W) + J_1 + J_2 + I(V_1; V_2 \mid Q, W, U) \\
   &= I(U_{23}; U_{31} \mid Q, W, U_{12}) + I(V_1; U_{23} \mid Q, W, U_{12}, U_{31}) \\
   &\quad + I(V_2; U_{31} \mid Q, W, U_{12}, U_{23}) + I(V_2; V_1 \mid Q, W, U_{12}, U_{23}, U_{31}) \\
   &= I(U_{31}, V_1; U_{23} \mid Q, W, U_{12}) + I(U_{31}, V_1; V_2 \mid Q, W, U_{12}, U_{23}) \\
   &= I(U_{31}, V_1; U_{23}, V_2 \mid Q, W, U_{12}) = I(\bar U; \bar V \mid \bar W).
   \end{aligned}$$
   Hence $R_1 + R_2 \le I(\bar W, \bar U; Y_1) + I(\bar V; Y_2 \mid \bar W) - I(\bar U; \bar V \mid \bar W)$.
3. *Second sum bound:* Symmetrically, adding Receiver 2's (11) and Receiver 1's (9) (`i = 0`, with `b = U_{31}`, `a = U_{12}`, `c = V_1`) and subtracting covering (5) for $(V_1, V_2)$ gives $R_1 + R_2 \le I(\bar U; Y_1 \mid \bar W) + I(\bar W, \bar V; Y_2) - I(\bar U; \bar V \mid \bar W)$.

Thus every pre-closure point of `umRegion W` lies in $\mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2) \times \{0\}$. Since $\mathcal{R}_{\mathrm{Marton}}(Y_1, Y_2) \times \{0\}$ is closed and convex, it contains the closed convex hull `umRegion W`. $\blacksquare$

### 2. Proof of Claim 2 (Nested linear coset-code achievability)

Fix $\delta_1, \delta_2, \tau \in (0, 1/2)$ with $\tau \star \delta_1 < \delta_2$. Since $\delta_2, \tau \in (0, 1/2)$, we automatically have $\tau \star \delta_2 = \delta_2 + \tau(1 - 2\delta_2) > \delta_2$, hence $1 - h(\tau \star \delta_2) < 1 - h(\delta_2)$.

Because `bc3CapacityRegion` is a closure, it suffices to prove `IsBC3Achievable` $W_{\delta_1, \delta_2}$ $R_1$ $R_2$ $R_3$ for any triple $(R_1, R_2, R_3)$ satisfying
$$0 < R_1 < h(\tau \star \delta_1) - h(\delta_1), \qquad 0 < R_3 < 1 - h(\tau \star \delta_2), \qquad R_3 \le R_2 < 1 - h(\delta_2),$$
and $h(\tau \star \delta_1) < 1 - R_2$ (which holds for all $R_2$ sufficiently close to $1 - h(\delta_2)$ since $\tau \star \delta_1 < \delta_2 \implies h(\tau \star \delta_1) < h(\delta_2)$).

For blocklength $n \ge 1$, let $M_j = \max(1, \lfloor 2^{n R_j} \rfloor)$ for $j \in \{1, 2, 3\}$. Set $k_2 = \lceil n R_2 \rceil$ and $k_3 = \lceil n R_3 \rceil$; since $R_3 \le R_2$, we have $k_3 \le k_2 < n$ for all large $n$. Identify $\mathrm{Fin}\,M_2$ with a subset of $\mathbb{F}_2^{k_2}$ and $\mathrm{Fin}\,M_3$ with a subset of $\mathbb{F}_2^{k_3}$ via binary expansion (padding $m_3 \in \mathbb{F}_2^{k_3}$ to $(m_3, 0^{k_2 - k_3}) \in \mathbb{F}_2^{k_2}$).

**Random codebook ensemble:**
- Draw a generator matrix $G_2 \in \mathbb{F}_2^{k_2 \times n}$ with i.i.d. $\mathrm{Uniform}(\mathbb{F}_2)$ entries, and let $G_3 \in \mathbb{F}_2^{k_3 \times n}$ be the first $k_3$ rows of $G_2$. Define the linear code $\mathcal{C}_2 := \{u G_2 : u \in \mathbb{F}_2^{k_2}\} \subseteq \mathbb{F}_2^n$.
- Independently of $G_2$, draw $\{e^n(m_1)\}_{m_1 \in \mathrm{Fin}\,M_1}$ with i.i.d. $\mathrm{Bern}(\tau)^n$ entries.

**Encoder:** Given $(m_1, m_2, m_3)$, transmit $X^n = (X_2^n, X_3^n)$ with
$$X_2^n = m_2 G_2, \qquad X_3^n = m_3 G_3 \oplus e^n(m_1).$$
Note that $X_2^n \oplus X_3^n = (m_2 G_2 \oplus m_3 G_3) \oplus e^n(m_1)$ where $m_2 G_2 \oplus m_3 G_3 = (m_2 \oplus (m_3, 0^{k_2-k_3})) G_2 \in \mathcal{C}_2$ deterministically (even if $G_2$ is rank-deficient).

**Decoders and error analysis** (averaging over the uniform message triple $(M_1, M_2, M_3)$, the channel noises $(N_1^n, N_2^n, N_3^n)$, and the random ensemble $(G_2, \{e^n\})$):

1. *Receiver 2:* Choose $\gamma_2 > 0$ such that $R_2 < 1 - h(\delta_2 + \gamma_2)$. Given $Y_2^n = M_2 G_2 \oplus N_2^n$, Receiver 2 outputs the unique $\hat{m}_2 \in \mathrm{Fin}\,M_2$ with Hamming weight $w_H(Y_2^n \oplus \hat{m}_2 G_2) \le n(\delta_2 + \gamma_2)$ (or $0$ if none/multiple).
   - Miss event ($w_H(N_2^n) > n(\delta_2 + \gamma_2)$): probability $\le e^{-2 n \gamma_2^2}$ by Hoeffding's inequality.
   - Collision event ($\exists m_2' \neq M_2$ with $w_H((M_2 \oplus m_2') G_2 \oplus N_2^n) \le n(\delta_2 + \gamma_2)$): for each $m_2' \neq M_2$, $(M_2 \oplus m_2') G_2$ is uniform on $\mathbb{F}_2^n$ and independent of $N_2^n$, so the probability is $\sum_{w \le n(\delta_2+\gamma_2)} \binom{n}{w} 2^{-n} \le 2^{-n(1 - h(\delta_2+\gamma_2))}$. By the union bound over $M_2 - 1 \le 2^{n R_2}$ alternatives, $\mathbb{E}[P_{e,2}] \le e^{-2 n \gamma_2^2} + 2^{-n(1 - h(\delta_2+\gamma_2) - R_2)} \to 0$.

2. *Receiver 3:* Choose $\gamma_3 > 0$ such that $R_3 < 1 - h(\tau \star \delta_2 + \gamma_3)$. Given $Y_3^n = M_3 G_3 \oplus \tilde{N}_3^n$ where $\tilde{N}_3^n := e^n(M_1) \oplus N_3^n$, Receiver 3 outputs the unique $\hat{m}_3 \in \mathrm{Fin}\,M_3$ with $w_H(Y_3^n \oplus \hat{m}_3 G_3) \le n(\tau \star \delta_2 + \gamma_3)$. Because $e^n(M_1)$ is i.i.d. $\mathrm{Bern}(\tau)^n$ independent of $(G_3, M_3, N_3^n)$, the effective noise $\tilde{N}_3^n$ is i.i.d. $\mathrm{Bern}(\tau \star \delta_2)^n$ independent of $(G_3, M_3)$. By the identical Hoeffding + union bound, $\mathbb{E}[P_{e,3}] \le e^{-2 n \gamma_3^2} + 2^{-n(1 - h(\tau \star \delta_2 + \gamma_3) - R_3)} \to 0$.

3. *Receiver 1 (two-step decoder):* Observe $Y_1^n = c^n \oplus Z^n$, where $c^n := M_2 G_2 \oplus M_3 G_3 \in \mathcal{C}_2$ and $Z^n := e^n(M_1) \oplus N_1^n \sim \mathrm{Bern}(\tau \star \delta_1)^n$ is independent of $G_2$. Choose $\gamma_1 > 0$ so that $h(\tau \star \delta_1 + \gamma_1) < 1 - R_2$.
   - *Step 1 (Coset/syndrome recovery of $Z^n$):* Search for the unique $\hat{z}^n \in \mathbb{F}_2^n$ with $w_H(\hat{z}^n) \le n(\tau \star \delta_1 + \gamma_1)$ such that $Y_1^n \oplus \hat{z}^n \in \mathcal{C}_2$. Since $Y_1^n \oplus Z^n = c^n \in \mathcal{C}_2$, a miss occurs only if $w_H(Z^n) > n(\tau \star \delta_1 + \gamma_1)$ (probability $\le e^{-2 n \gamma_1^2}$). A false match occurs only if there exists $z' \neq Z^n$ of weight $\le n(\tau \star \delta_1 + \gamma_1)$ with $Y_1^n \oplus z' \in \mathcal{C}_2$, i.e., $Z^n \oplus z' \in \mathcal{C}_2$. For any nonzero $v \in \mathbb{F}_2^n \setminus \{0\}$,
     $$\mathbb{P}_{G_2}(v \in \mathcal{C}_2) \le \sum_{u \in \mathbb{F}_2^{k_2} \setminus \{0\}} \mathbb{P}_{G_2}(u G_2 = v) = (2^{k_2} - 1) 2^{-n} < 2^{k_2 - n}.$$
     Conditioning on $Z^n$ (independent of $G_2$) and summing over at most $2^{n h(\tau \star \delta_1 + \gamma_1)}$ vectors $z'$ gives
     $$\mathbb{P}(\hat{z}^n \neq Z^n) \le e^{-2 n \gamma_1^2} + 2^{n h(\tau \star \delta_1 + \gamma_1) + k_2 - n} \to 0,$$
     since $k_2/n \to R_2 < 1 - h(\tau \star \delta_1 + \gamma_1)$.
   - *Step 2 (Point-to-point decoding of $M_1$ from $\hat{z}^n$):* Receiver 1 applies a standard Shannon joint-typicality decoder for the i.i.d. $\mathrm{Bern}(\tau)^n$ codebook $\{e^n(m_1)\}_{m_1=1}^{M_1}$ over $\mathrm{BSC}(\delta_1)$ to $\hat{z}^n$. On the event $\hat{z}^n = Z^n = e^n(M_1) \oplus N_1^n$, since $R_1 < I(E; E \oplus N_1) = h(\tau \star \delta_1) - h(\delta_1)$, the expected error probability $\mathbb{E}[\mathbf{1}\{\hat{m}_1 \neq M_1, \hat{z}^n = Z^n\}] \to 0$ as $n \to \infty$ (Shannon's channel coding theorem). Hence $\mathbb{E}[P_{e,1}] \le \mathbb{P}(\hat{z}^n \neq Z^n) + \mathbb{E}[\mathbf{1}\{\hat{m}_1 \neq M_1, \hat{z}^n = Z^n\}] \to 0$.

By union bound over the three receivers, $\mathbb{E}_{G_2, \{e^n\}}[\mathrm{err}] \le \mathbb{E}[P_{e,1}] + \mathbb{E}[P_{e,2}] + \mathbb{E}[P_{e,3}] \to 0$. Thus for every $\varepsilon > 0$ and all sufficiently large $n$, there exists a deterministic codebook $(G_2, \{e^n\})$ and decoders $(\mathrm{dec}_1, \mathrm{dec}_2, \mathrm{dec}_3)$ with $\mathrm{err} \le \varepsilon$. $\blacksquare$

### 3. Proof of Claim 3 (Exact LP dual reduction of `umRegion`)

Assume $C_2 < C_1 < 2 C_2$ and $M \ge 1$. Set $w_1 = \frac{1}{C_1}$, $w_2 = \frac{1}{C_2}$, $\alpha = \frac{w_2}{2} = \frac{1}{2 C_2}$, and $\beta = w_1 - \alpha = \frac{1}{C_1} - \frac{1}{2 C_2}$. Because $C_2 < C_1 < 2 C_2$, we have $\alpha > 0$, $\beta > 0$, and $w_2 - w_1 > 0$.

Fix any $k \in \mathbb{N}$, any $P \in \mathrm{ProbDist}(\mathrm{UMAux}\,k\,(\mathrm{Fin}\,4))$, and any nonnegative $(K, Ks, L, S, T, Sv)$ satisfying `umCoveringConstraints` and `umDecodingConstraints`. Form the nonnegative linear combination of the decoding upper bounds minus the covering lower bounds:
$$\begin{aligned}
\mathcal{D}_M :=\;& \beta \cdot \mathrm{Rx}_1(7) + \alpha \cdot \mathrm{Rx}_1(11)
+ \alpha \cdot \mathrm{Rx}_2(7) + \big(\alpha + (M-1)w_2\big) \cdot \mathrm{Rx}_2(11) \\
&+ \alpha \cdot \mathrm{Rx}_3(7) + \alpha \cdot \mathrm{Rx}_3(10) \\
&- w_1 \cdot \mathrm{Cov}(6) - (w_2 - w_1) \cdot \mathrm{Cov}_5(V_2, V_3) - (M-1)w_2 \cdot \mathrm{Cov}_2(U_{12}, U_{23}).
\end{aligned}$$
Direct inspection of all 18 rate variables (verified symbolically in exact rational arithmetic by Step 1 of `code/wave2-nit/certify_um_disproof.py`) yields:
$$\begin{aligned}
\text{LHS}(\mathcal{D}_M) =\;& w_1 R_1 + M w_2 R_2 + w_2 R_3
+ (M w_2 - w_1)(K_0 + Ks_0) + (M-1)w_2(K_2 + L_1 + Sv_1) + (w_2 - w_1) L_2 \\
\ge\;& w_1 R_1 + M w_2 R_2 + w_2 R_3,
\end{aligned}$$
with exact coefficient $0$ on $S_0, S_1, S_2, Sv_0, Sv_2$ and exact coefficient $\ge 0$ on every slack variable.

Now upper-bound $\text{RHS}(\mathcal{D}_M)$ step by step:

1. **$(M-1)w_2$ pair:** $\mathrm{RHS}(\mathrm{Rx}_2(11)) - \mathrm{RHS}(\mathrm{Cov}_2(U_{12}, U_{23})) = I(W, U_{12}, U_{23}, V_2; Y_2 \mid Q) \le I(W, U, V_2; Y_2 \mid Q) = H(Y_2 \mid Q) - H(Y_2 \mid Q, W, U, V_2) \le 1 - H(Y_2 \mid Q, W, U, V_2) = C_2 - \big(H(Y_2 \mid Q, W, U, V_2) - h(\delta_2)\big)$. Multiplying by $(M-1)w_2 = \frac{M-1}{C_2}$ gives
   $$(M-1) - \frac{M-1}{C_2}\Big(H(Y_2 \mid Q, W, U, V_2) - h(\delta_2)\Big).$$

2. **Grouping cloud vs. private terms in the remaining $\mathcal{D}_1$:**
   Using $\alpha + \beta = w_1$ and $2\alpha = w_2$, the decoding mutual informations split cleanly via the chain rule into
   - Private terms: $w_1 I(V_1; Y_1 \mid Q, W, U_{12}, U_{31}) + w_2 I(V_2; Y_2 \mid Q, W, U_{12}, U_{23}) + w_2 I(V_3; Y_3 \mid Q, W, U_{23}, U_{31})$;
   - Cloud terms: $\alpha\big[I(W, U_{12}, U_{31}; Y_1 \mid Q) + I(W, U_{12}, U_{23}; Y_2 \mid Q) + I(U_{23}, U_{31}; Y_3 \mid Q, W)\big]$;
   - Pairwise $U$-terms: $+\alpha\big[I(U_{12}; U_{31} \mid Q, W) + I(U_{12}; U_{23} \mid Q, W) + I(U_{23}; U_{31} \mid Q, W)\big]$.

3. **Eliminating $\Gamma_U$ by Han's inequality:** The covering terms $-w_1 \mathrm{Cov}(6) - (w_2 - w_1)\mathrm{Cov}_5(V_2, V_3)$ contribute $-w_2 \Gamma_U = -2\alpha \Gamma_U$. For any three variables $(A, B, C)$ conditioned on $(Q, W)$,
   $$I(A;B) + I(B;C) + I(C;A) - 2\Gamma(A;B;C) = 2 H(ABC) - H(AB) - H(BC) - H(CA) \le 0$$
   (since $H(ABC) = H(AB) + H(C \mid AB) \le H(AB) + H(C \mid B) = H(AB) + H(BC) - H(B)$ and $H(ABC) = H(CA) + H(B \mid CA) \le H(CA) + H(B)$; adding both gives $2 H(ABC) \le H(AB) + H(BC) + H(CA)$). Hence the pairwise $U$-terms minus $2\alpha\Gamma_U$ are $\le 0$.

4. **Eliminating $J_1, J_2, J_3$:** The covering terms contribute $-w_1 J_1 - w_2 J_2 - w_2 J_3$. For each cyclic $(i,j,k)$,
   $$I(V_i; Y_i \mid Q, W, U_{ij}, U_{ki}) - I(V_i; U_{jk} \mid Q, W, U_{ij}, U_{ki}) = I(V_i; Y_i \mid Q, W, U) - I(V_i; U_{jk} \mid Q, W, U_{ij}, U_{ki}, Y_i) \le I(V_i; Y_i \mid Q, W, U).$$
   Also, by symmetry of three-variable multi-information, $\mathrm{TCV} = I(V_2; V_3 \mid Q, W, U) + I(V_1; V_2, V_3 \mid Q, W, U)$, so the remaining $V$-covering terms equal $-w_1 I(V_1; V_2, V_3 \mid Q, W, U) - w_2 I(V_2; V_3 \mid Q, W, U)$.

5. **Absorbing the cloud terms into conditional input mutual informations:** Using the Markov chain $(Q, W, U) - X - Y_j$,
   $$I(W, U_{12}, U_{31}; Y_1 \mid Q) \le I(W, U; Y_1 \mid Q) = I(X; Y_1 \mid Q) - I(X; Y_1 \mid Q, W, U) \le C_1 - I(X; Y_1 \mid Q, W, U),$$
   and identically for $Y_2$ and $Y_3$ (using $I(U_{23}, U_{31}; Y_3 \mid Q, W) \le I(W, U; Y_3 \mid Q)$). Multiplying by $\alpha = \frac{1}{2 C_2}$ gives $\alpha(C_1 + C_2 + C_2) = 1 + \frac{C_1}{2 C_2}$ minus $\alpha \sum_{j=1}^3 I(X; Y_j \mid Q, W, U)$.

Collecting all terms, every remaining quantity is a conditional expectation over $(Q, W, U)$:
$$w_1 R_1 + M w_2 R_2 + w_2 R_3 \le (M - 1) + \mathbb{E}_{Q, W, U}\Big[\Phi_M\big(P_{V_1, V_2, V_3, X \mid Q, W, U}\big)\Big] \le (M - 1) + \sup_{P_3} \Phi_M(P_3).$$
Since the set $\{r \in \mathbb{R}^3 : w_1 r_1 + M w_2 r_2 + w_2 r_3 \le (M - 1) + \sup_{P_3} \Phi_M(P_3)\}$ is closed and convex, it contains the closed convex hull `umRegion` $W_{\delta_1, \delta_2}$. $\blacksquare$

### 4. Proof of Claim 4 (Three analytic upper bounds on $\Phi_M(P_3)$)

Fix any finite-alphabet joint distribution $P_3(V_1, V_2, V_3, X_2, X_3)$. Define:
- For each $v_2$, let $\hat{x}_2(v_2) \in \arg\max_{x \in \{0,1\}} \mathbb{P}(X_2 = x \mid V_2 = v_2)$, $A := \hat{x}_2(V_2)$, $q_2(v_2) := \mathbb{P}(X_2 \neq \hat{x}_2(v_2) \mid V_2 = v_2) \in [0, 1/2]$, $E_2 := X_2 \oplus A$, $q_2 := \mathbb{P}(E_2 = 1) = \mathbb{E}[q_2(V_2)] \in [0, 1/2]$, and $a := \min(\mathbb{P}(A = 0), \mathbb{P}(A = 1)) \in [0, 1/2]$ (so $H(A) = h(a)$).
- For each $v_3$, let $\hat{x}_3(v_3) \in \arg\max_{x \in \{0,1\}} \mathbb{P}(X_3 = x \mid V_3 = v_3)$, $C := \hat{x}_3(V_3)$, and $T_3 := q_3(V_3) := \mathbb{P}(X_3 \neq \hat{x}_3(V_3) \mid V_3) \in [0, 1/2]$. Note $H(X_3 \mid V_3) = \mathbb{E}[h(T_3)]$, $H(Y_3 \mid V_3) = \mathbb{E}[h(T_3 \star \delta_2)]$, and $H(X_3 \oplus N_1 \mid V_3) = \mathbb{E}[h(T_3 \star \delta_1)]$.
- Let $x_3 := \min(\mathbb{P}(X_3 = 0), \mathbb{P}(X_3 = 1)) \in [0, 1/2]$ (so $H(X_3) = h(x_3)$, $H(Y_3) = h(x_3 \star \delta_2)$, $H(X_3 \oplus N_1) = h(x_3 \star \delta_1)$, and $\mathbb{E}[h(T_3)] = H(X_3 \mid V_3) \le H(X_3) = h(x_3)$).
- Let $B := A \oplus C$, $S := X_2 \oplus X_3$, $\tilde{S} := A \oplus X_3 = S \oplus E_2$, and $\tilde{Y}_1 := \tilde{S} \oplus N_1 = Y_1 \oplus E_2$.

First rewrite $\Phi_M(P_3)$ identically using $I(X; Y_j) = H(Y_j) - h(\delta_j)$ and $I(V_j; Y_j) = H(Y_j) - H(Y_j \mid V_j)$:
$$\begin{aligned}
\Phi_M(P_3) =\;& \Big(1 + \frac{C_1}{2 C_2}\Big)
+ \frac{1}{C_1}\Big[I(V_1; Y_1) - I(V_1; V_2, V_3)\Big] - \frac{1}{2 C_2}\big(H(Y_1) - h(\delta_1)\big) \\
&+ \frac{1}{2 C_2}\big(H(Y_2) - h(\delta_2)\big) - \frac{M}{C_2}\big(H(Y_2 \mid V_2) - h(\delta_2)\big) \\
&+ \frac{1}{2 C_2}\big(H(Y_3) - h(\delta_2)\big) + \frac{1}{C_2}\big(h(\delta_2) - H(Y_3 \mid V_3)\big) - \frac{1}{C_2} I(V_2; V_3).
\end{aligned}$$

**Common $Y_2$ bound (used in all three bounds):**
- Since $r \mapsto h(r \star \delta_2)$ is concave on $[0, 1/2]$ with values $h(\delta_2)$ at $0$ and $1$ at $1/2$, we have $h(r \star \delta_2) - h(\delta_2) \ge 2 C_2 r$ for all $r \in [0, 1/2]$, hence
  $$-\frac{M}{C_2}\big(H(Y_2 \mid V_2) - h(\delta_2)\big) = -\frac{M}{C_2}\mathbb{E}\big[h(q_2(V_2) \star \delta_2) - h(\delta_2)\big] \le -2 M q_2.$$
- Let $x_2 := \min(\mathbb{P}(X_2 = 0), \mathbb{P}(X_2 = 1)) \in [0, 1/2]$. Since $|\mathbb{P}(X_2 = 1) - \mathbb{P}(A = 1)| \le \mathbb{P}(X_2 \neq A) = q_2$, we have $x_2 \le \min(\tfrac12, a + q_2)$. Because $r \mapsto h(r \star \delta_2)$ is concave and increasing on $[0, 1/2]$ with maximum derivative $L_2 = (1 - 2\delta_2)\log_2\frac{1-\delta_2}{\delta_2}$ at $r = 0$,
  $$H(Y_2) = h(x_2 \star \delta_2) \le h(a \star \delta_2) + L_2 q_2.$$
- Therefore the $Y_2$-terms are bounded above by $\frac{h(a \star \delta_2) - h(\delta_2)}{2 C_2} + \big(\frac{L_2}{2 C_2} - 2 M\big) q_2 = \frac{1}{2} - \frac{1 - h(a \star \delta_2)}{2 C_2} + \big(\frac{L_2}{2 C_2} - 2 M\big) q_2$.

**Derivation of Bound 1 (Binary dirty-paper / Barron–Chen–Wornell):** *(Note, claude-opus-5-5 2026-12-02: the argument below is self-contained and elementary; no result of Barron–Chen–Wornell is used, the name is only an analogy.)*
1. Since $(T_3, B)$ is a deterministic function of $(V_2, V_3)$, data processing and conditioning give
   $$\begin{aligned}
   I(V_1; Y_1) - I(V_1; V_2, V_3)
   &\le I(V_1; Y_1) - I(V_1; T_3, B) \\
   &= H(Y_1) - H(Y_1 \mid V_1) - I(V_1; T_3) - I(V_1; B \mid T_3) \\
   &\le H(Y_1) - H(Y_1 \mid V_1, T_3) - H(B \mid T_3) + H(B \mid V_1, T_3) \\
   &= \big[H(Y_1) - H(B \mid T_3)\big] + \mathbb{E}_{T_3}\Big[\mathbb{E}_{V_1 \mid T_3}\big[H(B \mid V_1, T_3) - H(Y_1 \mid V_1, T_3)\big]\Big].
   \end{aligned}$$
2. *Key lower bound on $H(B \mid T_3)$:* Because $(T_3, C)$ is a deterministic function of $V_3$ and $A$ is a deterministic function of $V_2$,
   $$H(B \mid T_3) = H(A \oplus C \mid T_3) \ge H(A \oplus C \mid T_3, C) = H(A \mid T_3, C) = H(A) - I(A; T_3, C) \ge h(a) - I(V_2; V_3).$$
3. *Binary dirty-paper bound:* Condition on any realization $T_3 = t_3$ and $V_1 = v_1$. Let $p_{v_1} := \min(\mathbb{P}(S=0 \mid v_1, t_3), \mathbb{P}(S=1 \mid v_1, t_3)) \in [0, 1/2]$, $q_{v_1} := \mathbb{P}(S \neq B \mid v_1, t_3) \in [0, 1]$, and $\tilde{q}_{v_1} := \min(q_{v_1}, 1 - q_{v_1}) \in [0, 1/2]$. Then $H(Y_1 \mid v_1, t_3) = h(p_{v_1} \star \delta_1)$, and by the triangle inequality (replacing $B$ by $B \oplus 1$ when $q_{v_1} > 1/2$, which preserves $H(B \mid v_1, t_3)$), $\min(\mathbb{P}(B=0 \mid v_1, t_3), \mathbb{P}(B=1 \mid v_1, t_3)) \le \min(\tfrac12, p_{v_1} + \tilde{q}_{v_1})$. Hence by hypothesis on $\hat{\psi}$ (nondecreasing, concave on $[0, \infty)$),
   $$H(B \mid v_1, t_3) - H(Y_1 \mid v_1, t_3) \le h\big(\min(\tfrac12, p_{v_1} + \tilde{q}_{v_1})\big) - h(p_{v_1} \star \delta_1) \le \hat{\psi}(\tilde{q}_{v_1}) \le \hat{\psi}(q_{v_1}).$$
   Taking expectation over $V_1 \mid (T_3 = t_3)$ and applying Jensen's inequality gives
   $$\mathbb{E}_{V_1 \mid T_3 = t_3}\big[H(B \mid V_1, T_3) - H(Y_1 \mid V_1, T_3)\big] \le \hat{\psi}\big(\mathbb{P}(S \neq B \mid T_3 = t_3)\big).$$
   Since $S \oplus B = (X_2 \oplus A) \oplus (X_3 \oplus C)$, the union bound gives $\mathbb{P}(S \neq B \mid T_3 = t_3) \le t_3 + r_2(t_3)$ where $r_2(t_3) := \mathbb{P}(X_2 \neq A \mid T_3 = t_3)$. Because $\hat{\psi}$ is concave and nondecreasing on $[0, \infty)$ with right-derivative $L_1 = \hat{\psi}'(0^+)$, we have $\hat{\psi}(t_3 + r_2(t_3)) \le \hat{\psi}(t_3) + L_1 r_2(t_3)$. Averaging over $T_3$ (using $\mathbb{E}[r_2(T_3)] = q_2$) gives
   $$\mathbb{E}_{T_3}\Big[\mathbb{E}_{V_1 \mid T_3}\big[H(B \mid V_1, T_3) - H(Y_1 \mid V_1, T_3)\big]\Big] \le \mathbb{E}_{T_3}\big[\hat{\psi}(T_3)\big] + L_1 q_2.$$
4. Combine with $H(Y_1) \le 1$ (valid since its net coefficient is $\frac{1}{C_1} - \frac{1}{2 C_2} > 0$), $\big(\frac{1}{C_1} - \frac{1}{C_2}\big) I(V_2; V_3) \le 0$ (since $C_1 > C_2$), the $Y_2$ bound, and the identity $\frac{H(Y_3) - h(\delta_2)}{2 C_2} + \frac{h(\delta_2) - H(Y_3 \mid V_3)}{C_2} = -\frac{1}{2} - \frac{1 - h(x_3 \star \delta_2)}{2 C_2} + \frac{1}{C_2}\mathbb{E}_{T_3}[1 - h(T_3 \star \delta_2)]$:
   $$\Phi_M(P_3) \le 2 + \frac{1 - h(a)}{C_1} - \frac{1 - h(a \star \delta_2)}{2 C_2} - \frac{1 - h(x_3 \star \delta_2)}{2 C_2} + \mathbb{E}_{T_3}\!\left[\frac{\hat{\psi}(T_3)}{C_1} + \frac{1 - h(T_3 \star \delta_2)}{C_2} - 1\right] + \Big(\frac{L_1}{C_1} + \frac{L_2}{2 C_2} - 2 M\Big) q_2.$$
   By the hypotheses on $\eta_1$ and $M$, this is $\le B_1(a, x_3)$.

**Common Lipschitz perturbation for Bounds 2A and 2B:**
By chain rule, $I(V_1; Y_1) - I(V_1; V_2, V_3) \le I(V_1; Y_1 \mid V_2, V_3) \le H(Y_1 \mid V_2, V_3) - h(\delta_1)$. Moreover, $p \mapsto h(p \star \delta_1)$ on $[0, 1]$ has Lipschitz constant $L_1'' = (1 - 2\delta_1)\log_2\frac{1 - \delta_1}{\delta_1}$. Since $|\mathbb{P}(S=1) - \mathbb{P}(\tilde{S}=1)| \le \mathbb{P}(E_2 = 1) = q_2$ and $|\mathbb{P}(S=1 \mid v_2, v_3) - \mathbb{P}(\tilde{S}=1 \mid v_2, v_3)| \le \mathbb{P}(E_2 = 1 \mid v_2, v_3)$ for every $(v_2, v_3)$, we obtain both
$$|H(Y_1) - H(\tilde{Y}_1)| \le L_1'' q_2 \qquad \text{and} \qquad |H(Y_1 \mid V_2, V_3) - H(\tilde{Y}_1 \mid V_2, V_3)| \le L_1'' q_2.$$
Also, because $A$ is a function of $V_2$, $H(\tilde{Y}_1 \mid V_2, V_3) = H(A \oplus X_3 \oplus N_1 \mid V_2, V_3) = H(X_3 \oplus N_1 \mid V_2, V_3) \le H(X_3 \oplus N_1 \mid V_3) = \mathbb{E}_{T_3}[h(T_3 \star \delta_1)]$. Finally, for each $j \in \{1, \dots, m\}$, since $\beta_j \ge 0$ and $\mathbb{E}[h(T_3)] \le h(x_3)$,
$$\mathbb{E}_{T_3}[f(T_3)] \le \alpha_j + \beta_j \mathbb{E}_{T_3}[h(T_3)] \le \alpha_j + \beta_j h(x_3) \implies \mathbb{E}_{T_3}[f(T_3)] \le F_{\mathrm{env}}(x_3).$$

**Derivation of Bound 2A (Additive conditioning identity):**
We prove the exact lower bound
$$H(\tilde{Y}_1) - h(\delta_1) + I(V_2; V_3) \ge I(V_3; X_3 \oplus N_1) + \big(H(\tilde{Y}_1 \mid V_2, V_3) - h(\delta_1)\big).$$
Indeed:
$$\begin{aligned}
H(\tilde{Y}_1) &\ge H(\tilde{Y}_1 \mid A) = H(A \oplus X_3 \oplus N_1 \mid A) = H(X_3 \oplus N_1 \mid A) = H(X_3 \oplus N_1) - I(A; X_3 \oplus N_1), \\
I(A; X_3 \oplus N_1) &\le I(A; V_3, X_3 \oplus N_1) = I(A; V_3) + H(X_3 \oplus N_1 \mid V_3) - H(X_3 \oplus N_1 \mid A, V_3),
\end{aligned}$$
where $I(A; V_3) \le I(V_2; V_3)$ and $H(X_3 \oplus N_1 \mid A, V_3) = H(\tilde{Y}_1 \mid A, V_3) \ge H(\tilde{Y}_1 \mid V_2, V_3)$. Subtracting gives the stated identity.

Now substitute into $\Phi_M(P_3)$ (dropping the remaining $-\frac{1}{2 C_2} I(V_2; V_3) \le 0$):
$$\begin{aligned}
&\frac{1}{C_1}\big(H(\tilde{Y}_1 \mid V_2, V_3) - h(\delta_1)\big) - \frac{1}{2 C_2}\big(H(\tilde{Y}_1) - h(\delta_1)\big) - \frac{1}{C_2} I(V_2; V_3) \\
&\le \Big(\frac{1}{C_1} - \frac{1}{2 C_2}\Big)\big(H(\tilde{Y}_1 \mid V_2, V_3) - h(\delta_1)\big) - \frac{1}{2 C_2} I(V_3; X_3 \oplus N_1) \\
&\le \Big(\frac{1}{C_1} - \frac{1}{2 C_2}\Big)\big(\mathbb{E}_{T_3}[h(T_3 \star \delta_1)] - h(\delta_1)\big) - \frac{1}{2 C_2}\big(h(x_3 \star \delta_1) - \mathbb{E}_{T_3}[h(T_3 \star \delta_1)]\big).
\end{aligned}$$
Adding $\big(1 + \frac{C_1}{2 C_2}\big)$, the $Y_2$ bound, the $Y_3$-terms $\frac{h(x_3 \star \delta_2) + h(\delta_2)}{2 C_2} - \frac{1}{C_2}\mathbb{E}_{T_3}[h(T_3 \star \delta_2)]$, and the Lipschitz error $\big(\frac{1}{C_1} + \frac{1}{2 C_2}\big) L_1'' q_2$, the $\mathbb{E}_{T_3}$ terms combine into $\mathbb{E}_{T_3}[f(T_3)] \le F_{\mathrm{env}}(x_3)$ and the $q_2$-coefficient is $\big(\frac{1}{C_1} + \frac{1}{2 C_2}\big) L_1'' + \frac{L_2}{2 C_2} - 2 M \le 0$, yielding $\Phi_M(P_3) \le B_{2A}(a, x_3)$.

**Derivation of Bound 2B (Binary triangle inequality):**
For any binary pair $(A, X_3)$ with $a = \min(\mathbb{P}(A=0), \mathbb{P}(A=1)) \le 1/2$ and $x_3 = \min(\mathbb{P}(X_3=0), \mathbb{P}(X_3=1)) \le 1/2$, we claim $\min(\mathbb{P}(A \oplus X_3 = 0), \mathbb{P}(A \oplus X_3 = 1)) \ge |a - x_3|$. Flipping $A$ and/or $X_3$ if necessary without changing $\min(\mathbb{P}(A \oplus X_3 = 0), \mathbb{P}(A \oplus X_3 = 1))$, assume $\mathbb{P}(A = 1) = a$ and $\mathbb{P}(X_3 = 1) = x_3$. Then:
- $\mathbb{P}(A \oplus X_3 = 1) = \mathbb{P}(A = 1, X_3 = 0) + \mathbb{P}(A = 0, X_3 = 1) \ge |\mathbb{P}(A = 1) - \mathbb{P}(X_3 = 1)| = |a - x_3|$, and
- $\mathbb{P}(A \oplus X_3 = 0) = 1 - \mathbb{P}(A \oplus X_3 = 1) \ge 1 - (a + x_3) \ge |a - x_3|$ since $a + x_3 + |a - x_3| = 2\max(a, x_3) \le 1$.

Hence $H(\tilde{Y}_1) = H((A \oplus X_3) \oplus N_1) \ge h(|a - x_3| \star \delta_1)$. Plugging this lower bound, $H(\tilde{Y}_1 \mid V_2, V_3) \le \mathbb{E}_{T_3}[h(T_3 \star \delta_1)]$, $-\frac{1}{C_2} I(V_2; V_3) \le 0$, the $Y_2$ bound, and the $Y_3$-terms into $\Phi_M(P_3)$ produces the identical $q_2$-coefficient $\big(\frac{1}{C_1} + \frac{1}{2 C_2}\big) L_1'' + \frac{L_2}{2 C_2} - 2 M \le 0$ and $\mathbb{E}_{T_3}[f(T_3)] \le F_{\mathrm{env}}(x_3)$, giving $\Phi_M(P_3) \le B_{2B}(a, x_3)$. $\blacksquare$

### 5. Proof of Claim 5 (Interval certificate and disproof)

The script `code/wave2-nit/certify_um_disproof.py` executes every check at `iv.dps = 30` (~100-bit outward-rounded interval arithmetic in `mpmath.iv`) with exact rational parameters $\delta_1 = 3/100$, $\delta_2 = 13/100$, $\tau = 1/10$, $M = 10$:

1. **Exact parameters & coset lower bound:**
   - $\tau \star \delta_1 = 31/250 < 13/100 = \delta_2$, and $\tau \star \delta_2 = 51/250 > 13/100 = \delta_2$.
   - $C_1 \in [0.805608142168, 0.805608142168]$, $C_2 \in [0.442561814972, 0.442561814972]$, certifying $C_2 < C_1 < 2 C_2$.
   - $R_1^* \in [0.3463586201, 0.3463586201]$, $R_2^* = C_2$, $R_3^* \in [0.2701436831, 0.2701436831]$.
   - $\frac{R_1^*}{C_1} + 10\frac{R_2^*}{C_2} + \frac{R_3^*}{C_2} = 9 + \big(\frac{R_1^*}{C_1} + 1 + \frac{R_3^*}{C_2}\big) \ge 9 + 2.040343286910 = 11.040343286910$.

2. **Explicit $C^1$ concave majorant $\hat{\psi}$:**
   Choose $t_0 = 1261/10000$, $L_1 = h'(t_0) = \log_2\frac{1 - t_0}{t_0} \in [2.7928999265, 2.7928999265]$, $c_0 = (h(t_0) - h(\delta_1)) - L_1 t_0 \in [0.0000680349, 0.0000680349] > 0$, $\varepsilon_0 = 1/1000$, and define
   $$\hat{\psi}(r) := \begin{cases} c_0 + \varepsilon_0 + L_1 r & 0 \le r \le t_0, \\ h(r) - h(\delta_1) + \varepsilon_0 & t_0 \le r \le 1/2, \\ C_1 + \varepsilon_0 & r \ge 1/2. \end{cases}$$
   Value and derivative agree at $r = t_0$ and $r = 1/2$, and $h$ is strictly concave on $(0, 1/2)$, so $\hat{\psi}$ is $C^1$, concave, and nondecreasing on $[0, \infty)$ with right-derivative $L_1$ at $0$. Adaptive 2D interval bisection certifies $h(\min(\tfrac12, p + r)) - h(p \star \delta_1) \le \hat{\psi}(r)$ on $[0, 1/2]^2$ (4,162 boxes, max upper bound $-2.571 \times 10^{-7} \le 0$). Adaptive 1D bisection certifies $\frac{\hat{\psi}(t)}{C_1} + \frac{1 - h(t \star \delta_2)}{C_2} - 1 \le \eta_1 = 2/1000$ on $[0, 1/2]$ (251 intervals, max upper bound $0.001999$).

3. **Explicit linear upper bounds on $f(t)$:**
   Adaptive 1D bisection certifies $f(t) \le \alpha_j + \beta_j h(t)$ on $[0, 1/2]$ for all five exact rational lines:
   - $(-1.21761,\; 0)$ (227 intervals),
   - $(-1.23763,\; 1/20)$ (187 intervals),
   - $(-1.25560,\; 1/8)$ (136 intervals),
   - $(-1.25671,\; 1/4)$ (38 intervals),
   - $(-1.25671,\; 1/2)$ (18 intervals).

4. **$q_2$-coefficients for $M = 10$:**
   $L_2 \in [2.029453, 2.029453]$, $L_1'' \in [4.714053, 4.714053]$.
   - Bound 1 coefficient: $\frac{L_1}{C_1} + \frac{L_2}{2 C_2} - 20 \in [-14.240331, -14.240331] < 0$.
   - Bounds 2A/2B coefficient: $\big(\frac{1}{C_1} + \frac{1}{2 C_2}\big) L_1'' + \frac{L_2}{2 C_2} - 20 \in [-6.529737, -6.529737] < 0$.

5. **Global 2D certificate on $[0, 1/2]^2$:**
   Adaptive 2D bisection partitions $[0, 1/2]^2$ into 186 exact dyadic boxes (78 certified by $B_1$, 100 by $B_{2A}$, 8 by $B_{2B}$) with every box upper bound $\le 2.0278642548 < 2.028$. By Claims 3 and 4, every $(R_1, R_2, R_3) \in \mathrm{umRegion}(W_{3/100, 13/100})$ satisfies
   $$\frac{R_1}{C_1} + 10\frac{R_2}{C_2} + \frac{R_3}{C_2} \le 9 + 2.028 = 11.028 < 11.0403432869 \le \frac{R_1^*}{C_1} + 10\frac{R_2^*}{C_2} + \frac{R_3^*}{C_2}.$$
   Therefore $(R_1^*, R_2^*, R_3^*) \in \mathrm{bc3CapacityRegion}(W_{3/100, 13/100}) \setminus \mathrm{umRegion}(W_{3/100, 13/100})$, proving $\neg\,\mathrm{Statement}$. $\blacksquare$

## Verification

Two independent scripts under `attempts/broadcast-channel-three-receivers/code/wave2-nit/` were written and executed cleanly. *(Correction, claude-opus-5-5 2026-12-02: the first script runs under `.venv/bin/python` (needs `mpmath`); the second imports `scipy`, which is not installed in `.venv`, and must be run with a Python that has `scipy`, e.g. `python3` with scipy 1.17.1.)*:

1. **Rigorous certificate:**
   ```
   .venv/bin/python attempts/broadcast-channel-three-receivers/code/wave2-nit/certify_um_disproof.py
   ```
   - Runs in 13.86 s with 0 warnings and 0 assertion failures.
   - Verifies exact rational dual feasibility of $\mathcal{D}_M$ on all 18 rate variables, exact rational channel conditions, all 1D/2D `mpmath.iv` bounds at `iv.dps = 30` (with no `float()` narrowing inside interval arithmetic or bound comparisons), and outputs `CERTIFIED STRICT GAP >= 0.0123432869 (> 0!)`.

2. **Independent randomized & adversarial stress test of every intermediate lemma:**
   ```
   python3 attempts/broadcast-channel-three-receivers/code/wave2-nit/verify_proof_steps_randomly.py   # needs scipy
   ```
   - **Test A:** 300 random 7-auxiliary UM distributions $P(W, U_{12}, U_{23}, U_{31}, V_1, V_2, V_3, X)$ (63 LP-feasible): verifies $\text{LP opt} \le \mathcal{D}_M(P) \le 9 + \mathbb{E}_{W,U}[\Phi_M] \le 11.028$ with zero violations (max $\mathbb{E}[\Phi_M] = 1.91016$).
   - **Test B:** 1,011 distributions $P_3(V_1, V_2, V_3, X)$ (including adversarial point masses, $X_2 = X_3$, all three corners, Z-channel auxiliaries, Naive Marton curves, and 1,000 random binary/ternary/4-ary distributions): verifies all 12 individual intermediate lemmas (Lemmas 1–12) with zero violations (max $\Phi_M = 2.000000$, max $\min(B_1, B_{2A}, B_{2B}) = 2.021905 \le 2.028$).
   - **Test C:** 300 random 7-auxiliary UM distributions with constant $Y_3$ (54 LP-feasible across 6 objective directions): verifies $R_3 = 0$ and all four Marton-with-$\bar W$ inequalities of Claim 1 with zero violations.

Not verified: a Lean 4 proof in `lean/InfoTheory/Solutions/` (would require formalizing random linear coding / Elias achievability and verified interval arithmetic in Lean 4).

## Dead ends

1. **Noiseless Receiver 1 ($Y_1 = X_2 \oplus X_3$, $\delta_1 = 0$) on the 4-input channel.**
   Our nested coset code achieves $(h(\tau), 1 - h(\delta_2), 1 - h(\tau \star \delta_2))$ for $\tau \le \delta_2$, beating time-sharing. However, unstructured Marton coding with $V_1 = X_2 \oplus X_3$, $V_2 = X_2$, $V_3 = A$ (where $X_3 = A \oplus E$, $E \sim \mathrm{Bern}(\tau)$) has $I(V_1; Y_1) = 1$ and $I(V_1; V_2; V_3) = 1 - h(\tau)$, so absorbing the entire binning cost $S_1 = 1 - h(\tau)$ at Receiver 1 already achieves $(h(\tau), 1 - h(\delta_2), 1 - h(\tau \star \delta_2))$ for *all* $\tau \in [0, 1/2]$ — matching and exceeding the coset code. Adding noise $\delta_1 > 0$ to $Y_1$ breaks this symmetry: naive Marton drops to $R_1 = h(\tau) - h(\delta_1)$ whereas syndrome-assisted coset coding achieves $R_1 = h(\tau \star \delta_1) - h(\delta_1)$.

2. **Erasure channels at Receivers 2 and 3 ($Y_2 = \mathrm{BEC}(\varepsilon)(X_2)$, $Y_3 = \mathrm{BEC}(\varepsilon)(X_3)$).**
   For $\mathrm{BEC}(\varepsilon)$, cascading with $\mathrm{BSC}(\tau)$ yields capacity $(1-\varepsilon)(1 - h(\tau))$, which is linear in $h(\tau)$ and therefore matches time-sharing (or falls below it when $\delta_1 > 0$). Strict concavity of $u \mapsto 1 - h(\delta_2 \star h^{-1}(u))$ (Mrs. Gerber's Lemma) for $\mathrm{BSC}(\delta_2)$ at Receiver 3 is essential for $R_3 / C_2$ to exceed $1 - h(\tau)$.

3. **Parameters with $R_1^* + R_2^* + R_3^* \le C_1$ (e.g., $\delta_1 = 0.05, \delta_2 = \delta_3 = 0.25, \tau = 0.10$).**
   At these noise levels, $R_1^* + R_2^* + R_3^* = 0.6053 < 0.7136 = C_1$. Consequently, simple UM superposition with $U_{12} = X_2$, $U_{31} = A$, $V_1 = X_3$ (where Receiver 1 decodes all three messages jointly) achieves the *exact* coset-code rate triple with zero binning. One must choose $(\delta_1, \delta_2, \tau)$ with $R_1^* + R_2^* + R_3^* > C_1$ (specifically $h(\tau \star \delta_1) + 1 - h(\delta_2) > h(\tau \star \delta_2)$), forcing Receiver 1 to be unable to decode $M_2$ and $M_3$ individually.

4. **8-input cost-emulating channels ($X = (X_1, X_2, X_3)$ with erasure or uniform noise when $X_1 = 1$).**
   Making $Y_2 = \mathsf{e}$ when $X_1 = 1$ leaks $X_1$ directly to Receiver 2, inflating $C_2$ and destroying the separation; making $Y_2 \sim \mathrm{Bern}(1/2)$ when $X_1 = 1$ gives a valid separation ($\approx 2.030$ vs. $2.000$), but keeps $(R_2^*, R_3^*)$ strictly inside the capacity box $(R_2^* < C_2)$ so the exact extreme-face reduction $q_2 \to 0$ is lost. The 4-input channel $W_{\delta_1, \delta_2}$ is strictly smaller and hits $R_2^* = C_2$ exactly.

5. **Pure tensorizing upper bounds (SDPI + Mrs. Gerber + subadditivity) on $\Phi_M(P_3)$.**
   Using only the tangent-line Mrs. Gerber bound $I(V_j; Y_j) \le s_j I(V_j; X_j) + b_j(s_j)$ and $I(V_1; S) + I(V_2; X_2) + I(V_3; X_3) - I(V_1; V_2; V_3) \le H(X_2, X_3) \le 2$ gives an upper bound of $2.2199 > 2.0403$ at $(\delta_1, \delta_2) = (0.05, 0.15)$. *[heuristic — relabeled by claude-opus-5-5, 2026-12-02: the n-letter value of $\Phi_1$ on the coset-code tuple is asserted, not computed]* This failure is structural: **no** tensorizing inequality can prove $\sup \Phi_M < 2.0403$, because on $n$-letter blocks our coset code itself is a valid $n$-letter $(V_1^n, V_2^n, V_3^n, X^n)$ tuple achieving $\frac{1}{n}\Phi_1 \ge 2.0403$. The proof *must* exploit single-letter non-tensorizing geometry (here, the single-bit MAP/dirty-paper structure of $X_2, X_3 \in \{0,1\}$).

6. **Conditioning on $T_2 = q_2(V_2)$ alongside $T_3 = q_3(V_3)$ at $M = 1$.**
   Attempting to prove $\Phi_1(P_3) \le 2$ directly at $M = 1$ by conditioning $B = A \oplus C$ on $(T_2, T_3)$ breaks when $V_2$ is asymmetric (e.g., $q_2(0) = 0.01, q_2(1) = 0.02$), because $T_2 = q_2(V_2)$ leaks $A$ and collapses $H(A \mid T_2)$ to $0$. Increasing the weight on $R_2$ to $M = 10$ replaces $T_2$ by the linear penalty $-2 M q_2$, leaving only $T_3$ so that $H(A \oplus C \mid T_3) \ge H(A \mid T_3, C) \ge h(a) - I(V_2; V_3)$ holds regardless of any asymmetry in $V_3$.

## References

- Prior attempt consulted: `attempts/broadcast-channel-three-receivers/2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md`.
- A. Padakandla and S. S. Pradhan, "Achievable rate region for three user discrete broadcast channel based on coset codes," *IEEE Trans. Inf. Theory*, vol. 64, no. 4, pp. 2267–2297, Apr. 2018 (arXiv:1207.3146v6).
- A. Padakandla and S. S. Pradhan, "Coset codes for communicating over non-additive channels," arXiv:1502.04367, 2015.
- R. J. Barron, B. Chen, and G. W. Wornell, "The duality between information embedding and source coding with side information and some applications," *IEEE Trans. Inf. Theory*, vol. 49, no. 5, pp. 1159–1180, May 2003.
- P. Elias, "Coding for noisy channels," *IRE Conv. Rec.*, pt. 4, pp. 37–46, 1955.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 8.
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, vol. 19, no. 6, pp. 769–772, Nov. 1973 (Mrs. Gerber's Lemma).
- M. Huang, Y. Liu, and Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast channel," arXiv:2608.19869, 2026.

## Verification (claude-opus-5-5, 2026-12-02)

Adversarial audit; full report in
`attempts/broadcast-channel-three-receivers/2026-12-02-claude-audit.md`. **Verdict: SURVIVES
(with minor corrections).** Status moved `unverified` → `community-reviewed` (one independent
re-derivation; not `verified`, since there is no Lean proof).

- **Statement match.** Targets the *repaired* statement (`umRegion`, statement-fix 49c683f,
  2026-11-27), not the old `marton3InnerBound`. No `statement_false` exists in
  `Known/Certificates/BroadcastChannelThreeReceivers.lean`. The Lean packing constraints
  (7)–(11) and covering constraints (1)–(6) agree with PP arXiv:1207.3146v6 §II-D (V_i
  superposed on (U_ij, U_ki)). Non-strict inequalities only enlarge the region, so the
  disproof also refutes the strict-inequality PP region.
- **Re-derived by hand:** Claim 2 (coset achievability, incl. rank-deficient G2 and
  message sets as subsets of F_2^{k_j}); Claim 3 (all 18 dual coefficients, Han step, J_i
  step, cloud absorption); Claim 4 (Bounds 1, 2A, 2B, common Y2 bound, Lipschitz steps);
  Claim 1. No errors found.
- **Interval code audited.** `iv_h2`, `iv_star`, `iv_psi_hat`, the bisection loops and the
  F_env upper bound are all outward and cover all of [0,1/2]^2. Re-run: PASS, 186 boxes,
  max 2.0278642548, gap ≥ 0.0123432869.
- **Independent falsification attempt**
  (`code/audit-2026-12-02/audit_um_outer_bound.py`, shares no code with `wave2-nit/`). LP
  over the Lean constraints on 199 feasible laws: LP_opt ≤ 9 + E[Φ_M] always (max slack
  −1.06e-3). sup Φ_M found by L-BFGS = 2.000 (both M = 10 and M = 1). Hill-climbing directly
  on the UM LP finds J = 11.000 at best (time sharing). Grid sup of min(B1, B2A, B2B) is
  2.02207 ≤ 2.028. Nothing dominates the coset point.
- **Corrections made in place:** (1) the second script needs scipy, so it does not run
  under `.venv/bin/python`; (2) the Dead-end 5 tensorization claim is relabeled
  [heuristic]; (3) Bound 1 does not use any result of Barron–Chen–Wornell (the name is an
  analogy only).
- **Literature:** no prior cost-free UM-suboptimality example was found. PP 2018 Examples 1
  and 2 and the classical-quantum example of arXiv:2203.00110 all use a Hamming cost;
  arXiv:2503.08755 was found in the search but not read. The novelty is real but modest: the channel is PP's Example 1 with X1 folded into
  X3, so receiver 3's own decoding requirement plays the role of the cost.

