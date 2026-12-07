---
problem: cognitive-interference-channel
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: reduction
status: unverified
---

# Exact Universal Equivalence of the Frozen RTD-Type Region and Published Rini–Tuninetti–Devroye (2011) Theorem 7, and Redundancy of the Third Primary Split

## Summary

Three prior attempts (`2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md` Claim 8, `2026-12-03-codex-attack-cognitive.md` Dead ends, and `2026-12-03-codex-wave-cognitive.md` Dead ends) flagged that the frozen Lean region `rtdInnerBound W` differs syntactically from the published Rini–Tuninetti–Devroye (2011, Theorem 7) unified inner bound in seven ways (D1–D7: a two-way rather than three-way primary message split, binning $U_{1p}$ against $U_{2c}$ rather than superposing $U_{1p}$ on $U_{2c}$, omitting two primary packing inequalities, and keeping all constraints rather than applying Remark V.2 rate-zero omissions), leaving open whether the two regions even coincide on general cognitive interference channels.

We resolve this completely by proving that **for every finite-alphabet discrete memoryless cognitive interference channel $W$**,
$$\texttt{rtdInnerBound}(W) \;=\; \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W),$$
where $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ is the closed, time-shared unified inner bound of Rini–Tuninetti–Devroye (2011, Theorem 7, equations (11a)–(11k) together with its Remark V.2 rate-zero omissions).

Specifically:
1. **Pointwise forward inclusion without omissions (`Claim 1a`, `[proved]`):** Shifting $R'_{1p} \mapsto R'_{1p} + \Delta$ ($\Delta := I(U_{1p}; U_{2c} \mid U_0, X_1, Q)$) and merging $R_{1p} \mapsto R_{1a} + R_{1p}$ maps every feasible rate/binning tuple of published RTD (11a)–(11k) into `rtdInnerBound W` at the **identical** joint law $p$.
2. **Full Remark V.2 forward inclusion (`Claim 1b`, `[proved]`):** Every feasible tuple of published RTD Theorem 7 under *any* of its Remark V.2 rate-zero omissions maps into `rtdInnerBound W` via at most one of five explicit auxiliary re-embeddings of the same underlying joint law $p$ (absorbing $U_0$ into time sharing $Q$, dropping $U_{2p}$, dropping $U_{1p}$, merging $(U_{2c}, U_{2p}) \to U_{2p}$, or pure-axis embeddings).
3. **Pointwise reverse inclusion (`Claim 1c`, `[proved]`):** Every feasible tuple of `rtdInnerBound W` maps into published RTD Theorem 7 with **$R_{1p}^{\mathrm{RTD}} = 0$** (dropping (11g)–(11h) via Remark V.2) at the **identical** joint law $p$, by setting $R'_{2c,\mathrm{RTD}} = b_{2c}$, $R'_{2p,\mathrm{RTD}} = R'_{2p}$, $R'_{1p,\mathrm{RTD}} = \max(0, M - R'_{2p})$, and shifting the excess $\mathrm{shift} = \min(R_{1p}, \max(0, R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f)) \le R'_{2c} - b_{2c}$ from primary private rate $R_{1a}$ into primary common rate $R_{1c}$.
4. **Structural consequences (`Claim 2`, `[proved]`):**
   - **Unconditional soundness/achievability of `rtdInnerBound W`:** Given RTD (2011) Theorem 7, $\texttt{rtdInnerBound}(W) \subseteq \mathcal{C}_{\mathrm{cog}}(W)$ holds for every finite-alphabet DM cognitive IC $W$ (closing the achievability gap left as `[sketch]` in `2026-11-26` Claim 6 and completing the reverse inclusion in `2026-12-03-codex-attack-cognitive.md` Claim 2).
   - **Zero fidelity gap:** `CognitiveInterferenceChannel.Statement` is logically equivalent to the original published question of Rini–Tuninetti–Devroye (2011); no fidelity-gap counterexample via D1–D7 exists and no statement-fix PR is required.
   - **Standalone simplification of published RTD (2011) Theorem 7:** Within RTD (2011) Theorem 7 itself, the third primary message split $R_{2pb}$ (Lean $R_{1p}^{\mathrm{RTD}}$) and its two extra Receiver-1 packing constraints (11g)–(11h) are **universally redundant** across all DM cognitive interference channels once Remark V.2 is retained.

All explicit rate/binning maps in both directions and across all Remark V.2 branches are constructively verified by `attempts/cognitive-interference-channel/code/verify_rtd_equivalence.py` (exit `0` in `9.25s`, 0 failures across 1,200 forward core checks, 1,390+ reverse checks including the overflow branch, and 750 full Remark V.2 branch checks with max excess $2.22 \times 10^{-16}$).

---

## Notation

We adopt the Lean indexing verified in `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md` (Tx1/Rx1 primary, Tx2/Rx2 cognitive; RTD's indices 1 and 2 swapped). For any joint law $p(Q, U_0, U_{1p}, U_{2c}, U_{2p}, X_1, X_2) W(y_1, y_2 \mid x_1, x_2)$ (suppressing conditioning on $Q$ throughout, as both regions condition every information term on $Q$):
$$
\begin{aligned}
b_{2c} &:= I(U_{2c}; X_1 \mid U_0), &
\Delta &:= I(U_{1p}; U_{2c} \mid U_0, X_1), &
\pi &:= I(X_1, U_{1p}; U_{2c} \mid U_0) = b_{2c} + \Delta,\\
b_{2p} &:= I(U_{2p}; X_1 \mid U_0, U_{2c}), &
b_{12p} &:= I(U_{1p}; U_{2p} \mid U_0, X_1, U_{2c}), &
M &:= b_{2p} + b_{12p}.
\end{aligned}
$$
By the chain rule, the RHS of Lean's fifth covering constraint (5) satisfies the exact identity
$$I(U_{2c}, U_{2p}; X_1 \mid U_0) + I(U_{1p}; U_{2c}, U_{2p} \mid U_0, X_1) \;=\; b_{2c} + \Delta + M \;=\; \pi + M.$$

**Frozen Lean constraints (1)–(11)** on nonnegative $(R_{1c}, R_{1p}, R_{2c}, R_{2p}, R'_{1p}, R'_{2c}, R'_{2p})$ with $R_1 = R_{1c} + R_{1p}$, $R_2 = R_{2c} + R_{2p}$:
$$
\begin{aligned}
(1)\;& R'_{2c} \ge b_{2c}, &
(2)\;& R'_{2p} \ge b_{2p}, &
(3)\;& R'_{1p} + R'_{2c} \ge \pi,\\
(4)\;& R'_{1p} + R'_{2p} \ge M, &
(5)\;& R'_{1p} + R'_{2c} + R'_{2p} \ge \pi + M,\\
(6)\;& R_{1p} + R'_{1p} \le I_6 + \pi, &
(7)\;& R_{1p} + R_{2c} + R'_{1p} + R'_{2c} \le I_7 + \pi, &
(8)\;& R_{1c} + R_{1p} + R_{2c} + R'_{1p} + R'_{2c} \le I_8 + \pi,\\
(9)\;& R_{2p} + R'_{2p} \le I_9, &
(10)\;& R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{10}, &
(11)\;& R_{1c} + R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{11},
\end{aligned}
$$
where $I_6 = I(X_1, U_{1p}; Y_1 \mid U_0, U_{2c})$, $I_7 = I(X_1, U_{1p}, U_{2c}; Y_1 \mid U_0)$, $I_8 = I(U_0, X_1, U_{1p}, U_{2c}; Y_1)$, $I_9 = I(U_{2p}; Y_2 \mid U_0, U_{2c})$, $I_{10} = I(U_{2c}, U_{2p}; Y_2 \mid U_0)$, and $I_{11} = I(U_0, U_{2c}, U_{2p}; Y_2)$.

**Published RTD (2011) Theorem 7 constraints (11a)–(11k)** on nonnegative $(R_{1c}, R_{1a}, R_{1p}, R_{2c}, R_{2p}, R'_{1p}, R'_{2c}, R'_{2p})$ with $R_1 = R_{1c} + R_{1a} + R_{1p}$, $R_2 = R_{2c} + R_{2p}$:
$$
\begin{aligned}
\text{(11a)}\;& R'_{2c} = b_{2c}, &
\text{(11b)}\;& R'_{2c} + R'_{2p} \ge b_{2c} + b_{2p}, &
\text{(11c)}\;& R'_{1p} + R'_{2c} + R'_{2p} \ge b_{2c} + M,\\
\text{(11d)}\;& R_{1c} + R_{1a} + R_{1p} + R_{2c} + R'_{1p} + R'_{2c} \le I_8 + b_{2c}, &
\text{(11e)}\;& R_{1a} + R_{1p} + R_{2c} + R'_{1p} + R'_{2c} \le I_7 + b_{2c},\\
\text{(11f)}\;& R_{1a} + R_{1p} + R'_{1p} \le I_6 + b_{2c}, &
\text{(11g)}\;& R_{1p} + R_{2c} + R'_{1p} + R'_{2c} \le I(U_{1p}, U_{2c}; Y_1 \mid U_0, X_1) + b_{2c},\\
\text{(11h)}\;& R_{1p} + R'_{1p} \le I(U_{1p}; Y_1 \mid U_0, X_1, U_{2c}),\\
\text{(11i)}\;& R_{1c} + R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{11}, &
\text{(11j)}\;& R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{10}, &
\text{(11k)}\;& R_{2p} + R'_{2p} \le I_9,
\end{aligned}
$$
together with the **Remark V.2 rate-zero omissions**: when a rate vanishes, any packing constraint corresponding to an error event in which no intended message is wrong is omitted — specifically: if $R_1 = 0$, omit (11d)–(11h); if $R_{1c} = 0$, omit (11d) and (11i); if $R_{1a} = R_{1p} = 0$, omit (11e)–(11h); if $R_{1p} = 0$, omit (11g)–(11h); if $R_2 = 0$, omit (11i)–(11k); if $R_{2p} = 0$, omit (11k). Let $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ denote the closure of the union over all finite-alphabet joint laws $p(Q, U_0, U_{1p}, U_{2c}, U_{2p}, X_1, X_2)$ of the rate pairs $(R_1, R_2)$ feasible under (11a)–(11k) with Remark V.2 omissions.

---

## Claims and Proofs

### Claim 1 (Exact Universal Equivalence $\texttt{rtdInnerBound}(W) = \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$) `[proved]`

**Statement.** For every finite-alphabet discrete memoryless cognitive interference channel $W : \mathcal{X}_1 \times \mathcal{X}_2 \to \mathcal{Y}_1 \times \mathcal{Y}_2$:
- **(1a)** *(Pointwise core forward inclusion)* Every rate pair $(R_1, R_2)$ feasible under RTD (11a)–(11k) (without omissions) at a joint law $p$ is feasible in `rtdInnerBound W` at the **same** joint law $p$.
- **(1b)** *(Full Remark V.2 forward inclusion)* Every rate pair $(R_1, R_2)$ feasible under RTD (11a)–(11k) with **any** valid Remark V.2 omission at a joint law $p$ is feasible in `rtdInnerBound W` (using at most one of five explicit auxiliary re-embeddings of $p$). Hence $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) \subseteq \texttt{rtdInnerBound}(W)$.
- **(1c)** *(Pointwise reverse inclusion)* Every rate pair $(R_1, R_2)$ feasible in `rtdInnerBound W` at a joint law $p$ is feasible under published RTD Theorem 7 with **$R_{1p}^{\mathrm{RTD}} = 0$** (and Remark V.2) at the **same** joint law $p$. Hence $\texttt{rtdInnerBound}(W) \subseteq \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$, and therefore $\texttt{rtdInnerBound}(W) = \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$.

**Proof.**

#### Proof of (1a) (Core forward map)
Let $(R_{1c}, R_{1a}, R_{1p}, R_{2c}, R_{2p}, R'_{1p}, R'_{2c}, R'_{2p}) \ge 0$ satisfy (11a)–(11k) at $p$. Define Lean rates at the identical $p$ by
$$\tilde{R}_{1c} := R_{1c}, \qquad \tilde{R}_{1p} := R_{1a} + R_{1p}, \qquad \tilde{R}_{2c} := R_{2c}, \qquad \tilde{R}_{2p} := R_{2p},$$
$$\tilde{R}'_{1p} := R'_{1p} + \Delta, \qquad \tilde{R}'_{2c} := R'_{2c} = b_{2c}, \qquad \tilde{R}'_{2p} := R'_{2p}.$$
All seven variables are nonnegative and preserve $(R_1, R_2)$. Using $\pi = b_{2c} + \Delta$:
- (1) $\tilde{R}'_{2c} = b_{2c} \ge b_{2c}$ by (11a).
- (2) $\tilde{R}'_{2p} = R'_{2p} \ge b_{2p}$ by (11b) minus (11a).
- (3) $\tilde{R}'_{1p} + \tilde{R}'_{2c} = R'_{1p} + \Delta + b_{2c} = R'_{1p} + \pi \ge \pi$ since $R'_{1p} \ge 0$.
- (4) $\tilde{R}'_{1p} + \tilde{R}'_{2p} = R'_{1p} + \Delta + R'_{2p} \ge R'_{1p} + R'_{2p} \ge M$ by (11c) minus (11a) and $\Delta \ge 0$.
- (5) $\tilde{R}'_{1p} + \tilde{R}'_{2c} + \tilde{R}'_{2p} = (R'_{1p} + R'_{2c} + R'_{2p}) + \Delta \ge (b_{2c} + M) + \Delta = \pi + M$ by (11c).
- (6) $\tilde{R}_{1p} + \tilde{R}'_{1p} = (R_{1a} + R_{1p} + R'_{1p}) + \Delta \le (I_6 + b_{2c}) + \Delta = I_6 + \pi$ by (11f).
- (7) $\tilde{R}_{1p} + \tilde{R}_{2c} + \tilde{R}'_{1p} + \tilde{R}'_{2c} = (R_{1a} + R_{1p} + R_{2c} + R'_{1p} + R'_{2c}) + \Delta \le (I_7 + b_{2c}) + \Delta = I_7 + \pi$ by (11e).
- (8) $\tilde{R}_{1c} + \tilde{R}_{1p} + \tilde{R}_{2c} + \tilde{R}'_{1p} + \tilde{R}'_{2c} \le I_8 + \pi$ identically by (11d).
- (9)–(11) are identical to (11k), (11j), (11i). $\square$

#### Proof of (1b) (All Remark V.2 omission branches)
Let $(R_{1c}, R_{1a}, R_{1p}, R_{2c}, R_{2p}, R'_{1p}, R'_{2c}, R'_{2p}) \ge 0$ satisfy (11a)–(11k) under any valid Remark V.2 omission pattern at $p$.

- **Case 0 (Pure axes $R_1 = 0$ or $R_2 = 0$):**
  - If $R_2 = 0$: If $R_{1c} > 0$, then (11d) and (11a) give $R_1 \le I_8 \le I(X_1, X_2; Y_1 \mid Q)$. Setting $\widetilde{U}_0 = \widetilde{U}_{2c} = \widetilde{U}_{2p} = \mathrm{const}$ and $\widetilde{U}_{1p} = X_2$ (with zero binning rates) yields Lean feasibility for $(R_1, 0)$. If $R_{1c} = 0$ (so (11d) is omitted and (11e) holds), then $R_1 \le I_7 \le I(X_1, X_2; Y_1 \mid Q, U_0)$; absorbing $U_0$ into $\widetilde{Q} := (Q, U_0)$ and setting $\widetilde{U}_0 = \widetilde{U}_{2c} = \widetilde{U}_{2p} = \mathrm{const}$, $\widetilde{U}_{1p} = X_2$ achieves $(R_1, 0)$ in Lean.
  - If $R_1 = 0$: Constraint (11j) and (11b) give $R_2 \le I_{10} - (b_{2c} + b_{2p}) = I(U_{2c}, U_{2p}; Y_2 \mid U_0, Q) - I(U_{2c}, U_{2p}; X_1 \mid U_0, Q) \le I(U_{2c}, U_{2p}; Y_2 \mid U_0, X_1, Q) \le I(X_2; Y_2 \mid U_0, X_1, Q)$. Setting $\widetilde{Q} := (Q, U_0, X_1)$ (so $X_1$ is deterministic given $\widetilde{Q}$), $\widetilde{U}_0 = \widetilde{U}_{1p} = \widetilde{U}_{2c} = \mathrm{const}$, and $\widetilde{U}_{2p} = X_2$ makes all covering terms vanish and achieves $(0, R_2)$ in Lean.

- **Now assume $R_1 > 0$ and $R_2 > 0$.** First, if $R_{1c} = 0$ (so (11d) and (11i) are omitted), absorb $U_0$ into time-sharing $\widetilde{Q} := (Q, U_0)$ and set $\widetilde{U}_0 := \mathrm{const}$. Under this relabeling, $I_8 = I_7$ and $I_{11} = I_{10}$, so (11d) coincides with (11e) and (11i) coincides with (11j). Thus without loss of generality (11d) and (11i) hold whenever $R_{1c} > 0$, or coincide with (11e) and (11j) when $R_{1c} = 0$. Note also that (11g) and (11h) are not used anywhere in (1a). It remains only to handle the two omissions $R_{2p} = 0$ (omitting (11k)) and $R_{1a} = R_{1p} = 0$ (omitting (11e)–(11f)).

- **Step 1 (Eliminating omission of (11k) when $R_{2p} = 0$):** If $R_{2p} = 0$ and $R'_{2p} \le I_9$, then (11k) already holds. Otherwise $R'_{2p} > I_9 = I(U_{2p}; Y_2 \mid U_0, U_{2c})$. Subtracting this strict inequality from (11j) ($R_{2c} + R'_{2c} + R'_{2p} \le I(U_{2c}, U_{2p}; Y_2 \mid U_0)$) and (11i) ($R_{1c} + R_{2c} + R'_{2c} + R'_{2p} \le I(U_0, U_{2c}, U_{2p}; Y_2)$) yields
  $$R_{2c} + R'_{2c} \;<\; I(U_{2c}; Y_2 \mid U_0), \qquad R_{1c} + R_{2c} + R'_{2c} \;<\; I(U_0, U_{2c}; Y_2).$$
  Now marginalize out $U_{2p}$ (setting $\widetilde{U}_{2p} := \mathrm{const}$, $\widetilde{R}'_{2p} := 0$) and lower $\widetilde{R}'_{1p} := 0$. Then (11a)–(11c) hold trivially (since $\widetilde{b}_{2p} = \widetilde{b}_{12p} = 0$), every active Receiver-1 constraint among (11d)–(11f) is only relaxed (since $R'_{1p}$ decreased to $0$), and (11i), (11j), (11k) all hold strictly! Thus we reduce to a feasible tuple satisfying (11k).

- **Step 2 (Eliminating omission of (11e)–(11f) when $R_{1a} = R_{1p} = 0$):** Here $R_1 = R_{1c} > 0$, and (11a)–(11d), (11i)–(11k) all hold. Apply the core forward map of (1a): all Lean constraints hold except possibly (6) and (7).
  - *Subcase 2.1:* Both Lean (6) and Lean (7) hold — done.
  - *Subcase 2.2 (Lean (7) fails):* Then $R_{2c} + R'_{1p} + b_{2c} > I_7 + b_{2c}$. Subtracting from (11d) ($R_1 + R_{2c} + R'_{1p} + b_{2c} \le I_8 + b_{2c}$) gives
    $$R_1 \;<\; I_8 - I_7 \;=\; I(U_0; Y_1) \;\le\; I(U_0, X_1; Y_1).$$
    Now take the Lean re-embedding $\widetilde{U}_0 := U_0$, $\widetilde{U}_{1p} := \mathrm{const}$, $\widetilde{U}_{2c} := \mathrm{const}$, $\widetilde{U}_{2p} := (U_{2c}, U_{2p})$, with rates $\widetilde{R}_{1c} = R_1$, $\widetilde{R}_{1p} = 0$, $\widetilde{R}_{2c} = 0$, $\widetilde{R}_{2p} = R_2$, $\widetilde{R}'_{1p} = \widetilde{R}'_{2c} = 0$, and $\widetilde{R}'_{2p} = I(U_{2c}, U_{2p}; X_1 \mid U_0) = b_{2c} + b_{2p} \le R'_{2c} + R'_{2p}$ (by (11b)). Then $\widetilde{\pi} = 0$, Lean (1)–(5) hold, Lean (6)–(7) read $0 \le I(X_1; Y_1 \mid U_0)$, Lean (8) reads $R_1 \le I(U_0, X_1; Y_1)$ (true by above), Lean (9)–(10) read $R_2 + \widetilde{R}'_{2p} \le R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{10}$ (by (11j)), and Lean (11) reads $R_1 + R_2 + \widetilde{R}'_{2p} \le I_{11}$ (by (11i)).
  - *Subcase 2.3 (Lean (7) holds, Lean (6) fails):* Then $R'_{1p} > I_6 + b_{2c}$. Subtracting from (11d) ($R_1 + R_{2c} + R'_{1p} + b_{2c} \le I_8 + b_{2c}$) yields
    $$R_1 + R_{2c} + b_{2c} \;<\; I_8 - I_6 \;=\; I(U_0, U_{2c}; Y_1) \;\le\; I(U_0, X_1, U_{2c}; Y_1).$$
    Now drop $U_{1p}$ ($\widetilde{U}_{1p} := \mathrm{const}$, $\widetilde{R}'_{1p} := 0$, keeping $U_0, U_{2c}, U_{2p}, R'_{2c} = b_{2c}, R'_{2p} = R'_{2p}$). Then Lean (1)–(5) hold (since $\widetilde{\Delta} = \widetilde{b}_{12p} = 0$), Lean (6) reads $0 \le I(X_1; Y_1 \mid U_0, U_{2c}) + b_{2c}$, Lean (8) reads $R_1 + R_{2c} + b_{2c} \le I(U_0, X_1, U_{2c}; Y_1) + b_{2c}$ (holds strictly by the display above), and Lean (9)–(11) are unchanged. Finally, check Lean (7) ($R_{2c} + b_{2c} \le I(X_1, U_{2c}; Y_1 \mid U_0) + b_{2c}$): if it holds, we are done; if it fails ($R_{2c} > I(X_1, U_{2c}; Y_1 \mid U_0)$), subtracting it from $R_1 + R_{2c} + b_{2c} < I(U_0, X_1, U_{2c}; Y_1)$ gives $R_1 < I(U_0; Y_1) - b_{2c} \le I(U_0, X_1; Y_1)$, and the Subcase 2.2 embedding yields a valid Lean tuple.

Taking closures establishes $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) \subseteq \texttt{rtdInnerBound}(W)$. $\square$

#### Proof of (1c) (Pointwise reverse map)
Let $(R_{1c}, R_{1p}, R_{2c}, R_{2p}, R'_{1p}, R'_{2c}, R'_{2p}) \ge 0$ satisfy Lean (1)–(11) at a joint law $p$. Set $e_{2c} := R'_{2c} - b_{2c} \ge 0$ (by Lean (1)), and define the published RTD binning rates at the **same** joint law $p$:
$$R'_{2c,\mathrm{RTD}} := b_{2c} \ge 0, \qquad R'_{2p,\mathrm{RTD}} := R'_{2p} \ge 0, \qquad R'_{1p,\mathrm{RTD}} := \max(0,\; M - R'_{2p}) \ge 0.$$
We first establish two key upper bounds on $R'_{1p,\mathrm{RTD}}$:
- By Lean (4), $M - R'_{2p} \le R'_{1p}$, so $R'_{1p,\mathrm{RTD}} \le R'_{1p}$.
- By Lean (5), $R'_{1p} + R'_{2c} + R'_{2p} \ge \pi + M = b_{2c} + \Delta + M$, so $M - R'_{2p} \le R'_{1p} + e_{2c} - \Delta$; and by Lean (3), $R'_{1p} + R'_{2c} \ge \pi = b_{2c} + \Delta$, so $0 \le R'_{1p} + e_{2c} - \Delta$. Together these give
  $$R'_{1p,\mathrm{RTD}} \;\le\; R'_{1p} + e_{2c} - \Delta \qquad\Longleftrightarrow\qquad R'_{1p,\mathrm{RTD}} + b_{2c} \;\le\; R'_{1p} + R'_{2c} - \Delta. \tag{$\star$}$$

Next, set $\mathrm{rhs}_f := I_6 + b_{2c}$ and define
$$\mathrm{shift} \;:=\; \min\!\Bigl(R_{1p},\; \max\bigl(0,\; R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f\bigr)\Bigr).$$
Clearly $0 \le \mathrm{shift} \le R_{1p}$. Furthermore, combining Lean (6) ($R_{1p} + R'_{1p} \le I_6 + \pi = \mathrm{rhs}_f + \Delta$) with $(\star)$ ($R'_{1p,\mathrm{RTD}} - R'_{1p} \le e_{2c} - \Delta$) gives
$$R_{1p} + R'_{1p,\mathrm{RTD}} \;\le\; \mathrm{rhs}_f + e_{2c},$$
whence $\max(0, R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f) \le e_{2c}$ and therefore **$\mathrm{shift} \le e_{2c}$**.

Now define the published RTD message rates at the same $p$:
$$R_{1c}^{\mathrm{RTD}} := R_{1c} + \mathrm{shift} \ge 0, \qquad R_{1a}^{\mathrm{RTD}} := R_{1p} - \mathrm{shift} \ge 0, \qquad R_{1p}^{\mathrm{RTD}} := 0, \qquad R_{2c}^{\mathrm{RTD}} := R_{2c}, \qquad R_{2p}^{\mathrm{RTD}} := R_{2p}.$$
Clearly $R_{1c}^{\mathrm{RTD}} + R_{1a}^{\mathrm{RTD}} + R_{1p}^{\mathrm{RTD}} = R_1$ and $R_{2c}^{\mathrm{RTD}} + R_{2p}^{\mathrm{RTD}} = R_2$. We verify every applicable RTD constraint:
- **(11a):** $R'_{2c,\mathrm{RTD}} = b_{2c}$.
- **(11b):** $R'_{2c,\mathrm{RTD}} + R'_{2p,\mathrm{RTD}} = b_{2c} + R'_{2p} \ge b_{2c} + b_{2p}$ by Lean (2).
- **(11c):** $R'_{1p,\mathrm{RTD}} + R'_{2c,\mathrm{RTD}} + R'_{2p,\mathrm{RTD}} = \max(R'_{2p}, M) + b_{2c} \ge b_{2c} + M$.
- **(11d):** By $(\star)$ and Lean (8), $R_1 + R_{2c} + R'_{1p,\mathrm{RTD}} + b_{2c} \le R_1 + R_{2c} + R'_{1p} + R'_{2c} - \Delta \le I_8 + \pi - \Delta = I_8 + b_{2c}$.
- **(11e):** By $(\star)$, $\mathrm{shift} \ge 0$, and Lean (7), $R_{1a}^{\mathrm{RTD}} + R_{2c} + R'_{1p,\mathrm{RTD}} + b_{2c} \le R_{1p} + R_{2c} + R'_{1p} + R'_{2c} - \Delta \le I_7 + b_{2c}$.
- **(11f):**
  - *Normal branch ($R'_{1p,\mathrm{RTD}} \le \mathrm{rhs}_f$):* Then $R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f \le R_{1p}$, so $\mathrm{shift} = \max(0, R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f)$ and hence $R_{1a}^{\mathrm{RTD}} + R'_{1p,\mathrm{RTD}} = (R_{1p} + R'_{1p,\mathrm{RTD}}) - \mathrm{shift} \le \mathrm{rhs}_f = I_6 + b_{2c}$.
  - *Overflow branch ($R'_{1p,\mathrm{RTD}} > \mathrm{rhs}_f$):* Then $R_{1p} + R'_{1p,\mathrm{RTD}} - \mathrm{rhs}_f > R_{1p}$, so $\mathrm{shift} = R_{1p}$, which forces **$R_{1a}^{\mathrm{RTD}} = 0$ and $R_{1p}^{\mathrm{RTD}} = 0$**. By Remark V.2, (11f) (along with (11e), (11g), (11h)) is omitted because the primary message has no private component!
- **(11g)–(11h):** Omitted by Remark V.2 because $R_{1p}^{\mathrm{RTD}} = 0$.
- **(11i):** Since $\mathrm{shift} \le e_{2c} = R'_{2c} - b_{2c}$, $R_{1c}^{\mathrm{RTD}} + R_{2c} + R_{2p} + b_{2c} + R'_{2p} = R_{1c} + R_{2c} + R_{2p} + (b_{2c} + \mathrm{shift}) + R'_{2p} \le R_{1c} + R_{2c} + R_{2p} + R'_{2c} + R'_{2p} \le I_{11}$ by Lean (11).
- **(11j):** Since $b_{2c} \le R'_{2c}$, $R_{2c} + R_{2p} + b_{2c} + R'_{2p} \le I_{10}$ by Lean (10).
- **(11k):** Identical to Lean (9).

Taking closures yields $\texttt{rtdInnerBound}(W) \subseteq \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$. $\square$

---

### Claim 2 (Consequences: Soundness, Zero Fidelity Gap, and Universal Redundancy of RTD's Third Primary Split) `[proved]`

**Statement.**
1. *(Soundness / achievability of `rtdInnerBound W`):* Given Rini–Tuninetti–Devroye (2011) Theorem 7 ($\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) \subseteq \mathcal{C}_{\mathrm{cog}}(W)$), Claim 1(c) proves $\texttt{rtdInnerBound}(W) \subseteq \mathcal{C}_{\mathrm{cog}}(W)$ for every finite-alphabet DM cognitive interference channel $W$.
2. *(Exact equivalence of catalog and published questions):* `CognitiveInterferenceChannel.Statement` holds if and only if $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) = \mathcal{C}_{\mathrm{cog}}(W)$ for every finite-alphabet DM cognitive interference channel $W$. In particular, no counterexample can arise from differences D1–D7 (`2026-11-26` Claim 8), and every channel class whose capacity equals $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ automatically satisfies `cognitiveICCapacityRegion W = rtdInnerBound W`.
3. *(Universal redundancy of the third primary message split $R_{2pb}$ in RTD 2011 Theorem 7):* For every finite-alphabet DM cognitive interference channel $W$, restricting published RTD Theorem 7 to $R_{2pb} = 0$ (our $R_{1p}^{\mathrm{RTD}} = 0$, retaining only the two-way primary split $(R_{2c}, R_{2pa})$ and constraints (11a)–(11f), (11i)–(11k) with Remark V.2) leaves the closed time-shared rate region $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ **unchanged**.

**Proof.**
Items 1 and 2 follow immediately from Claim 1 ($\texttt{rtdInnerBound}(W) = \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$). For Item 3, let $\mathcal{R}_{\mathrm{RTD}}^{R_{2pb}=0}(W) \subseteq \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ be the restricted region. By Claim 1(c), every point of $\texttt{rtdInnerBound}(W)$ lies in $\mathcal{R}_{\mathrm{RTD}}^{R_{2pb}=0}(W)$, and by Claim 1(b), $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) \subseteq \texttt{rtdInnerBound}(W)$. Hence $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) \subseteq \texttt{rtdInnerBound}(W) \subseteq \mathcal{R}_{\mathrm{RTD}}^{R_{2pb}=0}(W) \subseteq \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$. $\square$

---

## Dead Ends

1. **Searching for a small-channel fidelity-gap counterexample between `rtdInnerBound W` and published RTD Theorem 7:** Motivated by `2026-11-26` Claim 8 (differences D1–D7), we first attempted to separate `rtdInnerBound W` from published RTD Theorem 7 on small channels (including reverse cognitive Z channels where $Y_2$ is interference-free). While `rtdInnerBound W` can exceed RTD (11a)–(11k) *without* Remark V.2 at a fixed distribution by more than $0.51$ bits, once Remark V.2 is included the two regions turn out to be identically equal on every channel (Claim 1), permanently closing the fidelity-gap disproof route.
2. **Direct disproof of `CognitiveInterferenceChannel.Statement` without Huang–Liu–Liu:** Because Claim 1 shows `rtdInnerBound W` equals the full published RTD Theorem 7 region, disproving `CognitiveInterferenceChannel.Statement` requires either certifying a broadcast-channel counterexample to Marton's inner bound (e.g., via the unrefereed Huang–Liu–Liu preprint as in `2026-12-03-codex-wave-cognitive.md`) or constructing a genuinely new non-BC multi-letter cognitive-IC separation.
3. **Attempted capacity formula for reverse cognitive Z channels ($W_2(y_2 \mid x_2)$):** When $Y_2$ is interference-free and $|\mathcal{X}_1| = 1$, the reverse cognitive Z channel already specializes to an arbitrary general broadcast channel, so no general single-letter simplification exists without additional degradedness assumptions; even when $Y_2$ is stochastically degraded from $(X_1, Y_1)$ (e.g., $Y_1 = X_1 + X_2 \in \{0, 1, 2\}, Y_2 = X_2 \oplus Z$), the sum bound $R_1 + R_2 \le I(X_1, X_2; Y_1)$ is not tight at $R_2 = I(X_2; Y_2 \mid X_1)$ because encoding $M_1$ into $X_2$ introduces interference at $Y_2$.

---

## Verification

- Script: `attempts/cognitive-interference-channel/code/verify_rtd_equivalence.py`
- Run command: `python3 attempts/cognitive-interference-channel/code/verify_rtd_equivalence.py`
- Result: exit code `0` in `9.25s`:
  - **Claim 1a (Forward Core Map):** 1,200 feasible RTD (11a)–(11k) tuples mapped constructively into `rtdInnerBound` at identical $p$, 0 failures (tolerance $10^{-10}$).
  - **Claim 1b (Full Remark V.2 Forward Map):** 750 channel-direction checks across all Remark V.2 rate-zero patterns; max excess over our 5-branch Lean re-embedding family $= +2.22 \times 10^{-16} \le 0$.
  - **Claim 1c (Reverse Map):** 1,390 normal-branch Lean tuples plus explicitly triggered overflow-branch instances ($R'_{1p,\mathrm{RTD}} > \mathrm{rhs}_f \implies R_{1a}^{\mathrm{RTD}} = 0$) mapped constructively into published RTD with $R_{1p}^{\mathrm{RTD}} = 0$, 0 failures.
  - **Necessity of Remark V.2:** Verified strict pointwise separation $\max(\text{Lean} - \text{RTD}_{\mathrm{core}}) = +0.5132\text{ bits} > 0$ when Remark V.2 omissions of (11g)–(11h) are withheld.

---

## Novelty Check

We read all six prior attempts in `attempts/cognitive-interference-channel/` and checked Rini–Tuninetti–Devroye (2011, Theorem 7, equations (11a)–(11k), Remark V.2).
- `2026-11-26` Claim 8 explicitly left the universal comparison between `rtdInnerBound` and published RTD Theorem 7 open, and both `2026-12-03-codex-attack-cognitive.md` and `2026-12-03-codex-wave-cognitive.md` explicitly recorded the failure to relate the two regions on general cognitive channels in their Dead Ends sections.
- Claim 1 establishes the exact universal equality $\texttt{rtdInnerBound}(W) = \mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W)$ for all DM cognitive ICs, and Claim 2(3) extracts the standalone result that RTD's third primary message split $R_{2pb}$ and constraints (11g)–(11h) are universally redundant in RTD (2011) Theorem 7.

---

## What Remains Open

1. **Tightness of $\mathcal{R}_{\mathrm{RTD}}^{\mathrm{pub}}(W) = \texttt{rtdInnerBound}(W)$ vs. $\mathcal{C}_{\mathrm{cog}}(W)$:** Equivalently (via `2026-11-26` Claim 3 and `2026-12-03-codex-wave-cognitive.md`), kernel-certifying a counterexample to Marton's private-message inner bound (such as Huang–Liu–Liu 2026) or finding a smaller-alphabet / non-BC counterexample.
2. **Formal Lean 4 proof of Claim 1 and of `rtdInnerBound W ⊆ cognitiveICCapacityRegion W`:** Claim 1 is purely algebraic (finite linear combinations of conditional mutual informations and marginalizations of `ProbDist`), making it an ideal candidate for direct Lean 4 formalization.

---

## References

- N. Devroye, P. Mitran, and V. Tarokh, "Achievable rates in cognitive radio channels," *IEEE Trans. Inf. Theory*, 52(5):1813–1827, 2006.
- S. Rini, D. Tuninetti, and N. Devroye, "New inner and outer bounds for the memoryless cognitive interference channel and some new capacity results," *IEEE Trans. Inf. Theory*, 57(7):4087–4109, 2011 (arXiv:1003.4328v1, Theorem V.1 and Remark V.2).
- Prior attempts: `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`, `2026-12-01-claude-opus-5-5-cognitive-z-class.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-cognitive.md`, `2026-12-03-codex-wave-cognitive.md`, and `2026-12-05-sol-lit-audit.md`.
