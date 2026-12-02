---
id: oblivious-transfer-common-information-ceiling
title: "Universal Common-Information and Secret-Key Tension Ceiling for Two-Party Cryptographic Primitive Generation"
status: low-priority
kind: conjecture-bridge
category: security-privacy
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 4
score_novelty: 3
score_falsifiability: 7
score_tractability: 5
score_evidence: 0
related_problems: [intrinsic-vs-secret-key-gap, secret-key-capacity-public-discussion, common-information-exact-vs-wyner]
tags: [oblivious-transfer, bit-commitment, wyner-common-information, exact-common-information, secret-key-capacity, bound-information, cryptography]
summary: "Bridges two-party cryptographic primitive generation (OT and bit commitment) to secret-key agreement and common information by introducing the secret-key tension functional Φ_SK(P_XY), conjecturing that Φ_SK(OT_1) = 1 makes Φ_SK a strictly sharper universal upper bound on OT capacity than Prabhakaran–Prabhakaran tension via bound-information triples, and linking the OT capacity deficit directly to the exact-vs-Wyner common-information gap."
---

## Core Statement

Let $P_{XY}$ be a discrete memoryless correlated source over finite alphabets $\mathcal{X} \times \mathcal{Y}$. Let $C_{\mathrm{OT}}(P_{XY})$ denote its asymptotic **honest-but-curious (semi-honest) 1-out-of-2 bit oblivious transfer (OT) capacity** with unlimited noiseless two-way public communication (Ahlswede–Csiszár 2013), and let $C_{\mathrm{BC}}(X \to Y) = H(X_{\mathrm{min}} \mid Y)$ denote its **bit commitment capacity** from Alice to Bob (Winter–Nascimento–Imai 2003), where $X_{\mathrm{min}}$ is the minimal sufficient statistic of $X$ for $Y$ (merging rows with identical $P_{Y|X}$). Let $K_{\mathrm{GK}}(X; Y) = H(G(X, Y))$ denote Gács–Körner common information, $C_W(X; Y) = \inf_{X - W - Y} I(X, Y; W)$ denote Wyner's common information, $G(X; Y) = \inf_{n \ge 1}\frac{1}{n}\inf_{X^n - W - Y^n} H(W)$ denote Kumar–Li–El Gamal exact common information, and $S(X; Y \mathbin{\|} Q)$ denote the unlimited-round public-discussion secret-key capacity of $(X, Y)$ against an eavesdropper $Q$.

Recall the Prabhakaran–Prabhakaran (2014) **sum-tension functional**:
$$
T_{\mathrm{sum}}(P_{XY}) \;:=\; \inf_{P_{Q \mid XY}} \Bigl[ I(X; Q \mid Y) + I(Y; Q \mid X) + I(X; Y \mid Q) \Bigr],
$$
which satisfies $T_{\mathrm{sum}}(P_{XY}) \le \min\bigl(I(X; Y) - K_{\mathrm{GK}}(X; Y),\; C_W(X; Y) - I(X; Y),\; H(X \mid Y),\; H(Y \mid X)\bigr)$ and upper-bounds $C_{\mathrm{OT}}(P_{XY})$ because $T_{\mathrm{sum}}(\mathrm{OT}_1) = 1$ (where $\mathrm{OT}_1$ denotes the canonical 1-out-of-2 bit OT correlation $U = (M_0, M_1) \sim \mathrm{Unif}(\{0,1\}^2)$, $V = (B, M_B)$ with independent $B \sim \mathrm{Bern}(\tfrac{1}{2})$).

Now define the **Secret-Key Tension Functional** of $P_{XY}$ by replacing the conditional mutual information $I(X; Y \mid Q)$ with the true public-discussion secret-key capacity $S(X; Y \mathbin{\|} Q)$:
$$
\Phi_{\mathrm{SK}}(P_{XY}) \;:=\; \inf_{P_{Q \mid XY}} \Bigl[ I(X; Q \mid Y) + I(Y; Q \mid X) + S(X; Y \mathbin{\|} Q) \Bigr],
$$
and for a discrete memoryless channel (DMC) $W_{Y|X}$, define its single-letterized passive-OT ceiling $\Phi_{\mathrm{SK}}(W) := \max_{P_X} \Phi_{\mathrm{SK}}(P_X W_{Y|X})$.

**Conjecture-Bridge (Universal Secret-Key & Common-Information Ceiling for Two-Party Cryptography):**
1. *(Normalization on $\mathrm{OT}_1$ and Universal OT Upper Bound)* For the canonical 1-out-of-2 bit OT correlation $\mathrm{OT}_1$,
   $$
   \Phi_{\mathrm{SK}}(\mathrm{OT}_1) \;=\; 1.
   $$
   Combined with tensorization and semi-honest protocol monotonicity of $\Phi_{\mathrm{SK}}$ (verified below), this implies that for every finite correlated source $P_{XY}$ and every DMC $W_{Y|X}$,
   $$
   C_{\mathrm{OT}}(P_{XY}) \;\le\; \Phi_{\mathrm{SK}}(P_{XY}) \;\le\; T_{\mathrm{sum}}(P_{XY}) \;\le\; \min\bigl(C_W(X; Y) - I(X; Y),\; I(X; Y) - K_{\mathrm{GK}}(X; Y),\; C_{\mathrm{BC}}(X \to Y),\; C_{\mathrm{BC}}(Y \to X)\bigr),
   $$
   and $C_{\mathrm{OT}}^{\mathrm{passive}}(W) \le \Phi_{\mathrm{SK}}(W)$ for non-adaptive / passive-input channel OT.
2. *(Strict Separation $\Phi_{\mathrm{SK}} < T_{\mathrm{sum}}$ via Bound Information)* There exists a finite-alphabet bipartite source $P_{XY}$ (obtained as the $(X, Y)$-marginal of a bipartite bound-information triple $P_{XYQ^*}$ with $S(X; Y \mathbin{\|} Q^*) < I(X; Y \downarrow Q^*)$) for which
   $$
   \Phi_{\mathrm{SK}}(P_{XY}) \;<\; T_{\mathrm{sum}}(P_{XY})
   $$
   strictly—yielding a strictly sharper upper bound on $C_{\mathrm{OT}}(P_{XY})$ than the entire Prabhakaran–Prabhakaran tension region!
3. *(Common-Information Deficit Bridge)* For every binary-input symmetric correlated source $P_{XY}$ (in particular the doubly symmetric binary source $\mathrm{DSBS}(p)$, $p \in (0, 1/2)$, where $C_{\mathrm{OT}}(\mathrm{DSBS}(p))$ is famously open):
   - Whenever the exact-vs-Wyner common-information gap vanishes ($G(X; Y) = C_W(X; Y)$) and the optimal tension auxiliary $Q^*$ has zero secret-key gap ($S(X; Y \mathbin{\|} Q^*) = I(X; Y \downarrow Q^*)$)—as in the binary erasure source $\mathrm{BES}(e)$—we have $C_{\mathrm{OT}}(P_{XY}) = \Phi_{\mathrm{SK}}(P_{XY}) = T_{\mathrm{sum}}(P_{XY})$.
   - Conversely, whenever $G(X; Y) > C_W(X; Y)$ strictly (as proved by Yu–Tan 2020 for $\mathrm{DSBS}(p)$ for all $p \in (0, 1/2)$), the OT capacity is strictly separated from Wyner's ceiling: $C_{\mathrm{OT}}(P_{XY}) < \min\bigl(I(X; Y),\; C_W(X; Y) - I(X; Y)\bigr)$, and more sharply $C_{\mathrm{OT}}(\mathrm{DSBS}(p)) < T_{\mathrm{sum}}(\mathrm{DSBS}(p))$ for all $p \in (0, 1/2)$.

## Why This Matters to the Field

Oblivious transfer (OT) is the universal complete primitive of secure two-party computation (Kilian 1988), yet computing $C_{\mathrm{OT}}(P_{XY})$ or $C_{\mathrm{OT}}(W)$ remains wide open for nearly every non-erasure source or channel—including the simplest symmetric source $\mathrm{DSBS}(p)$ and the binary symmetric channel $\mathrm{BSC}(p)$. Meanwhile, two sister frontiers have seen major breakthroughs:
- **Secret-key agreement (`intrinsic-vs-secret-key-gap`, `secret-key-capacity-public-discussion`):** The strict separation $S(X; Y \mathbin{\|} Z) < I(X; Y \downarrow Z)$ (Renner–Wolf 2003; Pauwels–Gisin–Renner 2026 bipartite bound information $S = 0 < I_\downarrow$).
- **Common information (`common-information-exact-vs-wyner`):** The strict separation $C_W(X; Y) < G(X; Y)$ on $\mathrm{DSBS}(p)$ (Yu–Tan 2020) and non-attainment of $G(X; Y)$ at finite blocklength.

This conjecture-bridge directly injects **secret-key bound information** into **OT upper bounds**: because $\Phi_{\mathrm{SK}}$ replaces $I(X; Y \mid Q)$ with $S(X; Y \mathbin{\|} Q)$, any source admitting a virtual eavesdropper $Q$ with bound information immediately tightens the OT capacity ceiling below the classical tension bound $T_{\mathrm{sum}}$! Conversely, if $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) < 1$ were falsified by a clever bound-information eavesdropper $Q$ attached to $\mathrm{OT}_1$, it would reveal a surprising structural immunity of OT correlations against bound-information attacks.

## Intuition & Supporting Evidence

1. **Direct proof of semi-honest monotonicity and subadditivity of $\Phi_{\mathrm{SK}}$:**
   - *Local randomization:* Adding private coins $R_A \perp (X, Y, Q)$ leaves $I(X; Q \mid Y)$, $I(Y; Q \mid X)$, and $S(X; Y \mathbin{\|} Q)$ identically invariant.
   - *Interactive public communication:* If Alice transmits $M = f(X)$ publicly (updating Bob's view to $(Y, M)$) and we set $Q' := (Q, M)$, then: (i) $I(X; Q, M \mid Y, M) = I(X; Q \mid Y, M) = I(X; Q \mid Y) - I(M; Q \mid Y) \le I(X; Q \mid Y)$ (since $M - X - (Y, Q)$); (ii) $I(Y, M; Q, M \mid X) = I(Y; Q \mid X)$ (since $M = f(X)$); and (iii) $S(X; Y, M \mathbin{\|} Q, M) \le S(X; Y \mathbin{\|} Q)$ (public discussion cannot increase secret-key capacity).
   - *Semi-honest view reduction:* In any semi-honest realization of $(U, V)$ from final views $(\tilde{X}, \tilde{Y})$, $U = f(\tilde{X})$, $V = g(\tilde{Y})$, $I(\tilde{X}; V \mid U) = 0$, and $I(\tilde{Y}; U \mid V) = 0$. Therefore $I(U; \tilde{Y}) = I(U; V)$, giving $I(U; Q \mid V) = I(U; Q, V) - I(U; V) \le I(U; Q, \tilde{Y}) - I(U; \tilde{Y}) = I(U; Q \mid \tilde{Y}) \le I(\tilde{X}; Q \mid \tilde{Y})$, symmetrically $I(V; Q \mid U) \le I(\tilde{Y}; Q \mid \tilde{X})$, and by local processing $S(U; V \mathbin{\|} Q) \le S(\tilde{X}; \tilde{Y} \mathbin{\|} Q)$!
   - *Subadditivity / tensorization:* Since $S(X^n; Y^n \mathbin{\|} Q^n) = n S(X; Y \mathbin{\|} Q)$ for i.i.d. triples, $\Phi_{\mathrm{SK}}(P_{XY}^{\otimes n}) \le n \Phi_{\mathrm{SK}}(P_{XY})$ (with equality on $\mathrm{OT}_1^{\otimes k}$ if $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$ and $\Phi_{\mathrm{SK}}$ is superadditive on $\mathrm{OT}_1^{\otimes k}$, or equivalently by checking $\lim_{k \to \infty} \frac{1}{k}\Phi_{\mathrm{SK}}(\mathrm{OT}_1^{\otimes k}) = 1$).
2. **Boundary checks of $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$ on extremal auxiliaries $Q$:** On $\mathrm{OT}_1$ ($U = (M_0, M_1)$, $V = (B, M_B)$), write $F(Q) := I(U; Q \mid V) + I(V; Q \mid U) + S(U; V \mathbin{\|} Q)$:
   - $Q = \emptyset$: $0 + 0 + 1 = 1$;
   - $Q = U$: $1 + 0 + 0 = 1$;
   - $Q = V$: $0 + 1 + 0 = 1$;
   - $Q = M_0$: $\frac{1}{2} + 0 + \frac{1}{2} = 1$ (Bob announces $B$; when $B = 1$, $M_1$ is a secret bit);
   - $Q = M_0 \oplus M_1$: $1 + 0 + 1 = 2 \ge 1$;
   - $Q = M_B$: $0 + \frac{1}{2} + \frac{1}{2} = 1$ (Alice announces $M_0 \oplus M_1$; when $M_0 \neq M_1$, $M_0 = B \oplus M_B$ yields 1 full secret bit independent of $(M_0 \oplus M_1, M_B)$!).
   Notice that **bidirectional** public discussion (sometimes Bob speaks, sometimes Alice speaks!) is strictly required to hold $F(Q) \ge 1$ on $\mathrm{OT}_1$.
3. **Why $\Phi_{\mathrm{SK}}$ beats $T_{\mathrm{sum}}$ on bound-information marginals:** Note that replacing $I(X; Y \mid Q)$ with $I(X; Y \downarrow Q)$ does *not* improve $T_{\mathrm{sum}}$, because garbling $Q \to \bar{Q}$ also reduces $I(X; Q \mid Y)$ and $I(Y; Q \mid X)$ by DPI. By contrast, $S(X; Y \mathbin{\|} Q) < I(X; Y \downarrow Q)$ cannot be reproduced by garbling $Q$—so any source $P_{XY}$ whose optimal tension auxiliary $Q^*$ exhibits a positive secret-key gap $\Delta_{\mathrm{SK}} = I(X; Y \downarrow Q^*) - S(X; Y \mathbin{\|} Q^*) > 0$ immediately satisfies $\Phi_{\mathrm{SK}}(P_{XY}) < T_{\mathrm{sum}}(P_{XY})$.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Adversarial Bound-Information Attack on $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$):** Parameterize stochastic channels $P_{Q \mid U V}$ from the $8$-point support of $\mathrm{OT}_1$ to $|\mathcal{Q}| \in \{3, 4, 6\}$. Using an upper bound on $S(U; V \mathbin{\|} Q)$ that strictly beats $I(U; V \downarrow Q)$—specifically Gohari–Anantharam's $U_{\mathrm{GA}}(U; V \mathbin{\|} Q) = \inf_{P_{J|UVQ}}[I(U; V \downarrow QJ) + I(J; U, V \mid Q)]$ or the Pauwels–Gisin–Renner less-noisy bound $I_{\mathrm{ln}}(U; V \downarrow Q) = \inf_{Q \succeq_{\mathrm{ln}} J} I(U; V \mid J)$—numerically minimize
   $$
   \widehat{F}(Q) \;:=\; I(U; Q \mid V) + I(V; Q \mid U) + U_{\mathrm{GA}}(U; V \mathbin{\|} Q)
   $$
   over $P_{Q \mid UV}$. Finding *any* $P_{Q \mid UV}$ with $\widehat{F}(Q) < 1$ immediately proves $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) < 1$ and **falsifies Part 1**!
2. **Test 2 (Direct Evaluation of $\Phi_{\mathrm{SK}}$ vs. $T_{\mathrm{sum}}$ on the Pauwels–Gisin–Renner $2 \times 2$ Marginal):** Take the exact $2 \times 2 \times 3$ Pauwels–Gisin–Renner (2026) bound-information distribution $P_{XYZ}^{\mathrm{PGR}}$ (where $S(X; Y \mathbin{\|} Z) = 0 < I(X; Y \downarrow Z)$). Compute:
   - $T_{\mathrm{sum}}(P_{XY}^{\mathrm{PGR}}) = \inf_{P_{Q|XY}}[I(X; Q \mid Y) + I(Y; Q \mid X) + I(X; Y \mid Q)]$ via global optimization over $|\mathcal{Q}| \le 4$, and
   - the upper bound on $\Phi_{\mathrm{SK}}(P_{XY}^{\mathrm{PGR}})$ obtained by evaluating $Q = Z^{\mathrm{PGR}}$, namely $I(X; Z^{\mathrm{PGR}} \mid Y) + I(Y; Z^{\mathrm{PGR}} \mid X) + 0$.
   (Also test amplified / $k$-copy or asymmetric variants of $P_{XY}^{\mathrm{PGR}}$.) If $I(X; Z^{\mathrm{PGR}} \mid Y) + I(Y; Z^{\mathrm{PGR}} \mid X) < T_{\mathrm{sum}}(P_{XY}^{\mathrm{PGR}})$, Part 2 is **instantly confirmed**; if every known bound-information triple (Renner–Wolf 2003; PGR 2026) has $I(X; Z \mid Y) + I(Y; Z \mid X) \ge T_{\mathrm{sum}}(P_{XY})$, Part 2 comes under immediate pressure!
3. **Test 3 (Numerical Evaluation of $\Phi_{\mathrm{SK}}$ vs. $T_{\mathrm{sum}}$ on $\mathrm{DSBS}(p)$):** On $\mathrm{DSBS}(p)$ for $p \in \{0.05, 0.11, 0.20, 0.30\}$, compute $T_{\mathrm{sum}}(\mathrm{DSBS}(p))$ (known from Rao–Prabhakaran 2014 to improve on $\min(1-h(p), 2(h(p) - h(p_1)))$) and search over binary/ternary $Q$ with $S(X; Y \mathbin{\|} Q) < I(X; Y \downarrow Q)$ (e.g., noisy satellite/erasure $Q$ coupled symmetrically to $(X, Y)$) to test whether $\Phi_{\mathrm{SK}}(\mathrm{DSBS}(p)) < T_{\mathrm{sum}}(\mathrm{DSBS}(p))$ strictly on $\mathrm{DSBS}(p)$ itself!

## Promising Attack Avenues

- **Prove $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$ via interactive secret-key achievability on $\mathrm{OT}_1$:** Notice that for any $P_{Q|UV}$ on $\mathrm{OT}_1$, proving $F(Q) \ge 1$ is equivalent to showing that Alice and Bob can distill a secret key of rate at least $1 - I(U; Q \mid V) - I(V; Q \mid U)$ against $Q$. Test whether a 1-round randomized mixture of Bob announcing $B$ (yielding $1 - I(Q; M_B \mid B)$) and Alice announcing $M_0 \oplus M_1$ (yielding $\frac{1}{2} - \frac{1}{2}I(Q; M_0 \mid M_0 \oplus M_1 = 1, M_B)$) already lower-bounds $S(U; V \mathbin{\|} Q)$ strongly enough to prove $F(Q) \ge 1$, or whether 2-round advantage distillation is needed!
- **Tensorization check for $\Phi_{\mathrm{SK}}(\mathrm{OT}_1^{\otimes k})$:** Even if $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$, proving $C_{\mathrm{OT}}(P_{XY}) \le \Phi_{\mathrm{SK}}(P_{XY})$ rigorously requires proving $\Phi_{\mathrm{SK}}(\mathrm{OT}_1^{\otimes k}) = k$ (superadditivity on $\mathrm{OT}_1^{\otimes k}$). An inductive Csiszár-sum / chain-rule proof modeled on Prabhakaran–Prabhakaran (2014, Lemma 1) using superadditivity of $S$ or a single-letterized proxy $U_{\mathrm{GA}}$ is a clean intermediate milestone.
- **Channel OT extension ($W_{Y|X}$):** Analyze whether adaptive inputs in active channel OT can beat $\max_{P_X} \Phi_{\mathrm{SK}}(P_X W_{Y|X})$ (extending Rao–Prabhakaran 2014 and Ahlswede–Csiszár 2013).

## Related Literature

- **A. C. A. Nascimento and A. Winter**, "On the oblivious-transfer capacity of noisy resources," *IEEE Trans. Inf. Theory* **54**(6), 2572–2581 (2008); **A. Winter, A. C. A. Nascimento, and H. Imai**, *IMA Int. Conf. Cryptography and Coding*, LNCS **2898**, 35–51 (2003): bit commitment capacity $H(X_{\mathrm{min}} \mid Y)$ and OT-completeness of noisy channels/sources.
- **R. Ahlswede and I. Csiszár**, "On oblivious transfer capacity," *Information Theory, Combinatorics, and Search Theory*, LNCS **7777**, 145–166 (2013): formal capacity framework and bounds for correlated-source and channel OT.
- **S. Wolf and J. Wullschleger**, *IEEE Trans. Inf. Theory* **54**(6), 2792–2797 (2008); **S. Winkler and J. Wullschleger**, *ASIACRYPT 2010*, LNCS **6477**, 707–723 (2010): information-theoretic monotones for two-party cryptography.
- **V. M. Prabhakaran and M. M. Prabhakaran**, "Assisted common information with an application to secure two-party sampling," *IEEE Trans. Inf. Theory* **60**(3), 1599–1623 (2014); **S. S. Rao and V. M. Prabhakaran**, "A new upperbound for the oblivious transfer capacity of discrete memoryless channels," *Proc. IEEE ITW* (2014): tension region $\mathcal{T}(P_{XY})$ and sum-tension bound $T_{\mathrm{sum}}$.
- **H. Tyagi and S. Watanabe**, "A bound for multiparty secret key agreement and implications for a problem of secure computing," *EUROCRYPT 2014* / *IEEE Trans. Inf. Theory* **61**(2), 776–791 (2015): connected secret-key upper bounds to secure computation without formulating $\Phi_{\mathrm{SK}}$.
- **L. Yu and V. Y. F. Tan**, *IEEE Trans. Inf. Theory* **66**(5), 2799–2808 (2020); **J. Pauwels, N. Gisin, and R. Renner**, arXiv:2607.25838v2 (2026): strict $G > C_W$ on $\mathrm{DSBS}(p)$ and bipartite bound information $S = 0 < I_\downarrow$.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `8`, falsifiability `8`, tractability `7`, evidence `5`. Proved semi-honest monotonicity and subadditivity of $\Phi_{\mathrm{SK}}$, verified $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$ across six extremal auxiliaries (revealing the need for bidirectional key agreement at $Q = M_B$), noted why replacing $I(X; Y|Q)$ with $I_\downarrow$ collapses back to $T_{\mathrm{sum}}$ while $S(X; Y \| Q)$ strictly escapes it, and specified three concrete kill switches.
- **2026-12-01 (adversarial-review-1):** **ELIMINATED** (`review_rounds: 1`; composite `39.5`: impact `4`, novelty `3`, falsifiability `7`, tractability `5`, evidence `0`, per Automatic Elimination Triggers #1, #3, #4). **Elementary closed-form refutation of BOTH $T_{\mathrm{sum}}(\mathrm{OT}_1) = 1$ and Part 1 ($\Phi_{\mathrm{SK}}(\mathrm{OT}_1) = 1$):** On $\mathrm{OT}_1$ ($U = (M_0, M_1)$, $V = (B, M_B)$), take $Q := (B \oplus E,\; M_{B \oplus E})$ with independent $E \sim \mathrm{Bern}(q)$. Exact closed-form evaluation yields $I(U; Q \mid V) = q$, $I(V; Q \mid U) = 1 - h_2(q)$, and $I(U; V \mid Q) = q$, summing to $1 + 2q - h_2(q)$, which minimizes at $q = \frac{1}{5}$ to $3 - \log_2 5 \approx 0.67807 < 1$! Direct BFGS optimization over $|\mathcal{Q}| = 4$ lowers $T_{\mathrm{sum}}(\mathrm{OT}_1)$ even further to $\le 0.66520$ ($I(U;Q|V) = 0.1640$, $I(V;Q|U) = 0.2557$, $I(U;V|Q) = 0.2455$). Since $S(U; V \| Q) \le I(U; V \mid Q)$, this proves unconditionally that $\Phi_{\mathrm{SK}}(\mathrm{OT}_1) \le T_{\mathrm{sum}}(\mathrm{OT}_1) \le 0.66520 < 1 = C_{\mathrm{OT}}(\mathrm{OT}_1)$, immediately refuting Part 1 AND showing that neither $T_{\mathrm{sum}}$ nor $\Phi_{\mathrm{SK}}$ even upper-bounds $C_{\mathrm{OT}}$ (the proposal misquoted Prabhakaran–Prabhakaran 2014's unnormalized sum-tension as having value $1$ on $\mathrm{OT}_1$, and moreover Intuition item 1 only proved *subadditivity* rather than the required *superadditivity* on $\mathrm{OT}_1^{\otimes k}$). **#1 next test:** None on this dead formulation; if revived as a separate proposal, one would first have to compute the exact normalized constant $\lim_{k\to\infty}\frac{1}{k}\Phi_{\mathrm{SK}}(\mathrm{OT}_1^{\otimes k})$ (and verify whether dividing by $\le 0.665$ leaves any competitive OT bound on $\mathrm{DSBS}(p)$).
