---
problem: more-capable-bc-three-receivers
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We do not settle the general three-receiver more-capable broadcast channel (3-DMBC with $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{mc}} Y_3$), nor do we decide the algorithmic computability of its general weighted sum-capacity. Instead, we establish four sets of exact results and 50-digit interval-arithmetic (`mpmath.iv`) certifications:

1. **Complete 4-of-6 weight-cone collapse and pairwise merge outer bound (all 3-receiver more-capable BCs).** For every 3-receiver more-capable BC $W$, every achievable rate triple satisfies $(R_1 + R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$, $(R_1 + R_3, R_2) \in \mathcal{C}(Y_1, Y_2)$, and $(R_2, R_3) \in \mathcal{C}(Y_2, Y_3)$. Consequently, whenever $\alpha_1 \ge \min(\alpha_2, \alpha_3)$ or any $\alpha_j = 0$ — covering 4 of the 6 strict weight cones in $\mathbb{R}_{>0}^3$ — the weighted sum-capacity $C_\alpha(W)$ reduces exactly to a solved 2-receiver more-capable problem (El Gamal 1979) and is single-letter computable. Thus the entire open problem (including the frozen Lean computability proxy) reduces strictly to the open cone $0 < \alpha_1 < \min(\alpha_2, \alpha_3)$. Unlike the 3-receiver less-noisy case, the sub-cone $0 < \alpha_1 < \alpha_3 \le \alpha_2$ does **not** collapse to $\mathcal{C}(Y_1, Y_2)$.
2. **Exact single-letter capacity region for the virtual-receiver sandwiched subclass (Class A+).** Whenever $Y_1 \succeq_{\mathrm{mc}} Y_2$ and there exists a virtual channel $V$ satisfying $Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} V$, the exact capacity region $\mathcal{C}(W)$ equals the 3-level superposition region $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ with non-unique decoding at $Y_1$ (and bounded cardinalities $|\mathcal{U}_3| \le |\mathcal{X}| + 4$, $|\mathcal{U}_2| \le (|\mathcal{X}|+4)(|\mathcal{X}|+2)$, hence computable). This strictly generalizes Nair–Wang (2011) Theorem 1 ($V = Y_2$), covers every channel with $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{deg}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} Y_3$ ($V = Y_3$), and covers proper intermediate-$V$ channels where neither $Y_1 \succeq_{\mathrm{ln}} Y_2$ nor $Y_2 \succeq_{\mathrm{deg}} Y_3$ holds. We also certify with `mpmath.iv` on an explicit asymmetric channel that this single-shared-$U_3$ converse is strictly tighter than intersecting our general Class-A outer bound $\mathcal{O}_A(W)$ with $(R_1+R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$.
3. **Exact closed-form capacity region for the entire $(\mathrm{BEC}(\varepsilon), \mathrm{BSC}(p_2), \mathrm{BSC}(p_3))$ more-capable family (escaping Class A+).** For all $0 \le \varepsilon \le H_2(p_2)$ and $0 \le p_2 \le p_3 \le \frac12$ — explicitly including the doubly non-less-noisy regime $4p_2(1-p_2) < 4p_3(1-p_3) < \varepsilon \le H_2(p_2)$ where $Y_1$ is less noisy than neither $Y_2$ nor $Y_3$ — we prove that $\mathcal{C}(W) = \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ and obtain an explicit 2-scalar closed-form characterization via our $\mathcal{O}_A(W)$ bound, $(R_1+R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$, two applications of Mrs. Gerber's Lemma, and a $\theta$-cancellation time-sharing lemma.
4. **Shearer–Csiszár–MGL outer bounds, exact hyperplane capacities, and certified mutual suboptimality of both superposition orderings on Class B ($(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$).** Using Han/Shearer monotonicity for degraded erasures together with Csiszár's sum identity and Mrs. Gerber's Lemma, we derive two new outer bounds on $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), Y_3)$, determine the exact weighted sum-capacity of $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ along the entire ray family $\alpha = \bigl(\frac{1-\varepsilon_2}{1-\varepsilon_1}, 1, \alpha_3\bigr)$ ($\alpha_3 \ge 1$, $\varepsilon_1 \le 4p(1-p)$), and certify with 50-digit `mpmath.iv` duals that on $(X, \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$, **neither** chain-ordered superposition $\mathcal{R}_{\mathrm{ord1}}$ ($U_3 \to U_2 \to X$) **nor** reversed superposition $\mathcal{R}_{\mathrm{ord2}}$ ($U_2 \to U_3 \to X$) achieves capacity.

## Approach

1. **Audit `MoreCapableBcThreeReceivers.lean` and `problems/more-capable-bc-three-receivers.md`** to verify exact definitions, edge cases, and the scope of the frozen computability proxy.
2. **Exploit tensorization of the more-capable ordering** (which holds conditionally on arbitrary auxiliary variables) to determine which supporting hyperplanes $\alpha \cdot R$ of $\mathcal{C}(W)$ reduce to El Gamal's (1979) 2-receiver more-capable theorem.
3. **Split the remaining problem by which link fails to be less noisy:**
   - **Class A ($Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{ln}} Y_3$):** combine Nair–Wang's (2011) past-output auxiliary trick for the lower less-noisy link with El Gamal's (1979) Csiszár-sum auxiliary for the upper more-capable link, plus a new $\theta$-cancellation time-sharing lemma to eliminate the $R_1 \le I(X; Y_1 \mid U_2)$ gap; then push past $Y_1 \succeq_{\mathrm{ln}} Y_3$ on $(\mathrm{BEC}, \mathrm{BSC}, \mathrm{BSC})$ via Mrs. Gerber's Lemma.
   - **Class B ($Y_1 \succeq_{\mathrm{ln}} Y_2 \succeq_{\mathrm{mc}} Y_3$):** analyze $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ via Han/Shearer monotonicity for erasures, Csiszár's sum identity, and Mrs. Gerber's Lemma, and certify mutual suboptimality of both superposition orderings with 50-digit interval arithmetic (`mpmath.iv`).

## Audit of the Formalization and Problem File

- **`lean/InfoTheory/Problems/MoreCapableBcThreeReceivers.lean`:** The frozen Lean 4 statement is clean, non-vacuous, and mathematically faithful to the private-message 3-receiver more-capable broadcast channel problem:
  - `IsMoreCapableChain3 W` faithfully formalizes $\forall P \in \Delta(X),\; I(X; Y_3) \le I(X; Y_2) \le I(X; Y_1)$ on the three marginals `bc3Marg1`, `bc3Marg2`, `bc3Marg3`.
  - `IsBC3Achievable` uses deterministic encoders and decoders under average joint decoding error probability $\le \varepsilon$; standard derandomization (selecting a minimum-error realization of encoder randomness) shows deterministic and randomized encoders yield the same capacity region, and by the union bound $\max_j P_e^{(j)} \le P_e^{\mathrm{joint}} \le \sum_j P_e^{(j)}$, vanishing joint error is equivalent to vanishing marginal errors, so `bc3CapacityRegion W` depends only on the three marginals.
  - `Statement` requires `0 < a`, `hv` (which forces `0 < b, c, d`), `0 < α₁, α₂, α₃, q, prec`, prefix-free unary `encNat`, and the standard promise-problem computable-real specification for `bc3WeightedSumCapacity`. No modeling bugs or loopholes were found.
- **Minor catalog clarification in `problems/more-capable-bc-three-receivers.md` (not edited here):**
  - The summary and background emphasize that Nair–Xia (2012) disproved the optimality of three-level superposition coding using Marton binning; it is worth noting explicitly that even **without** binning, the two fixed chain orderings $\mathcal{R}_{\mathrm{ord1}}$ ($U_3 \to U_2 \to X$) and $\mathcal{R}_{\mathrm{ord2}}$ ($U_2 \to U_3 \to X$) are mutually incomparable on $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ (Claim 8 below), and that for the symmetric $(\mathrm{BEC}, \mathrm{BSC}, \mathrm{BSC})$ family three-level superposition coding with non-unique decoding at $Y_1$ *is* optimal even when neither $(Y_1, Y_2)$ nor $(Y_1, Y_3)$ is less noisy (Claim 5).

## Claims

Throughout, $W(y_1, y_2, y_3 \mid x)$ is a finite-alphabet 3-DMBC with marginals $(W_1, W_2, W_3)$ satisfying the more-capable chain $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{mc}} Y_3$ (i.e. $I(X; Y_1) \ge I(X; Y_2) \ge I(X; Y_3)$ for all $p(x)$), $\mathcal{C}(W) \subseteq \mathbb{R}_{\ge 0}^3$ is its operational private-message capacity region, $C_j = \max_{p(x)} I(X; Y_j)$, and $h_{\mathcal{A}}(\alpha) = \sup_{r \in \mathcal{A}} \alpha \cdot r$ is the support function for $\alpha \in \mathbb{R}_{\ge 0}^3$ (writing $C_\alpha(W) := h_{\mathcal{C}(W)}(\alpha)$). All logs and entropies are in bits; $a * b := a(1-b) + (1-a)b$.

1. **[proved]** **(Pairwise merge outer bound and 4-of-6 weight-cone collapse.)** For every 3-receiver more-capable BC $W$, every $(R_1, R_2, R_3) \in \mathcal{C}(W)$ satisfies
   $$(R_1 + R_2, R_3) \in \mathcal{C}(Y_1, Y_3), \qquad (R_1 + R_3, R_2) \in \mathcal{C}(Y_1, Y_2), \qquad (R_2, R_3) \in \mathcal{C}(Y_2, Y_3),$$
   and in particular $R_1 + R_2 + R_3 \le C_1$ and $R_2 + R_3 \le C_2$. Consequently:
   - If $\alpha_1 \ge \max(\alpha_2, \alpha_3)$, then $C_\alpha(W) = \alpha_1 C_1$.
   - If $\alpha_3 \ge \alpha_1 \ge \alpha_2$, then $C_\alpha(W) = h_{\mathcal{C}(Y_1, Y_3)}(\alpha_1, \alpha_3)$.
   - If $\alpha_2 \ge \alpha_1 \ge \alpha_3$, then $C_\alpha(W) = h_{\mathcal{C}(Y_1, Y_2)}(\alpha_1, \alpha_2)$.
   - If $\alpha_1 = 0$, then $C_\alpha(W) = h_{\mathcal{C}(Y_2, Y_3)}(\alpha_2, \alpha_3)$.
   In all four cases (4 of the 6 strict orderings of $(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}_{>0}^3$, plus all boundary faces), $C_\alpha(W)$ is given by El Gamal's (1979) single-letter 2-receiver more-capable formula and is algorithmically computable on rational instances. Thus the general open problem reduces strictly to the open cone
   $$\mathcal{K}_{\mathrm{open}} = \bigl\{ (\alpha_1, \alpha_2, \alpha_3) : 0 < \alpha_1 < \min(\alpha_2, \alpha_3) \bigr\}.$$
   Moreover, unlike 3-receiver less-noisy BCs, the sub-cone $0 < \alpha_1 < \alpha_3 \le \alpha_2$ does **not** collapse to $\mathcal{C}(Y_1, Y_2)$: on $W_{\mathrm{B}} = (X, \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ with $4p(1-p) < \varepsilon_2 \le H_2(p)$, the achievable triple $(R_1, 0, R_3)$ violates $(R_1, R_2 + R_3) \in \mathcal{C}(Y_1, Y_2)$ strictly (at $\varepsilon_2 = 9/20, p = 11/100$, certified gap $\ge 0.0126698$ bits at $\alpha = (11/20, 1, 1)$).

2. **[proved]** **(General Class-A outer bound $\mathcal{O}_A(W)$.)** For every 3-DMBC satisfying $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{ln}} Y_3$ (no degradedness and no $Y_1 \succeq_{\mathrm{ln}} Y_3$ assumed),
   $$\mathcal{C}(W) \subseteq \mathcal{O}_A(W) := \bigcup_{U_3 \to U_2 \to X} \left\{ (R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3 : \begin{array}{l}
   R_3 \le I(U_3; Y_3), \\
   R_2 \le I(U_2; Y_2 \mid U_3), \\
   R_1 + R_2 \le I(U_2; Y_2 \mid U_3) + I(X; Y_1 \mid U_2), \\
   R_1 + R_2 + R_3 \le I(X; Y_1)
   \end{array} \right\},$$
   and moreover $(R_1, R_2 + R_3) \in \mathcal{C}(Y_1, Y_2)$, so $C_\alpha(W)$ also collapses to $h_{\mathcal{C}(Y_1, Y_2)}(\alpha_1, \alpha_2)$ whenever $\alpha_2 \ge \alpha_3$.

3. **[proved]** **($\theta$-cancellation time-sharing lemma.)** Let $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ denote the 3-level superposition region with non-unique decoding at $Y_1$:
   $$\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W) := \bigcup_{U_3 \to U_2 \to X} \left\{ (R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3 : \begin{array}{l}
   R_3 \le I(U_3; Y_3), \\
   R_2 \le I(U_2; Y_2 \mid U_3), \\
   R_1 \le I(X; Y_1 \mid U_2), \\
   R_1 + R_2 \le I(X; Y_1 \mid U_3), \\
   R_1 + R_2 + R_3 \le I(X; Y_1)
   \end{array} \right\}.$$
   Whenever $Y_2 \succeq_{\mathrm{ln}} Y_3$, $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W) \subseteq \mathcal{C}(W)$ is operationally achievable. Furthermore, for **any** channel $W$ and **any** Markov chain $U_3 \to U_2 \to X$, every $(R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3$ satisfying the relaxed system (replacing $R_1 \le I(X; Y_1 \mid U_2)$ by $R_1 + R_2 \le I(U_2; Y_2 \mid U_3) + I(X; Y_1 \mid U_2)$ while keeping $R_1 + R_2 \le I(X; Y_1 \mid U_3)$) belongs to $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$.

4. **[proved]** **(Exact single-letter capacity of the virtual-receiver sandwiched subclass, Class A+.)** Suppose $W = (W_1, W_2, W_3)$ satisfies $Y_1 \succeq_{\mathrm{mc}} Y_2$ and there exists a finite-alphabet virtual channel $V$ (i.e. $p(v \mid x)$) such that
   $$Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3 \qquad \text{and} \qquad Y_1 \succeq_{\mathrm{ln}} V.$$
   Then $\mathcal{C}(W) = \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$, with cardinality bounds $|\mathcal{U}_3| \le |\mathcal{X}| + 4$ and $|\mathcal{U}_2| \le (|\mathcal{X}| + 4)(|\mathcal{X}| + 2)$ (hence $C_\alpha(W)$ is algorithmically computable on rational instances in this subclass). Special cases:
   - $V = Y_2$ recovers Nair–Wang (2011) Theorem 1 ($Y_1 \succeq_{\mathrm{ln}} Y_2 \succeq_{\mathrm{ln}} Y_3$);
   - $V = Y_3$ solves all channels with $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{deg}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} Y_3$ (for arbitrary finite alphabets, symmetric or asymmetric, e.g. $W_{\mathrm{A1}} = (\mathrm{BEC}(49/100), \mathrm{BSC}(11/100), \mathrm{BSC}(3/20))$ and $W_{\mathrm{A,asym}}$);
   - Proper intermediate $V$ solves channels where **neither** $Y_1 \succeq_{\mathrm{ln}} Y_2$ **nor** $Y_2 \succeq_{\mathrm{deg}} Y_3$ holds (exhibited explicitly by a 4-input direct-sum channel $W_{\mathrm{A,int}}$).
   Moreover, on the explicit rational asymmetric channel $W_{\mathrm{A,asym}} \in \text{Class A+}$ at $\alpha = (1, 21/20, 23/20)$, 50-digit `mpmath.iv` interval arithmetic certifies that $\mathcal{O}_A(W_{\mathrm{A,asym}}) \cap \mathcal{C}_{13}(W_{\mathrm{A,asym}})$ strictly exceeds $\mathcal{C}(W_{\mathrm{A,asym}}) = \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W_{\mathrm{A,asym}})$ by at least $+2.24 \times 10^{-4}$ bits, showing that Claim 4's single-shared-$U_3$ converse is strictly tighter than intersecting Claim 1 and Claim 2.

5. **[proved]** **(Exact closed-form capacity of all $(\mathrm{BEC}(\varepsilon), \mathrm{BSC}(p_2), \mathrm{BSC}(p_3))$ more-capable channels — escaping Class A+.)** For every $\varepsilon \in [0, 1]$ and $0 \le p_2 \le p_3 \le \frac12$ satisfying $\varepsilon \le H_2(p_2)$ — explicitly including the doubly non-less-noisy regime $4p_2(1-p_2) < 4p_3(1-p_3) < \varepsilon \le H_2(p_2)$ where $Y_1$ is less noisy than neither $Y_2$ nor $Y_3$ (e.g. $W_{\mathrm{A2}} = (\mathrm{BEC}(57/200), \mathrm{BSC}(1/20), \mathrm{BSC}(3/40))$) — the exact capacity region equals $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ and admits the closed-form 2-scalar characterization
   $$\mathcal{C}(W) = \bigcup_{0 \le q_2 \le q_3 \le 1/2} \left\{ (R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3 : \begin{array}{l}
   R_3 \le 1 - H_2(p_3 * q_3), \\
   R_2 \le H_2(p_2 * q_3) - H_2(p_2 * q_2), \\
   R_1 + R_2 \le \min\!\bigl((1-\varepsilon) H_2(q_3),\; H_2(p_2 * q_3) - H_2(p_2 * q_2) + (1-\varepsilon) H_2(q_2)\bigr), \\
   R_1 + R_2 + R_3 \le 1 - \varepsilon
   \end{array} \right\}.$$
   On $W_{\mathrm{A2}}$ at $\alpha = (1, 51/50, 28/25)$, 50-digit `mpmath.iv` certifies $h_{\mathcal{O}_A}(\alpha) \ge 0.7530896$ while $C_\alpha(W_{\mathrm{A2}}) \le 0.7487202$ (a strict gap $\ge 4.369 \times 10^{-3}$ bits closed completely by intersecting $\mathcal{O}_A$ with $(R_1+R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$).

6. **[proved]** **(Shearer–Csiszár outer bound and MGL residual bound on degraded-erasure Class B.)** Let $W = (\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), Y_3)$ with $0 \le \varepsilon_1 \le \varepsilon_2 < 1$ and arbitrary binary-input $Y_3$. Then:
   - *(Shearer–Csiszár bound)* For every $(R_1, R_2, R_3) \in \mathcal{C}(W)$, there exists $U \to X \to (Y_2, Y_3)$ such that
     $$R_3 \le I(U; Y_3), \qquad \frac{1-\varepsilon_2}{1-\varepsilon_1} R_1 + R_2 + R_3 \le I(U; Y_3) + I(X; Y_2 \mid U).$$
   - *(Residual MGL bound)* If in addition $Y_2 \succeq_{\mathrm{mc}} Y_3 = \mathrm{BSC}(p)$, then every $(R_1, R_2, R_3) \in \mathcal{C}(W)$ satisfies
     $$R_2 + R_3 + H_2\!\bigl(p * H_2^{-1}(R_1)\bigr) - H_2(p) \le 1 - \varepsilon_2.$$

7. **[proved]** **(Exact weighted sum-capacity of $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ along an explicit hyperplane family.)** Let $W = (\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ with $0 \le \varepsilon_1 \le 4p(1-p) < \varepsilon_2 \le H_2(p)$ (so $Y_1 \succeq_{\mathrm{deg}} Y_2 \succeq_{\mathrm{mc}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} Y_3$, while $Y_2 \not\succeq_{\mathrm{ln}} Y_3$). Then for every $\alpha_3 \ge 1$, the exact weighted sum-capacity at $\alpha = \bigl(\frac{1-\varepsilon_2}{1-\varepsilon_1}, 1, \alpha_3\bigr)$ is
   $$C_{\left(\frac{1-\varepsilon_2}{1-\varepsilon_1},\, 1,\, \alpha_3\right)}(W) = \max_{q \in [0, 1/2]} \Bigl[ (1 - \varepsilon_2) H_2(q) + \alpha_3 \bigl(1 - H_2(p * q)\bigr) \Bigr],$$
   achieved at $R_2 = 0$ by 2-level superposition on $(Y_1, Y_3)$. In particular, for $W_{\mathrm{B}} = (X, \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$ at $\alpha = (11/20, 1, 1)$, 50-digit `mpmath.iv` certifies $C_\alpha(W_{\mathrm{B}}) \in [0.5626698167, 0.5626751294]$.

8. **[proved]** **(Certified mutual suboptimality of both chain-ordered superposition regions on $W_{\mathrm{B}}$.)** On the rational 3-receiver more-capable BC $W_{\mathrm{B}} = (X, \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$:
   - Every triple in chain-ordered superposition $\mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}})$ ($U_3 \to U_2 \to X$, even with non-unique decoding of $U_3$ at $Y_2$ and $(U_3, U_2)$ at $Y_1$) satisfies $\frac{11}{20} R_1 + R_2 + R_3 \le \frac{11}{20} = 0.55$, whereas $C_{(11/20, 1, 1)}(W_{\mathrm{B}}) \ge 0.5626698167$ (certified gap $\ge 0.0126698$ bits; the same holds for $\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p)$ whenever $4p(1-p) < \varepsilon_2 \le H_2(p)$).
   - Symmetrically, at $\alpha = (1/2, 1, 51/50)$, $\mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}})$ achieves $\alpha \cdot R \ge 0.5578533573$ (at $U_2 = X$, symmetric binary $U_3$ with $q = 1/20$), whereas reversed superposition $\mathcal{R}_{\mathrm{ord2}}(W_{\mathrm{B}})$ ($U_2 \to U_3 \to X$, with non-unique decoding) is certified by the explicit rational dual $y = (0, 1/50, 1, 1/2, 0, 0)$ in 50-digit `mpmath.iv` to satisfy $h_{\mathcal{R}_{\mathrm{ord2}}}(1/2, 1, 51/50) \le 0.5448589554$ (certified gap $\ge 0.0129944$ bits).

## Details

### Preliminaries: Tensorization of More-Capable and Nair–Wang Lemma 1

We record two standard $n$-letter tools used throughout:

- **Conditional tensorization of more-capable (El Gamal 1979 / Csiszár–Körner).** If $Y_a \succeq_{\mathrm{mc}} Y_b$ on a memoryless channel and $A \to X^n \to (Y_a^n, Y_b^n)$ is a Markov chain, then $I(X^n; Y_a^n \mid A) \ge I(X^n; Y_b^n \mid A)$. *Proof:* Conditioning on $A = a$, write $B_i = (A, Y_a^{i-1}, Y_{b,i+1}^n)$. By Csiszár's telescoping identity,
  $$I(X^n; Y_a^n \mid A) - I(X^n; Y_b^n \mid A) = \sum_{i=1}^n \bigl[ I(X^n; Y_{a,i} \mid B_i) - I(X^n; Y_{b,i} \mid B_i) \bigr].$$
  By memorylessness, $H(Y_{a,i} \mid X^n, B_i) = H(Y_{a,i} \mid X_i) = H(Y_{a,i} \mid X_i, B_i)$, so $I(X^n; Y_{a,i} \mid B_i) = I(X_i; Y_{a,i} \mid B_i)$, and similarly for $Y_{b,i}$. For each realization $B_i = b$, $I(X_i; Y_{a,i} \mid B_i = b) \ge I(X_i; Y_{b,i} \mid B_i = b)$ by the single-letter more-capable condition. Summing over $i$ gives the claim.
- **Nair–Wang Lemma 1 (2011).** If $Y_a \succeq_{\mathrm{ln}} Y_b$ on a memoryless channel and $M \to X^n \to (Y_a^n, Y_b^n)$, then for every $i \in \{1, \dots, n\}$:
  - *(Part 1)* $I(Y_b^{i-1}; Y_{b,i} \mid M) \le I(Y_a^{i-1}; Y_{b,i} \mid M)$;
  - *(Part 2)* $I(Y_b^{i-1}; Y_{a,i} \mid M) \le I(Y_a^{i-1}; Y_{a,i} \mid M)$.
  *Proof:* Telescope $Y_b^{i-1} \to Y_a^{i-1}$ one coordinate $r \in \{1, \dots, i-1\}$ at a time with $A_r = (M, Y_a^{r-1}, Y_{b,r+1}^{i-1})$. For each $r < i$, memorylessness implies $Y_{c,i} \to X_r \to (Y_{a,r}, Y_{b,r})$ given $A_r$ (for $c \in \{a, b\}$), so $I(Y_{c,i}; Y_{b,r} \mid A_r) \le I(Y_{c,i}; Y_{a,r} \mid A_r)$ by single-letter less-noisiness.

---

### Proof of Claim 1

Take any $(n, M_1, M_2, M_3)$ code achieving $(R_1, R_2, R_3)$ with average joint error probability $\to 0$. By Fano's inequality, there exists $\varepsilon_n \to 0$ with $n(R_j - \varepsilon_n) \le I(M_j; Y_j^n)$ for $j = 1, 2, 3$.

1. **Proof of $(R_1 + R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$:**
   By mutual independence of $(M_1, M_2, M_3)$, data processing, and conditional tensorization of $Y_1 \succeq_{\mathrm{mc}} Y_2$:
   $$\begin{aligned}
   n(R_1 + R_2 - 2\varepsilon_n) &\le I(M_1; Y_1^n \mid M_3) + I(M_2; Y_2^n \mid M_1, M_3) \\
   &\le I(M_1; Y_1^n \mid M_3) + I(X^n; Y_2^n \mid M_1, M_3) \\
   &\le I(M_1; Y_1^n \mid M_3) + I(X^n; Y_1^n \mid M_1, M_3) = I(X^n; Y_1^n \mid M_3).
   \end{aligned}$$
   Similarly, using $Y_2 \succeq_{\mathrm{mc}} Y_3$ and $Y_1 \succeq_{\mathrm{mc}} Y_2$,
   $$\begin{aligned}
   n(R_1 + R_2 + R_3 - 3\varepsilon_n) &\le I(M_1; Y_1^n) + I(M_2; Y_2^n \mid M_1) + I(X^n; Y_3^n \mid M_1, M_2) \\
   &\le I(M_1; Y_1^n) + I(M_2; Y_2^n \mid M_1) + I(X^n; Y_2^n \mid M_1, M_2) \\
   &= I(M_1; Y_1^n) + I(X^n; Y_2^n \mid M_1) \le I(X^n; Y_1^n).
   \end{aligned}$$
   Now apply El Gamal's (1979) Csiszár-sum single-letterization to $n(R_3 - \varepsilon_n) \le I(M_3; Y_3^n)$, $n(R_1 + R_2 - 2\varepsilon_n) \le I(X^n; Y_1^n \mid M_3)$, and $n(R_1 + R_2 + R_3 - 3\varepsilon_n) \le I(X^n; Y_1^n)$: define $U_i := (M_3, Y_3^{i-1}, Y_{1,i+1}^n)$. Then
   $$\begin{aligned}
   I(M_3; Y_3^n) &= \sum_{i=1}^n I(M_3; Y_{3,i} \mid Y_3^{i-1}) \\
   &= \sum_{i=1}^n \bigl[ I(M_3, Y_{1,i+1}^n; Y_{3,i} \mid Y_3^{i-1}) - I(Y_{1,i+1}^n; Y_{3,i} \mid M_3, Y_3^{i-1}) \bigr] \\
   &\le \sum_{i=1}^n \bigl[ I(U_i; Y_{3,i}) - I(Y_{1,i+1}^n; Y_{3,i} \mid M_3, Y_3^{i-1}) \bigr],
   \end{aligned}$$
   and
   $$\begin{aligned}
   I(X^n; Y_1^n \mid M_3) &= \sum_{i=1}^n I(X^n; Y_{1,i} \mid M_3, Y_{1,i+1}^n) \\
   &= \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid U_i) + I(Y_3^{i-1}; Y_{1,i} \mid M_3, Y_{1,i+1}^n) \bigr].
   \end{aligned}$$
   By Csiszár's sum identity conditioned on $M_3$, $\sum_i I(Y_{1,i+1}^n; Y_{3,i} \mid M_3, Y_3^{i-1}) = \sum_i I(Y_3^{i-1}; Y_{1,i} \mid M_3, Y_{1,i+1}^n)$. Dropping the non-positive term in the first inequality, adding the two inequalities, and introducing $Q \sim \mathrm{Unif}\{1, \dots, n\}$, $U = (U_Q, Q)$, $X = X_Q$ yields (as $n \to \infty$, by compactness via Carathéodory's theorem $|\mathcal{U}| \le |\mathcal{X}|+2$):
   $$R_3 \le I(U; Y_3), \qquad (R_1 + R_2) + R_3 \le \min\bigl(I(U; Y_3) + I(X; Y_1 \mid U),\; I(X; Y_1)\bigr).$$
   Every pair $(r_1, r_3) \ge 0$ in this pentagon lies in El Gamal's 2-receiver more-capable capacity region $\mathcal{C}(Y_1, Y_3) = \bigcup_{V \to X} \{r_3 \le I(V; Y_3),\; r_1 \le I(X; Y_1 \mid V),\; r_1 + r_3 \le I(X; Y_1)\}$: its non-zero extreme points are $(0, I(U; Y_3))$, $(\min(I(X; Y_1 \mid U), I(X; Y_1) - I(U; Y_3)), I(U; Y_3))$ (both achieved by $V = U$), and $(\min(I(X; Y_1), I(U; Y_3) + I(X; Y_1 \mid U)), 0)$ (achieved by $V = \emptyset$). Since $\mathcal{C}(Y_1, Y_3)$ is convex and downward closed, $(R_1 + R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$.

2. **Proof of $(R_1 + R_3, R_2) \in \mathcal{C}(Y_1, Y_2)$:**
   Swap the roles of $M_2$ and $M_3$ using transitivity $Y_1 \succeq_{\mathrm{mc}} Y_3$:
   $$\begin{aligned}
   n(R_1 + R_3 - 2\varepsilon_n) &\le I(M_1; Y_1^n \mid M_2) + I(M_3; Y_3^n \mid M_1, M_2) \\
   &\le I(M_1; Y_1^n \mid M_2) + I(X^n; Y_3^n \mid M_1, M_2) \\
   &\le I(M_1; Y_1^n \mid M_2) + I(X^n; Y_1^n \mid M_1, M_2) = I(X^n; Y_1^n \mid M_2).
   \end{aligned}$$
   Together with $n(R_2 - \varepsilon_n) \le I(M_2; Y_2^n)$ and $n(R_1 + R_2 + R_3 - 3\varepsilon_n) \le I(X^n; Y_1^n)$, the exact same Csiszár-sum single-letterization with $U_i := (M_2, Y_2^{i-1}, Y_{1,i+1}^n)$ yields $(R_1 + R_3, R_2) \in \mathcal{C}(Y_1, Y_2)$.

3. **Proof of $(R_2, R_3) \in \mathcal{C}(Y_2, Y_3)$ and $R_2 + R_3 \le C_2$:**
   Ignoring $M_1$ (fixing a best realization $m_1^*$ minimizing the joint error of $(M_2, M_3)$) turns any $(n, M_1, M_2, M_3)$ code into an $(n, M_2, M_3)$ code for $(Y_2, Y_3)$, so $(R_2, R_3) \in \mathcal{C}(Y_2, Y_3)$; since $Y_2 \succeq_{\mathrm{mc}} Y_3$, its sum-rate satisfies $R_2 + R_3 \le C_2$.

4. **Weight-cone collapse and algorithmic computability:**
   - If $\alpha_1 \ge \alpha_2$, then $\alpha_1 R_1 + \alpha_2 R_2 + \alpha_3 R_3 \le \alpha_1(R_1 + R_2) + \alpha_3 R_3 \le h_{\mathcal{C}(Y_1, Y_3)}(\alpha_1, \alpha_3)$, with equality achieved by setting $R_2 = 0$ (as $\mathcal{C}(Y_1, Y_3) \times \{0\} \subseteq \mathcal{C}(W)$). If also $\alpha_1 \ge \alpha_3$, then $\alpha_1(R_1 + R_2) + \alpha_3 R_3 \le \alpha_1(R_1 + R_2 + R_3) \le \alpha_1 C_1$, achieved at $(C_1, 0, 0)$.
   - If $\alpha_1 \ge \alpha_3$, then $\alpha_1 R_1 + \alpha_2 R_2 + \alpha_3 R_3 \le \alpha_1(R_1 + R_3) + \alpha_2 R_2 \le h_{\mathcal{C}(Y_1, Y_2)}(\alpha_1, \alpha_2)$, achieved by setting $R_3 = 0$.
   - If $\alpha_1 = 0$, then $\alpha_2 R_2 + \alpha_3 R_3 \le h_{\mathcal{C}(Y_2, Y_3)}(\alpha_2, \alpha_3)$, achieved by setting $R_1 = 0$.
   - For computability: each 2-receiver more-capable support function $h_{\mathcal{C}(Y_a, Y_b)}(\beta_a, \beta_b)$ is the maximum of a continuous, explicitly modulus-of-continuity-bounded function over the compact simplex of joint distributions $p(u, x)$ with $|\mathcal{U}| \le |\mathcal{X}| + 2$, hence computable to any rational accuracy $1/\mathrm{prec}$ by finite grid evaluation with explicit Lipschitz/entropy modulus bounds.

5. **Sharpness of $\mathcal{K}_{\mathrm{open}}$:**
   On $W_{\mathrm{B}} = (X, \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ with $4p(1-p) < \varepsilon_2 \le H_2(p)$, every $(r_1, r_2) \in \mathcal{C}(Y_1, Y_2)$ satisfies $(1 - \varepsilon_2) r_1 + r_2 \le (1-\varepsilon_2) H(X \mid U) + (1-\varepsilon_2) I(U; X) = (1-\varepsilon_2) H(X) \le 1 - \varepsilon_2$, so $h_{\mathcal{C}(Y_1, Y_2)}(1 - \varepsilon_2, 1) = 1 - \varepsilon_2$. Yet setting $R_2 = 0$ and taking $U \sim \mathrm{Bern}(1/2)$, $X = U \oplus E$ ($E \sim \mathrm{Bern}(q)$) achieves $R_1 = H_2(q)$, $R_3 = 1 - H_2(p * q)$ (with $R_1 + R_3 = 1 + H_2(q) - H_2(p * q) \le 1$). Near $q = \frac12 - \delta$, $H_2(q) = 1 - \frac{2}{\ln 2}\delta^2 + O(\delta^4)$ and $1 - H_2(p * q) = \frac{2}{\ln 2}(1 - 2p)^2 \delta^2 + O(\delta^4)$, so
   $$(1 - \varepsilon_2) R_1 + R_3 = (1 - \varepsilon_2) + \frac{2}{\ln 2}\bigl[(1 - 2p)^2 - (1 - \varepsilon_2)\bigr]\delta^2 + O(\delta^4) = (1 - \varepsilon_2) + \frac{2}{\ln 2}\bigl[\varepsilon_2 - 4p(1-p)\bigr]\delta^2 + O(\delta^4) > 1 - \varepsilon_2.$$
   By continuity, the strict violation persists on an open neighborhood inside $0 < \alpha_1 < \alpha_3 < \alpha_2$. At $\varepsilon_2 = 9/20, p = 11/100, q = 37/250$, `verify_all.py` certifies $(1-\varepsilon_2)R_1 + R_3 \ge 0.5626698167 > 0.55 = 1 - \varepsilon_2$. $\square$

---

### Proof of Claim 2

Assume $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{ln}} Y_3$. Take any $(n, M_1, M_2, M_3)$ code with error $\varepsilon_n \to 0$.

1. **Collapse when $\alpha_2 \ge \alpha_3$:** Since $Y_2 \succeq_{\mathrm{ln}} Y_3$ tensorizes, $I(M_3; Y_3^n \mid M_2) \le I(M_3; Y_2^n \mid M_2)$, hence $n(R_2 + R_3 - 2\varepsilon_n) \le I(M_2; Y_2^n) + I(M_3; Y_2^n \mid M_2) = I(M_2, M_3; Y_2^n)$. Combined with $n(R_1 - \varepsilon_n) \le I(X^n; Y_1^n \mid M_2, M_3)$ and $n(R_1 + R_2 + R_3 - 3\varepsilon_n) \le I(X^n; Y_1^n)$, El Gamal's 2-receiver converse with $\tilde{M}_2 = (M_2, M_3)$ gives $(R_1, R_2 + R_3) \in \mathcal{C}(Y_1, Y_2)$.

2. **Proof of $\mathcal{C}(W) \subseteq \mathcal{O}_A(W)$:** Define
   $$U_{3,i} := (M_3, Y_2^{i-1}), \qquad U_{2,i} := (M_2, M_3, Y_2^{i-1}, Y_{1,i+1}^n).$$
   Clearly $U_{3,i} \to U_{2,i} \to X_i \to (Y_{1,i}, Y_{2,i}, Y_{3,i})$ is a Markov chain.
   - For $R_3$: by Nair–Wang Lemma 1 Part 1 (using $Y_2 \succeq_{\mathrm{ln}} Y_3$),
     $$n(R_3 - \varepsilon_n) \le \sum_{i=1}^n I(M_3; Y_{3,i} \mid Y_3^{i-1}) \le \sum_{i=1}^n \bigl[ I(M_3; Y_{3,i}) + I(Y_3^{i-1}; Y_{3,i} \mid M_3) \bigr] \le \sum_{i=1}^n \bigl[ I(M_3; Y_{3,i}) + I(Y_2^{i-1}; Y_{3,i} \mid M_3) \bigr] = \sum_{i=1}^n I(U_{3,i}; Y_{3,i}).$$
   - For $R_2$:
     $$\begin{aligned}
     n(R_2 - \varepsilon_n) \le I(M_2; Y_2^n \mid M_3) &= \sum_{i=1}^n I(M_2; Y_{2,i} \mid M_3, Y_2^{i-1}) \\
     &= \sum_{i=1}^n \bigl[ I(U_{2,i}; Y_{2,i} \mid U_{3,i}) - I(Y_{1,i+1}^n; Y_{2,i} \mid M_2, M_3, Y_2^{i-1}) \bigr],
     \end{aligned}$$
     which in particular yields $n(R_2 - \varepsilon_n) \le \sum_{i=1}^n I(U_{2,i}; Y_{2,i} \mid U_{3,i})$.
   - For $R_1 + R_2$:
     $$n(R_1 - \varepsilon_n) \le I(X^n; Y_1^n \mid M_2, M_3) = \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid U_{2,i}) + I(Y_2^{i-1}; Y_{1,i} \mid M_2, M_3, Y_{1,i+1}^n) \bigr].$$
     Adding the $R_2$ and $R_1$ bounds cancels the two sums by Csiszár's sum identity conditioned on $(M_2, M_3)$, giving $n(R_1 + R_2 - 2\varepsilon_n) \le \sum_{i=1}^n [I(U_{2,i}; Y_{2,i} \mid U_{3,i}) + I(X_i; Y_{1,i} \mid U_{2,i})]$.
   - For $R_1 + R_2 + R_3$: as in Claim 1, $n(R_1 + R_2 + R_3 - 3\varepsilon_n) \le I(X^n; Y_1^n) \le \sum_{i=1}^n I(X_i; Y_{1,i})$.

   Introducing $Q \sim \mathrm{Unif}\{1, \dots, n\}$, $U_3 = (U_{3,Q}, Q)$, $U_2 = (U_{2,Q}, Q)$, $X = X_Q$, noting $I(U_{3,Q}; Y_{3,Q} \mid Q) \le I(U_3; Y_3)$ and $I(X_Q; Y_{1,Q} \mid Q) \le I(X; Y_1)$, and letting $n \to \infty$ (via Carathéodory compactness) yields $(R_1, R_2, R_3) \in \mathcal{O}_A(W)$. $\square$

---

### Proof of Claim 3

1. **Achievability of $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ when $Y_2 \succeq_{\mathrm{ln}} Y_3$:**
   Fix $U_3 \to U_2 \to X$ and rates $(R_1, R_2, R_3) \ge 0$ strictly satisfying the five inequalities. Generate a 3-level superposition codebook: $2^{n R_3}$ sequences $u_3^n(m_3)$ i.i.d. $\sim p(u_3)$; for each $m_3$, $2^{n R_2}$ sequences $u_2^n(m_3, m_2)$ conditionally i.i.d. $\sim p(u_2 \mid u_3)$; for each $(m_3, m_2)$, $2^{n R_1}$ sequences $x^n(m_3, m_2, m_1)$ conditionally i.i.d. $\sim p(x \mid u_2)$.
   - Receiver 3 decodes $m_3$ via joint typicality $(u_3^n(\hat{m}_3), y_3^n) \in \mathcal{T}_\varepsilon^{(n)}$; error vanishes since $R_3 < I(U_3; Y_3)$.
   - Receiver 2 decodes $m_3$ first (succeeding since $R_3 < I(U_3; Y_3) \le I(U_3; Y_2)$ by $Y_2 \succeq_{\mathrm{ln}} Y_3$), and then decodes $m_2$ conditioned on $u_3^n(\hat{m}_3)$ (succeeding since $R_2 < I(U_2; Y_2 \mid U_3)$).
   - Receiver 1 performs non-unique joint typicality decoding for $m_1$: find unique $\hat{m}_1$ for which there exist $(\tilde{m}_3, \tilde{m}_2)$ with $(u_3^n(\tilde{m}_3), u_2^n(\tilde{m}_3, \tilde{m}_2), x^n(\tilde{m}_3, \tilde{m}_2, \hat{m}_1), y_1^n) \in \mathcal{T}_\varepsilon^{(n)}$. Partitioning the error event $\{\hat{m}_1 \ne m_1\}$ into three cases — $(\tilde{m}_3 = m_3, \tilde{m}_2 = m_2)$, $(\tilde{m}_3 = m_3, \tilde{m}_2 \ne m_2)$, and $(\tilde{m}_3 \ne m_3)$ — the packing lemma gives vanishing error probability precisely when $R_1 < I(X; Y_1 \mid U_2)$, $R_1 + R_2 < I(U_2, X; Y_1 \mid U_3) = I(X; Y_1 \mid U_3)$, and $R_1 + R_2 + R_3 < I(U_3, U_2, X; Y_1) = I(X; Y_1)$. Closure yields $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W) \subseteq \mathcal{C}(W)$.

2. **$\theta$-cancellation time-sharing lemma:**
   Let $(R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3$ satisfy for some $U_3 \to U_2 \to X$:
   $$\begin{aligned}
   R_3 &\le I(U_3; Y_3), \qquad R_2 \le I(U_2; Y_2 \mid U_3), \\
   R_1 + R_2 &\le I(U_2; Y_2 \mid U_3) + I(X; Y_1 \mid U_2), \\
   R_1 + R_2 &\le I(X; Y_1 \mid U_3), \qquad R_1 + R_2 + R_3 \le I(X; Y_1).
   \end{aligned}$$
   - If $R_1 \le I(X; Y_1 \mid U_2)$, then $(R_1, R_2, R_3)$ already satisfies all five inequalities of $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ for $(U_3, U_2, X)$.
   - Suppose instead $R_1 > I(X; Y_1 \mid U_2)$. Then $R_1 + R_2 \le I(U_2; Y_2 \mid U_3) + I(X; Y_1 \mid U_2)$ forces $R_2 < I(U_2; Y_2 \mid U_3)$, so in particular $I(U_2; Y_2 \mid U_3) > 0$. Set
     $$\theta := \frac{R_2}{I(U_2; Y_2 \mid U_3)} \in [0, 1).$$
     Let $B \sim \mathrm{Bern}(\theta)$ be independent of $(U_3, U_2, X, Y_1, Y_2, Y_3)$, and define
     $$\tilde{U}_3 := (U_3, B), \qquad \tilde{U}_2 := \begin{cases} (U_2, 1) & \text{if } B = 1, \\ (U_3, 0) & \text{if } B = 0. \end{cases}$$
     Then $\tilde{U}_3 \to \tilde{U}_2 \to X \to (Y_1, Y_2, Y_3)$ is a valid Markov chain with:
     - $I(\tilde{U}_3; Y_3) = I(U_3; Y_3) \ge R_3$,
     - $I(\tilde{U}_2; Y_2 \mid \tilde{U}_3) = \theta I(U_2; Y_2 \mid U_3) + (1-\theta)\cdot 0 = R_2$,
     - $I(X; Y_1 \mid \tilde{U}_3) = I(X; Y_1 \mid U_3) \ge R_1 + R_2$,
     - $I(X; Y_1) \ge R_1 + R_2 + R_3$,
     - $I(X; Y_1 \mid \tilde{U}_2) = \theta I(X; Y_1 \mid U_2) + (1 - \theta) I(X; Y_1 \mid U_3)$.
     To verify $R_1 \le I(X; Y_1 \mid \tilde{U}_2)$, observe that we have both
     $$R_1 \le I(X; Y_1 \mid U_2) + (1 - \theta) I(U_2; Y_2 \mid U_3) \qquad \text{and} \qquad R_1 \le I(X; Y_1 \mid U_3) - \theta I(U_2; Y_2 \mid U_3).$$
     Taking the convex combination $\theta \times (\text{first}) + (1-\theta) \times (\text{second})$, the $\theta(1-\theta) I(U_2; Y_2 \mid U_3)$ terms cancel identically:
     $$R_1 \le \theta I(X; Y_1 \mid U_2) + (1 - \theta) I(X; Y_1 \mid U_3) = I(X; Y_1 \mid \tilde{U}_2).$$
     Hence $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$. $\square$

---

### Proof of Claim 4

Assume $Y_1 \succeq_{\mathrm{mc}} Y_2$ and there exists a finite-alphabet channel $V$ with $Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} V$. Since $\succeq_{\mathrm{deg}} \implies \succeq_{\mathrm{ln}} \implies \succeq_{\mathrm{mc}}$ and $\succeq_{\mathrm{ln}}$ is transitive, we have $Y_2 \succeq_{\mathrm{ln}} Y_3$ and $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{mc}} Y_3$.

1. **Achievability:** Immediate from Claim 3 since $Y_2 \succeq_{\mathrm{ln}} Y_3$.

2. **Converse:** Since $\mathcal{C}(W)$ depends only on the marginals $(W_1, W_2, W_3)$, couple $(Y_1, Y_2, Y_3, V)$ given $X$ on a common probability space so that $X \to Y_2 \to V$ is a physical Markov chain (using $Y_2 \succeq_{\mathrm{deg}} V$, i.e. $V$ is generated from $Y_2$ through a memoryless degrading kernel $Q(v \mid y_2)$ with fresh independent noise at each channel use). Then for every $i \in \{1, \dots, n\}$,
   $$V^{i-1} \to Y_2^{i-1} \to (M_1, M_2, M_3, X^n, Y_1^n, Y_{2,i}^n, Y_3^n)$$
   is a Markov chain. Define
   $$U_{3,i} := (M_3, V^{i-1}), \qquad U_{2,i} := (M_2, M_3, Y_2^{i-1}, V^{i-1}, Y_{1,i+1}^n).$$
   Then $U_{3,i}$ is a coordinate projection of $U_{2,i}$, and by memorylessness $U_{3,i} \to U_{2,i} \to X_i \to (Y_{1,i}, Y_{2,i}, Y_{3,i})$ is a Markov chain.

   - **Bound on $R_3$:** By Nair–Wang Lemma 1 Part 1 (using $V \succeq_{\mathrm{ln}} Y_3$),
     $$n(R_3 - \varepsilon_n) \le \sum_{i=1}^n \bigl[ I(M_3; Y_{3,i}) + I(Y_3^{i-1}; Y_{3,i} \mid M_3) \bigr] \le \sum_{i=1}^n \bigl[ I(M_3; Y_{3,i}) + I(V^{i-1}; Y_{3,i} \mid M_3) \bigr] = \sum_{i=1}^n I(U_{3,i}; Y_{3,i}).$$
   - **Bound on $R_2$:** By the physical degradation Markov chain $V^{i-1} \to Y_2^{i-1} \to (M_2, M_3, Y_{2,i}, Y_{1,i+1}^n)$, we have $H(Y_{2,i} \mid M_3, Y_2^{i-1}) = H(Y_{2,i} \mid M_3, Y_2^{i-1}, V^{i-1}) \le H(Y_{2,i} \mid M_3, V^{i-1})$, $H(Y_{2,i} \mid M_2, M_3, Y_2^{i-1}) = H(Y_{2,i} \mid M_2, M_3, Y_2^{i-1}, V^{i-1})$, and $I(Y_{1,i+1}^n; Y_{2,i} \mid M_2, M_3, Y_2^{i-1}, V^{i-1}) = I(Y_{1,i+1}^n; Y_{2,i} \mid M_2, M_3, Y_2^{i-1})$. Therefore
     $$\begin{aligned}
     n(R_2 - \varepsilon_n) \le \sum_{i=1}^n I(M_2; Y_{2,i} \mid M_3, Y_2^{i-1}) &\le \sum_{i=1}^n \bigl[ H(Y_{2,i} \mid M_3, V^{i-1}) - H(Y_{2,i} \mid M_2, M_3, Y_2^{i-1}, V^{i-1}) \bigr] \\
     &= \sum_{i=1}^n I(M_2, Y_2^{i-1}; Y_{2,i} \mid M_3, V^{i-1}) \\
     &= \sum_{i=1}^n \bigl[ I(U_{2,i}; Y_{2,i} \mid U_{3,i}) - I(Y_{1,i+1}^n; Y_{2,i} \mid M_2, M_3, Y_2^{i-1}) \bigr],
     \end{aligned}$$
     which in particular gives $n(R_2 - \varepsilon_n) \le \sum_{i=1}^n I(U_{2,i}; Y_{2,i} \mid U_{3,i})$.
   - **First bound on $R_1 + R_2$:** By memorylessness and $V^{i-1} \to Y_2^{i-1} \to (M_2, M_3, X_i, Y_{1,i}, Y_{1,i+1}^n)$,
     $$\begin{aligned}
     n(R_1 - \varepsilon_n) \le I(X^n; Y_1^n \mid M_2, M_3) &= \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid M_2, M_3, Y_2^{i-1}, Y_{1,i+1}^n) + I(Y_2^{i-1}; Y_{1,i} \mid M_2, M_3, Y_{1,i+1}^n) \bigr] \\
     &= \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid U_{2,i}) + I(Y_2^{i-1}; Y_{1,i} \mid M_2, M_3, Y_{1,i+1}^n) \bigr].
     \end{aligned}$$
     Adding the $R_2$ and $R_1$ bounds cancels the two sums by Csiszár's sum identity conditioned on $(M_2, M_3)$, yielding $n(R_1 + R_2 - 2\varepsilon_n) \le \sum_{i=1}^n [I(U_{2,i}; Y_{2,i} \mid U_{3,i}) + I(X_i; Y_{1,i} \mid U_{2,i})]$.
   - **Second bound on $R_1 + R_2$:** As in Claim 1 (using $Y_1 \succeq_{\mathrm{mc}} Y_2$), $n(R_1 + R_2 - 2\varepsilon_n) \le I(X^n; Y_1^n \mid M_3)$. Expanding forward in time and applying Nair–Wang Lemma 1 Part 2 (using $Y_1 \succeq_{\mathrm{ln}} V$):
     $$\begin{aligned}
     I(X^n; Y_1^n \mid M_3) &= \sum_{i=1}^n \bigl[ H(Y_{1,i} \mid M_3, Y_1^{i-1}) - H(Y_{1,i} \mid X_i) \bigr] \\
     &= \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid M_3) - I(Y_1^{i-1}; Y_{1,i} \mid M_3) \bigr] \\
     &\le \sum_{i=1}^n \bigl[ I(X_i; Y_{1,i} \mid M_3) - I(V^{i-1}; Y_{1,i} \mid M_3) \bigr] \\
     &= \sum_{i=1}^n I(X_i; Y_{1,i} \mid M_3, V^{i-1}) = \sum_{i=1}^n I(X_i; Y_{1,i} \mid U_{3,i}).
     \end{aligned}$$
   - **Bound on $R_1 + R_2 + R_3$:** As in Claim 1, $n(R_1 + R_2 + R_3 - 3\varepsilon_n) \le \sum_{i=1}^n I(X_i; Y_{1,i})$.

   Introducing $Q \sim \mathrm{Unif}\{1, \dots, n\}$, $U_3 = (U_{3,Q}, Q)$, $U_2 = (U_{2,Q}, Q)$, $X = X_Q$, letting $n \to \infty$, and invoking the cardinality bounds below yields a single-letter Markov chain $U_3 \to U_2 \to X$ satisfying all five hypotheses of Claim 3's $\theta$-cancellation lemma. Hence $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$.

3. **Cardinality bounds and computability:**
   For any fixed $u_3$, preserving $p(x \mid u_3)$ ($|\mathcal{X}| - 1$ constraints) together with $H(Y_2 \mid U_2, U_3 = u_3)$ and $H(Y_1 \mid U_2, U_3 = u_3)$ ($2$ constraints) requires at most $|\mathcal{X}| + 2$ support points for $U_2 \mid (U_3 = u_3)$ by Carathéodory's theorem (in $\mathbb{R}^{|\mathcal{X}|+1}$). Next, preserving $p(x)$ ($|\mathcal{X}| - 1$ constraints) together with the four linear functionals of $p(u_3)$ — namely $H(Y_3 \mid U_3)$, $H(Y_1 \mid U_3)$, $I(U_2; Y_2 \mid U_3) = \sum_{u_3} p(u_3) I(U_2; Y_2 \mid U_3 = u_3)$, and $I(X; Y_1 \mid U_2) = \sum_{u_3} p(u_3) I(X; Y_1 \mid U_2, U_3 = u_3)$ — requires at most $|\mathcal{X}| + 4$ support points for $U_3$ by Carathéodory's theorem (in $\mathbb{R}^{|\mathcal{X}|+3}$). Thus $|\mathcal{U}_3| \le |\mathcal{X}| + 4$ and $|\mathcal{U}_2| \le (|\mathcal{X}| + 4)(|\mathcal{X}| + 2)$ suffice without changing the region, which makes $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ compact and $C_\alpha(W)$ algorithmically computable on rational instances in Class A+.

4. **Proper intermediate-$V$ example ($W_{\mathrm{A,int}}$) and strict tightness over $\mathcal{O}_A \cap \mathcal{C}_{13}$ ($W_{\mathrm{A,asym}}$):**
   - For $W_{\mathrm{A,int}}$, take input $X = (B, X') \in \{0, 1\}^2$ where all receivers observe the branch selector $B$ noiselessly, and conditionally on $B$:
     - when $B = 0$: $(Y_1, Y_2, Y_3) = (\mathrm{BEC}(49/100), \mathrm{BSC}(11/100), \mathrm{BSC}(3/20))$ (so $Y_1 \not\succeq_{\mathrm{ln}} Y_2$), with $V = \mathrm{BSC}(3/20)$;
     - when $B = 1$: $(Y_1, Y_2, Y_3) = (\mathrm{BEC}(1/5), \mathrm{BEC}(3/10), \mathrm{BSC}(1/10))$ (so $2(1/10) = 0.2 < 0.3 < 4(0.1)(0.9) = 0.36$, meaning $Y_2 \succeq_{\mathrm{ln}} Y_3$ but $Y_2 \not\succeq_{\mathrm{deg}} Y_3$), with $V = \mathrm{BEC}(3/10)$.
     Because $B$ is observed noiselessly by all channels, every mutual information decomposes as $I(X; Y_j) = H(B) + \sum_{b} p(b) I(X'; Y_j \mid B = b)$ and similarly for any auxiliary $U \to X$: $I(U; Y_a) - I(U; Y_b) = \sum_b p(b) [I(U; Y_a \mid B=b) - I(U; Y_b \mid B=b)]$. Hence $Y_1 \succeq_{\mathrm{mc}} Y_2$, $Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3$, and $Y_1 \succeq_{\mathrm{ln}} V$ hold globally, while neither $Y_1 \succeq_{\mathrm{ln}} Y_2$ nor $Y_2 \succeq_{\mathrm{deg}} Y_3$ holds.
   - For $W_{\mathrm{A,asym}}$, take binary input and
     $$W_1 = \begin{pmatrix} 4/5 & 0 & 1/5 \\ 0 & 13/20 & 7/20 \end{pmatrix}, \quad W_2 = \begin{pmatrix} 24/25 & 1/25 \\ 7/100 & 93/100 \end{pmatrix}, \quad W_3 = W_2 \begin{pmatrix} 97/100 & 3/100 \\ 3/100 & 97/100 \end{pmatrix}.$$
     Certificate 1 and Certificate 4 in `verify_all.py` certify in 50-digit `mpmath.iv` that $W_{\mathrm{A,asym}} \in \text{Class A+}$ (with $Y_1 \not\succeq_{\mathrm{ln}} Y_2$), that $C_{(1, 21/20, 23/20)}(W_{\mathrm{A,asym}}) = h_{\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}}(1, 21/20, 23/20) \le 0.7702087618$ (via the dual $s = 643/1000$ and two exact rational supporting lines $m_1 = 12985/10^6$, $m_2 = 65941/10^6$), and that an explicit rational triple $(R_1, R_2, R_3) \approx (0.186425, 0.485704, 0.064364)$ certified to belong to both $\mathcal{O}_A(W_{\mathrm{A,asym}})$ and $\mathcal{C}_{13}(W_{\mathrm{A,asym}})$ achieves $\alpha \cdot R \ge 0.7704331263$, giving a certified strict gap $\ge 2.243 \times 10^{-4}$ bits. $\square$

---

### Proof of Claim 5

Let $W = (\mathrm{BEC}(\varepsilon), \mathrm{BSC}(p_2), \mathrm{BSC}(p_3))$ with $0 \le \varepsilon \le H_2(p_2)$ and $0 \le p_2 \le p_3 \le \frac12$. Recall $\mathrm{BEC}(\varepsilon) \succeq_{\mathrm{mc}} \mathrm{BSC}(p_2) \iff \varepsilon \le H_2(p_2)$ (Nair 2010), and $p_2 \le p_3 \implies Y_2 \succeq_{\mathrm{deg}} Y_3 \implies Y_2 \succeq_{\mathrm{ln}} Y_3$. Let $\mathcal{R}_{\mathrm{cf}}(W)$ denote the 2-scalar region in the statement of Claim 5.

- **Edge case $p_2 = \frac12$:** Then $p_3 = \frac12$, $C_2 = C_3 = 0$, so $R_2 = R_3 = 0$ and $R_1 \le 1 - \varepsilon$, which trivially matches $\mathcal{R}_{\mathrm{cf}}(W)$ and $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ (taking $q_2 = q_3 = \frac12$). Assume henceforth $0 \le p_2 < \frac12$.

1. **Converse ($\mathcal{C}(W) \subseteq \mathcal{R}_{\mathrm{cf}}(W)$):**
   Take any $(R_1, R_2, R_3) \in \mathcal{C}(W)$. Since $0 \le R_3 \le C_3 = 1 - H_2(p_3)$, there exists a unique $q_3 \in [0, \frac12]$ such that $1 - H_2(p_3 * q_3) = R_3$ (taking $q_3 = \frac12$ if $p_3 = \frac12$, in which case $R_3 = 0$).
   - **Step A (from Claim 1):** $(R_1 + R_2, R_3) \in \mathcal{C}(\mathrm{BEC}(\varepsilon), \mathrm{BSC}(p_3))$. By El Gamal (1979), there exists $V \to \tilde{X} \to (Y_1, Y_3)$ with $R_3 \le I(V; Y_3) \le 1 - H(Y_3 \mid V)$, $R_1 + R_2 \le (1-\varepsilon) H(\tilde{X} \mid V)$, and $R_1 + R_2 + R_3 \le (1-\varepsilon) H(\tilde{X}) \le 1 - \varepsilon$. By Mrs. Gerber's Lemma (Wyner–Ziv 1973), $v \mapsto H_2(p_3 * H_2^{-1}(v))$ is convex on $[0, 1]$, so Jensen's inequality gives
     $$H_2(p_3 * q_3) = 1 - R_3 \ge H(Y_3 \mid V) = \mathbb{E}_V\bigl[ H_2(p_3 * H_2^{-1}(H(\tilde{X} \mid V))) \bigr] \ge H_2\!\left(p_3 * H_2^{-1}(H(\tilde{X} \mid V))\right).$$
     If $p_3 < \frac12$, strict monotonicity of $v \mapsto H_2(p_3 * H_2^{-1}(v))$ yields $H(\tilde{X} \mid V) \le H_2(q_3)$, hence $R_1 + R_2 \le (1-\varepsilon) H_2(q_3)$. (If $p_3 = \frac12$, then $q_3 = \frac12$, $H_2(q_3) = 1$, and $R_1 + R_2 \le 1 - \varepsilon = (1-\varepsilon) H_2(q_3)$ trivially.)
   - **Step B (from Claim 2):** By Claim 2, there exists $U_3 \to U_2 \to X$ satisfying
     $$\begin{aligned}
     R_3 &\le I(U_3; Y_3) \le 1 - H(Y_3 \mid U_3), \\
     R_2 &\le I(U_2; Y_2 \mid U_3) = H(Y_2 \mid U_3) - H(Y_2 \mid U_2), \\
     R_1 + R_2 &\le H(Y_2 \mid U_3) - H(Y_2 \mid U_2) + (1-\varepsilon) H(X \mid U_2).
     \end{aligned}$$
     Write $p_3 = p_2 * \delta$ with $\delta := \frac{p_3 - p_2}{1 - 2p_2} \in [0, \frac12]$, and couple $Y_3 = Y_2 \oplus Z'$ with $Z' \sim \mathrm{Bern}(\delta)$ independent of $(U_3, U_2, X, Y_2)$.
     - If $p_3 < \frac12$, then $\delta < \frac12$, and Mrs. Gerber's Lemma applied to $U_3 \to Y_2 \to Y_3 = Y_2 \oplus Z'$ gives
       $$H_2(\delta * (p_2 * q_3)) = H_2(p_3 * q_3) = 1 - R_3 \ge H(Y_3 \mid U_3) \ge H_2\!\left(\delta * H_2^{-1}(H(Y_2 \mid U_3))\right),$$
       so strict monotonicity of $x \mapsto H_2(\delta * x)$ on $[0, \frac12]$ implies $H(Y_2 \mid U_3) \le H_2(p_2 * q_3)$. (If $p_3 = \frac12$, then $q_3 = \frac12$ and $H(Y_2 \mid U_3) \le 1 = H_2(p_2 * q_3)$ trivially.)
     - Next, set $q_2 := H_2^{-1}(H(X \mid U_2)) \in [0, \frac12]$. Mrs. Gerber's Lemma applied to $U_2 \to X \to Y_2 = X \oplus Z_2$ yields $H(Y_2 \mid U_2) \ge H_2(p_2 * q_2)$. Since $U_3 \to U_2 \to Y_2$, $H_2(p_2 * q_2) \le H(Y_2 \mid U_2) \le H(Y_2 \mid U_3) \le H_2(p_2 * q_3)$; since $p_2 < \frac12$, strict monotonicity of $x \mapsto H_2(p_2 * x)$ gives $0 \le q_2 \le q_3 \le \frac12$.
     Substituting $H(Y_2 \mid U_3) \le H_2(p_2 * q_3)$, $H(Y_2 \mid U_2) \ge H_2(p_2 * q_2)$, and $H(X \mid U_2) = H_2(q_2)$ into the $R_2$ and $R_1 + R_2$ bounds of Step B, and combining with Step A, gives $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{cf}}(W)$.

2. **Achievability ($\mathcal{R}_{\mathrm{cf}}(W) \subseteq \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W) \subseteq \mathcal{C}(W)$):**
   Given $0 \le q_2 \le q_3 \le \frac12$ and $(R_1, R_2, R_3) \in \mathbb{R}_{\ge 0}^3$ satisfying the four inequalities of $\mathcal{R}_{\mathrm{cf}}(W)$, define the symmetric binary Markov chain $U_3^* \to U_2^* \to X^*$: $U_3^* \sim \mathrm{Bern}(1/2)$, $U_2^* = U_3^* \oplus E_2$ with $E_2 \sim \mathrm{Bern}(\beta)$ where $\beta = \frac{q_3 - q_2}{1 - 2q_2} \in [0, \frac12]$ (or $\beta = 0$ if $q_2 = q_3 = \frac12$), and $X^* = U_2^* \oplus E_1$ with $E_1 \sim \mathrm{Bern}(q_2)$ independent of $(U_3^*, E_2)$. Then $X^* = U_3^* \oplus (E_2 \oplus E_1)$ with $E_2 \oplus E_1 \sim \mathrm{Bern}(q_3)$, and:
   - $I(U_3^*; Y_3) = 1 - H_2(p_3 * q_3) \ge R_3$,
   - $I(U_2^*; Y_2 \mid U_3^*) = H_2(p_2 * q_3) - H_2(p_2 * q_2) \ge R_2$,
   - $I(X^*; Y_1 \mid U_2^*) = (1 - \varepsilon) H_2(q_2)$,
   - $I(X^*; Y_1 \mid U_3^*) = (1 - \varepsilon) H_2(q_3) \ge R_1 + R_2$,
   - $I(X^*; Y_1) = 1 - \varepsilon \ge R_1 + R_2 + R_3$.
   Thus $(R_1, R_2, R_3)$ satisfies all five hypotheses of Claim 3's $\theta$-cancellation lemma for $(U_3^*, U_2^*, X^*)$, so $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W) \subseteq \mathcal{C}(W)$. $\square$

---

### Proof of Claim 6

Let $W = (\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), Y_3)$ with $0 \le \varepsilon_1 \le \varepsilon_2 < 1$, and take any $(n, M_1, M_2, M_3)$ code with error $\varepsilon_n \to 0$.

1. **Han/Shearer monotonicity for erasures:**
   For any $\mathrm{BEC}(\varepsilon)$ with erasure indicator $E^n \sim \mathrm{Bern}(\varepsilon)^{\otimes n}$ independent of $(X^n, B)$,
   $$I(X^n; Y^n \mid B) = \mathbb{E}_{E^n}\bigl[ H(X^n_{E=0} \mid B) \bigr] = \sum_{k=1}^n \binom{n}{k} (1-\varepsilon)^k \varepsilon^{n-k} (k h_k),$$
   where $h_k := \frac{1}{k} \binom{n}{k}^{-1} \sum_{|S|=k} H(X_S \mid B)$. By Han's inequality (submodularity of conditional entropy), $h_1 \ge h_2 \ge \dots \ge h_n$. Dividing by $q := 1 - \varepsilon \in (0, 1]$ gives
   $$\frac{I(X^n; Y^n \mid B)}{1 - \varepsilon} = n \sum_{k=1}^n \binom{n-1}{k-1} q^{k-1} (1-q)^{n-k} h_k = n \, \mathbb{E}_{K \sim \mathrm{Bin}(n-1, q)}[h_{K+1}].$$
   Since $\mathrm{Bin}(n-1, q)$ is stochastically increasing in $q$ and $k \mapsto h_{k+1}$ is non-increasing, $q \mapsto I(X^n; Y^n \mid B)/q$ is non-increasing on $(0, 1]$. For $0 \le \varepsilon_1 \le \varepsilon_2 < 1$ ($1 - \varepsilon_1 \ge 1 - \varepsilon_2 > 0$), setting $B = (M_2, M_3)$ yields
   $$\frac{1-\varepsilon_2}{1-\varepsilon_1} I(X^n; Y_1^n \mid M_2, M_3) \le I(X^n; Y_2^n \mid M_2, M_3).$$

2. **Shearer–Csiszár outer bound:**
   Writing $\rho := \frac{1-\varepsilon_2}{1-\varepsilon_1}$, we obtain
   $$\begin{aligned}
   n(\rho R_1 + R_2 - 2\varepsilon_n) &\le \rho I(X^n; Y_1^n \mid M_2, M_3) + I(M_2; Y_2^n \mid M_3) \\
   &= \rho I(X^n; Y_1^n \mid M_2, M_3) + I(X^n; Y_2^n \mid M_3) - I(X^n; Y_2^n \mid M_2, M_3) \le I(X^n; Y_2^n \mid M_3).
   \end{aligned}$$
   Together with $n(R_3 - \varepsilon_n) \le I(M_3; Y_3^n)$, applying the exact Csiszár-sum single-letterization of Claim 1 to $(Y_2, Y_3)$ with $U_i := (M_3, Y_3^{i-1}, Y_{2,i+1}^n)$ and $Q \sim \mathrm{Unif}\{1, \dots, n\}$ yields (as $n \to \infty$) a Markov chain $U \to X \to (Y_2, Y_3)$ satisfying
   $$R_3 \le I(U; Y_3), \qquad \rho R_1 + R_2 + R_3 \le I(U; Y_3) + I(X; Y_2 \mid U).$$

3. **Residual MGL outer bound:**
   Assuming $Y_2 \succeq_{\mathrm{mc}} Y_3 = \mathrm{BSC}(p)$, by Fano's inequality, independence of $(M_1, M_2, M_3)$, and conditional tensorization of $Y_2 \succeq_{\mathrm{mc}} Y_3$,
   $$\begin{aligned}
   n(R_2 + R_3 - 2\varepsilon_n) &\le I(M_2; Y_2^n) + I(M_3; Y_3^n \mid M_2) \\
   &= I(M_2; Y_2^n) + I(X^n; Y_3^n \mid M_2) - I(X^n; Y_3^n \mid M_2, M_3) \\
   &\le I(M_2; Y_2^n) + I(X^n; Y_2^n \mid M_2) - I(X^n; Y_3^n \mid M_2, M_3) \\
   &= I(X^n; Y_2^n) - I(X^n; Y_3^n \mid M_2, M_3) \le n(1 - \varepsilon_2) - I(X^n; Y_3^n \mid M_2, M_3).
   \end{aligned}$$
   By Fano and data processing, $\frac{1}{n} H(X^n \mid M_2, M_3) \ge \frac{1}{n} I(X^n; Y_1^n \mid M_2, M_3) \ge R_1 - \varepsilon_n$. By the $n$-letter Mrs. Gerber's Lemma on $Y_3^n = X^n \oplus Z_3^n$,
   $$\frac{1}{n} I(X^n; Y_3^n \mid M_2, M_3) = \frac{1}{n} H(Y_3^n \mid M_2, M_3) - H_2(p) \ge H_2\!\left(p * H_2^{-1}\!\left(\frac{1}{n} H(X^n \mid M_2, M_3)\right)\right) - H_2(p) \ge H_2\!\bigl(p * H_2^{-1}(R_1 - \varepsilon_n)\bigr) - H_2(p).$$
   Letting $n \to \infty$ yields $R_2 + R_3 + H_2(p * H_2^{-1}(R_1)) - H_2(p) \le 1 - \varepsilon_2$. $\square$

---

### Proof of Claim 7

Assume $W = (\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$ with $0 \le \varepsilon_1 \le 4p(1-p) < \varepsilon_2 \le H_2(p)$, and fix $\alpha_3 \ge 1$. Write $\rho := \frac{1-\varepsilon_2}{1-\varepsilon_1}$.

- **Converse:** For any $(R_1, R_2, R_3) \in \mathcal{C}(W)$, Claim 6 gives $U \to X \to (Y_2, Y_3)$ such that
  $$\rho R_1 + R_2 + \alpha_3 R_3 = (\rho R_1 + R_2 + R_3) + (\alpha_3 - 1) R_3 \le I(X; Y_2 \mid U) + \alpha_3 I(U; Y_3).$$
  Let $q := H_2^{-1}(H(X \mid U)) \in [0, \frac12]$. Then $I(X; Y_2 \mid U) = (1-\varepsilon_2) H_2(q)$ and, by Mrs. Gerber's Lemma, $I(U; Y_3) \le 1 - H(Y_3 \mid U) \le 1 - H_2(p * q)$. Thus
  $$\rho R_1 + R_2 + \alpha_3 R_3 \le (1-\varepsilon_2) H_2(q) + \alpha_3 \bigl(1 - H_2(p * q)\bigr).$$
- **Achievability:** Let $q^* \in [0, \frac12]$ maximize $(1-\varepsilon_2) H_2(q) + \alpha_3 (1 - H_2(p * q))$, and take $U^* \sim \mathrm{Bern}(1/2)$, $X^* = U^* \oplus E$ ($E \sim \mathrm{Bern}(q^*)$). Set $R_1 = (1-\varepsilon_1) H_2(q^*)$, $R_2 = 0$, $R_3 = 1 - H_2(p * q^*)$. Because $\varepsilon_1 \le 4p(1-p)$, $Y_1 = \mathrm{BEC}(\varepsilon_1) \succeq_{\mathrm{ln}} Y_3 = \mathrm{BSC}(p)$, so $R_3 = I(U^*; Y_3) \le I(U^*; Y_1) = (1-\varepsilon_1)(1 - H_2(q^*))$. Hence $R_1 + R_3 \le 1 - \varepsilon_1 = I(X^*; Y_1)$, so $(R_1, 0, R_3) \in \mathcal{C}(Y_1, Y_3) \times \{0\} \subseteq \mathcal{C}(W)$ achieves $\rho R_1 + \alpha_3 R_3 = (1-\varepsilon_2) H_2(q^*) + \alpha_3 (1 - H_2(p * q^*))$. $\square$

---

### Proof of Claim 8

Consider $W_{\mathrm{B}} = (X, \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$ (with $\varepsilon_1 = 0, \varepsilon_2 = 9/20, p = 11/100$).

1. **Suboptimality of chain-ordered superposition $\mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}})$:**
   In 3-level superposition coding along $U_3 \to U_2 \to X$ (even with non-unique decoding of $U_3$ at $Y_2$ and $(U_3, U_2)$ at $Y_1$), the rate region is the union over $U_3 \to U_2 \to X$ of
   $$\begin{aligned}
   R_3 &\le I(U_3; Y_3), \qquad R_2 \le I(U_2; Y_2 \mid U_3), \qquad R_2 + R_3 \le I(U_2; Y_2), \\
   R_1 &\le I(X; Y_1 \mid U_2), \qquad R_1 + R_2 \le I(X; Y_1 \mid U_3), \qquad R_1 + R_2 + R_3 \le I(X; Y_1).
   \end{aligned}$$
   (The constraint $R_2 + R_3 \le I(U_2; Y_2)$ arises from the error event $(\tilde{m}_3 \ne m_3, \tilde{m}_2 \ne m_2)$ at Receiver 2 whenever $U_2^n(m_3, m_2)$ is superimposed on $U_3^n(m_3)$.) For $W_{\mathrm{B}}$ (or more generally $(\mathrm{BEC}(\varepsilon_1), \mathrm{BEC}(\varepsilon_2), \mathrm{BSC}(p))$), $I(X; Y_1 \mid U_2) = (1-\varepsilon_1) H(X \mid U_2)$ and $I(U_2; Y_2) = (1-\varepsilon_2) I(U_2; X)$. Therefore every $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}})$ satisfies
   $$\frac{1-\varepsilon_2}{1-\varepsilon_1} R_1 + R_2 + R_3 \le (1-\varepsilon_2) H(X \mid U_2) + (1-\varepsilon_2) I(U_2; X) = (1-\varepsilon_2) H(X) \le 1 - \varepsilon_2.$$
   For $W_{\mathrm{B}}$, this gives $\frac{11}{20} R_1 + R_2 + R_3 \le \frac{11}{20} = 0.55$, whereas Claim 7 (certified in `verify_all.py`) gives $C_{(11/20, 1, 1)}(W_{\mathrm{B}}) \ge 0.5626698167$.

2. **Suboptimality of reversed superposition $\mathcal{R}_{\mathrm{ord2}}(W_{\mathrm{B}})$:**
   In reversed 3-level superposition along $U_2 \to U_3 \to X$ (with non-unique decoding of $U_2$ at $Y_3$ and $(U_2, U_3)$ at $Y_1$), every $(R_1, R_2, R_3) \in \mathcal{R}_{\mathrm{ord2}}(W_{\mathrm{B}})$ satisfies
   $$R_3 \le I(U_3; Y_3 \mid U_2), \qquad R_2 + R_3 \le I(U_3; Y_3), \qquad R_1 \le I(X; Y_1 \mid U_3)$$
   for some $U_2 \to U_3 \to X$. Taking the nonnegative dual combination with weights $y_2 = \frac{1}{50}$, $y_3 = 1$, $y_4 = \frac{1}{2}$ (and $y_1 = y_5 = y_6 = 0$) at $\alpha = (\frac12, 1, \frac{51}{50})$:
   $$\begin{aligned}
   \frac12 R_1 + R_2 + \frac{51}{50} R_3 &= \frac12 R_1 + (R_2 + R_3) + \frac{1}{50} R_3 \\
   &\le \frac12 I(X; Y_1 \mid U_3) + I(U_3; Y_3) + \frac{1}{50} I(U_3; Y_3 \mid U_2) \\
   &= I(X; Y_3) + \frac{1}{50} I(X; Y_3 \mid U_2) + \mathbb{E}_{U_3}\!\left[ \frac12 H(X \mid U_3) - \frac{51}{50} I(X; Y_3 \mid U_3) \right] \\
   &\le \frac{51}{50}\bigl(1 - H_2(p)\bigr) + \sup_{x \in [0, 1/2]} \left[ \frac12 H_2(x) - \frac{51}{50}\bigl(H_2(p * x) - H_2(p)\bigr) \right],
   \end{aligned}$$
   using $I(X; Y_3 \mid U_2) \le I(X; Y_3) \le 1 - H_2(p)$ (since $Y_3 = \mathrm{BSC}(p)$) and symmetry $x \leftrightarrow 1-x$. Certificate 2 in `verify_all.py` rigorously bounds the supremum in 50-digit `mpmath.iv` by $M_1 \le 0.03477323$, yielding $h_{\mathcal{R}_{\mathrm{ord2}}}(1/2, 1, 51/50) \le 0.5448589554$. Meanwhile, in $\mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}})$, setting $U_2 = X$ ($R_1 = 0$) and symmetric binary $U_3$ with $q = \frac{1}{20}$ achieves $R_3 = 1 - H_2(p * \frac{1}{20}) \ge 0.39266786$ and $R_2 = \min(\frac{11}{20} H_2(\frac{1}{20}), \frac{11}{20} - R_3) = \frac{11}{20} - R_3 \ge 0.15733214$, giving $\alpha \cdot R = R_2 + \frac{51}{50} R_3 \ge 0.5578533573 > 0.5448589554$ (certified gap $\ge 0.0129944$ bits). $\square$

## Verification

All numerical certificates and exploratory comparisons are reproduced by two standalone, zero-warning scripts under `attempts/more-capable-bc-three-receivers/code/wave3-nit/`:

1. **50-digit interval-arithmetic certification (`mpmath.iv` + `fractions.Fraction`):**
   ```bash
   .venv/bin/python attempts/more-capable-bc-three-receivers/code/wave3-nit/verify_all.py
   ```
   Verified output (all assertions passed, exit code 0):
   - **Certificate 1 (Channel predicates):**
     - $W_{\mathrm{A1}} = (\mathrm{BEC}(49/100), \mathrm{BSC}(11/100), \mathrm{BSC}(3/20))$: $4p_2(1-p_2) = 0.3916 < 0.49 < H_2(p_2) \approx 0.499916$ ($Y_1 \succeq_{\mathrm{mc}} Y_2$, not $\succeq_{\mathrm{ln}}$), $0.49 < 4p_3(1-p_3) = 0.51$ ($Y_1 \succeq_{\mathrm{ln}} Y_3$), $Y_2 \succeq_{\mathrm{deg}} Y_3$.
     - $W_{\mathrm{A2}} = (\mathrm{BEC}(57/200), \mathrm{BSC}(1/20), \mathrm{BSC}(3/40))$: $4p_2(1-p_2) = 0.19 < 4p_3(1-p_3) = 0.2775 < 0.285 < H_2(p_2) \approx 0.286397$ (doubly non-less-noisy Class A).
     - $W_{\mathrm{A,asym}}$: certified $I_1'(p) > I_2'(p)$ on $(0, 0.01]$, $I_1'(p) < I_2'(p)$ on $[0.99, 1)$, $\min_{[0.01,0.99]} (I_1 - I_2) \ge 0.005 > 0$ ($Y_1 \succeq_{\mathrm{mc}} Y_2$); $(I_1 - I_2)''(1/2) \ge 0.273298 > 0$ (not $Y_1 \succeq_{\mathrm{ln}} Y_2$); $\max_{[0.02,0.98]} (I_1 - I_3)'' \le -0.147755 < 0$ and strictly negative near endpoints ($Y_1 \succeq_{\mathrm{ln}} Y_3$); $Y_2 \succeq_{\mathrm{deg}} Y_3$ by explicit $D$.
     - $W_{\mathrm{A,int}}$: certified neither $Y_1 \succeq_{\mathrm{ln}} Y_2$ nor $Y_2 \succeq_{\mathrm{deg}} Y_3$, yet $Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3$ and $Y_1 \succeq_{\mathrm{ln}} V$.
     - $W_{\mathrm{B}} = (X, \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$ and $W_{\mathrm{B2}} = (\mathrm{BEC}(1/5), \mathrm{BEC}(9/20), \mathrm{BSC}(11/100))$: $4p(1-p) = 0.3916 < 0.45 < H_2(p) \approx 0.499916$.
   - **Certificate 2 ($W_{\mathrm{B}}$ exact capacity & mutual suboptimality):**
     - At $\alpha = (11/20, 1, 1)$: $h_{\mathcal{R}_{\mathrm{ord1}}}(\alpha) \le 0.55$; achievable at $q = 37/250$ gives $[0.5626698167, 0.5626698167]$; exact $C_\alpha(W_{\mathrm{B}}) \in [0.5626698167, 0.5626751294]$ (certified gap $\ge 0.0126698167$).
     - At $\alpha = (1/2, 1, 51/50)$: $\mathcal{R}_{\mathrm{ord1}}$ achieves $\ge 0.5578533573$ (at $U_2 = X, q = 1/20$); $\mathcal{R}_{\mathrm{ord2}}$ certified $\le 0.5448589554$ via $y = (0, 1/50, 1, 1/2, 0, 0)$ (certified gap $\ge 0.0129944019$).
   - **Certificate 3 ($W_{\mathrm{A2}}$ tightness & $\mathcal{O}_A$ strict looseness):**
     - At $\alpha = (1, 51/50, 28/25)$: $\mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}$ achieves $\ge 0.7486185195$ (at $q_2 = 8/250, q_3 = 63/500$); Claim 5 dual ($s = 4/5$) certifies $C_\alpha(W_{\mathrm{A2}}) \le 0.7487201496$; explicit $\mathcal{O}_A$ point ($q_2 = 27/500, q_3 = 29/200$) achieves $\ge 0.7530896877$ (certified strict looseness of $\mathcal{O}_A$ alone $\ge 0.0043695381$).
   - **Certificate 4 ($W_{\mathrm{A,asym}}$ separation of Claim 4 from $\mathcal{O}_A \cap \mathcal{C}_{13}$):**
     - At $\alpha = (1, 21/20, 23/20)$: Claim 4 dual ($s = 643/1000$, rational supporting slopes $m_1 = 12985/10^6, m_2 = 65941/10^6$, mean-value interval branch-and-bound) certifies $C_\alpha(W_{\mathrm{A,asym}}) \le 0.7702087618$; explicit rational point in $\mathcal{O}_A \cap \mathcal{C}_{13}$ achieves $\ge 0.7704331263$ (certified strict gap $\ge 2.243645 \times 10^{-4}$).

2. **Outer bound $\mathcal{O}_B$ vs. $\max(h_{\mathcal{R}_{\mathrm{ord1}}}, h_{\mathcal{R}_{\mathrm{ord2}}})$ scan on $W_{\mathrm{B}}$ and $W_{\mathrm{B2}}$:**
   ```bash
   .venv/bin/python attempts/more-capable-bc-three-receivers/code/wave3-nit/check_bec_bec_bsc_exact.py
   ```
   Confirms Claim 7 to machine precision (`+2.2e-16` at $\alpha = (\rho, 1, 1)$) and locates the exact remaining gap between our outer bound $\mathcal{O}_B$ and $\operatorname{conv}(\mathcal{R}_{\mathrm{ord1}} \cup \mathcal{R}_{\mathrm{ord2}})$ on off-ray weights (e.g. gap $+1.20 \times 10^{-2}$ at $\alpha = (0.55, 1.023, 1.0)$ on $W_{\mathrm{B}}$, reduced slightly to $+1.17 \times 10^{-2}$ by Claim 6's residual MGL bound).

## Dead ends

1. **Direct single-letter converse for all of Class A ($Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{ln}} Y_3$) via $U_{3,i} = (M_3, Y_2^{i-1})$.**
   - *Obstruction:* This auxiliary choice proves $\mathcal{O}_A(W)$ (Claim 2) without needing $Y_1 \succeq_{\mathrm{ln}} Y_3$, but fails to yield $R_1 + R_2 \le I(X; Y_1 \mid U_3)$ because upper-bounding $I(X^n; Y_1^n \mid M_3) = \sum [I(X_i; Y_{1,i} \mid M_3) - I(Y_1^{i-1}; Y_{1,i} \mid M_3)]$ by $\sum I(X_i; Y_{1,i} \mid M_3, Y_2^{i-1})$ requires $I(Y_1^{i-1}; Y_{1,i} \mid M_3) \ge I(Y_2^{i-1}; Y_{1,i} \mid M_3)$, which fails when $Y_1 \not\succeq_{\mathrm{ln}} Y_2$. Certificate 3 proves that $\mathcal{O}_A(W)$ is strictly loose (by $> 4.3 \times 10^{-3}$ bits on $W_{\mathrm{A2}}$).
   - Adding $Y_{1,i+1}^n$ to $U_{3,i}$ (setting $U_{3,i} = (M_3, Y_2^{i-1}, Y_{1,i+1}^n)$) introduces the Csiszár cross-term $+I(Y_{1,i+1}^n; Y_{2,i} \mid M_3, Y_2^{i-1})$ into $R_2$ while $R_3$ only supplies $-I(Y_{1,i+1}^n; Y_{3,i} \mid M_3, Y_2^{i-1})$; because $Y_2 \succeq_{\mathrm{ln}} Y_3$, the difference has the wrong sign ($\ge 0$).

2. **Replacing Claim 4 by the decoupled intersection $\mathcal{O}_A(W) \cap \mathcal{C}_{13}(W)$.**
   - *Obstruction:* While $\mathcal{O}_A(W) \cap \mathcal{C}_{13}(W) = \mathcal{R}_{\mathrm{sup}}^{\mathrm{mc}}(W)$ holds for the symmetric $(\mathrm{BEC}, \mathrm{BSC}, \mathrm{BSC})$ family (Claim 5, because fixing $I(U_3; Y_3)$ plus Mrs. Gerber's Lemma aligns the two auxiliaries to a single scalar $q_3$), on general asymmetric channels in Class A+ the two bounds can choose different auxiliaries $U_3 \ne U_3'$ sharing the same $I(U_3; Y_3)$. Certificate 4 proves a certified strict gap $> 2.24 \times 10^{-4}$ bits on $W_{\mathrm{A,asym}}$. Thus the general Class-A case without $Y_1 \succeq_{\mathrm{ln}} Y_3$ (asymmetric channels with $Y_1 \succeq_{\mathrm{mc}} Y_2 \succeq_{\mathrm{ln}} Y_3$, $Y_1 \not\succeq_{\mathrm{ln}} Y_3$) remains open.

3. **Searching for a Marton binning gain ($I(U_2; U_3 \mid W) > 0$) over $\operatorname{conv}(\mathcal{R}_{\mathrm{ord1}} \cup \mathcal{R}_{\mathrm{ord2}})$ on binary-input $W_{\mathrm{B}} = (X, \mathrm{BEC}(0.45), \mathrm{BSC}(0.11))$ and ternary Blackwell-erasure channels.**
   - *Obstruction:* On $W_{\mathrm{B}}$ (binary input), optimizing the full 3-receiver Marton inner bound with common cloud $W$ ($|\mathcal{W}| = |\mathcal{U}_2| = |\mathcal{U}_3| = 2$) at crossing weights (e.g. $\alpha = (0.55, 1.023, 1.0)$, $(0.52, 1.0, 1.03)$, $(0.58, 1.04, 1.0)$) never exceeded $\max(h_{\mathcal{R}_{\mathrm{ord1}}}, h_{\mathcal{R}_{\mathrm{ord2}}})$ — consistent with the analytic identity $0.55 R_1 + R_2 + R_3 \le 0.55 H(X \mid U_3) + I(U_3; Y_3) - 0.45 I(U_2; U_3) - 0.55 I(U_2; U_3 \mid X)$ for $W = \emptyset$, which penalizes binning. On a ternary Blackwell-erasure more-capable channel, an initial $N = 30$ 2-simplex grid upper-envelope evaluation of $\mathcal{R}_{\mathrm{ord1}}$ appeared to be beaten by Marton+$W$ by $+1.69 \times 10^{-3}$ at $\alpha = (0.55, 1.0, 1.25)$, but inspecting the optimizer revealed $R_{31} = 0$ and $I(U_2; U_3 \mid W) = 0$ — catching a pure 2-simplex grid discretization artifact. Whether $\mathcal{C}(W_{\mathrm{B}}) = \operatorname{conv}(\mathcal{R}_{\mathrm{ord1}}(W_{\mathrm{B}}) \cup \mathcal{R}_{\mathrm{ord2}}(W_{\mathrm{B}}))$ or whether a genuine Marton binning / indirect-decoding gain occurs on $W_{\mathrm{B}}$ (or on a larger-alphabet Class-B channel) remains open here.

## Novelty check

- **Sources checked:** `problems/more-capable-bc-three-receivers.md`, `lean/InfoTheory/Problems/MoreCapableBcThreeReceivers.lean`, `lean/InfoTheory/Known/Certificates/MoreCapableBcThreeReceivers.lean`, `attempts/less-noisy-bc-four-receivers/2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`, and web searches for Nair–Xia (ISIT 2012, *"On three-receiver more capable channels"*), Nair–Wang (IEEE T-IT 2011), Nair (IEEE T-IT 2010), El Gamal–Kim (2010/2011), Salman–Varanasi (2018), Romero–Varanasi (2020), and queries combining `"three-receiver more capable"`, `"Mrs. Gerber"`, `"BEC" "BSC" "BSC"`, and `"superposition" "optimal" subclass`.
- **Assessment:**
  - Claim 1's unweighted sum-capacity $R_1 + R_2 + R_3 \le C_1$ is known (Nair–Xia 2012; problem file), and the pairwise merges $(R_1 + R_2, R_3) \in \mathcal{C}(Y_1, Y_3)$ and $(R_1 + R_3, R_2) \in \mathcal{C}(Y_1, Y_2)$ are elementary consequences of El Gamal (1979) likely known as folklore, though we found no explicit written statement of the sharp 4-of-6 cone collapse to $0 < \alpha_1 < \min(\alpha_2, \alpha_3)$ nor the contrast with the 3-receiver less-noisy cone.
  - Claim 4 (exact capacity of the virtual-$V$ sandwiched subclass $Y_1 \succeq_{\mathrm{mc}} Y_2$, $Y_2 \succeq_{\mathrm{deg}} V \succeq_{\mathrm{ln}} Y_3$, $Y_1 \succeq_{\mathrm{ln}} V$ via the $\theta$-cancellation lemma of Claim 3) and Claim 5 (exact closed-form capacity of the entire $(\mathrm{BEC}(\varepsilon), \mathrm{BSC}(p_2), \mathrm{BSC}(p_3))$ family including the doubly non-less-noisy regime $4p_3(1-p_3) < \varepsilon \le H_2(p_2)$) appear to be new exact capacity results; we did not find either theorem stated in the literature searched, though we could not read the full PDF of Nair–Xia (ISIT 2012) directly and therefore flag overlap with any special cases in Nair–Xia (2012) as something for a reviewer with IEEE Xplore access to check.
  - Claim 8 reproduces the suboptimality of chain-ordered superposition coding on $(\mathrm{BEC}, \mathrm{BEC}, \mathrm{BSC})$ (Nair–Xia 2012) with a self-contained 3-line proof and 50-digit `mpmath.iv` certification of mutual incomparability of both chain orderings; Claims 6–7 provide self-contained Shearer–Csiszár–MGL outer bounds and exact hyperplane capacities on the same family.

## References

- A. El Gamal, "The capacity of a class of broadcast channels," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 166–169, 1979.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1, Jan. 2010, Lecture 5, pp. 5–47–5–48 (Open Problem #2); *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 5.
- C. Nair, "Capacity regions of two new classes of two-receiver broadcast channels," *IEEE Trans. Inf. Theory*, vol. 56, no. 9, pp. 4207–4214, 2010.
- C. Nair and Z. V. Wang, "The capacity region of the three receiver less noisy broadcast channel," *IEEE Trans. Inf. Theory*, vol. 57, no. 7, pp. 4058–4062, 2011 (arXiv:1001.1799).
- C. Nair and L. Xia, "On three-receiver more capable channels," in *Proc. IEEE ISIT*, pp. 378–382, 2012.
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, vol. 19, no. 6, pp. 769–772, 1973 (Mrs. Gerber's Lemma).
- Prior attempts consulted: none on `more-capable-bc-three-receivers` (0 prior attempts); consulted `attempts/less-noisy-bc-four-receivers/2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md` for closely related weight-cone and virtual-receiver techniques.
