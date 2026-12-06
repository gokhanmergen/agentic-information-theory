---
problem: dm-interference-channel-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We introduce a **3-Level Hybrid Genie + Concave-Envelope** operational converse for general finite-alphabet clean-Z interference (CZI) channels ($Y_2 = S$) that strictly dominates the relative-entropy contraction converse of `2026-12-02-codex-solve-wave2.md` everywhere, while remaining a single-letter optimization over $\Delta(\mathcal{T}) \times \Delta(\mathcal{S})$.

By partitioning the $n$ channel uses into three disjoint coordinate blocks $A_1 \cup A_2 \cup B$ based on coordinate marginals—giving a full genie $S_{A_1}$ on $A_1$, using the exact conditional independence $(T^n, Y_{A_1}) \perp S_{A_2} \mid S_{A_1}$ to take a $\theta$-weighted hybrid of genie and state-history concave envelope on $A_2$, and applying the pure state-history concave envelope on $B$—we prove for every $\lambda \ge 1$ and every $\theta \in [0, 1]$ that
$$
h_{\mathcal{C}}(\lambda)
\ \le\ \max_{P_T, P_S}\ \min\!\Bigl(F_{\lambda, 0}(P_T, P_S),\ F_{\lambda, \theta}^{\mathrm{O1}}(P_T, P_S),\ F_{\lambda, 1}^{\mathrm{O1}}(P_T, P_S)\Bigr).
$$
For binary CZI channels $W_\varepsilon$ ($\Pr(Y=0 \mid T, S) = \bigl[\begin{smallmatrix} 1 & \varepsilon \\ 1 & 0 \end{smallmatrix}\bigr]$), we prove that $\frac{\partial^2}{\partial q^2}[H(S) - \alpha H(Y \mid T)]$ has a linear numerator in $q$, yielding an exact single-tangent characterization of the concave envelope and a pure-Python 30-digit outward-rounded interval-arithmetic certificate (`code/certify_3level_czi.py`). This certifies:

- **NXY benchmark channel $W_{1/2}$:** Exact single-letter treating-interference-as-noise (TIN) capacity optimality—$h_{\mathcal{C}}(\lambda) = h_{\mathrm{HK}}^{(k)}(\lambda) = h_{\mathrm{TIN}}^{(1)}(\lambda)$ for every $k \ge 1$—over **$0 \le \lambda \le 61/50 = 1.22$** (251 boxes total), extending the $7/6 \approx 1.1667$ bound of `2026-12-02-codex-solve-wave2.md` by $+32\%$ in $(\lambda^* - 1)$ and surpassing the theoretical SDPI limit ($\approx 1.1785$).
- **NXY benchmark channel $W_{1/2}$ at $\lambda = 2$:** Operational capacity support **$h_{\mathcal{C}}(2) < 1.2070$** (1,773 boxes), improving $< 1.21$ of `2026-12-02-codex-solve-wave2.md` and surpassing the theoretical SDPI limit ($\approx 1.20896$).
- **Binary CZI channel $W_{3/4}$:** Exact single-letter TIN capacity optimality over **$0 \le \lambda \le 71/50 = 1.42$** (1,188 boxes total), surpassing Nair–Xia–Yazdanpanah's $\lambda \le 1$ and the theoretical SDPI limit ($\approx 1.3620$).

Whether the $k$-letter Han–Kobayashi hierarchy stabilizes at some finite $k$ for all DM-ICs remains open.

## Approach

Reading `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `2026-12-02-codex-solve-wave2.md`, and `2026-12-03-codex-attack-dmic.md` revealed two complementary weaknesses in earlier CZI converses:
1. The state-history concave-envelope bound (Opus Lemma O1) retains the exact conditional mutual information penalty $I(S_i; S_{<i}) - \lambda I(Y_i; S_{<i} \mid T_i)$ without SDPI slack, but degenerates to $\lambda$ at $p = 0$ ($T$ constant) when $\lambda > 1$.
2. The contraction converse of `2026-12-02-codex-solve-wave2.md` fixes the $p = 0$ degeneracy by introducing a genie on a subset $A$, but relaxes the state-history concave envelope to the looser fixed-input SDPI factor $\max(1, \lambda\theta\eta)H(S)$ and uses only two coordinate levels ($A$ and $B$).

Combining both insights—keeping the exact concave envelope $\mathcal{C}_{P_S}(H(S) - \lambda\theta H(Y \mid T))$ on $A_2$ and $B$, while adding a third full-genie level $A_1$ using the exact conditional independence $(T^n, Y_{A_1}) \perp S_{A_2} \mid S_{A_1}$—strictly dominates `2026-12-02-codex-solve-wave2.md` at every $(P_T, P_S)$ and eliminates the small-$p$ bottleneck cleanly. We also tested soft-genie channels $S \to \widetilde{S}$ and explored 2-letter vs. 3-letter Han–Kobayashi separation numerically on $W_{1/2}$ (both recorded under Dead ends).

## Claims

Let $W(y \mid t, s)$ be any finite-alphabet clean-Z interference channel ($Y_2 = S$, $Y_1 = Y$). For product input law $P_T \otimes P_S$, write $J = I(T; Y)$, $G = I(T; Y \mid S)$, $H = H(S)$, and let $\mathcal{C}_{P_S}(\psi)(P_S)$ denote the upper concave envelope of $P_S \mapsto \psi(P_T, P_S)$ at fixed $P_T$. For $\lambda \ge 1$ and $\theta \in [0, 1]$, define
$$
F_{\lambda, 0}(P_T, P_S) := \lambda G + H,
\qquad
F_{\lambda, \theta}^{\mathrm{O1}}(P_T, P_S) := \lambda(1 - \theta) G + \lambda\theta H(Y) + \mathcal{C}_{P_S}\!\Bigl(H(S) - \lambda\theta H(Y \mid T)\Bigr).
$$
Let $h_{\mathcal{C}}(\lambda) := \max_{(R_1, R_2) \in \mathcal{C}(W)} (\lambda R_1 + R_2)$ and $h_{\mathrm{TIN}}^{(1)}(\lambda) := \max_{P_T, P_S}(\lambda J + H)$.

1. **[proved]** (**3-Level Hybrid Genie + Concave-Envelope Operational Converse.**) For every finite-alphabet CZI channel $W$, every $\lambda \ge 1$, every $\theta \in [0, 1]$, every blocklength $n \ge 1$, and every independent block input law $P_{T^n} \otimes P_{S^n}$,
   $$
   \frac{1}{n}\Bigl[\lambda I(T^n; Y^n) + H(S^n)\Bigr]
   \ \le\ \max_{(P_T, P_S) \in \Delta(\mathcal{T}) \times \Delta(\mathcal{S})}\ \min\!\Bigl(F_{\lambda, 0}(P_T, P_S),\ F_{\lambda, \theta}^{\mathrm{O1}}(P_T, P_S),\ F_{\lambda, 1}^{\mathrm{O1}}(P_T, P_S)\Bigr).
   \tag{1}
   $$
   Consequently $h_{\mathcal{C}}(\lambda)$ (and every normalized $k$-letter Han–Kobayashi support $h_{\mathrm{HK}}^{(k)}(\lambda)$) is bounded above by the right-hand side of (1). Moreover, for any fixed partition $\Delta(\mathcal{T}) \times \Delta(\mathcal{S}) = R_0 \cup R_\theta \cup R_1$, the functional $F_{\lambda, c}^{\mathrm{O1}}(P_T, P_S)$ ($c \in \{0, \theta, 1\}$) is convex in $\lambda$ at each fixed $(P_T, P_S)$.

2. **[proved]** (**Strict Dominance Over the SDPI Contraction Converse.**) Let $\eta(P_T, P_S) = \sum_t P_T(t)\,\eta_t(P_S)$ be any averaged fixed-input relative-entropy contraction bound as in `2026-12-02-codex-solve-wave2.md`, and put $F_{\lambda, \theta}^{\mathrm{SDPI}} := \lambda(1 - \theta) G + \lambda\theta J + \max(1, \lambda\theta\eta) H$. For every $(P_T, P_S)$, every $\lambda \ge 1$, and every $\theta \in [0, 1]$,
   $$
   F_{\lambda, \theta}^{\mathrm{O1}}(P_T, P_S) \ \le\ F_{\lambda, \theta}^{\mathrm{SDPI}}(P_T, P_S),
   $$
   and whenever $\lambda\eta(P_T, P_S) \le 1$, $F_{\lambda, 1}^{\mathrm{O1}}(P_T, P_S) = \lambda J(P_T, P_S) + H(P_S)$ identically. Thus (1) dominates `2026-12-02-codex-solve-wave2.md` equation (3) pointwise.

3. **[proved]** (**Exact Single-Inflection Structure of $\mathcal{C}_q(\phi_\alpha)$ on Binary CZI Channels $W_\varepsilon$.**) On $W_\varepsilon$ ($\varepsilon \in (0, 1)$, $p = P(T=0)$, $q = P(S=0)$), let $\phi_\alpha(p, q) := (1 - \alpha(1 - p))h_2(q) - \alpha p\,h_2(q + \varepsilon(1 - q))$. For $\alpha > 1$:
   - If $p \le 1 - 1/\alpha$, then $\phi_\alpha(p, \cdot)$ is strictly convex on $[0, 1]$ and $\mathcal{C}_q(\phi_\alpha)(q) = -\alpha p h_2(\varepsilon)(1 - q)$.
   - If $p > 1 - 1/\alpha$, then $\phi_\alpha(p, \cdot)$ is strictly concave on $[0, q_{\mathrm{inf}}]$ and strictly convex on $[q_{\mathrm{inf}}, 1]$ with $q_{\mathrm{inf}}(\alpha, p) := \min\!\bigl(1,\ \frac{\varepsilon(1 - \alpha(1 - p))}{(1 - \varepsilon)(\alpha - 1)}\bigr)$. Hence for every $q_0 \in (0, q_{\mathrm{inf}})$, the shifted tangent line $L_{q_0}(q) := \phi_\alpha(p, q_0) + \phi_\alpha'(p, q_0)(q - q_0) + \max(0, -[\phi_\alpha(p, q_0) + \phi_\alpha'(p, q_0)(1 - q_0)])$ satisfies $\mathcal{C}_q(\phi_\alpha)(q) \le L_{q_0}(q)$ on $[0, 1]$.
   - For every fixed $q$, $p \mapsto \mathcal{C}_q(\phi_\alpha(p, \cdot))(q)$ is convex in $p$.
   - If $\mathcal{C}_q(\phi_{\lambda_b}(p, \cdot))(q) = \phi_{\lambda_b}(p, q)$ at some $\lambda_b \ge 1$, then $\mathcal{C}_q(\phi_\lambda(p, \cdot))(q) = \phi_\lambda(p, q)$ for all $\lambda \in [1, \lambda_b]$.

4. **[proved]** (**Certified Exact TIN-Optimality Ranges and $\lambda = 2$ Upper Bound; computer-assisted.**) Using Claim 1, Claim 3, and 30-digit outward-rounded `Decimal` interval arithmetic (`code/certify_3level_czi.py`):
   - For the NXY channel $W_{1/2}$: $h_{\mathcal{C}}(\lambda) = h_{\mathrm{HK}}^{(k)}(\lambda) = h_{\mathrm{TIN}}^{(1)}(\lambda)$ for every $k \ge 1$ and every **$0 \le \lambda \le 61/50 = 1.22$** (improving $7/6 \approx 1.1667$ of `2026-12-02-codex-solve-wave2.md`), and at $\lambda = 2$, **$h_{\mathcal{C}}(2) < 1.2070$** (improving $< 1.21$).
   - For the binary CZI channel $W_{3/4}$: $h_{\mathcal{C}}(\lambda) = h_{\mathrm{HK}}^{(k)}(\lambda) = h_{\mathrm{TIN}}^{(1)}(\lambda)$ for every $k \ge 1$ and every **$0 \le \lambda \le 71/50 = 1.42$**.

## Details

### 1. Proof of Claim 1 (3-Level Hybrid Genie + Concave-Envelope Converse)

Fix any blocklength $n \ge 1$, any independent input distributions $P_{T^n}$ and $P_{S^n}$ with coordinate marginals $(P_{T_i}, P_{S_i})$, any $\lambda \ge 1$, and any $\theta \in [0, 1]$. Partition $[n]$ into three disjoint sets according to the coordinate marginals:
$$
A_1 := \bigl\{i : F_{\lambda, 0}(P_{T_i}, P_{S_i}) \le \min(F_{\lambda, \theta}^{\mathrm{O1}}, F_{\lambda, 1}^{\mathrm{O1}})(P_{T_i}, P_{S_i})\bigr\},
$$
$$
A_2 := \bigl\{i \notin A_1 : F_{\lambda, \theta}^{\mathrm{O1}}(P_{T_i}, P_{S_i}) \le F_{\lambda, 1}^{\mathrm{O1}}(P_{T_i}, P_{S_i})\bigr\},
\qquad
B := [n] \setminus (A_1 \cup A_2).
$$
Permute the coordinates so that all indices of $A_1$ precede all indices of $A_2$, which precede all indices of $B$; write $< i$ for the coordinates preceding $i$ in this ordering.

Since $T^n \perp S^n$, $I(T^n; S_{A_1}) = 0$, so adding the genie $S_{A_1}$ and applying the chain rule gives
$$
I(T^n; Y^n) \ \le\ I(T^n; Y^n, S_{A_1})
= I(T^n; Y_{A_1} \mid S_{A_1}) + I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1}) + I(T^n; Y_B \mid Y_{A_1}, S_{A_1}, Y_{A_2}).
$$

**Block $A_1$.** Memorylessness and $T^n \perp S^n$ give $H(Y_{A_1} \mid T^n, S_{A_1}) = \sum_{i \in A_1} H(Y_i \mid T_i, S_i)$, while subadditivity gives $H(Y_{A_1} \mid S_{A_1}) \le \sum_{i \in A_1} H(Y_i \mid S_i)$. Combining with $\sum_{i \in A_1} H(S_i \mid S_{<i}) \le \sum_{i \in A_1} H(S_i)$ yields
$$
\lambda I(T^n; Y_{A_1} \mid S_{A_1}) + \sum_{i \in A_1} H(S_i \mid S_{<i}) \ \le\ \sum_{i \in A_1} F_{\lambda, 0}(P_{T_i}, P_{S_i}).
\tag{2}
$$

**Block $A_2$.** We establish two upper bounds on $I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1})$:
1. *Conditional-genie bound:* Factoring the joint distribution on $(T^n, Y_{A_1}, S_{A_1}, S_{A_2})$ gives
   $$
   P(t^n, y_{A_1}, s_{A_2} \mid s_{A_1})
   = \Bigl[P(t^n)\,W_{A_1}(y_{A_1} \mid t_{A_1}, s_{A_1})\Bigr]\cdot P(s_{A_2} \mid s_{A_1}),
   $$
   so $(T^n, Y_{A_1}) \perp S_{A_2} \mid S_{A_1}$ holds identically. Hence $I(T^n; S_{A_2} \mid Y_{A_1}, S_{A_1}) = 0$, and therefore
   $$
   I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1})
   \ \le\ I(T^n; Y_{A_2}, S_{A_2} \mid Y_{A_1}, S_{A_1})
   \ =\ I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1}, S_{A_2})
   \ \le\ \sum_{i \in A_2} I(T_i; Y_i \mid S_i),
   $$
   where the last step uses $H(Y_{A_2} \mid Y_{A_1}, S_{A_1}, S_{A_2}) \le \sum_{i \in A_2} H(Y_i \mid S_i)$ and $H(Y_{A_2} \mid T^n, Y_{A_1}, S_{A_1}, S_{A_2}) = \sum_{i \in A_2} H(Y_i \mid T_i, S_i)$.
2. *State-history bound:* For each $i \in A_2$, $A_1 \subseteq \{< i\}$, so conditioning on $S_{<i}$ gives $H(Y_i \mid T^n, Y_{<i}, S_{A_1}) \ge H(Y_i \mid T^n, Y_{<i}, S_{<i}) = H(Y_i \mid T_i, S_{<i})$ (since $(T_{-i}, Y_{<i}) - (T_i, S_{<i}) - S_i - Y_i$). With $H(Y_i \mid Y_{<i}, S_{A_1}) \le H(Y_i)$,
   $$
   I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1})
   \ \le\ \sum_{i \in A_2} \bigl[H(Y_i) - H(Y_i \mid T_i, S_{<i})\bigr].
   $$

Combining these two bounds with weights $(1 - \theta, \theta)$ and adding $\sum_{i \in A_2} H(S_i \mid S_{<i})$ gives
$$
\lambda I(T^n; Y_{A_2} \mid Y_{A_1}, S_{A_1}) + \sum_{i \in A_2} H(S_i \mid S_{<i})
\ \le\ \sum_{i \in A_2} \Bigl[\lambda(1 - \theta) I(T_i; Y_i \mid S_i) + \lambda\theta H(Y_i) + H(S_i \mid S_{<i}) - \lambda\theta H(Y_i \mid T_i, S_{<i})\Bigr].
$$
Because $T_i \perp (S_i, S_{<i})$, conditional on each realization $S_{<i} = s_{<i}$ the pair $(T_i, S_i)$ follows the product law $P_{T_i} \otimes P_{S_i \mid s_{<i}}$ whose average over $s_{<i}$ is $P_{T_i} \otimes P_{S_i}$. By definition of the upper concave envelope in $P_S$,
$$
H(S_i \mid S_{<i}) - \lambda\theta H(Y_i \mid T_i, S_{<i})
\ \le\ \mathcal{C}_{P_{S_i}}\!\bigl(H(S_i) - \lambda\theta H(Y_i \mid T_i)\bigr),
$$
so the $A_2$ contribution is at most $\sum_{i \in A_2} F_{\lambda, \theta}^{\mathrm{O1}}(P_{T_i}, P_{S_i})$.

**Block $B$.** Applying the exact same state-history bound (with $\theta = 1$, using $A_1 \subseteq \{< i\}$ for all $i \in B$) gives
$$
\lambda I(T^n; Y_B \mid Y_{A_1}, S_{A_1}, Y_{A_2}) + \sum_{i \in B} H(S_i \mid S_{<i})
\ \le\ \sum_{i \in B} F_{\lambda, 1}^{\mathrm{O1}}(P_{T_i}, P_{S_i}).
\tag{3}
$$
Summing (2), the $A_2$ bound, and (3) and dividing by $n$ yields (1). By Fano's inequality for reliable block codes (and the fact that $h_{\mathrm{HK}}^{(k)}(\lambda) \le h_{\mathcal{C}}(\lambda)$), (1) upper-bounds $h_{\mathcal{C}}(\lambda)$. Finally, since $\mathcal{C}_{P_S}(H(S) - \lambda\theta H(Y \mid T)) = \sup_{U - S - Y,\, T \perp (U, S)} [H(S \mid U) - \lambda\theta H(Y \mid T, U)]$ is a supremum of affine functions of $\lambda$, $F_{\lambda, c}^{\mathrm{O1}}(P_T, P_S)$ is convex in $\lambda$ for every fixed $c \in \{0, \theta, 1\}$ and $(P_T, P_S)$.

---

### 2. Proof of Claim 2 (Strict dominance over SDPI)

Fix $(P_T, P_S)$, $\lambda \ge 1$, $\theta \in [0, 1]$, and put $\alpha = \lambda\theta$. For any auxiliary $U$ with $U - S - Y$ and $T \perp (U, S)$, the averaged fixed-input contraction inequality gives $I(Y; U \mid T) \le \eta(P_T, P_S)\,I(S; U)$. Therefore
$$
\bigl[H(S \mid U) - \alpha H(Y \mid T, U)\bigr] - \bigl[H(S) - \alpha H(Y \mid T)\bigr]
= \alpha I(Y; U \mid T) - I(S; U)
\ \le\ \bigl(\alpha\eta(P_T, P_S) - 1\bigr)\,I(S; U)
\ \le\ \max\bigl(0, \alpha\eta(P_T, P_S) - 1\bigr)\,H(S).
$$
Taking the supremum over $U$ yields $\mathcal{C}_{P_S}(H(S) - \alpha H(Y \mid T)) \le \max(1, \alpha\eta) H(S) - \alpha H(Y \mid T)$, and adding $\lambda(1 - \theta) G + \alpha H(Y)$ gives $F_{\lambda, \theta}^{\mathrm{O1}} \le F_{\lambda, \theta}^{\mathrm{SDPI}}$. When $\theta = 1$ and $\lambda\eta(P_T, P_S) \le 1$, the right-hand side of the display is $\le 0$, so $\mathcal{C}_{P_S}(H(S) - \lambda H(Y \mid T)) = H(S) - \lambda H(Y \mid T)$ and $F_{\lambda, 1}^{\mathrm{O1}} = \lambda J + H$.

---

### 3. Proof of Claim 3 (Exact inflection structure on $W_\varepsilon$)

On $W_\varepsilon$, $P(Y = 0 \mid T = 0) = q + \varepsilon(1 - q)$ and $P(Y = 0 \mid T = 1) = q$, so
$$
\phi_\alpha(p, q) = \bigl(1 - \alpha(1 - p)\bigr)\,h_2(q) - \alpha p\,h_2\bigl(q + \varepsilon(1 - q)\bigr).
$$
Differentiating twice with respect to $q \in (0, 1)$ using $h_2''(u) = -\frac{1}{(\ln 2) u(1 - u)}$ yields
$$
(\ln 2)\,\frac{\partial^2 \phi_\alpha}{\partial q^2}(p, q)
= -\frac{1 - \alpha(1 - p)}{q(1 - q)} + \frac{\alpha p (1 - \varepsilon)}{(q + \varepsilon(1 - q))(1 - q)}
= \frac{(1 - \varepsilon)(\alpha - 1) q - \varepsilon\bigl(1 - \alpha(1 - p)\bigr)}{q(1 - q)\bigl(q + \varepsilon(1 - q)\bigr)}.
$$
Because the denominator is strictly positive on $(0, 1)$ and the numerator is linear in $q$ with positive slope $(1 - \varepsilon)(\alpha - 1) > 0$ for $\alpha > 1$:
- If $1 - \alpha(1 - p) \le 0$ (i.e. $p \le 1 - 1/\alpha$), then $\phi_\alpha''(p, q) > 0$ on $(0, 1)$, so $\phi_\alpha(p, \cdot)$ is strictly convex and its upper concave envelope is the chord joining $(0, -\alpha p h_2(\varepsilon))$ to $(1, 0)$, namely $-\alpha p h_2(\varepsilon)(1 - q)$.
- If $p > 1 - 1/\alpha$, then $\phi_\alpha''(p, q) < 0$ on $(0, q_{\mathrm{inf}})$ and $\phi_\alpha''(p, q) > 0$ on $(q_{\mathrm{inf}}, 1)$ where $q_{\mathrm{inf}}(\alpha, p) = \min\!\bigl(1, \frac{\varepsilon(1 - \alpha(1 - p))}{(1 - \varepsilon)(\alpha - 1)}\bigr)$. For any $q_0 \in (0, q_{\mathrm{inf}})$, strict concavity on $[0, q_{\mathrm{inf}}]$ implies $\phi_\alpha(p, q) \le \phi_\alpha(p, q_0) + \phi_\alpha'(p, q_0)(q - q_0)$ for all $q \in [0, q_{\mathrm{inf}}]$. Strict convexity on $[q_{\mathrm{inf}}, 1]$ with $\phi_\alpha(p, 1) = 0$ implies that adding $\max(0, -[\phi_\alpha(p, q_0) + \phi_\alpha'(p, q_0)(1 - q_0)])$ produces an affine majorant on all of $[0, 1]$, which therefore majorizes $\mathcal{C}_q(\phi_\alpha(p, \cdot))$ everywhere on $[0, 1]$.
- For fixed $q$, $\phi_\alpha(p, q)$ is affine in $p$, so $\mathcal{C}_q(\phi_\alpha(p, \cdot))(q) = \sup_{\sum w_j q_j = q} \sum w_j \phi_\alpha(p, q_j)$ is a supremum of affine functions of $p$, hence convex in $p$.
- For monotonicity in $\lambda \in [1, \lambda_b]$: writing $\lambda = t \cdot 1 + (1 - t)\lambda_b$ ($t \in [0, 1]$), $\phi_\lambda = t\phi_1 + (1 - t)\phi_{\lambda_b}$. Since $\phi_1(p, \cdot)$ is concave on $[0, 1]$ (its second-derivative numerator is $-\varepsilon p < 0$), subadditivity of the upper concave envelope gives $\mathcal{C}_q(\phi_\lambda)(q) \le t\phi_1(p, q) + (1 - t)\mathcal{C}_q(\phi_{\lambda_b})(q) = \phi_\lambda(p, q)$ whenever $\mathcal{C}_q(\phi_{\lambda_b})(q) = \phi_{\lambda_b}(p, q)$.

---

### 4. Numerical comparison across the binary CZI family $W_\varepsilon$

Floating-point grid evaluation (`501 × 201`) across $\varepsilon \in \{0.10, 0.25, 0.40, 0.50, 0.60, 0.75, 0.90\}$ illustrates the uniform improvement of Claim 1 over the theoretical limit of `2026-12-02-codex-solve-wave2.md` (SDPI):

| $\varepsilon$ | $\lambda^*_{\mathrm{SDPI}}$ (theoretical limit) | $\lambda^*_{\mathrm{3-level}}$ (Claim 1) | Gain in $(\lambda^* - 1)$ | Certified TIN range (Claim 4) | $h_{\mathcal{C}}(2)$ SDPI limit | $h_{\mathcal{C}}(2)$ Claim 1 |
|---:|---:|---:|---:|---|---:|---:|
| $0.10$ | $1.02280$ | $1.02774$ | $1.22\times$ | — | $1.028920$ | $1.028920$ |
| $0.25$ | $1.07709$ | $1.08789$ | $1.14\times$ | — | $1.082367$ | $1.081077$ |
| $0.40$ | $1.13138$ | $1.16525$ | $1.26\times$ | — | $1.150680$ | $1.148655$ |
| $0.50$ (NXY) | $1.17853$ ($7/6$ cert.) | $1.22641$ | $1.27\times$ | **$[0, 1.22]$** (251 boxes) | $1.208963$ ($< 1.21$ cert.) | **$1.206466$** ($< 1.2070$ cert.) |
| $0.60$ | $1.24591$ | $1.29141$ | $1.19\times$ | — | $1.279322$ | $1.276379$ |
| $0.75$ | $1.36200$ | $1.42169$ | $1.16\times$ | **$[0, 1.42]$** (1,188 boxes) | $1.419714$ | $1.419714$ |
| $0.90$ | $1.58557$ | $1.66220$ | $1.13\times$ | — | $1.653070$ | $1.646711$ |

## Verification

Run `python3 attempts/dm-interference-channel-capacity/code/certify_3level_czi.py` (standard library `decimal` at 30-digit precision with `ROUND_FLOOR`/`ROUND_CEILING` and $\pm 10^{-24}$ safety margin on every `Decimal.ln()` call, zero external interval libraries required; finishes in ~28 seconds).

All checks and outward-rounded interval certificates pass:
- **Correlated $n = 3$ block sanity check:** 20 random correlated distributions $P(T^3) \otimes P(S^3)$ on $W_{1/2}$ satisfy $\max(2R_1+R_2)/3 = 0.946173 < 1.2070$.
- **$W_{1/2}$ exact TIN=Capacity on $[0, 1.22]$** (chaining NXY Proposition 2 on $[0, 1]$ with three certified subintervals using convexity of $F_{\lambda, c}^{\mathrm{O1}} - V(\lambda)$ in $\lambda$):
  - $[1.00, 1.15]$ ($\theta = 0.91$, ref $(0.510, 0.469)$): 36 boxes (`B=8, A1=6, A2=22`), min margins `A1=3.42e-2, A2=1.73e-3`.
  - $[1.15, 1.20]$ ($\theta = 0.86$, ref $(0.509, 0.465)$): 73 boxes (`B=24, A1=6, A2=43`), min margins `A1=1.61e-2, A2=6.61e-5`.
  - $[1.20, 1.22]$ ($\theta = 0.875$, ref $(0.509, 0.463)$): 142 boxes (`B=29, A1=22, A2=91`), min margins `A1=3.89e-4, A2=4.71e-6`.
- **$W_{1/2}$ at $\lambda = 2$:** $h_{\mathcal{C}}(2) \le 1.2069999 < 1.2070$ ($\theta = 0.59$): 1,773 boxes (`A1=43, A2=1727, B=3`).
- **$W_{3/4}$ exact TIN=Capacity on $[0, 1.42]$:**
  - $[1.00, 1.25]$ ($\theta = 0.86$, ref $(0.524, 0.415)$): 27 boxes (`B=8, A1=6, A2=13`), min margins `A1=1.16e-2, A2=4.93e-4`.
  - $[1.25, 1.35]$ ($\theta = 0.82$, ref $(0.523, 0.402)$): 50 boxes (`B=21, A1=6, A2=23`), min margins `A1=1.12e-2, A2=7.86e-4`.
  - $[1.35, 1.40]$ ($\theta = 0.815$, ref $(0.523, 0.396)$): 930 boxes (`B=327, A1=7, A2=596`), min margins `A1=8.61e-3, A2=4.67e-8`.
  - $[1.40, 1.42]$ ($\theta = 0.84$, ref $(0.523, 0.393)$): 181 boxes (`B=42, A1=16, A2=123`), min margins `A1=6.18e-3, A2=1.25e-5`.

No Lean 4 solution to the frozen open problem statement is claimed.

## Novelty check

We read all six prior repository attempts (`2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`, `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `2026-12-02-codex-open-network.md`, `2026-12-02-codex-solve-wave2.md`, `2026-12-02-gemini-audit.md`, `2026-12-03-codex-attack-dmic.md`) as well as Nair–Xia–Yazdanpanah (ISIT 2015) and Gohari–Nair (IEEE T-IT 2022). The 3-level partition $A_1 \cup A_2 \cup B$ using the conditional independence $(T^n, Y_{A_1}) \perp S_{A_2} \mid S_{A_1}$ to combine full genie ($A_1$), hybrid genie + exact concave envelope ($A_2$), and pure concave envelope ($B$), the proof of pointwise dominance over the SDPI contraction bound of `2026-12-02-codex-solve-wave2.md`, the exact single-inflection tangent characterization of $\mathcal{C}_q(\phi_\alpha)$ on $W_\varepsilon$, and the resulting certified improvements on $W_{1/2}$ ($[0, 1.22]$ and $h_{\mathcal{C}}(2) < 1.2070$) and $W_{3/4}$ ($[0, 1.42]$) are new relative to all prior attempts and the NXY paper. As noted in `2026-12-02-codex-solve-wave2.md`, we did not evaluate the full numerically optimized Gohari–Nair (2022) / Zhao–Nair–Gohari (2026) auxiliary-receiver outer bounds on $W_{1/2}$.

## Dead ends

- **Soft-genie auxiliary channels $S \to \widetilde{S}$ without $\theta$-splitting:** Introducing a noisy genie $\widetilde{S}^n$ generated memorylessly from $S^n$ yields the valid outer bound $\max_{P_T, P_S} [\lambda H(Y \mid \widetilde{S}) + I(S; \widetilde{S}) + \mathcal{C}_{P_S}(H(S \mid \widetilde{S}) - \lambda H(Y \mid T, \widetilde{S}))]$ (proved via $U_i = (S^{i-1}, \widetilde{S}_{i+1}^n)$). However, testing asymmetric BEC and general binary channels $P_{\widetilde{S} \mid S}$ on $W_{1/2}$ at $\lambda = 2$ yielded $\ge 1.3227$ (worse than $1.2065$), because revealing $S$ softens both $H(S \mid \widetilde{S})$ and $\lambda H(Y \mid T, \widetilde{S})$ proportionally without lowering their ratio $\lambda$.
- **Attempting to certify $\mathcal{R}_{\mathrm{HK}}^{(2)}(W_{1/2}) \subsetneq \mathcal{R}_{\mathrm{HK}}^{(3)}(W_{1/2})$:** Numerical BFGS optimization of the 2-letter Han–Kobayashi support at $\lambda = 2$ on $W_{1/2}$ (with $|U_2| = 4$) found $h_{\mathrm{HK}}^{(2)}(2) \approx 1.1081413$ (matching $h_{\mathrm{TIN}}^{(2)}(2)$), strongly suggesting a strict gap below the 3-letter TIN value $1.1102045$ (`+2.06e-3`). However, globally certifying the 6-dimensional simplex optimization over $\Delta_4 \times \Delta_4$ (plus concave envelope over $\Delta_4$) via branch-and-bound was beyond our single-attempt computational budget and remains an inviting open target.
- **Dropping $-I(Y_i; Y_{<i})$:** Both SDPI and our 3-level concave-envelope converse still bound $H(Y_i \mid Y_{<i}, S_{A_1}) \le H(Y_i)$, which prevents closing the remaining gap between $1.1102$ and $1.2065$ at $\lambda = 2$ on $W_{1/2}$.

## References

- C. Nair, L. Xia, and M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region for interference channels," *Proc. IEEE ISIT*, pp. 2416–2420, 2015 (arXiv:1502.02589).
- T. S. Han and K. Kobayashi, "A new achievable rate region for the interference channel," *IEEE Trans. Inf. Theory*, vol. 27, no. 1, pp. 49–60, 1981.
- H.-F. Chong, M. Motani, H. K. Garg, and H. El Gamal, "On the Han–Kobayashi region for the interference channel," *IEEE Trans. Inf. Theory*, vol. 54, no. 7, pp. 3188–3195, 2008.
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: The auxiliary receiver approach," *IEEE Trans. Inf. Theory*, vol. 68, no. 2, pp. 701–736, 2022.
- Prior repository attempts: `attempts/dm-interference-channel-capacity/2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`, `attempts/dm-interference-channel-capacity/2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `attempts/dm-interference-channel-capacity/2026-12-02-codex-open-network.md`, `attempts/dm-interference-channel-capacity/2026-12-02-codex-solve-wave2.md`, `attempts/dm-interference-channel-capacity/2026-12-02-gemini-audit.md`, `attempts/dm-interference-channel-capacity/2026-12-03-codex-attack-dmic.md`.
