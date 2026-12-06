---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We extend the enhanced-receiver versus linear-feedback analysis of [2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md](2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md) to arbitrary unequal channel gains $h_1, h_2 \ne 0$, proving an exact closed-form factorization of the enhanced-receiver sum-rate outer bound $U(h_1, h_2, P)$, an exact uniform gap $U(h_1, h_2, P) - C_{\mathrm{LF}}(h_1, h_2, P) < \frac{\log_2 e}{8P}(h_1^{-2} + h_2^{-2})$ for every $P > 0$ (certified by an exact rational bivariate polynomial positivity proof), exact $O(1/P)$ second-order high-SNR asymptotics, and a cubic low-SNR gain bound $1 + \frac{\gamma^3}{1 + \gamma + \gamma^2}$ ($\gamma = \min(h_1^2, h_2^2)/\max(h_1^2, h_2^2)$). On the symmetric channel itself, we prove an exact two-letter nonlinear feedback identity yielding sharp dual energy-split converses, and we remove the almost-sure peak block-energy restriction of [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md) via a Novikov–Doob–BDG sub-exponential moment argument that covers unbounded (e.g. Gaussian and linear-feedback) small-energy blocks. Neither direction of the frozen symmetric equality statement is settled.

## Approach

1. **Asymmetric enhanced-receiver vs. linear-feedback duality.** For general gains $a = h_1^2 > 0, b = h_2^2 > 0$, both the enhanced-receiver intersection $\mathcal{A}_1 \cap \mathcal{A}_2$ and the linear-feedback crossing at the proportional power split $P_1 = \frac{a}{a+b}P$, $P_2 = \frac{b}{a+b}P$ depend only on the two dimensionless invariants $Q = (a+b)P > 0$ and $r = (a+b)^2/(ab) \ge 4$. Rationalizing the enhanced-receiver quadratic via $Q = s(s + r - 1)$ factors its maximizing point identically as $4^{R_1^*} = 1 + (a/b)s$, $4^{R_2^*} = 1 + (b/a)s$ and reduces the uniform gap inequality $S_U / S_L < 1 + r/(4Q)$ to verifying nonnegativity of an explicit shifted bivariate polynomial in $(t, m) = (s - (r-1)/6, r - 4)$.
2. **Symmetric 2-letter exact identity and unbounded small-energy blocks.** For $n = 2$ on the symmetric channel, applying the exact Shannon identity $I(A; C) + I(B; C) = I(A, B; C) + I(A; B) - I(A; B \mid C)$ to $A = (U_1, Y_{1,1})$, $B = (U_2, Y_{2,1})$, $C = Y_{1,2}$ and exploiting conditional independence $Y_{1,1} \perp Y_{2,1} \mid (U_1, U_2)$ yields an exact identity for $V = I(U_1; Y_1^2) + I(U_2; Y_2^2)$ with dual bounds that beat $\frac{2}{3}E$ whenever the Time-1 energy share lies outside $[1/3, 2/3]$. For arbitrary $n$, replacing the almost-sure cap $A \le b$ of [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md) by a uniform exponential moment $\mathbb{E}_Q[e^{66A}] \le C_0$ and bounded third-moment concentration $\mathbb{E}_Q[A^3] \le K(\mathbb{E}_Q[A])^3$ controls $\mathbb{E}_Q[\sup L_t^6]$ via the supermartingale bound on $\exp(12\int u\,dB - 72A)$ and closes all three likelihood remainders uniformly in blocklength.

## Claims

Write $a = h_1^2 > 0$, $b = h_2^2 > 0$, $Q = (a+b)P > 0$, $r = (a+b)^2/(ab) \ge 4$, and let $s > 0$ be the unique positive root of $s(s + r - 1) = Q$, i.e. $s = \sqrt{Q + (\frac{r-1}{2})^2} - \frac{r-1}{2}$.

1. **[proved]** **(Exact asymmetric enhanced-receiver sum-rate bound.)** For every $h_1, h_2 \ne 0$ and $P > 0$, every feedback-achievable rate pair $(R_1, R_2)$ lies in $\mathcal{A}_1 \cap \mathcal{A}_2$, where
   $$
   \mathcal{A}_1 = \Big\{(R_1, R_2) \ge 0 : 4^{R_2}\big(a + b\cdot 4^{R_1}\big) \le (a+b)(1 + bP)\Big\},
   $$
   and $\mathcal{A}_2$ swaps $(a, R_1) \leftrightarrow (b, R_2)$. The maximum of $R_1 + R_2$ over $\mathcal{A}_1 \cap \mathcal{A}_2$ is attained uniquely at
   $$
   4^{R_1^*} = 1 + \frac{a}{b}s > 1, \qquad 4^{R_2^*} = 1 + \frac{b}{a}s > 1,
   $$
   yielding the closed-form outer bound
   $$
   C_{\mathrm{FB,sum}}(h_1, h_2, P) \le U(h_1, h_2, P)
   := \frac{1}{2}\log_2\!\big(1 + (a+b)P - s\big)
   = \frac{1}{2}\log_2\!\left(Q + \frac{r+1}{2} - \sqrt{Q + \left(\frac{r-1}{2}\right)^2}\right).
   \tag{1}
   $$
   For all $a, b, P > 0$, $\frac{1}{2}\log_2(1 + \max(a,b)P) < U(h_1, h_2, P) < \frac{1}{2}\log_2(1 + (a+b)P)$.

2. **[proved]** **(Uniform $O(1/P)$ gap, high-SNR second-order capacity, and cubic low-SNR window for all unequal gains.)** For every $h_1, h_2 \ne 0$ and $P > 0$:
   $$
   C_{\mathrm{LF}}(h_1, h_2, P) \le C_{\mathrm{FB,sum}}(h_1, h_2, P) \le U(h_1, h_2, P)
   < C_{\mathrm{LF}}(h_1, h_2, P) + \frac{\log_2 e}{8 P}\left(\frac{1}{h_1^2} + \frac{1}{h_2^2}\right).
   \tag{2}
   $$
   Moreover, the constant is asymptotically exact for this pair of bounds:
   $$
   \lim_{P \to \infty} P\big(U(h_1, h_2, P) - C_{\mathrm{LF}}(h_1, h_2, P)\big)
   = \frac{\log_2 e}{8}\left(\frac{1}{h_1^2} + \frac{1}{h_2^2}\right),
   \tag{3}
   $$
   and hence the true feedback sum-capacity satisfies, for every $h_1, h_2 \ne 0$,
   $$
   C_{\mathrm{FB,sum}}(h_1, h_2, P)
   = \frac{1}{2}\log_2\!\big((h_1^2 + h_2^2)P\big)
   - \frac{\log_2 e}{2\sqrt{(h_1^2 + h_2^2)P}}
   + O_{h_1, h_2}\!\left(\frac{1}{P}\right).
   \tag{4}
   $$
   At low SNR ($P \downarrow 0$), assuming $a \ge b > 0$ and $\gamma = b/a \in (0, 1]$,
   $$
   \frac{a}{2} \le \lim_{P \downarrow 0} \frac{C_{\mathrm{FB,sum}}(h_1, h_2, P)\ln 2}{P}
   \le \frac{(a^2 + b^2)(a + b)}{2(a^2 + ab + b^2)}
   = \frac{a}{2}\left(1 + \frac{\gamma^3}{1 + \gamma + \gamma^2}\right).
   \tag{5}
   $$

3. **[proved]** **(Exact 2-letter symmetric identity and dual energy-split bounds.)** On the symmetric unit-gain channel ($h_1 = h_2 = 1$), let $(U_1, U_2, X_1, X_2)$ be any measurable 2-letter causal feedback scheme with independent messages and finite expected energies $E_1 = \mathbb{E}[X_1^2]$, $E_2 = \mathbb{E}[X_2^2]$, $E = E_1 + E_2$. In nats, $V = I(U_1; Y_1^2) + I(U_2; Y_2^2)$ satisfies the exact identity
   $$
   V = 2 I(X_1; Y_{1,1}) + I(X_2; Y_{1,2})
   - I(Y_{1,1}; Y_{1,2}) - I(Y_{2,1}; Y_{2,2})
   - I(U_1, Y_{1,1}; U_2, Y_{2,1} \mid Y_{1,2}),
   \tag{6}
   $$
   and consequently the dual bounds
   $$
   V \le \min\!\left(
     \frac{1}{2}\ln(1 + E_1) + \ln(1 + E_2),\;\;
     \ln(1 + E_1) + \frac{1}{2}\ln(1 + E_2)
   \right).
   \tag{7}
   $$
   In particular, $V / E \le \min(1 - \frac{1}{2}\lambda, \frac{1}{2} + \frac{1}{2}\lambda)$ where $\lambda = E_1 / E$, strictly beating the enhanced-receiver slope $2/3$ whenever $\lambda \notin [1/3, 2/3]$, and any 2-letter scheme with $E_1 \to 0$ (such as high-frequency nonlinear noise-feedback phase-modulation schemes) obeys $\limsup V \le \frac{1}{2}\ln(1 + E_2)$.

4. **[proved]** **(Unbounded-peak extension of the small-energy score-projection expansion.)** Retain the Gaussian broadcast setup and zero-input reference measure $Q$ of [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md) (finitely many receivers with gains $h_k$, positive-definite noise covariance $\Sigma$, $\gamma = h^\top\Sigma^{-1}h > 0$, $A = \gamma \sum_{i=1}^n X_i^2$). Fix constants $K, C_0 \ge 1$. Over all measurable causal feedback schemes of arbitrary blocklength $n$ satisfying
   $$
   \delta := \mathbb{E}_Q[A] > 0, \qquad
   \mathbb{E}_Q[A^3] \le K \delta^3, \qquad
   \mathbb{E}_Q[\exp(66 A)] \le C_0,
   \tag{8}
   $$
   the energy comparison, message-score expansion, and symmetric residual identity of [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md) hold uniformly as $\delta \downarrow 0$ with relative remainder $O_{K, C_0}(\sqrt{\delta}\,\mathbb{E}_Q[A])$, with no almost-sure bound on $\sum_i X_i^2$. In particular, any family of sub-exponential (e.g. Gaussian or linear-feedback) blocks satisfying (8) with $\delta \downarrow 0$ has limiting upper sum efficiency at most $\max_k h_k^2 / (2\Sigma_{kk})$ nats per unit energy ($1/2$ in the symmetric unit-gain case).

## Details

### 1. Proof of Claim 1

For general gains $h_1, h_2 \ne 0$, enhancing receiver 1 with $Y_2^n$ produces the sufficient statistic $S_i = \frac{h_1 Y_{1,i} + h_2 Y_{2,i}}{h_1^2 + h_2^2} = X_i + N_i$ with $N_i \sim \mathcal{N}(0, (a+b)^{-1})$ independent of $D_i = h_2 Y_{1,i} - h_1 Y_{2,i} = h_2 Z_{1,i} - h_1 Z_{2,i}$, and $Y_{2,i} = h_2 S_i + N_i'$ with $N_i' = -\frac{h_1}{a+b} D_i \sim \mathcal{N}(0, \frac{a}{a+b})$ independent of $(S_i, U_i)$. Repeating the physically-degraded feedback converse of El Gamal (1978) and [2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md](2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md) gives, for some $\alpha \in [0, 1]$,
$$
R_1 \le \frac{1}{2}\log_2\!\big(1 + (a+b)\alpha P\big), \qquad
R_2 \le \frac{1}{2}\log_2\!\frac{1 + bP}{1 + b\alpha P}.
$$
Eliminating $\alpha = (4^{R_1} - 1)/((a+b)P)$ yields $4^{R_2}(a + b\cdot 4^{R_1}) \le (a+b)(1 + bP)$, which defines $\mathcal{A}_1$; swapping receivers gives $\mathcal{A}_2$.

Write $x = 4^{R_1} \ge 1$, $y = 4^{R_2} \ge 1$, and $S = xy = 4^{R_1 + R_2}$. On $\mathcal{A}_1 \cap \mathcal{A}_2$,
$$
0 < a \le a y \le (a+b)(1 + bP) - b S, \qquad
0 < b \le b x \le (a+b)(1 + aP) - a S.
$$
In particular, $bS \le (a+b)(1+bP) - a = b(1 + Q)$, so $S \le 1 + Q$. Multiplying the two inequalities gives
$$
a b S \le \big((a+b)(1+bP) - bS\big)\big((a+b)(1+aP) - aS\big).
$$
Dividing by $ab$ and substituting $Q = (a+b)P$ and $r = (a+b)^2/(ab)$ produces the quadratic inequality
$$
S^2 - \big(2Q + r + 1\big)S + Q^2 + rQ + r \ge 0.
$$
Its axis of symmetry is $M = Q + \frac{r+1}{2} > 1 + Q$ (since $r \ge 4$), so the quadratic is strictly decreasing on $[1, 1 + Q]$. Completing the square yields
$$
M^2 - (Q^2 + rQ + r) = Q + \left(\frac{r-1}{2}\right)^2,
$$
so the smaller root is $S_U = Q + \frac{r+1}{2} - \sqrt{Q + (\frac{r-1}{2})^2} = 1 + Q - s$, where $s = \sqrt{Q + (\frac{r-1}{2})^2} - \frac{r-1}{2} > 0$ satisfies $s(s + r - 1) = Q$. Hence $S \le S_U$ throughout $\mathcal{A}_1 \cap \mathcal{A}_2$.

Conversely, setting $x^* = 1 + \frac{a}{b}s > 1$ and $y^* = 1 + \frac{b}{a}s > 1$ gives
$$
x^* y^* = 1 + \left(\frac{a}{b} + \frac{b}{a}\right)s + s^2 = 1 + (r - 2)s + s^2 = 1 + Q - s = S_U,
$$
and direct substitution verifies $a y^* + b S_U = (a+b)(1 + bP)$ and $b x^* + a S_U = (a+b)(1 + aP)$, so $(R_1^*, R_2^*) \in \mathcal{A}_1 \cap \mathcal{A}_2$ uniquely attains $U(h_1, h_2, P)$. Finally, $S_U = 1 + Q - s < 1 + Q$ since $s > 0$; and assuming $a \ge b$, $r - 1 = \frac{a^2 + ab + b^2}{ab} > \frac{a+b}{b}$ implies $s = \frac{Q}{s + r - 1} < \frac{(a+b)P}{(a+b)/b} = bP$, hence $S_U = 1 + aP + bP - s > 1 + aP$.

### 2. Proof of Claim 2

**Uniform gap (2).** Evaluate `InLinearFbRegion` at the feasible proportional power split $P_1 = \frac{a}{a+b}P$, $P_2 = \frac{b}{a+b}P$, for which $A = aP_1 = \frac{a^2}{(a+b)^2}Q$, $B = bP_2 = \frac{b^2}{(a+b)^2}Q$, so $A + B = (1 - \frac{2}{r})Q$, $AB = \frac{Q^2}{r^2}$, and $2\sqrt{AB} = \frac{2Q}{r}$. Putting $w = 1 - \rho \in [0, 1]$ and $u = w(2 - w)$, the sum-rate bound is $\frac{1}{2}\log_2(1 + Q - \frac{2Q}{r}w)$ (strictly decreasing in $w$) and the product of individual bounds is $\frac{1}{2}\log_2(1 + (1 - \frac{2}{r})Qu + \frac{Q^2}{r^2}u^2)$ (strictly increasing in $w$). Their crossing is the unique root $w \in (0, 1)$ of
$$
F(w) := \left(1 - \frac{2}{r}\right)Q w(2 - w) + \frac{Q^2}{r^2}w^2(2 - w)^2 - Q + \frac{2Q}{r}w = 0,
$$
since $F(0) = -Q < 0$, $F(1) = Q^2/r^2 > 0$, and $F$ is strictly increasing on $[0, 1]$. Thus $C_{\mathrm{LF}}(h_1, h_2, P) \ge \frac{1}{2}\log_2 S_L$ with $S_L = 1 + Q - \frac{2Q}{r}w$.

To prove $U - C_{\mathrm{LF}} < \frac{\log_2 e}{8P}(a^{-1} + b^{-1}) = \frac{r\log_2 e}{8Q}$, it suffices (since $1 + x < e^x$ for $x > 0$) to prove
$$
\frac{S_U}{S_L} < 1 + \frac{r}{4Q} \iff S_L > S_* := \frac{4Q S_U}{4Q + r}
\iff w < w_* := \frac{r(1 + Q - S_*)}{2Q} = \frac{r(4Qs + r(1 + Q))}{2Q(4Q + r)}.
$$
Write $m = r - 4 \ge 0$, $D = 2Q(4Q + r)$, and $N_w = r(4Qs + r(1 + Q))$, so $w_* = N_w / D$.
- **Case 1 ($0 < s \le \frac{m + 3}{6} = \frac{r - 1}{6}$):** Expanding in $(s, m)$ gives
  $$
  D - N_w = -(m+4)^2 - (m+4)(m^2 + 5m + 6)s + (3m^2 + 14m + 16)s^2 + (12m + 32)s^3 + 8s^4,
  $$
  which is strictly convex in $s \ge 0$ (all coefficients of $s^2, s^3, s^4$ are positive) and negative at $s = 0$. At $s = (m+3)/6$, every coefficient of $D - N_w$ as a polynomial in $m \ge 0$ is strictly negative (constant term $-39/2$; checked in exact rational arithmetic in [code/verify_asymmetric_gap_and_2step.py](code/verify_asymmetric_gap_and_2step.py)). Hence $D - N_w < 0$, i.e. $w_* > 1 > w$, so $S_L > S_*$ immediately.
- **Case 2 ($s > \frac{m + 3}{6}$):** If $w_* \ge 1$ we are already done; otherwise $w_* \in (0, 1)$, and since $F$ is strictly increasing on $[0, 1]$ it suffices to show $F(w_*) > 0$. Setting $s = \frac{m + 3}{6} + t$ ($t > 0, m \ge 0$), the cleared numerator $F_{\mathrm{num}}(t, m) = \frac{r^2 D^4}{Q} F(w_*)$ expands to a bivariate polynomial with 180 terms, all strictly positive (constant term $6{,}518{,}596$; zero negative terms, verified in exact rational arithmetic). Thus $F(w_*) > 0 = F(w)$, giving $w < w_*$ and $S_L > S_*$.

Combining both cases proves (2).

**High-SNR asymptotics (3)–(4).** As $Q = (a+b)P \to \infty$, $s = \sqrt{Q} - \frac{r-1}{2} + O(Q^{-1/2})$, so $S_U = Q - \sqrt{Q} + \frac{r+1}{2} + O(Q^{-1/2})$ and
$$
\frac{1}{2}\ln S_U = \frac{1}{2}\ln Q - \frac{1}{2}Q^{-1/2} + \frac{r}{4}Q^{-1} + O(Q^{-3/2}).
$$
For $C_{\mathrm{LF}}$, parameterize any power split $P_1 = uP$, $P_2 = (1-u)P$ with $u = \frac{a}{a+b} + \xi Q^{-1/2}$ and $\rho = 1 - \delta$ with $\delta = \frac{r}{2}Q^{-1/2}(1 + c_2 Q^{-1/2} + o(Q^{-1/2}))$. Expanding the product bound $(1 + aP_1(1-\rho^2))(1 + bP_2(1-\rho^2))$ and the sum bound $1 + aP_1 + bP_2 + 2\sqrt{abP_1P_2}\rho$ to relative order $Q^{-1}$ gives the crossing condition $c_2 = -\frac{r - 2}{4} - \frac{(a+b)(b-a)}{2ab}\xi$, upon which the linear term in $\xi$ cancels in the sum bound, leaving
$$
S_{\mathrm{LF}}(u) = Q\left[1 - Q^{-1/2} + \left(1 + \frac{r - 2}{4} - \frac{r}{4}\xi^2\right)Q^{-1} + O(Q^{-3/2})\right].
$$
The maximum over $\xi$ is at $\xi = 0$, giving $\frac{1}{2}\ln S_{\mathrm{LF}} = \frac{1}{2}\ln Q - \frac{1}{2}Q^{-1/2} + \frac{r}{8}Q^{-1} + O(Q^{-3/2})$. Subtracting from $\frac{1}{2}\ln S_U$ yields $\frac{r}{8Q} + O(Q^{-3/2}) = \frac{a+b}{8abP} + O(P^{-3/2})$, proving (3) and (4).

**Low-SNR window (5).** As $Q \downarrow 0$, $s = \frac{Q}{r-1} + O(Q^2)$, so
$$
U_{\mathrm{nats}}(a, b, P) = \frac{1}{2}\ln(1 + Q - s) = \frac{1}{2}\left(1 - \frac{1}{r-1}\right)Q + O(Q^2)
= \frac{r - 2}{2(r - 1)}(a + b)P + O(P^2).
$$
Substituting $r - 2 = (a^2 + b^2)/(ab)$ and $r - 1 = (a^2 + ab + b^2)/(ab)$ gives $\frac{(a^2+b^2)(a+b)}{2(a^2+ab+b^2)}P = \frac{a}{2}(1 + \frac{\gamma^3}{1 + \gamma + \gamma^2})P$, while transmitting only to the stronger receiver achieves $\frac{a}{2}P$.

### 3. Proof of Claim 3

For any random variables $(A, B, C)$, the chain rule gives the identity
$$
I(A; C) + I(B; C) - I(A, B; C) = I(B; C) - I(B; C \mid A) = I(A; B) - I(A; B \mid C).
$$
Set $A = (U_1, Y_{1,1})$, $B = (U_2, Y_{2,1})$, and $C = Y_{1,2}$. Because $X_2 = f_2(A, B)$ and $Z_{1,2}, Z_{2,2} \sim \mathcal{N}(0, 1)$ are independent of $(A, B)$, the pairs $(B, Y_{2,2})$ and $(B, Y_{1,2})$ have identical joint distributions, so $I(B; Y_{2,2}) = I(B; Y_{1,2})$ and $I(A, B; Y_{1,2}) = I(X_2; Y_{1,2})$. Subtracting $I(Y_{1,1}; Y_{1,2}) + I(Y_{2,1}; Y_{2,2})$ from both sides yields
$$
I(U_1; Y_{1,2} \mid Y_{1,1}) + I(U_2; Y_{2,2} \mid Y_{2,1})
= I(X_2; Y_{1,2}) + I(A; B) - I(Y_{1,1}; Y_{1,2}) - I(Y_{2,1}; Y_{2,2}) - I(A; B \mid Y_{1,2}).
$$
Now expand $I(A; B) = I(U_1, Y_{1,1}; U_2, Y_{2,1})$ using $U_1 \perp U_2$ and $Y_{1,1} \perp Y_{2,1} \mid (U_1, U_2)$ (since $X_1 = f_1(U_1, U_2)$ is deterministic given $(U_1, U_2)$):
$$
I(A; B) = I(U_1; Y_{2,1} \mid U_2) + I(U_2; Y_{1,1} \mid U_1).
$$
Adding $V_1 = I(U_1; Y_{1,1}) + I(U_2; Y_{2,1})$ combines into
$$
V_1 + I(A; B) = I(U_1, U_2; Y_{1,1}) + I(U_1, U_2; Y_{2,1}) = 2 I(X_1; Y_{1,1}),
$$
which proves (6). Dropping the three nonnegative subtracted mutual informations in (6) and applying the scalar Gaussian capacity bound $I(X_i; Y_{1,i}) \le \frac{1}{2}\ln(1 + E_i)$ yields $V \le \ln(1 + E_1) + \frac{1}{2}\ln(1 + E_2)$. On the other hand, at Time 1, $Y_{1,1} \stackrel{d}{=} Y_{2,1}$ given $(U_1, U_2)$ and $U_1 \perp U_2$ give $V_1 \le I(U_1; Y_{1,1}) + I(U_2; Y_{1,1} \mid U_1) = I(X_1; Y_{1,1}) \le \frac{1}{2}\ln(1 + E_1)$, while at Time 2 each term $I(U_k; Y_{k,2} \mid Y_{k,1}) \le I(X_2; Y_{k,2} \mid Y_{k,1}) \le \frac{1}{2}\ln(1 + E_2)$, yielding $V \le \frac{1}{2}\ln(1 + E_1) + \ln(1 + E_2)$ and thus (7).

### 4. Proof of Claim 4

Keep the exact Brownian embedding $u_t = \Sigma^{-1/2} h X_i$ on $(i-1, i]$, $A = \int_0^n \|u_t\|^2 dt$, $L_t = \exp(\int_0^t u_s\,dB_s - \frac{1}{2}\int_0^t \|u_s\|^2 ds)$, $D_t = L_t - 1 = \int_0^t L_s u_s\,dB_s$, $S_t = \int_0^t u_s\,dB_s$, and $R_t = D_t - S_t = \int_0^t D_s u_s\,dB_s$ from [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md).

Since $\mathbb{E}_Q[\exp(\frac{1}{2}A)] \le \mathbb{E}_Q[\exp(66 A)] \le C_0 < \infty$, Novikov's condition holds, so $L_t$ is a true $Q$-martingale and $dP = L_n\,dQ$. Define the nonnegative local martingale $M_t = \exp(12\int_0^t u_s\,dB_s - 72\int_0^t \|u_s\|^2 ds)$; by Fatou's lemma it is a supermartingale with $\mathbb{E}_Q[M_n] \le 1$. Writing $L_n^6 = M_n^{1/2}\exp(33 A)$ and applying Cauchy–Schwarz gives
$$
\mathbb{E}_Q[L_n^6] \le \big(\mathbb{E}_Q[M_n]\big)^{1/2}\big(\mathbb{E}_Q[\exp(66 A)]\big)^{1/2} \le \sqrt{C_0}.
$$
By Doob's $L^6$ maximal inequality, $\mathbb{E}_Q[\sup_{t \le n} L_t^6] \le (6/5)^6 \sqrt{C_0}$. Now bound the three remainder quantities using (8):
1. **Third moment of $D$.** By Burkholder–Davis–Gundy ($p = 3$) and Cauchy–Schwarz,
   $$
   \mathbb{E}_Q\!\left[\sup_{t \le n} |D_t|^3\right]
   \le C_{\mathrm{BDG},3}\,\mathbb{E}_Q\!\left[\left(\int_0^n L_s^2 \|u_s\|^2 ds\right)^{3/2}\right]
   \le C_{\mathrm{BDG},3}\,\big(\mathbb{E}_Q[\sup_{t \le n} L_t^6]\big)^{1/2}\big(\mathbb{E}_Q[A^3]\big)^{1/2}
   = O_{K, C_0}(\delta^{3/2}).
   $$
2. **$L^2$ norm of $R_n$.** By Itô's isometry and Hölder's inequality with exponents $(3/2, 3)$,
   $$
   \|R_n\|_2^2 = \mathbb{E}_Q\!\left[\int_0^n D_s^2 \|u_s\|^2 ds\right]
   \le \big(\mathbb{E}_Q[\sup_{t \le n} |D_t|^3]\big)^{2/3}\big(\mathbb{E}_Q[A^3]\big)^{1/3}
   = O_{K, C_0}(\delta^2),
   $$
   so $\|R_n\|_2 = O_{K, C_0}(\delta)$ and $\|S_n\|_2 \|R_n\|_2 = O_{K, C_0}(\delta^{3/2})$.
3. **Energy comparison.** By Hölder $(3, 3/2)$ and Jensen ($\mathbb{E}_Q[A^{3/2}] \le (\mathbb{E}_Q[A^3])^{1/2}$),
   $$
   |\mathbb{E}_P[A] - \mathbb{E}_Q[A]| = |\mathbb{E}_Q[D_n A]|
   \le \big(\mathbb{E}_Q[|D_n|^3]\big)^{1/3}\big(\mathbb{E}_Q[A^{3/2}]\big)^{2/3}
   = O_{K, C_0}(\delta^{3/2}).
   $$

Since $|(1+d)\ln(1+d) - d - d^2/2| \le \frac{1}{2}|d|^3$ for all $d \ge -1$, conditional Jensen on $\mathbb{E}_Q[D_n \mid \mathcal{F}]$ and the score-projection algebra of [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md) apply verbatim with every remainder $O_{K, C_0}(\delta^{3/2}) = O_{K, C_0}(\sqrt{\delta}\,\mathbb{E}_Q[A])$.

## Verification

The script [code/verify_asymmetric_gap_and_2step.py](code/verify_asymmetric_gap_and_2step.py) certifies in exact rational arithmetic:
1. All sign patterns of $D - N_w$ in $(s, m)$ (negative for $s^0, s^1$; positive for $s^2, s^3, s^4$) and strict negativity of all 5 coefficients of $(D - N_w)\big|_{s = (m+3)/6}$ (constant term $-39/2$).
2. Strict positivity of all 180 terms (zero negative terms, constant term $6{,}518{,}596$) of the shifted bivariate numerator polynomial $F_{\mathrm{num}}(t, m)$ at $s = \frac{m+3}{6} + t$, completing the unconditional proof of (2) for all $h_1, h_2 \ne 0, P > 0$.
3. Numerical consistency of the exact factorization $x^* y^* = 1 + Q - s$, the low-SNR cubic gain formula (5), and the high-SNR gap limit (3) across gain ratios $a/b \in \{1, 2, 4, 10\}$.

Novelty check: consulted all five prior attempts in `attempts/gaussian-bc-feedback-sum-capacity/`, Belhadj Amor–Steinberg–Wigger (2015), Gastpar–Lapidoth–Steinberg–Wigger (2014), Bhaskaran (2008), and Ozarow–Leung (1984). The symmetric special case ($a = b$) of Claims 1–2 is [2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md](2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md); the exact asymmetric factorization, uniform gap $\frac{\log_2 e}{8P}(h_1^{-2} + h_2^{-2})$, second-order high-SNR capacity for unequal gains, cubic low-SNR window, exact 2-letter identity (6), and unbounded-peak moment extension (Claim 4) are new relative to these sources.

## Dead ends

- **Beating the $\frac{2}{3}E$ enhanced-receiver slope for general $n$-letter (or even 2-letter) schemes.** Even for $n = 2$ with $\lambda = E_1/E \in [1/3, 2/3]$, combining (7) with the non-enhanced last-step I-MMSE inequality $I(U_1; Y_{1,2}\mid Y_{1,1}) + I(U_2; Y_{2,2}\mid U_1, Y_{1,1}, Y_{2,1}) \le \frac{1}{2}E_2$ still leaves an LP vertex at $E_1/E = 1/3$ achieving $V/E = 2/3$, mirroring the two-phase erasure-BC scheme.
- **High-frequency nonlinear noise-feedback phase modulation ($X_1 = \frac{\pi}{\omega_1}U_1 + \frac{\pi}{\omega_2}U_2$, $X_2 = h_2(Z_{1,1}, Z_{2,1})$).** Although nonlinear noise feedback can make the Fisher information of $\tilde{Z}_k$ with respect to $X_1$ arbitrarily large at negligible $E_1$, Claim 3 (specifically $V \le \ln(1+E_1) + \frac{1}{2}\ln(1+E_2)$) proves that this cannot beat even the no-feedback rate $\frac{1}{2}\ln(1+E_2)$ as $E_1 \to 0$.
- **One-sided feedback as a route to $\kappa = 1/2$.** Numerical tests of one-sided linear feedback ($X = G_1 + G_2 + L Z_1$) show it strictly beats no-feedback sum capacity at every tested $P > 0$ (e.g. $0.5312$ vs. $0.5000$ bits at $P = 1, n = 2$) and allows $h(Y_1^n \mid U_2) - h(Y_2^n \mid U_2) > 0$, blocking the naive entropy-cancellation converse $I(U_1; Y_1^n\mid U_2) \le I(X^n; Y_2^n\mid U_2)$.
- **Gaussian-genie improvements over $\mathcal{A}_1 \cap \mathcal{A}_2$.** Any physically degraded Gaussian enhancement $\hat{Y}_1 = X + \hat{Z}$ from which both $Y_1$ and $Y_2$ with independent noises can be simulated satisfies $\operatorname{Var}(\hat{Z}) \le (h_1^2 + h_2^2)^{-1}$ by Cauchy–Schwarz on the residual noise covariance, so $(Y_1, Y_2)$ is already the minimal physically degraded Gaussian enhancement.

## References

- L. H. Ozarow and S. K. Leung-Yan-Cheong, "An achievable region and outer bound for the Gaussian broadcast channel with feedback," *IEEE Trans. Inf. Theory*, vol. 30, no. 4, pp. 667–671, 1984.
- S. R. Bhaskaran, "Gaussian broadcast channel with feedback," *IEEE Trans. Inf. Theory*, vol. 54, no. 11, pp. 5252–5257, 2008.
- M. Gastpar, A. Lapidoth, Y. Steinberg, and M. Wigger, "Coding schemes and asymptotic capacity for the Gaussian broadcast and interference channels with feedback," *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 54–71, 2014.
- S. Belhadj Amor, Y. Steinberg, and M. Wigger, "MIMO MAC–BC duality with linear-feedback coding schemes," *IEEE Trans. Inf. Theory*, vol. 61, no. 11, pp. 5976–5998, 2015.
- Prior attempts consulted: [2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md](2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md), [2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md](2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md), [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md), and [2026-12-03-codex-attack-gaussian-bc-fb.md](2026-12-03-codex-attack-gaussian-bc-fb.md).
