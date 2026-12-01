---
problem: gaussian-relay-channel-capacity
date: 2026-11-30
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish two sharp, completely algebraic theorems that narrow the unit-gain symmetric AWGN relay channel energy-per-bit problem (`gaussian-relay-channel-capacity`) from both sides:

1. **Exact characterization of when linear relaying beats direct transmission (Theorem 1 — unconditional, operational, self-contained).** For the memoryless AWGN relay channel $Y_r = g_{12} X + Z_r$, $Y = g_{13} X + g_{23} X_r + Z$ ($g_{13} \ne 0$, unit noises), we prove a universal spectral matrix inequality for all block lengths $k \ge 1$, all strictly lower-triangular relay matrices $D \in \mathbb{R}^{k \times k}$, and all input second-moment matrices $\Sigma \succeq 0$. This gives the exact operational phase boundary
   $$E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) < \frac{2\ln 2}{g_{13}^2} \iff |g_{12} g_{23}| > g_{13}^2$$
   and the exact finite-block-length threshold $E_{\mathrm{lin}}^{(k)} < \frac{2\ln 2}{g_{13}^2} \iff k \ge 2 \text{ and } \frac{g_{12}^2 g_{23}^2}{g_{13}^4} > \frac{k}{k-1}$. In particular, **at unit gains $g_{12} = g_{13} = g_{23} = 1$, $E^*_{\mathrm{lin}}(1, 1, 1) = 2\ln 2$** — linear relaying cannot save any energy per bit over direct transmission. Thus the catalog `Statement` ($E^*(1,1,1) = E^*_{\mathrm{lin}}(1,1,1)$) is rigorously equivalent to $E^*(1,1,1) = 2\ln 2$. The same method yields the first non-trivial all-block-length lower bounds on $E^*_{\mathrm{lin}}$ for $|g_{12} g_{23}| > g_{13}^2$, proving $E^* < E^*_{\mathrm{lin}}$ (strict suboptimality of linear relaying) throughout the entire strip $|g_{12}| > |g_{13}| > 0$, $g_{23} \ne 0$, $|g_{12} g_{23}| \le g_{13}^2$ and even beyond it (e.g., $E^*(2,1,1) \le 0.625 \cdot 2\ln 2 < 0.7870 \cdot 2\ln 2 \le E^*_{\mathrm{lin}}(2,1,1)$, certified in `mpmath.iv`).

2. **Exact non-asymptotic closed-form converse strictly beating the cutset bound (Theorem 2 — conditional on El Gamal–Gohari–Nair 2022 Corollary 1 / Theorem 2).** Using an exact algebraic reduction of EGN's Gaussian bound at $g_{12} = g_{13} = 1$, $g_{23} = b > 0$, followed by two sum-of-squares identities, we eliminate all auxiliary variables $(\alpha, \beta, \sigma)$ and the power ratio $\kappa = P_2 / P_1$ *without taking a $P \to 0$ limit, without invoking EGN eq. (52) ($\max_U$), and without interval branch-and-bound*. For every finite $P_1 > 0$, $P_2 \ge 0$ and every $b > 0$:
   $$C_{\mathrm{EGN}}(1, 1, b, P_1, P_2) \le \frac{1 + b^2}{1 + b^2 + \sqrt{1 + 2 b^2}} \frac{P_1 + P_2}{\ln 2} \text{ bits}, \qquad E^*(1, 1, b) \ge \left(\frac{1}{2} + \frac{\sqrt{1 + 2 b^2}}{2(1 + b^2)}\right) \cdot 2\ln 2.$$
   This strictly beats the El Gamal–Mohseni–Zahedi (2006) cutset lower bound $\left(\frac{1}{2} + \frac{1}{2(1+b^2)}\right) \cdot 2\ln 2$ for every $b > 0$. At unit gains $b = 1$, it certifies the exact closed-form bound
   $$E^*(1, 1, 1) \ge \frac{2 + \sqrt{3}}{4} \cdot 2\ln 2 \approx 0.9330127 \cdot 2\ln 2$$
   (improving on cutset $\frac{3}{4} \cdot 2\ln 2 = 0.75 \cdot 2\ln 2$ by $+24.4\%$), and at equal powers $P_1 = P_2 = P > 0$ gives $C_{\mathrm{EGN}}(1, 1, 1, P, P) \le \frac{4}{3\sqrt{3}\ln 2} P \approx 1.110587\,P$ bits for *all* $P > 0$, completely closing the `[sketch]` gaps in Claims 2, 5, and 6 of `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md`.

Combining Theorems 1 and 2 sharpens the rigorously established unit-gain bracket (modulo EGN 2022 for the lower bound) from $[\frac{3}{4}, 1] \cdot 2\ln 2$ to
$$\frac{2 + \sqrt{3}}{4} \cdot 2\ln 2 \;\le\; E^*(1, 1, 1) \;\le\; E^*_{\mathrm{lin}}(1, 1, 1) \;=\; 2\ln 2.$$

## Approach

**Prong 1 (Linear relaying).** For any block-$k$ linear relay $X_r = D Y_r$ ($D$ strictly lower triangular) and source second-moment matrix $\Sigma \succeq 0$, minimizing the energy-minus-rate surplus $\mathrm{Tr}(W \tilde{\Sigma}) - \log\det(I + R^{-1/2} A \tilde{\Sigma} A^T R^{-1/2})$ over $\tilde{\Sigma} \succeq 0$ via Hadamard's inequality produces $\sum_{i=1}^k \phi(\mu_i)$, where $\phi(\mu) = \mathbf{1}_{\mu > 1}(\log\mu + \frac{1}{\mu} - 1)$ and $\mu_i$ are the squared singular values of $B = R^{-1/2} A W^{-1/2}$. Because $W = I + g_{12}^2 D^T D \succeq I$ and $R = I + g_{23}^2 D D^T \succeq I$, Weyl's monotonicity theorem bounds $\mu_i \le t_i$, where $t_i$ are the squared singular values of the *unit* lower-triangular matrix $A = I + \frac{g_{12} g_{23}}{g_{13}} D$. Unit lower triangularity gives $\prod t_i = (\det A)^2 = 1$ and $\sum (t_i - 1) = \frac{g_{12}^2 g_{23}^2}{g_{13}^2}\mathrm{Tr}(D D^T)$. A 10-line convexity/Jensen lemma then proves $\sum \phi(t_i) \le \frac{k-1}{k}\sum(t_i - 1)$ for all $t_i > 0$ with $\prod t_i = 1$. Combining with Gaussian max-entropy and Fano's inequality gives the exact operational converse directly for the catalog's Lean model without relying on EMZ's Theorem 1 or single-letterization.

**Prong 2 (EGN converse).** In the exact finite-power Gaussian evaluation of EGN Corollary 1 at $g_{12} = g_{13} = 1$, $g_{23} = b > 0$, both $(1 + 2Q)$ and the conditional determinant $(V_y V_r - C_{ry}^2)$ cancel identically in $R = A_1 - A_2 - A_3$, collapsing $2 R$ to a single difference of logarithms $\ln(1+Q) + \ln(1+Q\alpha) - \ln(1+Z)$ with $Z = (W + u)^2 / (\beta - u^2) \ge (W + u)^2$ ($u = \sigma\sqrt{\beta}$). Dropping the $\max_U$ branch of the constraint leaves $I(V; Y_r \mid X_r) \le I(V, X_r; Y)$, which simplifies identically to $1 - \beta - 2 W u \le \frac{1+Q\alpha}{1+M} t(\rho + b s)^2 \le t(\rho + b s)^2$. Monotonicity of $x - \ln(1+x)$ immediately linearizes the rate bound at *finite* power without any $O(t)$ remainder, after which two explicit sum-of-squares identities eliminate $(\alpha, u)$ and then $(\rho, s)$ in closed form.

## Claims

1. **[proved]** *(Sharp spectral lemma.)* For every integer $k \ge 2$ and every $t_1, \dots, t_k > 0$ with $\prod_{i=1}^k t_i = 1$,
   $$\sum_{i=1}^k \phi(t_i) \le \frac{k - 1}{k} \sum_{i=1}^k (t_i - 1), \qquad \text{where } \phi(t) := \begin{cases} \ln t + \frac{1}{t} - 1 & t > 1, \\ 0 & 0 < t \le 1. \end{cases}$$

2. **[proved]** *(Universal matrix inequality for linear relaying.)* For every integer $k \ge 1$, every $(g_{12}, g_{13}, g_{23}) \in \mathbb{R}^3$ with $g_{13} \ne 0$, every strictly lower-triangular $D \in \mathbb{R}^{k \times k}$, and every symmetric positive semidefinite $\Sigma \in \mathbb{R}^{k \times k}$,
   $$\ln\det\!\left(I + (g_{13} I + g_{12} g_{23} D)\Sigma(g_{13} I + g_{12} g_{23} D)^T (I + g_{23}^2 D D^T)^{-1}\right) \le g_{13}^2 \mathrm{Tr}(\Sigma + g_{12}^2 D \Sigma D^T) + \frac{k - 1}{k} \frac{g_{12}^2 g_{23}^2}{g_{13}^2} \mathrm{Tr}(D D^T).$$

3. **[proved]** *(Operational linear-relaying converse and exact unit-gain value — unconditional.)* In the exact operational model of `problems/gaussian-relay-channel-capacity.md`, whenever $|g_{12} g_{23}| \le g_{13}^2$ ($g_{13} \ne 0$), every linearly-relayed achievable rate $R$ at powers $(P_1, P_2)$ satisfies $R \le \frac{g_{13}^2}{2\ln 2}(P_1 + P_2)$ bits, hence
   $$E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) = \frac{2\ln 2}{g_{13}^2}.$$
   In particular, **$E^*_{\mathrm{lin}}(1, 1, 1) = 2\ln 2$**, and the catalog `Statement` ($E^*(1,1,1) = E^*_{\mathrm{lin}}(1,1,1)$) is equivalent to $E^*(1,1,1) = 2\ln 2$.

4. **[proved]** *(Exact finite-$k$ and operational threshold for linear relaying.)* Define the block-$k$ Gaussian linear-relaying energy per bit $E_{\mathrm{lin}}^{(k)}(g_{12}, g_{13}, g_{23}) := \inf_{D, \Sigma} \frac{\mathrm{Tr}(\Sigma + g_{12}^2 D\Sigma D^T + D D^T)}{\frac{1}{2\ln 2}\ln\det(I + (g_{13}I + g_{12}g_{23}D)\Sigma(g_{13}I + g_{12}g_{23}D)^T(I + g_{23}^2 D D^T)^{-1})}$ over strictly lower-triangular $D$ and $\Sigma \succeq 0$ with nonzero denominator. Then for every $k \ge 1$ and $g_{13} \ne 0$:
   $$E_{\mathrm{lin}}^{(k)}(g_{12}, g_{13}, g_{23}) < \frac{2\ln 2}{g_{13}^2} \iff k \ge 2 \text{ and } \frac{g_{12}^2 g_{23}^2}{g_{13}^4} > \frac{k}{k - 1}.$$
   Modulo standard i.i.d. vector AWGN coding with per-codeword power constraints (e.g. Cover–Thomas Thm. 9.1.1 / EMZ Sec. V), this yields the operational phase boundary
   $$E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) < \frac{2\ln 2}{g_{13}^2} \iff |g_{12} g_{23}| > g_{13}^2.$$

5. **[proved]** *(Global all-block-length lower bounds on $E^*_{\mathrm{lin}}$ for $|g_{12} g_{23}| > g_{13}^2$, and strict suboptimality of linear relaying.)* Write $\gamma := |g_{12} g_{23}| / g_{13}^2 > 1$. For every $\theta > 1$, let $c(\theta) := \sup_{t > \theta} \frac{\phi(t/\theta)}{t - 1 - \ln t}$.
   - **(a) Closed-form bound:** $c(\theta) \le 1/\theta$ for all $\theta > 1$, yielding the explicit operational bound
     $$E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) \ge \frac{2\ln 2}{\max(g_{13}^2, |g_{12} g_{23}|)}.$$
   - **(b) Sharp implicit bound:** Any $\theta > 1$ satisfying $c(\theta) \gamma^2 \le \theta$ gives $E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) \ge \frac{2\ln 2}{\theta \, g_{13}^2}$. For $\gamma = 2$, `code/certify_theorems.py` certifies $c(1.27062) \le 1.27062 / 4$ in `mpmath.iv`, proving $E^*_{\mathrm{lin}}(g_{12}, 1, g_{23}) \ge 0.787017 \cdot 2\ln 2$ whenever $|g_{12} g_{23}| = 2$.
   - **(c) Strict suboptimality of linear relaying** (modulo decode-and-forward achievability, Cover–El Gamal 1979 Thm. 1 / EMZ 2006 Table II): $E^*(g_{12}, g_{13}, g_{23}) < E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23})$ throughout the entire strip $|g_{12}| > |g_{13}| > 0$, $g_{23} \ne 0$, $|g_{12} g_{23}| \le g_{13}^2$ (where $E^*_{\mathrm{lin}} = \frac{2\ln 2}{g_{13}^2}$ while DF beats $\frac{2\ln 2}{g_{13}^2}$), and also at $(g_{12}, g_{13}, g_{23}) = (2, 1, 1)$ where linear relaying *does* beat direct transmission: $E^*(2, 1, 1) \le \frac{5}{8} \cdot 2\ln 2 = 0.625 \cdot 2\ln 2 < 0.787017 \cdot 2\ln 2 \le E^*_{\mathrm{lin}}(2, 1, 1)$.

6. **[proved]** *(Exact non-asymptotic EGN upper bound for $g_{12} = g_{13} = 1$, arbitrary $b = g_{23} > 0$ — conditional on EGN 2022 Corollary 1 and Theorem 2 / Lemma 7.)* Let $C_{\mathrm{EGN}}(1, 1, b, P_1, P_2)$ be the Gaussian evaluation of El Gamal–Gohari–Nair (2022) Corollary 1 (eqs. (50)–(51)) in nats. For **every** finite $P_1 > 0$, $P_2 \ge 0$, and **every** $b > 0$:
   $$2 C_{\mathrm{EGN}}(1, 1, b, P_1, P_2) \le \frac{2(1 + b^2)}{1 + b^2 + \sqrt{1 + 2 b^2}} (P_1 + P_2).$$
   Consequently,
   $$E^*(1, 1, b) \ge \left(\frac{1}{2} + \frac{\sqrt{1 + 2 b^2}}{2(1 + b^2)}\right) \cdot 2\ln 2,$$
   strictly improving the cutset lower bound $\left(\frac{1}{2} + \frac{1}{2(1+b^2)}\right) \cdot 2\ln 2$ for every $b > 0$. In particular:
   - at unit gains $b = 1$: $E^*(1, 1, 1) \ge \frac{2 + \sqrt{3}}{4} \cdot 2\ln 2 \approx 0.9330127 \cdot 2\ln 2$ (vs. cutset $0.75 \cdot 2\ln 2$);
   - at $b = 2$: $E^*(1, 1, 2) \ge \frac{4}{5} \cdot 2\ln 2 = 0.80 \cdot 2\ln 2$ (vs. cutset $0.60 \cdot 2\ln 2$).

7. **[proved]** *(Exact non-asymptotic equal-power slope bound at unit gains — conditional on EGN 2022 Corollary 1 and Theorem 2 / Lemma 7.)* For **every** $P > 0$,
   $$2 C_{\mathrm{EGN}}(1, 1, 1, P, P) \le \frac{8}{3\sqrt{3}} P \text{ nats}, \qquad C_{\mathrm{bits}}(1, 1, 1, P, P) \le \frac{4}{3\sqrt{3}\ln 2} P \approx 1.110587\, P \text{ bits}.$$
   This rigorously closes the `[sketch]` gap in `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md` Claims 2 and 5 (proving `¬ LowSnrCutsetSlopeStatement` modulo EGN 2022) with an exact closed form replacing the 1,097,530-box interval search.

## Details

### 1. Proof of the Sharp Spectral Lemma

Fix $k \ge 2$ and $t_1, \dots, t_k > 0$ with $\prod_{i=1}^k t_i = 1$. Set $u_i := \ln t_i$, so $\sum_{i=1}^k u_i = 0$. If all $u_i = 0$ then both sides vanish. Otherwise partition $\{1, \dots, k\}$ into $P := \{i : u_i > 0\}$ ($1 \le m := |P| \le k - 1$) and $N := \{i : u_i \le 0\}$ ($r := |N| = k - m \in \{1, \dots, k - 1\}$). Put $v_j := -u_j \ge 0$ for $j \in N$, and $S := \sum_{i \in P} u_i = \sum_{j \in N} v_j > 0$.

Adding $\frac{k-1}{k}\sum_{i=1}^k u_i = 0$ to the difference gives
$$\sum_{i=1}^k \phi(e^{u_i}) - \frac{k - 1}{k}\sum_{i=1}^k (e^{u_i} - 1) = \sum_{i \in P} \alpha(u_i) - \sum_{j \in N} \beta(v_j),$$
where for $x \ge 0$:
$$\alpha(x) := (x + e^{-x} - 1) - \frac{k - 1}{k}(e^x - 1 - x), \qquad \beta(x) := \frac{k - 1}{k}(e^{-x} - 1 + x).$$
Define $q(x) := (k - 1)\beta\!\left(\frac{x}{k - 1}\right) = \frac{(k - 1)^2}{k}\!\left(e^{-x/(k - 1)} - 1 + \frac{x}{k - 1}\right)$ for $x \ge 0$.

1. **Pointwise bound $\alpha(x) \le q(x)$ for all $x \ge 0$.** We have $q(0) - \alpha(0) = 0$, $q'(0) - \alpha'(0) = 0$, and for every $x \ge 0$:
   $$q''(x) - \alpha''(x) = \frac{1}{k} e^{-x/(k - 1)} + \frac{k - 1}{k} e^x - e^{-x} \ge \frac{1}{k} e^{-x} + \frac{k - 1}{k} e^{-x} - e^{-x} = 0,$$
   using $k - 1 \ge 1 \implies -x/(k - 1) \ge -x$ and $x \ge -x$. Integrating twice from $0$ yields $\alpha(x) \le q(x)$.
2. **Superadditivity of $q$.** Since $q(0) = 0$ and $q''(x) = \frac{1}{k} e^{-x/(k-1)} > 0$, $q$ is convex on $[0, \infty)$ with $q(0) = 0$. Hence for every $i \in P$, $q(u_i) = q\!\left(\frac{u_i}{S} S + \left(1 - \frac{u_i}{S}\right)\cdot 0\right) \le \frac{u_i}{S} q(S)$; summing over $i \in P$ gives $\sum_{i \in P} q(u_i) \le q(S)$.
3. **Jensen and monotonicity on $N$.** Since $\beta''(x) = \frac{k-1}{k} e^{-x} > 0$, Jensen's inequality gives $\sum_{j \in N} \beta(v_j) \ge r \beta(S / r)$. Moreover $h(\rho) := \rho \beta(S/\rho)$ satisfies
   $$h'(\rho) = \beta(S/\rho) - \frac{S}{\rho}\beta'(S/\rho) = \frac{k - 1}{k}\!\left(\left(1 + \frac{S}{\rho}\right) e^{-S/\rho} - 1\right) \le 0$$
   because $e^y \ge 1 + y$ for $y = S/\rho \ge 0$. Since $1 \le r \le k - 1$, $r\beta(S/r) \ge (k - 1)\beta(S/(k - 1)) = q(S)$.

Combining (1)–(3) gives $\sum_{i \in P} \alpha(u_i) \le \sum_{i \in P} q(u_i) \le q(S) \le r\beta(S/r) \le \sum_{j \in N} \beta(v_j)$, proving Claim 1. $\blacksquare$

### 2. Proof of the Universal Matrix Inequality for Linear Relaying

If $k = 1$, then $D = 0$ and $\ln(1 + g_{13}^2 \Sigma_{11}) \le g_{13}^2 \Sigma_{11}$. Assume $k \ge 2$. Set $\tilde{\Sigma} := g_{13}^2 \Sigma \succeq 0$, $A := I + \frac{g_{12} g_{23}}{g_{13}} D$, $W := I + g_{12}^2 D^T D \succeq I$, and $R := I + g_{23}^2 D D^T \succeq I$. Then
$$\det\!\left(I + (g_{13} I + g_{12} g_{23} D)\Sigma(g_{13} I + g_{12} g_{23} D)^T R^{-1}\right) = \det\!\left(I + R^{-1/2} A \tilde{\Sigma} A^T R^{-1/2}\right).$$
Let $B := R^{-1/2} A W^{-1/2}$, $M := B^T B \succeq 0$, and $S := W^{1/2} \tilde{\Sigma} W^{1/2} \succeq 0$. Notice $\mathrm{Tr}(S) = \mathrm{Tr}(W \tilde{\Sigma}) = g_{13}^2 \mathrm{Tr}(\Sigma + g_{12}^2 D \Sigma D^T)$. By Sylvester's determinant identity applied twice,
$$\det(I + R^{-1/2} A \tilde{\Sigma} A^T R^{-1/2}) = \det(I + B S B^T) = \det(I + S^{1/2} B^T B S^{1/2}) = \det(I + M^{1/2} S M^{1/2}).$$
Write the eigendecomposition $M = U \mathrm{diag}(\mu_1, \dots, \mu_k) U^T$ with orthogonal $U$ and $\mu_1 \ge \dots \ge \mu_k \ge 0$, and set $T := U^T S U \succeq 0$, whose diagonal entries $s_i := T_{ii} \ge 0$ satisfy $\sum_{i=1}^k s_i = \mathrm{Tr}(T) = \mathrm{Tr}(S)$. By Hadamard's determinant inequality applied to the positive definite matrix $I + \mathrm{diag}(\sqrt{\mu_i}) T \mathrm{diag}(\sqrt{\mu_i})$,
$$\det(I + M^{1/2} S M^{1/2}) \le \prod_{i=1}^k (1 + \mu_i s_i).$$
Therefore
$$\ln\det(I + R^{-1/2} A \tilde{\Sigma} A^T R^{-1/2}) - \mathrm{Tr}(W \tilde{\Sigma}) \le \sum_{i=1}^k \big(\ln(1 + \mu_i s_i) - s_i\big) \le \sum_{i=1}^k \phi(\mu_i),$$
since for fixed $\mu \ge 0$, $s \mapsto \ln(1 + \mu s) - s$ on $[0, \infty)$ is maximized at $s = 0$ if $\mu \le 1$ (value $0$) and at $s = 1 - 1/\mu$ if $\mu > 1$ (value $\ln\mu + 1/\mu - 1 = \phi(\mu)$).

Note that $\phi$ is continuous and nondecreasing on $[0, \infty)$ (for $\mu > 1$, $\phi'(\mu) = (\mu - 1)/\mu^2 > 0$). Let $t_1 \ge \dots \ge t_k > 0$ be the eigenvalues of $A^T A$ (equivalently $A A^T$). Because $R^{-1} \preceq I$, we have $M = W^{-1/2} A^T R^{-1} A W^{-1/2} \preceq W^{-1/2} A^T A W^{-1/2}$, so Weyl's monotonicity theorem gives $\mu_i \le \lambda_i(W^{-1/2} A^T A W^{-1/2}) = \lambda_i(A W^{-1} A^T)$. Because $W^{-1} \preceq I$, $A W^{-1} A^T \preceq A A^T$, so Weyl's monotonicity gives $\lambda_i(A W^{-1} A^T) \le \lambda_i(A A^T) = t_i$ for every $i$.

Since $D$ is strictly lower triangular, $A = I + \frac{g_{12} g_{23}}{g_{13}} D$ is unit lower triangular, so $\det(A) = 1$, $\prod_{i=1}^k t_i = \det(A^T A) = (\det A)^2 = 1$, and $\mathrm{Tr}(D) = 0$ gives
$$\sum_{i=1}^k (t_i - 1) = \mathrm{Tr}(A^T A) - k = \frac{g_{12}^2 g_{23}^2}{g_{13}^2} \mathrm{Tr}(D^T D) = \frac{g_{12}^2 g_{23}^2}{g_{13}^2} \mathrm{Tr}(D D^T).$$
Applying monotonicity of $\phi$ and Claim 1 yields
$$\sum_{i=1}^k \phi(\mu_i) \le \sum_{i=1}^k \phi(t_i) \le \frac{k - 1}{k} \sum_{i=1}^k (t_i - 1) = \frac{k - 1}{k} \frac{g_{12}^2 g_{23}^2}{g_{13}^2} \mathrm{Tr}(D D^T),$$
which rearranges to Claim 2. $\blacksquare$

### 3. Proof of the Operational Converse ($E^*_{\mathrm{lin}} = \frac{2\ln 2}{g_{13}^2}$ for $|g_{12} g_{23}| \le g_{13}^2$)

Let $R > 0$ be operationally achievable with linear relaying at powers $(P_1, P_2)$ ($P_1, P_2 > 0$). Fix $\varepsilon \in (0, 1)$ and take any block length $n \ge N(\varepsilon)$ with $M = \max(1, \lfloor 2^{nR} \rfloor)$, source codewords $x^n(m)$ satisfying $\|x^n(m)\|^2 \le n P_1$, strictly lower-triangular $D \in \mathbb{R}^{n \times n}$ satisfying $\mathbb{E}[\|D(g_{12} x^n(m) + Z_r^n)\|^2] \le n P_2$ for every $m$, and average error probability $\le \varepsilon$.

Let $W \sim \mathrm{Unif}\{1, \dots, M\}$, $X^n = x^n(W)$, and $\Sigma := \mathbb{E}[X^n (X^n)^T] \succeq 0$. Since $Z_r^n \sim \mathcal{N}(0, I_n)$ is independent of $W$ and zero-mean,
$$\mathrm{Tr}(\Sigma + g_{12}^2 D \Sigma D^T + D D^T) = \mathbb{E}[\|X^n\|^2] + \mathbb{E}[\|D(g_{12} X^n + Z_r^n)\|^2] \le n(P_1 + P_2).$$
The destination observes $Y^n = (g_{13} I + g_{12} g_{23} D) X^n + N^n$, where $N^n := g_{23} D Z_r^n + Z^n \sim \mathcal{N}(0, I + g_{23}^2 D D^T)$ is independent of $X^n$. Since $I + g_{23}^2 D D^T \succ 0$, $Y^n$ is a finite Gaussian mixture with smooth density and finite second-moment matrix $\mathbb{E}[Y^n (Y^n)^T] = (g_{13} I + g_{12} g_{23} D)\Sigma(g_{13} I + g_{12} g_{23} D)^T + I + g_{23}^2 D D^T \succeq \mathrm{Cov}(Y^n)$. By Gaussian maximization of differential entropy,
$$2 I_{\mathrm{nats}}(X^n; Y^n) = 2\big(h(Y^n) - h(N^n)\big) \le \ln\det\!\left(I + (g_{13} I + g_{12} g_{23} D)\Sigma(g_{13} I + g_{12} g_{23} D)^T (I + g_{23}^2 D D^T)^{-1}\right).$$
When $|g_{12} g_{23}| \le g_{13}^2$, Claim 2 gives $\frac{n-1}{n}\frac{g_{12}^2 g_{23}^2}{g_{13}^2} \le g_{13}^2$, so
$$2 I_{\mathrm{nats}}(X^n; Y^n) \le g_{13}^2 \mathrm{Tr}(\Sigma + g_{12}^2 D \Sigma D^T + D D^T) \le g_{13}^2 n(P_1 + P_2).$$
By Fano's inequality and the data-processing inequality ($W - X^n - Y^n - \hat{W}$),
$$(1 - \varepsilon)\log_2 M - 1 \le I_{\mathrm{bits}}(W; Y^n) \le \frac{1}{\ln 2} I_{\mathrm{nats}}(X^n; Y^n) \le \frac{g_{13}^2 n(P_1 + P_2)}{2\ln 2}.$$
Dividing by $n$, letting $n \to \infty$ (so $\frac{1}{n}\log_2 M \to R$), and then $\varepsilon \to 0^+$ yields $R \le \frac{g_{13}^2(P_1 + P_2)}{2\ln 2}$, i.e., $\frac{P_1 + P_2}{R} \ge \frac{2\ln 2}{g_{13}^2}$. Taking the infimum gives $E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) \ge \frac{2\ln 2}{g_{13}^2}$. Since direct transmission ($D = 0$, which is linear) achieves $\frac{2\ln 2}{g_{13}^2}$, equality holds. $\blacksquare$

### 4. Proof of the Exact Finite-$k$ and Operational Threshold

Necessity ($\frac{g_{12}^2 g_{23}^2}{g_{13}^4} \le \frac{k}{k-1} \implies E_{\mathrm{lin}}^{(k)} \ge \frac{2\ln 2}{g_{13}^2}$) is immediate from Claim 2, since $\frac{k-1}{k}\frac{g_{12}^2 g_{23}^2}{g_{13}^2} \le g_{13}^2$ implies $2 I_{\mathrm{nats}} \le g_{13}^2 P_{\mathrm{tot}}$.

For sufficiency, assume $k \ge 2$ and $\frac{g_{12}^2 g_{23}^2}{g_{13}^4} > \frac{k}{k-1}$. Set $s := \mathrm{sgn}(g_{12} g_{13} g_{23}) \in \{-1, +1\}$, let $L \in \mathbb{R}^{k \times k}$ be the strictly lower-triangular all-ones matrix ($L_{ij} = \mathbf{1}_{i > j}$), and for $\varepsilon > 0$ put
$$D := s \frac{\varepsilon}{k} L, \qquad \Sigma := x x^T, \qquad x := \sqrt{\frac{c \varepsilon}{k}}\, \mathbf{1}, \qquad c := \frac{|g_{12} g_{23}|}{|g_{13}|^3} \frac{k - 1}{k} > 0.$$
Then:
- $\mathrm{Tr}(\Sigma) = c \varepsilon$, $\mathrm{Tr}(D D^T) = \frac{k(k-1)}{2}\frac{\varepsilon^2}{k^2} = \frac{k-1}{2k}\varepsilon^2$, and $\mathrm{Tr}(g_{12}^2 D \Sigma D^T) = O(\varepsilon^3)$, so $g_{13}^2 P_{\mathrm{tot}} = g_{13}^2 c \varepsilon + g_{13}^2 \frac{k-1}{2k}\varepsilon^2 + O(\varepsilon^3)$.
- With $v := (g_{13} I + g_{12} g_{23} D) x$, we have $v_i = g_{13}\sqrt{\frac{c\varepsilon}{k}}\left(1 + \frac{|g_{12} g_{23}|}{|g_{13}|}\frac{\varepsilon}{k}(i - 1)\right)$ for $i = 1, \dots, k$. Hence
  $$\|v\|^2 = g_{13}^2 c \varepsilon + 2 |g_{12} g_{13} g_{23}| \frac{c\varepsilon^2}{k^2} \frac{k(k-1)}{2} + O(\varepsilon^3) = g_{13}^2 c \varepsilon + |g_{12} g_{13} g_{23}| \frac{k-1}{k} c \varepsilon^2 + O(\varepsilon^3).$$
- Since $(I + g_{23}^2 D D^T)^{-1} = I + O(\varepsilon^2)$ and $\|v\|^2 = O(\varepsilon)$, $\mathrm{SNR} := v^T (I + g_{23}^2 D D^T)^{-1} v = \|v\|^2 + O(\varepsilon^3)$, and therefore
  $$\ln(1 + \mathrm{SNR}) = g_{13}^2 c \varepsilon + \left(|g_{12} g_{13} g_{23}|\frac{k-1}{k} c - \frac{g_{13}^4}{2} c^2\right)\varepsilon^2 + O(\varepsilon^3).$$
Subtracting gives
$$g_{13}^2 P_{\mathrm{tot}} - \ln(1 + \mathrm{SNR}) = g_{13}^2 \frac{k - 1}{2k}\left(1 - \frac{g_{12}^2 g_{23}^2}{g_{13}^4} \frac{k - 1}{k}\right)\varepsilon^2 + O(\varepsilon^3) < 0$$
for all sufficiently small $\varepsilon > 0$. Hence $E_{\mathrm{lin}}^{(k)} < \frac{2\ln 2}{g_{13}^2}$. As $k \to \infty$, $\frac{k}{k-1} \downarrow 1$, yielding the operational threshold $|g_{12} g_{23}| > g_{13}^2$. $\blacksquare$

### 5. Proof of Global Lower Bounds on $E^*_{\mathrm{lin}}$ for $|g_{12} g_{23}| > g_{13}^2$ and Strict Suboptimality

Fix $\gamma := |g_{12} g_{23}| / g_{13}^2 > 1$ and $\theta > 1$. Repeating the Hadamard step in Claim 2 with weight $\theta$ on $\mathrm{Tr}(W \tilde{\Sigma})$ yields
$$\ln\det(I + R^{-1/2} A \tilde{\Sigma} A^T R^{-1/2}) - \theta \mathrm{Tr}(W \tilde{\Sigma}) \le \sum_{i=1}^k \max_{s \ge 0}\big(\ln(1 + \mu_i s) - \theta s\big) = \sum_{i=1}^k \phi(\mu_i / \theta) \le \sum_{i=1}^k \phi(t_i / \theta).$$
By definition of $c(\theta) := \sup_{t > \theta} \frac{\phi(t/\theta)}{t - 1 - \ln t}$ (and $\phi(t/\theta) = 0 \le c(\theta)(t - 1 - \ln t)$ for $0 < t \le \theta$), we have $\phi(t_i / \theta) \le c(\theta)(t_i - 1 - \ln t_i)$ for all $t_i > 0$. Summing over $i = 1, \dots, k$ and using $\sum \ln t_i = 0$ and $\sum(t_i - 1) = \gamma^2 g_{13}^2 \mathrm{Tr}(D D^T)$ gives
$$\ln\det(\cdots) \le \theta \, g_{13}^2 \mathrm{Tr}(\Sigma + g_{12}^2 D \Sigma D^T) + c(\theta) \gamma^2 g_{13}^2 \mathrm{Tr}(D D^T).$$
Hence whenever $c(\theta)\gamma^2 \le \theta$, $\ln\det(\cdots) \le \theta g_{13}^2 P_{\mathrm{tot}}$, and the Fano argument of Claim 3 yields $E^*_{\mathrm{lin}}(g_{12}, g_{13}, g_{23}) \ge \frac{2\ln 2}{\theta \, g_{13}^2}$.

**(a) Elementary bound $c(\theta) \le 1/\theta$:** Set $u = t / \theta > 1$. Since $\phi(u) = \ln u + \frac{1}{u} - 1 \le u - 1 - \ln u$ (the difference $u - \frac{1}{u} - 2\ln u$ vanishes at $1$ with derivative $(1 - 1/u)^2 \ge 0$),
$$(\theta u - 1 - \ln(\theta u)) - \theta \phi(u) \ge (\theta u - 1 - \ln\theta - \ln u) - \theta(u - 1 - \ln u) = (\theta - 1 - \ln\theta) + (\theta - 1)\ln u \ge 0$$
for all $\theta > 1, u > 1$. Hence $c(\theta) \le 1/\theta$, so $\theta = \gamma$ satisfies $c(\gamma)\gamma^2 \le \gamma$, giving $E^*_{\mathrm{lin}} \ge \frac{2\ln 2}{\gamma g_{13}^2} = \frac{2\ln 2}{|g_{12} g_{23}|}$.

**(b) Exact certification of $c(\theta) \le c$:** Substituting $u = t/\theta \ge 1$, the condition $c(\theta) \le c$ is equivalent to $h(u) := c(\theta u - 1 - \ln\theta - \ln u) - (\ln u + 1/u - 1) \ge 0$ for all $u \ge 1$. Its derivative is
$$h'(u) = \frac{c \theta u^2 - (c + 1) u + 1}{u^2}.$$
Because $c \theta > 0$, $h$ can decrease only between the two roots of the numerator quadratic; thus $\min_{u \ge 1} h(u) = \min\{h(1), h(\max(1, u_+))\}$ where $u_+ = \frac{(c+1) + \sqrt{(c+1)^2 - 4c\theta}}{2c\theta}$ (when the discriminant is nonnegative). Outward-rounded `mpmath.iv` evaluation of $h(1)$ and $h(u_+)$ in `code/certify_theorems.py` certifies:

| $\gamma = |g_{12} g_{23}|/g_{13}^2$ | Certified $\theta$ | Certified $E^*_{\mathrm{lin}} \cdot g_{13}^2 / (2\ln 2) \ge 1/\theta$ | Elementary bound $1/\gamma$ |
|---|---|---|---|
| 1.01 | 1.000075 | **0.99992500** | 0.990099 |
| 1.05 | 1.001730 | **0.99827298** | 0.952381 |
| 1.10 | 1.006390 | **0.99365057** | 0.909091 |
| 1.20 | 1.022210 | **0.97827256** | 0.833333 |
| 1.50 | 1.099660 | **0.90937198** | 0.666667 |
| 2.00 | 1.270620 | **0.78701736** | 0.500000 |
| 3.00 | 1.657000 | **0.60350030** | 0.333333 |
| 5.00 | 2.465450 | **0.40560546** | 0.200000 |

**(c) Strict suboptimality of linear relaying:** Normalize $g_{13} = 1$, $a = g_{12}$, $b = g_{23}$. Decode-and-forward achieves $R_{\mathrm{DF}}(P_1, P_2) = \max_{\rho \in [0, 1]} \min\{C(a^2(1-\rho^2) P_1),\, C(P_1 + b^2 P_2 + 2\rho|b|\sqrt{P_1 P_2})\}$.
- If $|a| > 1$ and $b \ne 0$: pick $\rho = \sqrt{(a^2 - 1)/(2a^2)} \in (0, 1)$ (so $a^2(1-\rho^2) = (a^2 + 1)/2 > 1$). For sufficiently small $\kappa = P_2/P_1 > 0$, both $1 + b^2\kappa + 2\rho|b|\sqrt{\kappa} \le (a^2 + 1)/2$ and $1 + b^2\kappa + 2\rho|b|\sqrt{\kappa} > 1 + \kappa$ hold, giving $E_{\mathrm{DF}} \le \frac{1+\kappa}{1+b^2\kappa+2\rho|b|\sqrt{\kappa}} \cdot 2\ln 2 < 2\ln 2$. Whenever also $|ab| \le 1$, Claim 3 gives $E^*_{\mathrm{lin}} = 2\ln 2 > E_{\mathrm{DF}} \ge E^*$.
- At $(a, 1, b) = (2, 1, 1)$: taking $\kappa = 3/7$, $\rho = \sqrt{3/7}$ gives $4(1 - \rho^2) = 16/7 = 1 + \kappa + 2\rho\sqrt{\kappa}$, so $E^*(2, 1, 1) \le E_{\mathrm{DF}}(2, 1, 1) \le \frac{1 + 3/7}{16/7} \cdot 2\ln 2 = \frac{5}{8} \cdot 2\ln 2 = 0.625 \cdot 2\ln 2 < 0.787017 \cdot 2\ln 2 \le E^*_{\mathrm{lin}}(2, 1, 1)$. $\blacksquare$

### 6. Proof of the Exact Non-Asymptotic EGN Bound ($g_{12} = g_{13} = 1$, $g_{23} = b > 0$)

By El Gamal–Gohari–Nair (2022, Corollary 1 and Theorem 2 / Lemma 7, eqs. (50)–(51)), for the AWGN relay channel $Y_r = X + Z_r$, $Y = X + b X_r + Z$ under average power constraints $\mathbb{E}[X^2] \le P_1$, $\mathbb{E}[X_r^2] \le P_2$ (which are weaker than the catalog's per-codeword / per-message constraints), every achievable rate $R$ (in nats) is bounded by
$$R \le I(X; Y, Y_r \mid X_r) - I(V; Y \mid X_r, Y_r) - I(X; Y_r \mid V, X_r, Y)$$
for some jointly Gaussian $(V, X, X_r, Z_r)$ independent of $Z$ with $\mathrm{Var}(X) = P_1' \le P_1$, $\mathrm{Var}(X_r) = P_2' \le P_2$, $Z_r \perp (X, X_r)$, $Z_r \sim \mathcal{N}(0, 1)$, satisfying $I(V, X_r; Y_r) - I(V, X_r; Y) \le \min\{I(X_r; Y_r),\, \max_{p(u|x, x_r)}[I(U; Y_r) - I(U; Y)]\}$.

Relaxing the right-hand side to $I(X_r; Y_r)$ and canceling $I(X_r; Y_r)$ via the chain rule $I(V, X_r; Y_r) = I(X_r; Y_r) + I(V; Y_r \mid X_r)$ gives the necessary constraint
$$I(V; Y_r \mid X_r) \le I(V, X_r; Y). \tag{C1}$$

If $P_1' = 0$, then $R \le 0$. Assume $t := P_1' > 0$, write $s := \sqrt{P_2' / P_1'} \ge 0$ (so $P_1' + P_2' = (1 + s^2) t \le P_1 + P_2$), and let $\rho \in [-1, 1]$ be the correlation of $(X, X_r)$ (taking $\rho = 0$ if $P_2' = 0$). Set $q := 1 - \rho^2 \in [0, 1]$, $Q := q t \ge 0$, and $M := (1 + 2 b s \rho + b^2 s^2) t = Q + (\rho + b s)^2 t \ge Q$. Following EGN eqs. (50)–(51), write the conditional covariance of $(X, Z_r)$ given $(V, X_r)$ as $\begin{psmallmatrix} Q\alpha & \sigma\sqrt{Q\alpha\beta} \\ \sigma\sqrt{Q\alpha\beta} & \beta \end{psmallmatrix}$ with $\alpha, \beta \in [0, 1]$, $|\sigma| \le 1$, and PSD feasibility $(1 - \alpha)(1 - \beta) \ge \sigma^2 \alpha \beta$.

Let $V_r := \mathrm{Var}(Y_r \mid V, X_r) = Q\alpha + \beta + 2 c$, $V_y := \mathrm{Var}(Y \mid V, X_r) = 1 + Q\alpha$, and $C_{ry} := \mathrm{Cov}(Y_r, Y \mid V, X_r) = Q\alpha + c$, where $c := \sigma\sqrt{Q\alpha\beta}$.

**Boundary cases.** If $Q = 0$, then $I(X; Y, Y_r \mid X_r) = 0 \implies R \le 0$. Assume $Q > 0$. If $\beta = 0$ and $\alpha = 0$, then $V_r = 0$, making $I(V; Y_r \mid X_r) = +\infty$ and violating (C1) since $I(V, X_r; Y) \le \frac{1}{2}\ln(1 + M) < \infty$. If $\beta = 0$ and $\alpha > 0$, then $Z_r$ is deterministic given $(V, X_r)$ while $\mathrm{Var}(Y_r \mid V, X_r, Y) = Q\alpha / (1 + Q\alpha) > 0$, making $I(X; Y_r \mid V, X_r, Y) = +\infty$ and $R = -\infty$. If $\beta > 0$ and $|\sigma| = 1$, then $V_y V_r - C_{ry}^2 = (\sqrt{Q\alpha} \pm \sqrt{\beta})^2$; if this vanishes then $\sigma = -1$ and $Q\alpha = \beta$, giving $V_r = 0$ (violating (C1)), and if it is positive then $\beta(1-\sigma^2) = 0$ makes $I(X; Y_r \mid V, X_r, Y) = +\infty$. Thus any feasible point with $R > 0$ has $Q > 0$, $\beta \in (0, 1]$, and $|\sigma| < 1$.

**Exact reduction of $2 R$ and (C1).** Direct evaluation of the three Gaussian mutual informations gives
$$2 A_1 = \ln(1 + 2Q), \qquad 2 A_2 = \ln\frac{(1 + 2Q) V_r}{(1 + Q)(V_y V_r - C_{ry}^2)}, \qquad 2 A_3 = \ln\frac{V_y V_r - C_{ry}^2}{V_y \beta(1 - \sigma^2)}.$$
Both $(1 + 2Q)$ and $(V_y V_r - C_{ry}^2)$ cancel identically in $2 R = 2(A_1 - A_2 - A_3)$:
$$2 R = \ln\!\left(\frac{(1 + Q)(1 + Q\alpha)\beta(1 - \sigma^2)}{V_r}\right).$$
Set $W := \sqrt{Q\alpha} \ge 0$ and $u := \sigma\sqrt{\beta}$. Then $\beta(1 - \sigma^2) = \beta - u^2 > 0$ and $V_r = (W + u)^2 + (\beta - u^2)$, so
$$2 R = \ln(1 + Q) + \ln(1 + Q\alpha) - \ln(1 + Z), \qquad Z := \frac{(W + u)^2}{\beta - u^2} \ge 0. \tag{E1}$$
Likewise, $2 I(V; Y_r \mid X_r) = \ln\frac{1 + Q}{V_r}$ and $2 I(V, X_r; Y) = \ln\frac{1 + M}{1 + Q\alpha}$, so (C1) is equivalent to $\frac{1 + Q\alpha}{V_r} \le \frac{1 + M}{1 + Q}$, i.e.,
$$1 - \beta - 2 W u = (1 + Q\alpha) - V_r \le (1 + Q\alpha)\left(1 - \frac{1 + Q}{1 + M}\right) = \frac{1 + Q\alpha}{1 + M} (\rho + b s)^2 t \le (\rho + b s)^2 t =: B, \tag{E2}$$
where the last inequality holds because $0 \le Q\alpha \le Q \le M \implies \frac{1 + Q\alpha}{1 + M} \le 1$.

Set $c_2(b) := \frac{2}{1 + b^2 + \sqrt{1 + 2 b^2}}$ and $c_1(b) := (1 + b^2) c_2(b) = \frac{2(1 + b^2)}{1 + b^2 + \sqrt{1 + 2 b^2}}$. Notice $c_1(b) \ge 1$ for all $b$ (since $1 + b^2 \ge \sqrt{1 + 2b^2}$).

**Case 1: $Z \ge Q\alpha$** (this includes $\alpha = 0$ and $\alpha = 1$, since at $\alpha = 1$ PSD forces $\sigma = 0 \implies u = 0 \implies Z = Q/\beta \ge Q = Q\alpha$). Then $\ln(1 + Q\alpha) - \ln(1 + Z) \le 0$, so by (E1),
$$2 R \le \ln(1 + Q) \le Q \le t \le (1 + s^2) t \le c_1(b)(1 + s^2) t \le c_1(b)(P_1 + P_2).$$

**Case 2: $Z < Q\alpha$** (hence $0 < \alpha < 1$). Since $0 < \beta - u^2 \le 1$, we have $0 \le Z_0 := (W + u)^2 \le Z < Q\alpha$. Because $x \mapsto x - \ln(1 + x)$ is nondecreasing on $[0, \infty)$, $\ln(1 + Q\alpha) - \ln(1 + Z) \le \ln(1 + Q\alpha) - \ln(1 + Z_0) \le Q\alpha - Z_0$. Combined with $\ln(1 + Q) \le Q$, (E1) gives
$$2 R \le Q + Q\alpha - (W + u)^2 = Q - 2 W u - u^2. \tag{E3}$$
Meanwhile, PSD feasibility $(1 - \alpha)(1 - \beta) \ge \alpha u^2$ combined with (E2) gives
$$\frac{\alpha}{1 - \alpha} u^2 - 2 W u \le 1 - \beta - 2 W u \le B. \tag{E4}$$

Now set $\lambda := \left(\frac{Q}{Q + B}\right)^2 \in (0, 1]$ and $c_u := 1 + \frac{\lambda\alpha}{1 - \alpha} > 0$. Expanding directly verifies the exact sum-of-squares identity (checked to $10^{-49}$ in `code/certify_theorems.py`):
$$\left(Q + \frac{Q B}{Q + B}\right) - (Q - 2 W u - u^2) + \lambda\left(\frac{\alpha}{1 - \alpha} u^2 - 2 W u - B\right) = c_u\left(u + \frac{(1 - \lambda) W}{c_u}\right)^2 + \frac{Q(1 - \lambda)^2}{1 - (1 - \lambda)\alpha}\left(\alpha - \frac{Q + B}{2Q + B}\right)^2 \ge 0.$$
*(Verification: write $\mu = 1 - \lambda \in [0, 1)$, $c = \frac{1 - \sqrt{1-\mu}}{\mu} = \frac{Q+B}{2Q+B}$, so $\mu c^2 - 2c + 1 = 0$ and $\mu c = \frac{B}{Q+B}$. Completing the square in $u$ leaves $\frac{QB}{Q+B} - \lambda B - \frac{\mu^2 Q\alpha}{c_u} = Q(\mu c)^2 - \frac{\mu^2 Q\alpha(1-\alpha)}{1 - \mu\alpha} = \frac{Q\mu^2}{1 - \mu\alpha}(c^2(1 - \mu\alpha) - \alpha(1-\alpha)) = \frac{Q\mu^2}{1 - \mu\alpha}(\alpha - c)^2$.)*

Since $\lambda > 0$ and (E4) holds, (E3) yields
$$2 R \le Q + \frac{Q B}{Q + B}. \tag{E5}$$
Next, set $r_0 := \frac{\sqrt{1 + 2 b^2} - 1}{2} > 0$, so $1 + r_0 = \frac{1 + \sqrt{1 + 2 b^2}}{2}$, $(1 + r_0)^2 = \frac{1 + b^2 + \sqrt{1 + 2 b^2}}{2} = \frac{1}{c_2(b)}$, and $2 r_0^2 + 2 r_0 = b^2$, which gives $1 + \frac{r_0^2}{(1 + r_0)^2} = \frac{(1 + r_0)^2 + r_0^2}{(1 + r_0)^2} = \frac{1 + b^2}{(1 + r_0)^2} = (1 + b^2) c_2(b) = c_1(b)$. Expanding directly verifies the tangent-plane identity
$$c_1(b) Q + c_2(b) B - \left(Q + \frac{Q B}{Q + B}\right) = \frac{c_2(b) (B - r_0 Q)^2}{Q + B} \ge 0.$$
Finally, substituting $Q = (1 - \rho^2) t$ and $B = (\rho + b s)^2 t$ gives the identity
$$c_1(b) Q + c_2(b) B = c_2(b) t \Big[(1 + b^2)(1 - \rho^2) + (\rho + b s)^2\Big] = c_2(b) t \Big[(1 + b^2)(1 + s^2) - (b\rho - s)^2\Big] \le c_1(b)(1 + s^2) t \le c_1(b)(P_1 + P_2).$$
This proves $2 C_{\mathrm{EGN}}(1, 1, b, P_1, P_2) \le c_1(b)(P_1 + P_2)$ for all finite $P_1 > 0, P_2 \ge 0$, whence $E^*(1, 1, b) \ge \frac{2\ln 2}{c_1(b)} = \left(\frac{1}{2} + \frac{\sqrt{1 + 2 b^2}}{2(1 + b^2)}\right) \cdot 2\ln 2$.

*Tightness remark:* At the saddle point $s = b\rho$, $B = r_0 Q$ (giving $\rho^2 = \frac{r_0}{r_0 + (1+b^2)^2}$, $\kappa = b^2\rho^2$, $\alpha = \frac{1+r_0}{2+r_0}$), all inequalities in Case 2 become tight as $t \to 0^+$. At $b = 1$, $\kappa^* = \rho^{*2} = \frac{1}{5 + 4\sqrt{3}} = \frac{4\sqrt{3} - 5}{23} \approx 0.083835$, where the dropped $\max_U$ branch gives $\tilde{\lambda}_0 \approx 0.4301 > B_1 \approx 0.3353$, so Claim 6's value $\frac{2+\sqrt{3}}{4} \cdot 2\ln 2$ is the **exact** first-order optimum of the full EGN bound (including $\max_U$). For small $b$ (e.g. $b = 0.25, 0.5$), $\tilde{\lambda}_0 < B_1$ at the Branch-1 saddle point, so the full EGN bound is slightly tighter still, while Claim 6 remains an exact non-asymptotic bound beating cutset for all $b > 0$. $\blacksquare$

### 7. Proof of the Equal-Power Bound at Unit Gains ($P_1 = P_2 = P > 0$)

Specialize the proof of Claim 6 to $b = 1$ and $P_1' \le P$, $P_2' \le P$. In Case 1 ($Z \ge Q\alpha$), $2 R \le Q \le P_1' \le P < \frac{8}{3\sqrt{3}} P$. In Case 2 ($Z < Q\alpha$), (E5) gives $2 R \le f(Q, B) := Q + \frac{Q B}{Q + B}$. Notice $f$ is nondecreasing in both $Q \ge 0$ and $B \ge 0$ (since $\partial_Q f = 1 + \frac{B^2}{(Q+B)^2} > 0$ and $\partial_B f = \frac{Q^2}{(Q+B)^2} \ge 0$). Put $r := |\rho| \in [0, 1]$; then $Q = (1 - r^2) P_1' \le (1 - r^2) P$ and $B = (\rho\sqrt{P_1'} + \sqrt{P_2'})^2 \le (r\sqrt{P} + \sqrt{P})^2 = (1 + r)^2 P$. Therefore, with $u := 1 + r \in [1, 2]$,
$$2 R \le f\big((1 - r^2) P,\; (1 + r)^2 P\big) = P \cdot \frac{(1 - r^2)(3 + r)}{2} = P \cdot \frac{4 u - u^3}{2} = \frac{8}{3\sqrt{3}} P - \frac{P}{2}\left(u - \frac{2}{\sqrt{3}}\right)^2\left(u + \frac{4}{\sqrt{3}}\right) \le \frac{8}{3\sqrt{3}} P.$$
Converting nats to bits divides by $2\ln 2$, giving $C_{\mathrm{bits}}(1, 1, 1, P, P) \le \frac{4}{3\sqrt{3}\ln 2} P$ for every $P > 0$. $\blacksquare$

## Verification

All claims and numerical certificates were independently verified by running the standalone script `attempts/gaussian-relay-channel-capacity/code/certify_theorems.py` (`.venv/bin/python`, `numpy 2.5.1`, `mpmath 1.4.1`, runtime $\approx 2$ seconds on one core):

- **Section 1A:** Stress-tested Claim 2's matrix inequality across $10{,}000$ random $(k, g_{12}, g_{13}, g_{23}, D, \Sigma)$ instances ($k \in \{1, 2, 3, 4, 5, 8, 12, 20\}$, arbitrary ranks and signs): $\max(\text{LHS} - \text{RHS}) = -7.60 \times 10^{-18} \le 0$.
- **Section 1B:** Interval-certified (50-digit `mpmath.iv`, using the exact operator inequality $(I + b^2 D D^T)^{-1} \succeq I - b^2 D D^T$) explicit rank-1 constructions beating $2\ln 2$ at $a = 1$:
  - $k = 25, b = 1.05 > \sqrt{25/24} \approx 1.0206$: $E/(2\ln 2) \le 0.999843167605 < 1$;
  - $k = 60, b = 1.02 > \sqrt{60/59} \approx 1.0084$: $E/(2\ln 2) \le 0.999968473500 < 1$;
  - $k = 120, b = 1.01 > \sqrt{120/119} \approx 1.0042$: $E/(2\ln 2) \le 0.999992516343 < 1$.
- **Section 1C:** Certified the exact global bounds on $c(\theta)$ in 50-digit `mpmath.iv` via analytic unimodality ($h'(u)$ quadratic) for all $\gamma \in \{1.01, 1.05, 1.1, 1.2, 1.5, 2, 3, 5\}$, certifying $E^*(2, 1, 1) \le 0.625 \cdot 2\ln 2 < 0.78701736 \cdot 2\ln 2 \le E^*_{\mathrm{lin}}(2, 1, 1)$.
- **Section 2A:** Verified all three sum-of-squares identities in Claim 6 to 50 digits over 500 random points ($\max|\text{err}| \le 6.8 \times 10^{-49}$).
- **Section 2B:** Stress-tested Claim 6 and Claim 7 against the unmodified `exact_terms()` implementation from `code/egn_lowsnr.py` across $75{,}000$ random finite-power points for $b \in \{0.25, 0.5, 1, 2, 5\}$ and $20{,}000$ equal-power points at $b = 1$, and verified exact first-order tightness at the saddle point at $t = 10^{-7}$ (e.g., at $b = 1$, $2 R / ((1+\kappa^*) t) = 1.07179672$ vs. $4(2-\sqrt{3}) = 1.07179677$).
- **Section 3:** Cross-checked the decode-and-forward values against EMZ Table II.

**What is and is not certified:** Claims 1–3 and 5(a) are 100% self-contained unconditional proofs; Claim 5(b) is additionally `mpmath.iv`-certified; Claims 4 and 5(c) cite standard AWGN/DF coding theorems for the achievability direction; Claims 6 and 7 are 100% rigorous modulo El Gamal–Gohari–Nair (2022) Corollary 1 and Theorem 2 / Lemma 7. Not yet independently reviewed or formalized in Lean 4 (though Claims 1–3 are elementary and well-suited for Lean formalization).

## Dead ends

1. **All-eigenvalue bound $\sum_{i=1}^k (\ln \mu_i + \frac{1}{\mu_i} - 1) = \ln\det M(D) + \mathrm{Tr}(M(D)^{-1}) - k$.** While $\phi(\mu) \le \ln\mu + \frac{1}{\mu} - 1$ for all $\mu > 0$ and the small-$D$ expansion matches $\mathrm{Tr}(D D^T)$ to $O(\|D\|^2)$, the $1/\mu_i$ terms for eigenvalues $\mu_i \ll 1$ blow up at finite $\|D\|_F$ (margin $\mathrm{Tr}(D D^T) - \sum \psi(\mu_i)$ drops to $-1.29 \times 10^9$ at $k = 20$). *Resolution:* Pass from $M = B^T B$ to $A^T A$ via Weyl monotonicity and bound $\phi(t_i)$ by $t_i - 1 - \ln t_i$ (or the sharp $\frac{k-1}{k}$ version), which remains bounded as $t_i \to 0^+$.
2. **Frobenius perturbation bound $\frac{1}{2}\|M(D) - I\|_F^2 = \frac{1}{2}\sum_{i=1}^k (\mu_i - 1)^2$.** Again matches $\mathrm{Tr}(D D^T)$ at $O(\|D\|^2)$ because $\mathrm{Tr}(D^2) = 0$, and holds at $k = 2$, but fails at $k \ge 3$ (margin $-3.19 \times 10^{-4}$ at $k = 5$) because eigenvalues $\mu_i < 1$ contribute positively to $\|M - I\|_F^2$ while contributing $0$ to $\sum \phi(\mu_i)$.
3. **Induction on block length $k$ via the chain rule $I(X^{k+1}; Y_{k+1} \mid Y^k)$.** Writing $D_{k+1} = \begin{psmallmatrix} D_k & 0 \\ d^T & 0 \end{psmallmatrix}$, the step-$(k+1)$ rate increment can exceed the step-$(k+1)$ energy increment $\mathbb{E}[X_{k+1}^2 + X_{r,k+1}^2]$ by up to a factor of $2$ via coherent beamforming, because $X_{k+1}$ correlates with $a d^T X^k$ using energy already paid in steps $1, \dots, k$. Thus a per-step invariant cannot close without carrying a global state matrix.
4. **Block-length-2 nonlinear on-off keying (flash signaling) with threshold relaying at $a = b = 1$.** With $X_1 \in \{0, A\}$ (prob $p$), $X_2 = c X_1$, and $X_{r,2} = d \mathbf{1}_{Y_{r,1} > \tau}$, naive high-SNR intuition suggests signal separation $D^2 = A^2 + (c A + d)^2 > (1+c^2)A^2 + d^2 = E_{\mathrm{fire}}$. The obstruction is relay false alarms when $X_1 = 0$: capacity-per-unit-cost $I \approx \frac{p}{2} D^2$ requires $p \ll e^{-D^2/2}$, whereas avoiding false-alarm energy blowup requires $e^{-\tau^2/2} \ll p$, forcing $\tau > D > A$ and exponentially killing detection probability. Clean 50-node Gauss–Hermite optimization over $(p, A, c, d, \tau)$ collapses to the silent relay ($d = 0$, $E/(2\ln 2) \ge 1$).
5. **3D `mpmath.iv` branch-and-bound over $(\kappa, \rho, \alpha)$ for EGN.** Initially planned to certify $E^*(1,1,1) \ge 0.933 \cdot 2\ln 2$ via a finite-$t$ perturbation bound plus 3D interval bisection. Abandoned once the exact cancellation in $2 R$, the change of variables $u = \sigma\sqrt{\beta}$, and the two sum-of-squares identities reduced the entire proof to exact closed-form algebra valid at all finite powers.

## Novelty check

- **Literature consulted:** El Gamal–Mohseni–Zahedi (2006, full problem summary and Table II / Sec. V), Kosut–Effros–Langberg (ISIT 2024, arXiv:2401.15495), El Gamal–Gohari–Nair (2022, arXiv:2101.11139), plus web searches for `"2 + sqrt(3)" "relay channel" "energy per bit"`, `"linear relaying" "direct transmission" "ab <= 1" OR "g12 g23"`, and `"8/(3 sqrt(3))" "relay channel"`.
- **Why these results appear new:**
  - `problems/gaussian-relay-channel-capacity.md` explicitly records that no non-trivial lower bound on $E^*_{\mathrm{lin}}$ valid for all block lengths was known beyond general converses (EMZ's second open problem), and that whether $E^*_{\mathrm{lin}}(1,1,1) < 2\ln 2$ was open (noting $k = 12$ beat $2\ln 2$ down to $b = 1.05$ in `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md`). Claims 1–5 completely resolve $E^*_{\mathrm{lin}}(1,1,1) = 2\ln 2$, give the exact phase boundary $|g_{12} g_{23}| \le g_{13}^2$ and finite-$k$ threshold $\frac{k}{k-1}$, and provide the first general all-block-length lower bounds on $E^*_{\mathrm{lin}}$.
  - EGN (2022) do not analyze low SNR or minimum energy per bit; KEL (2024) still use only the 2006 cutset lower bound $E_{\mathrm{CS}}$. Claims 6 and 7 turn the heuristic numerical observation of `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md` into an exact, non-asymptotic closed-form theorem for all $b > 0$ and all finite powers $(P_1, P_2)$.

## References

- Prior attempts consulted:
  - `attempts/gaussian-relay-channel-capacity/2026-11-26-claude-opus-5-5-time-sharing-catalog-error.md` (verified).
  - `attempts/gaussian-relay-channel-capacity/2026-11-27-claude-opus-5-5-egn-low-snr-slope.md` (unverified; Claims 2, 5, 6, 7 directly extended/resolved here; `code/egn_lowsnr.py` used for cross-validation).
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory*, vol. 25, no. 5, pp. 572–584, 1979.
- A. El Gamal, M. Mohseni, and S. Zahedi, "Bounds on capacity and minimum energy-per-bit for AWGN relay channels," *IEEE Trans. Inf. Theory*, vol. 52, no. 4, pp. 1545–1561, 2006.
- A. El Gamal, A. Gohari, and C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," *IEEE Trans. Inf. Theory*, vol. 68, no. 7, pp. 4247–4263, 2022; arXiv:2101.11139.
- O. Kosut, M. Effros, and M. Langberg, "Nobody expects a differential equation: minimum energy-per-bit for the Gaussian relay channel with rank-1 linear relaying," *Proc. IEEE ISIT*, 2024; arXiv:2401.15495.
