---
problem: kissing-number-high-dim
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We develop an **iterated Delsarte–Schur method** for high-dimensional spherical codes and establish five theorems illuminating both the upper-bound and lower-bound obstructions of Problem #54 (`kissing-number-high-dim`). First, via an elementary monotone Riccati contraction on the Gegenbauer three-term recurrence, we derive an exact two-term closed-form formula $\Phi(\alpha, u)$ for the exponential off-diagonal growth of the Levenshtein–Kabatiansky extremal polynomial on $[\alpha, 1]$, interpolating analytically between the Chabauty–Shannon–Wyner (CSW) exponent at $u = \alpha$ and the Kabatiansky–Levenshtein (KL) exponent at $u = 1$. Second, we deduce a universal pairwise-distribution necessity for unrestricted kissing codes beating CSW and an explicit band-gap upper bound $R_{\mathrm{band}}(\alpha, \beta)$ that strictly beats the classical KL constant $0.400944\ldots$ for every gap $(\alpha, \beta)$ with $\alpha \le 0.29017$ (and drops below CSW for wide gaps such as $(0, 0.49)$). Third, we prove a non-asymptotic polynomial upper bound $|C| \le K(s)\, d^{1/s + 2}$ (explicitly $|C| \le \frac{1}{3}d^4 + \frac{1}{2}d^3 - \frac{1}{3}d^2 - \frac{1}{2}d$ at $s = 1/2$) for any spherical code with off-diagonal inner products in $[-1, 0] \cup \{s\}$ (arbitrary continuous nonpositive inner products), and a **Zero-Rate Theorem** $\lim_{d\to\infty} \frac{1}{d}\log_2 |C_d| = 0$ for $[-1, 0] \cup S_+$ with any finite positive set $S_+ \subset (0, 1)$. Fourth, iterating the Delsarte–Schur recursion yields an optimal-stopping upper bound $R_{\mathrm{IDS}}(\alpha)$ for kissing codes with inner products in $[-1, \alpha] \cup \{1/2\}$ that coincides identically with $f_{\mathrm{KL}}(\arccos \alpha)$ up to $\alpha_{\mathrm{match}} = 0.4496244793\ldots$, **strictly rules out reaching even the CSW rate** $\log_2(2/\sqrt{3}) \approx 0.207519$ for all $\alpha < \alpha_{\mathrm{CSW}} = 0.3432502606\ldots$ (including Leech-type $\alpha = 1/4$ at $0.121095$ and $\alpha = 1/3$ at $0.197372$), and strictly beats the classical KL bound $0.400944\ldots$ up to $\alpha_{\mathrm{KL}} = 0.4802979065\ldots$. Fifth, on the lower-bound side, we extend the product-constellation barrier of `2026-12-02-codex-open-codes.md` via Lagrange–Sinkhorn duality and Jensen's inequality to arbitrary weighted heterogeneous constant-composition product ensembles.

## Approach

Resolving the frozen statement ($\limsup_{d\to\infty} \frac{1}{d}\log_2 \tau(d) > \log_2(2/\sqrt{3})$) directly remains open: neither existing probabilistic/graph-packing lower bounds (analyzed in `2026-12-03-codex-wave-kissing.md`, `2026-12-03-codex-attack-kissing.md`, and `2026-12-03-codex-scheduled.md`) nor product-constellation constructions (`2026-12-02-codex-open-codes.md`) breach $2/\sqrt{3}$, while classical 2-point Delsarte linear programming stalls at the Levenshtein-angle upper exponent $0.4009442331\ldots$ (`2026-12-06-claude-opus-5-5-kl-exponent-check.md`).

Instead of treating the kissing threshold $\langle x, y \rangle \le 1/2$ solely through a single 2-point polynomial forced to be nonpositive on all of $[-1, 1/2]$, we apply a Levenshtein–Kabatiansky polynomial $F_{\alpha, d}$ that is nonpositive only on $[-1, \alpha]$ ($\alpha < 1/2$) and control the remaining mass in $(\alpha, 1/2]$ by **Schur-complement spherical slicing**: projecting $\{y \in C : \langle x, y \rangle = s\}$ onto $x^\perp \cap S^{d-1} \cong S^{d-2}$ maps inner products by $u \mapsto (u - s^2)/(1 - s^2)$, strictly contracting the continuous part $[-1, \alpha]$ toward $(-\infty, 0]$ in finitely many steps while contracting the top shell along $s_j = 1/(j+2)$. Evaluating the exact off-diagonal growth of $F_{\alpha, d}$ on $[\alpha, 1]$ turns this recursion into sharp closed-form asymptotic and non-asymptotic bounds.

## Claims

Throughout, logarithms are base $2$ unless written $\ln$; $S^{d-1} \subset \mathbb{R}^d$ carries normalized surface measure $\sigma_d$; $f_{\mathrm{KL}}(\phi) := \frac{1+\sin\phi}{2\sin\phi}\log_2\frac{1+\sin\phi}{2\sin\phi} - \frac{1-\sin\phi}{2\sin\phi}\log_2\frac{1-\sin\phi}{2\sin\phi}$ is the direct Kabatiansky–Levenshtein exponent; $f_{\mathrm{KL}}^{\mathrm{opt}}(\theta) := \min_{\phi \in [\theta, \pi/2]} [f_{\mathrm{KL}}(\phi) + \frac{1}{2}\log_2\frac{1-\cos\phi}{1-\cos\theta}]$ is the classical optimized KL exponent ($f_{\mathrm{KL}}^{\mathrm{opt}}(\pi/3) = \frac{1}{2} - c^* = 0.4009442331\ldots$ at $\theta^* = 62.997418^\circ$); and $R_{\mathrm{CSW}} := \log_2(2/\sqrt{3}) \approx 0.2075187496$. For $0 < \alpha \le u \le 1$, define
$$
\Phi(\alpha, u) := \frac{1}{\sqrt{1 - \alpha^2}} \log_2\!\left(\frac{u + \sqrt{u^2 - \alpha^2}}{\alpha}\right) - \log_2\!\left(\frac{u\sqrt{1 - \alpha^2} + \sqrt{u^2 - \alpha^2}}{\alpha}\right).
$$

1. **[proved]** *(Closed-form off-diagonal growth of the Levenshtein–Kabatiansky polynomial via Riccati contraction.)* For $d \ge 3$ and $k \ge 1$, let $Q_j(u) = P_j^{(d)}(u)$ be the normalized Gegenbauer polynomials ($Q_j(1) = 1$) with $m_j = \frac{2j+d-2}{d-2}\binom{j+d-3}{j}$ and $a_j = \frac{j+d-2}{2j+d-2}$, and let $t = t_k^{(d)} \in (t_{1,k}^{(d)}, t_{1,k+1}^{(d)})$ be a root of $Q_k(t) + Q_{k+1}(t) = 0$. Define
   $$
   F_{k, d}(u) := (u - t)\left(\sum_{j=0}^k m_j Q_j(t) Q_j(u)\right)^2.
   $$
   Then $F_{k, d}(\langle x, y \rangle)$ is a positive-definite zonal kernel on $S^{d-1}$ with $F_{k, d}(u) \le 0$ for all $u \in [-1, t]$, spherical mean $f_0 = m_k a_k Q_k(t)^2 > 0$, and exact ratio
   $$
   \frac{F_{k, d}(u)}{f_0} = \frac{m_k a_k}{u - t}\left(Q_k(u) + Q_{k+1}(u)\right)^2 \qquad (u \in (t, 1]).
   $$
   Moreover, for any fixed $\alpha \in (0, 1)$, setting $\rho(\alpha) := \frac{1 - \sqrt{1 - \alpha^2}}{2\sqrt{1 - \alpha^2}}$ and $k_d := \lfloor \rho(\alpha)(d - 2) \rfloor$, we have $\lim_{d\to\infty} t_{k_d}^{(d)} = \alpha$, and for every $u \in (\alpha, 1]$,
   $$
   \frac{1}{d}\log_2 \frac{F_{k_d, d}(u)}{f_0} = \Phi(\alpha, u) + O_{\alpha, u}\!\left(\frac{\log d}{d}\right).
   $$
   The function $\Phi(\alpha, u)$ is strictly increasing in $u \in [\alpha, 1]$ with $\Phi(\alpha, \alpha) = -\frac{1}{2}\log_2(1 - \alpha^2) = R_{\mathrm{CSW}}(\arccos \alpha)$ and $\Phi(\alpha, 1) = f_{\mathrm{KL}}(\arccos \alpha)$.

2. **[proved]** *(Universal pairwise-distribution necessity for unrestricted kissing codes and band-gap upper bound.)* Let $C_d \subset S^{d-1}$ be any sequence of kissing codes ($\langle x, y \rangle \le 1/2$ for distinct $x, y \in C_d$), and let $\nu_{C_d}^{\mathrm{off}}$ be the uniform distribution of $\langle X, Y \rangle$ over distinct ordered pairs $(X, Y) \in C_d \times C_d$.
   - **(a) Pairwise band concentration:** For every $\alpha \in (0, 1/2)$ with $f_{\mathrm{KL}}(\arccos \alpha) < \liminf_{d\to\infty} \frac{1}{d}\log_2 |C_d|$,
     $$
     \liminf_{d\to\infty} \frac{1}{d}\log_2 \nu_{C_d}^{\mathrm{off}}\!\left([\alpha, 1/2]\right) \ge -\Phi(\alpha, 1/2).
     $$
     In particular, if $C_d$ strictly beats CSW ($\liminf_{d\to\infty} \frac{1}{d}\log_2 |C_d| > R_{\mathrm{CSW}}$), then with $\alpha_{\mathrm{CSW}} = 0.3432502606\ldots$ (the unique root of $f_{\mathrm{KL}}(\arccos \alpha) = R_{\mathrm{CSW}}$, corresponding to $69.924978^\circ$),
     $$
     \liminf_{d\to\infty} \frac{1}{d}\log_2 \nu_{C_d}^{\mathrm{off}}\!\left([\alpha_{\mathrm{CSW}}, 1/2]\right) \ge -\Phi(\alpha_{\mathrm{CSW}}, 1/2) = -0.1377644665\ldots,
     $$
     which exceeds the uniform-sphere kissing-cap exponent $-R_{\mathrm{CSW}} = -0.2075187496\ldots$ by $+0.0697542831\ldots$ bits per dimension.
   - **(b) Band-gap upper bound:** If $C_d$ avoids an open inner-product band $(\alpha, \beta)$ with $0 \le \alpha < \beta \le 1/2$ (i.e., all off-diagonal inner products lie in $[-1, \alpha] \cup [\beta, 1/2]$), then
     $$
     \limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le R_{\mathrm{band}}(\alpha, \beta) := \max\!\left\{ f_{\mathrm{KL}}(\arccos \alpha),\; \max_{s \in [\beta, 1/2]} \left[\Phi(\alpha, s) + f_{\mathrm{KL}}^{\mathrm{opt}}\!\left(\arccos\frac{1/2 - s^2}{1 - s^2}\right)\right] \right\},
     $$
     where $f_{\mathrm{KL}}(\pi/2) = \Phi(0, s) = 0$. In the limit $\beta \downarrow \alpha \le 0.29017\ldots$, $R_{\mathrm{band}}(\alpha, \alpha^+) = f_{\mathrm{KL}}^{\mathrm{opt}}(\pi/3) = 0.4009442331\ldots$ identically; for every gap $(\alpha, \beta)$ with $\alpha < \beta$ and $\alpha \le 0.29017$, $R_{\mathrm{band}}(\alpha, \beta)$ strictly beats $0.4009442331\ldots$ (for instance, $R_{\mathrm{band}}(0, 0.49) = 0.206246 < R_{\mathrm{CSW}}$).

3. **[proved]** *(Non-asymptotic polynomial bound for $[-1, 0] \cup \{s\}$ and Zero-Rate Theorem for $[-1, 0] \cup S_+$.)*
   - **(a) Single positive inner product:** Fix $s \in (0, 1)$. Every spherical code $C \subset S^{d-1}$ ($d \ge 2$) with all off-diagonal inner products in $[-1, 0] \cup \{s\}$ satisfies $|C| \le K(s)\, d^{1/s + 2}$ (and $|C| \le K'(s)\, d^2$ if $s > 1/2$). Explicitly, at the kissing inner product $s = 1/2$,
     $$
     |C| \le \frac{1}{3} d^4 + \frac{1}{2} d^3 - \frac{1}{3} d^2 - \frac{1}{2} d \qquad \text{for all } d \ge 2.
     $$
   - **(b) Arbitrarily many fixed positive inner products (Zero-Rate Theorem):** Fix any finite set $S_+ = \{s_1, \dots, s_r\} \subset (0, 1)$ (of arbitrary cardinality $r \ge 0$). Every sequence of spherical codes $C_d \subset S^{d-1}$ whose off-diagonal inner products lie in $[-1, 0] \cup S_+$ (allowing arbitrary continuous negative inner products) satisfies
     $$
     \lim_{d\to\infty} \frac{1}{d}\log_2 |C_d| = 0.
     $$

4. **[proved]** *(Iterated Delsarte–Schur upper bound for gap-separated kissing codes $[-1, \alpha] \cup \{1/2\}$.)* Fix $\alpha \in [0, 1/2)$ and let $C_d \subset S^{d-1}$ be any sequence of kissing codes with off-diagonal inner products in $[-1, \alpha] \cup \{1/2\}$. Define the exact Schur orbit
   $$
   s_j := \frac{1}{j + 2}, \qquad \alpha_j := \frac{1 - (j + 1)(1 - 2\alpha)}{j + 2}, \qquad J := \left\lceil \frac{1}{1 - 2\alpha} \right\rceil - 1,
   $$
   so that $\alpha_j > 0$ for $0 \le j < J$ and $\alpha_J \le 0$. Define the optimal-stopping iterated Delsarte–Schur bound
   $$
   R_{\mathrm{IDS}}(\alpha) := \min_{0 \le m \le J} \max\!\left( \left\{ f_{\mathrm{KL}}(\arccos \alpha_j) + \sum_{i=0}^{j-1} \Phi(\alpha_i, s_i) : 0 \le j < m \right\} \cup \left\{ \sum_{i=0}^{m-1} \Phi(\alpha_i, s_i) + B_m \right\} \right),
   $$
   where $B_J := 0$ and $B_m := f_{\mathrm{KL}}^{\mathrm{opt}}(\arccos s_m)$ for $m < J$. Then:
   - **(a)** $\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le R_{\mathrm{IDS}}(\alpha)$.
   - **(b) Exact KL-matching phase:** For every $\alpha \in [0, \alpha_{\mathrm{match}}]$ with $\alpha_{\mathrm{match}} = 0.4496244793\ldots$ ($\arccos \alpha_{\mathrm{match}} = 63.280407^\circ$), $R_{\mathrm{IDS}}(\alpha) = f_{\mathrm{KL}}(\arccos \alpha)$ identically: adding the entire kissing shell $\{1/2\}$ on top of $[-1, \alpha]$ incurs zero asymptotic increase in the KL upper bound.
   - **(c) Impossibility of reaching CSW:** For every $\alpha \in [0, \alpha_{\mathrm{CSW}})$ ($\alpha_{\mathrm{CSW}} = 0.3432502606\ldots$), $\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le f_{\mathrm{KL}}(\arccos \alpha) < R_{\mathrm{CSW}}$. In particular, Leech-type gap codes ($\alpha = 1/4$) satisfy $\le 0.12109457\ldots$, and $\alpha = 1/3$ gap codes satisfy $\le 0.19737189\ldots$ — both strictly below CSW.
   - **(d) Improvement over classical KL:** For every $\alpha \in [0, \alpha_{\mathrm{KL}})$ with $\alpha_{\mathrm{KL}} = 0.4802979065\ldots$ ($\arccos \alpha_{\mathrm{KL}} = 61.295139^\circ$), $R_{\mathrm{IDS}}(\alpha) < f_{\mathrm{KL}}^{\mathrm{opt}}(\pi/3) = 0.4009442331\ldots$.
   - **(e)** More generally, for any $\alpha \in [0, 1)$ and any finite set $S_+ \subset (\alpha, 1)$, the same Schur orbit drives $\alpha$ to $\le 0$ in finitely many steps along every branch, terminating via Claim 3(b) to give a finite explicit upper bound.

5. **[proved]** *(Weighted heterogeneous constant-composition product barrier — extending `2026-12-02-codex-open-codes.md`.)* Fix finite spherical constellations $\mathcal{A}_1 \subset S^{m_1 - 1}, \dots, \mathcal{A}_k \subset S^{m_k - 1}$, rational block proportions $\lambda_1, \dots, \lambda_k > 0$ ($\sum_{r=1}^k \lambda_r = 1$), target empirical distributions $\mu_r$ on $\mathcal{A}_r$ (with rational weights), and positive energy weights $w_1, \dots, w_k > 0$ with $\sum_{r=1}^k \lambda_r w_r = 1$. Let $\bar{m} := \sum_{r=1}^k \lambda_r m_r$, and for $N$ along multiples of the common denominator of $\{\lambda_r, \lambda_r \mu_r(a)\}$, embed the product type class $\mathcal{T}_N := \prod_{r=1}^k \mathcal{T}_{\lambda_r N}(\mu_r)$ into $S^{\bar{m}N - 1}$ via $x \mapsto (\sqrt{w_r/N}\, x_{r, j})_{r, j}$. Then for every $s \in (0, 1)$ and independent $X, Y \sim \mathrm{Unif}(\mathcal{T}_N)$,
   $$
   \lim_{N\to\infty} -\frac{1}{\bar{m} N} \log_2 \Pr\!\left[\langle X, Y \rangle > s\right] \le -\frac{1}{2}\log_2(1 - s^2).
   $$
   At $s = 1/2$, no weighted heterogeneous constant-composition product ensemble can exceed the CSW exponent $R_{\mathrm{CSW}} = \log_2(2/\sqrt{3})$ via reciprocal-average-conflict packing.

## Details

### Proof of Claim 1

**Algebraic structure of $F_{k, d}$.** Let $Q_j(u) = P_j^{(d)}(u)$ ($d \ge 3$) be the Gegenbauer polynomials normalized by $Q_j(1) = 1$, orthogonal on $[-1, 1]$ with respect to the spherical inner-product law $\sigma_d(du) = \gamma_d (1 - u^2)^{(d-3)/2}\,du$ with squared norms $\|Q_j\|_{L^2(\sigma_d)}^2 = 1/m_j$, where $m_j = \dim \mathcal{H}_j(S^{d-1}) = \frac{2j+d-2}{d-2}\binom{j+d-3}{j}$. They satisfy the three-term recurrence
$$
u Q_j(u) = a_j Q_{j+1}(u) + b_j Q_{j-1}(u), \qquad a_j = \frac{j+d-2}{2j+d-2},\quad b_j = \frac{j}{2j+d-2},
$$
with $Q_0 \equiv 1$, $Q_1(u) = u$, and $m_j a_j = m_{j+1} b_{j+1}$. Multiplying $S(u) := \sum_{j=0}^k m_j Q_j(t) Q_j(u)$ by $(u - t)$ telescopes via $m_j b_j = m_{j-1} a_{j-1}$ to the Christoffel–Darboux identity
$$
(u - t) S(u) = m_k a_k \left(Q_k(t) Q_{k+1}(u) - Q_{k+1}(t) Q_k(u)\right).
$$

By interlacing of roots of orthogonal polynomials, the largest roots satisfy $t_{1, k}^{(d)} < t_{1, k+1}^{(d)} < 1$, with $Q_k(t_{1, k}^{(d)}) + Q_{k+1}(t_{1, k}^{(d)}) = Q_{k+1}(t_{1, k}^{(d)}) < 0$ and $Q_k(t_{1, k+1}^{(d)}) + Q_{k+1}(t_{1, k+1}^{(d)}) = Q_k(t_{1, k+1}^{(d)}) > 0$. By the intermediate value theorem, there exists $t = t_k^{(d)} \in (t_{1, k}^{(d)}, t_{1, k+1}^{(d)})$ with $Q_k(t) + Q_{k+1}(t) = 0$. For this $t$, we have $Q_j(t) > 0$ for all $0 \le j \le k$ and $-Q_{k+1}(t) = Q_k(t) > 0$.

Now define $F_{k, d}(u) := (u - t) S(u)^2$. Immediately $F_{k, d}(u) \le 0$ for all $u \in [-1, t]$. Using Christoffel–Darboux and $-Q_{k+1}(t) = Q_k(t)$,
$$
F_{k, d}(u) = m_k a_k Q_k(t)\left(Q_{k+1}(u) + Q_k(u)\right) \sum_{j=0}^k m_j Q_j(t) Q_j(u).
$$
Each zonal kernel $Q_i(\langle x, y \rangle) = m_i^{-1}\sum_{r=1}^{m_i} Y_{i,r}(x) Y_{i,r}(y)$ is positive semidefinite on $S^{d-1}$, so every product $Q_i(\langle x, y \rangle) Q_j(\langle x, y \rangle)$ is positive semidefinite by Schur's product theorem. Since every scalar coefficient $m_k a_k Q_k(t) m_j Q_j(t)$ is strictly positive, $F_{k, d}(\langle x, y \rangle)$ is a positive-definite zonal kernel on $S^{d-1}$. By orthogonality of $\{Q_j\}$, its spherical average is
$$
f_0 := \int_{-1}^1 F_{k, d}(u)\,d\sigma_d(u) = m_k a_k Q_k(t) \cdot m_k Q_k(t) \cdot \frac{1}{m_k} = m_k a_k Q_k(t)^2 > 0.
$$
For $u \in (t, 1]$, substituting $S(u) = m_k a_k Q_k(t) (Q_{k+1}(u) + Q_k(u)) / (u - t)$ yields
$$
\frac{F_{k, d}(u)}{f_0} = \frac{(u - t) S(u)^2}{m_k a_k Q_k(t)^2} = \frac{m_k a_k}{u - t}\left(Q_k(u) + Q_{k+1}(u)\right)^2.
$$
By positive definiteness and $O(d)$-invariance of $F_{k, d}$, for any probability measure $P$ on $S^{d-1}$ with $\nu := P - \sigma_d$,
$$
0 \le \iint F_{k, d}(\langle x, y \rangle)\,d\nu(x)\,d\nu(y) = \iint F_{k, d}(\langle x, y \rangle)\,dP(x)\,dP(y) - f_0,
$$
giving Delsarte's inequality $\frac{1}{|C|^2}\sum_{x, y \in C} F_{k, d}(\langle x, y \rangle) \ge f_0$ for every finite $C \subset S^{d-1}$.

**Monotone Riccati contraction and root asymptotics.** Fix $u \in (0, 1)$ and $\rho > 0$ with $u > \frac{2\sqrt{\rho(\rho+1)}}{2\rho+1}$, i.e., $(2\rho+1)\sqrt{1 - u^2} < 1$. For $x \in [0, \rho]$, set $w(x) := \sqrt{1 - (1 - u^2)(2x + 1)^2} > 0$ and define the quadratic roots of $\frac{x+1}{2x+1} r + \frac{x}{2x+1} r^{-1} = u$:
$$
r_\pm(x, u) := \frac{(2x + 1) u \pm w(x)}{2(x + 1)}.
$$
Notice $r_+(x, u) r_-(x, u) = \frac{x}{x + 1}$, $r_+(0, u) = u$, and $0 \le r_-(x, u) < r_+(x, u)$. Writing $z = 2x + 1$ and $N(z) = z u + \sqrt{1 - (1 - u^2)z^2}$, we have $r_+(x, u) = N(z)/(z + 1)$. Differentiating and using $(z u)^2 - w^2 = z^2 - 1$ and $u^2 - w^2 = (1 - u^2)(z^2 - 1)$ gives
$$
\frac{d}{dx} \ln r_+(x, u) = 2 \left(\frac{N'(z)}{N(z)} - \frac{1}{z + 1}\right) = -\frac{2(u - w(x))}{(z^2 - 1) w(x)} = -\frac{2(1 - u^2)}{w(x)(u + w(x))} < 0.
$$
Thus $r_+(x, u)$ is smooth and strictly decreasing on $[0, \rho]$ with bounded derivative $|r_+'(x, u)| \le L := \frac{2 u (1 - u^2)}{w(\rho)(u + w(\rho))}$.

Now let $d \ge 3$, $k \le \rho(d - 2)$, and $x_j := \frac{j}{d - 2} \in [0, \rho]$ for $0 \le j \le k$. Then $a_j = \frac{x_j + 1}{2x_j + 1}$ and $b_j = \frac{x_j}{2x_j + 1}$ exactly, so $r_+(x_j, u)$ is a fixed point of the strictly increasing map $T_j(r) := (u - b_j / r)/a_j$. Set $r_j := Q_{j+1}(u)/Q_j(u)$ with $r_0 = u = r_+(x_0, u)$. By induction on $j$: if $r_{j-1} \ge r_+(x_{j-1}, u)$, then since $r_+$ is decreasing, $r_{j-1} > r_+(x_j, u) > 0$, whence
$$
r_j = T_j(r_{j-1}) \ge T_j(r_+(x_j, u)) = r_+(x_j, u) > 0.
$$
In particular, $Q_j(u) > 0$ for all $0 \le j \le k + 1$, which immediately proves the upper root bound $t_{1, k+1}^{(d)} < u$ whenever $u > \frac{2\sqrt{\rho(\rho+1)}}{2\rho+1}$. For the matching lower root bound, $t_{1, k}^{(d)}$ is the largest eigenvalue of the $k \times k$ symmetric tridiagonal Jacobi matrix $J_k$ with off-diagonal entries $c_j = \sqrt{a_{j-1} b_j} = \sqrt{\frac{(j + d - 3) j}{(2j + d - 4)(2j + d - 2)}}$ ($1 \le j \le k - 1$). Testing $J_k$ on the indicator vector $v$ of the last $L_k = \lfloor \sqrt{k} \rfloor$ coordinates gives
$$
t_{1, k}^{(d)} \ge \frac{v^T J_k v}{\|v\|^2} = \frac{2}{L_k} \sum_{j = k - L_k + 1}^{k - 1} c_j \ge 2\left(1 - \frac{1}{L_k}\right) \min_{j \ge k - L_k} c_j \;\xrightarrow{d \to \infty}\; \frac{2\sqrt{\rho(\rho + 1)}}{2\rho + 1}.
$$
Since $t_{1, k}^{(d)} < t_k^{(d)} < t_{1, k+1}^{(d)}$ and $\frac{2\sqrt{\rho(\alpha)(\rho(\alpha)+1)}}{2\rho(\alpha)+1} = \alpha$, we obtain $\lim_{d\to\infty} t_{k_d}^{(d)} = \alpha$.

To upper-bound $e_j := r_j - r_+(x_j, u) \ge 0$, note $r_+(x_j, u) r_-(x_j, u) = b_j / a_j$, so
$$
e_j = T_j(r_{j-1}) - T_j(r_+(x_j, u)) = \frac{b_j}{a_j r_{j-1} r_+(x_j, u)}\left(r_{j-1} - r_+(x_j, u)\right) \le \frac{r_-(x_j, u)}{r_+(x_j, u)}\left(e_{j-1} + \frac{L}{d - 2}\right).
$$
Since $\kappa := \max_{x \in [0, \rho]} \frac{r_-(x, u)}{r_+(x, u)} = \frac{r_-(\rho, u)}{r_+(\rho, u)} < 1$ and $e_0 = 0$, induction gives $0 \le e_j \le \frac{\kappa L}{(1 - \kappa)(d - 2)}$ for all $0 \le j \le k$. Because $Q_k(u) = \prod_{j=0}^{k-1} r_j$ and $r_+(x, u)$ is smooth and strictly positive on $[0, \rho]$, Riemann-sum comparison yields
$$
\frac{1}{d} \log_2 Q_{k_d}(u) = \int_0^{\rho(\alpha)} \log_2 r_+(x, u)\,dx + O_{\alpha, u}\!\left(\frac{1}{d}\right),
$$
and $Q_{k_d + 1}(u) = r_{k_d} Q_{k_d}(u) = \Theta_{\alpha, u}(Q_{k_d}(u))$.

**Exact closed-form evaluation of $\int_0^\rho \ln r_+(x, u)\,dx$.** Substituting $z = 2x + 1 \in [1, Z]$ where $Z := 2\rho(\alpha) + 1 = 1/s_\alpha$ ($s_\alpha := \sqrt{1 - \alpha^2}$), we integrate $\int_1^Z \ln N(z)\,dz$ by parts using
$$
z \frac{N'(z)}{N(z)} = 1 + \frac{1}{z^2 - 1} - \frac{u z}{(z^2 - 1) w(z)}.
$$
Substituting $w = \sqrt{1 - (1 - u^2) z^2}$ gives $\frac{u z\,dz}{(z^2 - 1) w} = -\frac{u\,dw}{u^2 - w^2}$, so the antiderivative of $\frac{1}{z^2 - 1} - \frac{u z}{(z^2 - 1) w}$ is
$$
\frac{1}{2}\ln\frac{z - 1}{z + 1} + \frac{1}{2}\ln\frac{u + w}{u - w} = \frac{1}{2}\ln\frac{(u + w)^2}{(1 - u^2)(z + 1)^2} = \ln\frac{u + w}{\sqrt{1 - u^2}(z + 1)},
$$
using $(z - 1)/(u - w) = (u + w)/((1 - u^2)(z + 1))$. Subtracting $\int_1^Z \ln(z + 1)\,dz = [(z+1)\ln(z+1) - (z+1)]_1^Z$, the linear $z$-terms cancel and we obtain
$$
\int_0^{\rho(\alpha)} \ln r_+(x, u)\,dx = \frac{1}{2}\left[ Z \ln\frac{N(Z)}{Z + 1} - \ln(u + W) + \ln 2 \right],
$$
where $W = \sqrt{1 - (1 - u^2) Z^2} = \frac{\sqrt{u^2 - \alpha^2}}{s_\alpha}$ and $\frac{N(Z)}{Z + 1} = \frac{u + \sqrt{u^2 - \alpha^2}}{1 + s_\alpha}$. By Stirling's formula, $\frac{1}{d}\log_2 m_{k_d} = f_{\mathrm{KL}}(\arccos \alpha) + O(\frac{\log d}{d})$. Adding $f_{\mathrm{KL}}(\arccos \alpha) = \frac{1+s_\alpha}{2s_\alpha}\log_2(1+s_\alpha) - \frac{1-s_\alpha}{2s_\alpha}\log_2(1-s_\alpha) - \log_2(2s_\alpha)$ to $2\int_0^{\rho(\alpha)}\log_2 r_+(x, u)\,dx$ cancels all $\log_2(1+s_\alpha)$, $\log_2 2$, and $\log_2 s_\alpha$ terms, yielding $\Phi(\alpha, u)$. Finally, differentiating $\Phi(\alpha, u)$ directly gives
$$
\frac{\partial \Phi}{\partial u}(\alpha, u) = \frac{\alpha^2}{\ln 2 \cdot \sqrt{1 - \alpha^2}\left(u\sqrt{1 - \alpha^2} + \sqrt{u^2 - \alpha^2}\right)} > 0,
$$
and direct substitution gives $\Phi(\alpha, \alpha) = -\frac{1}{2}\log_2(1 - \alpha^2)$ and $\Phi(\alpha, 1) = f_{\mathrm{KL}}(\arccos \alpha)$. $\square$

### Proof of Claim 2

**Part (a).** Fix $\alpha \in (0, 1/2)$ with $f_{\mathrm{KL}}(\arccos \alpha) < R := \liminf_{d\to\infty} \frac{1}{d}\log_2 |C_d|$. Choose any $\alpha' \in (\alpha, 1/2)$ with $f_{\mathrm{KL}}(\arccos \alpha') < R$, and apply Claim 1 with parameter $\alpha'$. Since $t_{k_d}^{(d)} \to \alpha' > \alpha$, for all sufficiently large $d$ we have $t_{k_d}^{(d)} \ge \alpha$, so $F_{k_d, d}(u) \le 0$ for all $u \in [-1, \alpha]$. By Delsarte's inequality on $C_d$,
$$
1 \le \frac{1}{|C_d|} \frac{F_{k_d, d}(1)}{f_0} + \left(1 - \frac{1}{|C_d|}\right) \int_{\alpha}^{1/2} \frac{F_{k_d, d}(u)}{f_0}\,d\nu_{C_d}^{\mathrm{off}}(u).
$$
Because $\frac{1}{|C_d|} \frac{F_{k_d, d}(1)}{f_0} = 2^{(f_{\mathrm{KL}}(\arccos \alpha') - R + o(1))d} \to 0$, and $F_{k_d, d}(u) \le 0$ on $[\alpha, t_{k_d}^{(d)}]$ while $F_{k_d, d}(u) = (u - t_{k_d}^{(d)}) S(u)^2$ is strictly increasing on $[t_{k_d}^{(d)}, 1]$ (since $t_{k_d}^{(d)} > t_{1, k_d}^{(d)} \ge t_{1, j}^{(d)}$ for all $1 \le j \le k_d$, Rolle's theorem places all roots of $Q_j'$ strictly below $t_{k_d}^{(d)}$, making every $Q_j(u)$ positive and nondecreasing on $[t_{k_d}^{(d)}, 1]$), we have $F_{k_d, d}(u) \le F_{k_d, d}(1/2)$ for all $u \in [\alpha, 1/2]$. It follows that for all large $d$,
$$
\nu_{C_d}^{\mathrm{off}}([\alpha, 1/2]) \ge \left(1 - o(1)\right) \left(\frac{F_{k_d, d}(1/2)}{f_0}\right)^{-1} = 2^{-(\Phi(\alpha', 1/2) + o(1))d}.
$$
Taking $\liminf_{d\to\infty} \frac{1}{d}\log_2$ and letting $\alpha' \downarrow \alpha$ proves Part (a).

**Part (b).** Suppose $C_d$ has all off-diagonal inner products in $[-1, \alpha] \cup [\beta, 1/2]$ with $0 \le \alpha < \beta \le 1/2$. Pick $\alpha' \in (\alpha, \beta)$ (for $\alpha = 0$, we may also directly use $F_0(u) = u(u+1)$ with $f_0 = 1/d$, giving $\Phi(0, s) = 0$). Partition $[\beta, 1/2]$ into $L_d = d$ intervals $I_\ell = [s_\ell, s_{\ell+1}]$ of width $(1/2 - \beta)/d$. Since $F_{k_d, d}$ is nonpositive on $[-1, \alpha]$ and increasing on $[\beta, 1/2]$,
$$
|C_d| \le \frac{F_{k_d, d}(1)}{f_0} + \sum_{\ell=0}^{d-1} \frac{F_{k_d, d}(s_{\ell+1})}{f_0} \max_{x \in C_d} \left|\{y \in C_d : \langle x, y \rangle \in I_\ell\}\right|.
$$
For fixed $x \in C_d$ and any distinct $y, z \in C_d$ with $\langle x, y \rangle, \langle x, z \rangle \in [s_\ell, s_{\ell+1}]$, writing $y = \langle x, y \rangle x + \sqrt{1 - \langle x, y \rangle^2}\,\tilde{y}$ with $\tilde{y} \in x^\perp \cap S^{d-1} \cong S^{d-2}$ gives
$$
\langle \tilde{y}, \tilde{z} \rangle = \frac{\langle y, z \rangle - \langle x, y \rangle \langle x, z \rangle}{\sqrt{(1 - \langle x, y \rangle^2)(1 - \langle x, z \rangle^2)}} \le \frac{1/2 - s_\ell^2}{1 - s_{\ell+1}^2} = \frac{1/2 - s_\ell^2}{1 - s_\ell^2} + O(1/d).
$$
Thus $|\{y \in C_d : \langle x, y \rangle \in I_\ell\}| \le A\!\left(d - 1, \arccos\!\left(\frac{1/2 - s_\ell^2}{1 - s_\ell^2} + O(1/d)\right)\right)$. Taking $\limsup_{d\to\infty} \frac{1}{d}\log_2$, applying the classical optimized KL bound $f_{\mathrm{KL}}^{\mathrm{opt}}$ on $S^{d-2}$, and letting $\alpha' \downarrow \alpha$ gives $\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le R_{\mathrm{band}}(\alpha, \beta)$.

To see the exact collapse at $\beta \downarrow \alpha \le \sqrt{1 - \frac{1/2}{1 - \cos\theta^*}} = 0.29017\ldots$: for $s = \alpha$ in this range, $u_{\mathrm{slice}} = \frac{1/2 - \alpha^2}{1 - \alpha^2} \ge \cos\theta^*$, so $f_{\mathrm{KL}}^{\mathrm{opt}}(\arccos u_{\mathrm{slice}}) = -\frac{1}{2}\log_2(1 - u_{\mathrm{slice}}) - c^* = \frac{1}{2} + \frac{1}{2}\log_2(1 - \alpha^2) - c^*$, which adds to $\Phi(\alpha, \alpha) = -\frac{1}{2}\log_2(1 - \alpha^2)$ to give $\frac{1}{2} - c^* = f_{\mathrm{KL}}^{\mathrm{opt}}(\pi/3)$ identically. $\square$

### Proof of Claim 3

**Part (a).** Fix $s_0 = s \in (0, 1)$, set $c := 1/s_0 > 1$, and define for $j \ge 0$:
$$
s_j := \frac{1}{c + j}, \qquad \alpha_j := \frac{-j}{(c - 1)(c + j)} \le 0.
$$
Let $M_j(d)$ be the maximum cardinality of a spherical code in $S^{d - 1 - j}$ whose off-diagonal inner products lie in $[-1, \alpha_j] \cup \{s_j\}$. For any $C \subset S^{d - 1 - j}$ attaining $M_j(d)$ and any $x \in C$, the shell $C_{s_j}(x) := \{y \in C : \langle x, y \rangle = s_j\}$ maps injectively into $x^\perp \cap S^{d-1-j} \cong S^{d-2-j}$ via $y \mapsto \frac{y - s_j x}{\sqrt{1 - s_j^2}}$, sending inner products $u \mapsto \frac{u - s_j^2}{1 - s_j^2}$. Direct algebra verifies $\frac{s_j - s_j^2}{1 - s_j^2} = \frac{1}{c + j + 1} = s_{j+1}$ and
$$
\frac{\alpha_j - s_j^2}{1 - s_j^2} = \frac{-j(c+j) - (c-1)}{(c-1)((c+j)^2 - 1)} = \frac{-(j+1)(c+j-1)}{(c-1)(c+j-1)(c+j+1)} = \alpha_{j+1}.
$$
Hence $|C_{s_j}(x)| \le M_{j+1}(d)$ for every $x \in C$.

Now apply the degree-$2$ polynomial $F_j(u) := (u - \alpha_j)(u + 1) = u^2 + (1 - \alpha_j) u - \alpha_j$ on $S^{d_j - 1}$ ($d_j := d - j \ge 2$). Since $u^2 = \frac{1}{d_j} P_0^{(d_j)}(u) + \frac{d_j - 1}{d_j} P_2^{(d_j)}(u)$ for all $d_j \ge 2$,
$$
F_j(u) = \left(-\alpha_j + \frac{1}{d_j}\right) P_0^{(d_j)}(u) + (1 - \alpha_j) P_1^{(d_j)}(u) + \frac{d_j - 1}{d_j} P_2^{(d_j)}(u),
$$
whose Gegenbauer coefficients are all strictly positive, while $F_j(u) \le 0$ for all $u \in [-1, \alpha_j]$ (and vacuously if $\alpha_j < -1$). Applying Delsarte's inequality:
- At $j = 0$ ($\alpha_0 = 0$, $f_{0,0} = 1/d$, $F_0(1) = 2$, $F_0(s_0) = s_0(s_0+1)$):
  $$
  M_0(d) \le 2 d + d\, s_0(s_0 + 1)\, M_1(d).
  $$
- At $j \ge 1$ ($f_{j,0} = |\alpha_j| + 1/d_j > |\alpha_j| > 0$):
  $$
  M_j(d) \le a_j + b_j M_{j+1}(d), \qquad a_j := \frac{F_j(1)}{|\alpha_j|} = 2\left(1 + \frac{(c-1)(c+j)}{j}\right), \qquad b_j := \frac{F_j(s_j)}{|\alpha_j|} = \frac{(c+j-1)(c+j+1)}{j(c+j)}.
  $$
Since $M_{d-1}(d) \le |S^0| = 2$, unwinding the linear recurrence from $j = d - 2$ down to $j = 1$ gives
$$
M_1(d) \le \sum_{j=1}^{d-2} a_j \prod_{i=1}^{j-1} b_i + 2 \prod_{i=1}^{d-2} b_i.
$$
Because $\prod_{i=1}^{m} b_i = \frac{c+m+1}{c+1} \cdot \frac{\Gamma(c+m)}{\Gamma(c)\,\Gamma(m+1)} = \Theta_c(m^c)$ and $a_j = O_c(1)$, we get $M_1(d) = O_c(d^{c+1})$ and $M_0(d) = O_c(d^{c+2}) = O_s(d^{1/s + 2})$. If $s_0 > 1/2$ ($1 < c < 2$), then $\alpha_{j_0} < -1$ at $j_0 = \lceil \frac{c(c-1)}{2-c} \rceil = O_s(1)$; every code in $S^{d - 1 - j_0}$ with all off-diagonal inner products equal to $s_{j_0} > 0$ has positive-definite Gram matrix $(1 - s_{j_0}) I + s_{j_0} J$, hence full rank and cardinality $M_{j_0}(d) \le d - j_0$, giving $M_0(d) = O_s(d^2)$.

At $s_0 = 1/2$ ($c = 2$), $\prod_{i=1}^{j-1} b_i = \frac{j(j+2)}{3}$ and $a_j = 4 + \frac{4}{j}$, so
$$
M_1(d) \le \frac{4}{3} \sum_{j=1}^{d-2} (j+1)(j+2) + \frac{2}{3}(d^2 - 1) = \frac{4}{9} d^3 + \frac{2}{3} d^2 - \frac{4}{9} d - \frac{10}{3},
$$
and $M_0(d) \le 2 d + \frac{3}{4} d M_1(d) = \frac{1}{3} d^4 + \frac{1}{2} d^3 - \frac{1}{3} d^2 - \frac{1}{2} d$.

**Part (b).** We proceed by induction on $r = |S_+|$. For $r = 0$, Rankin's bound gives $|C_d| \le 2d$, so the asymptotic rate is $0$. Assume the statement holds for all finite subsets of $(0, 1)$ of size at most $r - 1$, and fix $S_+ = \{s_1 < \dots < s_r\} \subset (0, 1)$. Fix any integer $k \ge 2$ (independent of $d$).

Starting from $(C_d, S_+)$ at depth $0$, build a finite recursion tree of depth at most $k$ as follows. At any node at depth $t < k$ with code $C \subset S^{d - 1 - t}$ and positive inner-product set $S$:
- If $|S| \le r - 1$, declare it a **Type A leaf** (whose asymptotic rate is $0$ by induction).
- If $|S| = r$, apply $F_0(u) = u(u+1)$ to get $|C| \le 2 d + 2 d \sum_{s \in S} \max_{x \in C} |C_s(x)|$, branching to at most $r$ children $(C_s(x_s), S^{(s)})$ at depth $t + 1$, where $S^{(s)} := \{\frac{u - s^2}{1 - s^2} : u \in S,\; u > s^2\}$.
- Every node reaching depth $t = k$ with $|S| = r$ is a **Type B leaf**.

Because $k$ and $r$ are independent of $d$, the tree has at most $r^k$ leaves, the multiplicative factor along each root-to-leaf path is at most $(2 d)^k = 2^{o(d)}$, and the finite set $S$ at every leaf is independent of $d$. Along any path to a Type B leaf, no element of $S$ was eliminated, so $u_t := \min S_t$ remains the minimum element at each step and satisfies
$$
u_{t+1} = \frac{u_t - s^2}{1 - s^2} \le \frac{u_t - u_t^2}{1 - u_t^2} = \frac{u_t}{1 + u_t} \qquad (s \in S_t \implies s \ge u_t),
$$
because $s \mapsto \frac{u_t - s^2}{1 - s^2}$ is strictly decreasing on $[u_t, 1)$. Thus $\frac{1}{u_k} \ge \frac{1}{u_0} + k > k$, so $v_1 := \min S < k^{-1}$ at every Type B leaf $S = \{v_1 < v_2 < \dots < v_r\}$.

Consider the $r$ pairwise-disjoint intervals $I_p := (k^{-2^{-p}},\, k^{-2^{-(p+1)}}]$ ($p = 0, 1, \dots, r - 1$). Since $v_1 < k^{-1}$, only the $r - 1$ points $v_2, \dots, v_r$ can lie in $\bigcup_{p=0}^{r-1} I_p$. By the pigeonhole principle, some $I_p$ is disjoint from $S$. Set $\alpha := k^{-2^{-p}} \le k^{-2^{-(r-1)}}$. Then every $v \in S$ satisfies either $v \le \alpha$ or $v > \sqrt{\alpha}$. Choose any $\alpha' \in (\alpha, \sqrt{\alpha})$ and apply Claim 1's polynomial $F_{\alpha', d - k}$ to $C_{\mathrm{leaf}} \subset S^{d - k - 1}$:
$$
|C_{\mathrm{leaf}}| \le \frac{F_{\alpha', d-k}(1)}{f_0} + \sum_{\substack{v \in S \\ v > \sqrt{\alpha}}} \frac{F_{\alpha', d-k}(v)}{f_0} \max_{x \in C_{\mathrm{leaf}}} |C_{\mathrm{leaf}, v}(x)|.
$$
For each $v \in S$ with $v > \sqrt{\alpha}$, we have $v^2 > \alpha \ge k^{-1} > v_1$, so $v_1$ maps to $\frac{v_1 - v^2}{1 - v^2} < 0$; hence $|S^{(v)}| \le r - 1$, and by the inductive hypothesis $\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_{\mathrm{leaf}, v}(x)| = 0$. Since $\frac{1}{d}\log_2(F_{\alpha', d-k}(v)/f_0) \le f_{\mathrm{KL}}(\arccos \alpha') + o(1)$, we get $\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_{\mathrm{leaf}}| \le f_{\mathrm{KL}}(\arccos \alpha')$. Letting $\alpha' \downarrow \alpha \le k^{-2^{-(r-1)}}$ across all Type B leaves gives
$$
\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le f_{\mathrm{KL}}\!\left(\arccos\!\left(k^{-2^{-(r-1)}}\right)\right).
$$
Letting $k \to \infty$ forces the right-hand side to $f_{\mathrm{KL}}(\pi/2) = 0$. $\square$

### Proof of Claim 4

**Part (a).** Fix $\alpha = \alpha_0 \in [0, 1/2)$ and $s_0 = 1/2$. Under repeated Schur slicing along the top shell $s_j$, $s_{j+1} = \frac{s_j}{1 + s_j} = \frac{1}{j + 2}$ and
$$
s_{j+1} - \alpha_{j+1} = \frac{s_j - \alpha_j}{1 - s_j^2} = \frac{(j+2)^2}{(j+1)(j+3)}(s_j - \alpha_j).
$$
Telescoping from $0$ to $j - 1$ gives $s_j - \alpha_j = \frac{2(j+1)}{j+2}(\frac{1}{2} - \alpha_0)$, hence $\alpha_j = \frac{1 - (j+1)(1 - 2\alpha_0)}{j+2}$, which becomes $\le 0$ at $J = \lceil \frac{1}{1 - 2\alpha_0} \rceil - 1$.

For any $m \in \{0, 1, \dots, J\}$ and any $j \in \{0, \dots, m - 1\}$, we have $0 < \alpha_j < s_j$. Applying Claim 1 with any $\alpha_j' \in (\alpha_j, s_j)$ to the $j$-th projected code $C^{(j)} \subset S^{d - 1 - j}$ (whose off-diagonal inner products lie in $[-1, \alpha_j] \cup \{s_j\}$) gives
$$
|C^{(j)}| \le \frac{F_{\alpha_j', d - j}(1)}{f_0} + \frac{F_{\alpha_j', d - j}(s_j)}{f_0} \max_{x \in C^{(j)}} |C^{(j)}_{s_j}(x)|.
$$
Iterating from $j = 0$ to $m - 1$, taking $\limsup_{d\to\infty} \frac{1}{d}\log_2$, and letting $\alpha_j' \downarrow \alpha_j$ yields
$$
\limsup_{d\to\infty} \frac{1}{d}\log_2 |C_d| \le \max\!\left( \left\{ f_{\mathrm{KL}}(\arccos \alpha_j) + \sum_{i=0}^{j-1} \Phi(\alpha_i, s_i) : 0 \le j < m \right\} \cup \left\{ \sum_{i=0}^{m-1} \Phi(\alpha_i, s_i) + \limsup_{d\to\infty} \frac{1}{d}\log_2 |C^{(m)}| \right\} \right).
$$
At the terminal step $m$, if $m < J$ then $|C^{(m)}| \le A(d - m, \arccos s_m)$ gives rate $\le f_{\mathrm{KL}}^{\mathrm{opt}}(\arccos s_m) = B_m$; if $m = J$, then $\alpha_J \le 0$ so Claim 3(a) gives $|C^{(J)}| = O(d^{J + 4})$, hence rate $0 = B_J$. Minimizing over $m \in \{0, \dots, J\}$ proves Part (a).

**Parts (b)–(d).** Exact evaluation of the finite closed-form expressions (certified in `code/verify_iterated_delsarte_schur.py`) establishes:
- At $\alpha = 1/4$: $J = 1$, $\alpha_1 = 0$, $R_{\mathrm{IDS}}(1/4) = \max\{f_{\mathrm{KL}}(\arccos(1/4)), \Phi(1/4, 1/2)\} = \max\{0.12109457, 0.08707217\} = 0.12109457 < R_{\mathrm{CSW}}$.
- At $\alpha = 1/3$: $J = 2$, $\alpha_1 = 1/9$, $\alpha_2 = 0$, $R_{\mathrm{IDS}}(1/3) = f_{\mathrm{KL}}(\arccos(1/3)) = 0.19737189 < R_{\mathrm{CSW}}$.
- On $(0, \alpha_{\mathrm{match}}]$ with $\alpha_{\mathrm{match}} = 0.4496244793\ldots$, $m = J$ attains $R_{\mathrm{IDS}}(\alpha) = f_{\mathrm{KL}}(\arccos \alpha)$. At $\alpha_{\mathrm{match}}$, the $j = 5$ term $\sum_{i=0}^4 \Phi(\alpha_i, s_i) + f_{\mathrm{KL}}(\arccos \alpha_5)$ crosses $f_{\mathrm{KL}}(\arccos \alpha)$.
- On $[0, \alpha_{\mathrm{CSW}})$ with $\alpha_{\mathrm{CSW}} = 0.3432502606\ldots < \alpha_{\mathrm{match}}$, $R_{\mathrm{IDS}}(\alpha) = f_{\mathrm{KL}}(\arccos \alpha) < R_{\mathrm{CSW}}$.
- On $[0, \alpha_{\mathrm{KL}})$ with $\alpha_{\mathrm{KL}} = 0.4802979065\ldots$ (where the $m = 1$ stopping bound $\Phi(\alpha, 1/2) + f_{\mathrm{KL}}(\arccos(1/3))$ crosses $f_{\mathrm{KL}}^{\mathrm{opt}}(\pi/3)$), $R_{\mathrm{IDS}}(\alpha) < 0.4009442331\ldots$.

**Part (e).** For $[-1, \alpha] \cup S_+$ with finite $S_+ \subset (\alpha, 1)$, set $s_{\min} := \min S_+ > \alpha$. Along every branch $s \in S_+$, $\alpha$ maps to $\alpha' = \frac{\alpha - s^2}{1 - s^2} \le \frac{\alpha - s_{\min}^2}{1 - s_{\min}^2}$ while $s_{\min}$ maps to $\le \frac{s_{\min}}{1 + s_{\min}}$, so the exact formula $\alpha_j = \frac{\alpha_0 - s_{\min}^2 - (j-1)s_{\min}(s_{\min}-\alpha_0)}{(1-s_{\min})(1+j s_{\min})}$ reaches $\le 0$ in at most $J \le \lceil \frac{\alpha_0(1-s_{\min})}{s_{\min}(s_{\min}-\alpha_0)} \rceil$ steps along every branch, where Claim 3(b) terminates the rate at $0$. $\square$

### Proof of Claim 5

Let $N$ run over multiples of the common denominator of $\{\lambda_r, \lambda_r \mu_r(a)\}$, so $N_r := \lambda_r N \in \mathbb{N}$ and $\mathcal{T}_{N_r}(\mu_r) \neq \emptyset$. Every $x \in \mathcal{T}_N$ embeds on the exact unit sphere $S^{D - 1}$ ($D := \bar{m} N$) because $\|x\|^2 = \frac{1}{N}\sum_{r=1}^k w_r N_r = \sum_{r=1}^k \lambda_r w_r = 1$.

For independent $X, Y \sim \mathrm{Unif}(\mathcal{T}_N)$, the joint empirical distributions $(W_1, \dots, W_k)$ of $(X_{r, j}, Y_{r, j})$ on $\mathcal{A}_r \times \mathcal{A}_r$ satisfy both marginal constraints $W_{r, 1} = W_{r, 2} = \mu_r$. By the method of types (Sanov's theorem for finite alphabets), the probability exponent per block $N$ is
$$
E_{\mathrm{cc}}(s) := \lim_{N\to\infty} -\frac{1}{N}\ln \Pr\!\left[\langle X, Y \rangle > s\right] = \inf_{\substack{W_{r, 1} = W_{r, 2} = \mu_r \\ \sum_{r=1}^k \lambda_r w_r \mathbb{E}_{W_r}[\langle U, V \rangle] \ge s}} \sum_{r=1}^k \lambda_r D_{\mathrm{KL}}(W_r \| \mu_r \otimes \mu_r),
$$
where strict $> s$ and non-strict $\ge s$ coincide because the diagonal coupling $W_r(a, b) = \mu_r(a)\mathbf{1}_{a=b}$ is strictly feasible ($\sum \lambda_r w_r \cdot 1 = 1 > s$) with finite KL divergence $\sum_r \lambda_r H(\mu_r)$. Moreover, replacing $W_r$ by $\frac{1}{2}(W_r + W_r^T)$ preserves feasibility and does not increase the strictly convex objective, so we may restrict to symmetric couplings $W_r = W_r^T$, where a single marginal constraint $W_{r, 1} = \mu_r$ suffices.

By Slater's condition, strong Lagrange duality holds with dual variables $t \ge 0$ and $\psi_r : \mathcal{A}_r \to \mathbb{R}$:
$$
E_{\mathrm{cc}}(s) = \sup_{t \ge 0,\, \psi_1, \dots, \psi_k} \left\{ t s + \sum_{r=1}^k \lambda_r \left( 2 \mathbb{E}_{\mu_r}[\psi_r] - \ln \mathbb{E}_{\mu_r \otimes \mu_r}\!\left[e^{t w_r \langle U, V \rangle + \psi_r(U) + \psi_r(V)}\right] \right) \right\}.
$$
For any fixed $t \ge 0$ and $\psi_1, \dots, \psi_k$, define the tilted probability measures $\tilde{\mu}_r(a) := \mu_r(a) e^{\psi_r(a)} / Z_r$ ($Z_r := \mathbb{E}_{\mu_r}[e^{\psi_r}]$). Then
$$
2 \mathbb{E}_{\mu_r}[\psi_r] - \ln \mathbb{E}_{\mu_r \otimes \mu_r}\!\left[e^{t w_r \langle U, V \rangle + \psi_r(U) + \psi_r(V)}\right] = 2\left(\mathbb{E}_{\mu_r}[\psi_r] - \ln \mathbb{E}_{\mu_r}[e^{\psi_r}]\right) - \ln \mathbb{E}_{\tilde{\mu}_r \otimes \tilde{\mu}_r}\!\left[e^{t w_r \langle U, V \rangle}\right].
$$
By Jensen's inequality, $\mathbb{E}_{\mu_r}[\psi_r] - \ln \mathbb{E}_{\mu_r}[e^{\psi_r}] \le 0$. Let $P_N$ be the distribution on $S^{D - 1}$ of $(\sqrt{w_r/N}\,\tilde{X}_{r, j})_{r, j}$ with independent $\tilde{X}_{r, j} \sim \tilde{\mu}_r$. Because $K_\beta(x, y) = e^{\beta \langle x, y \rangle}$ is positive definite on $S^{D - 1}$ for all $\beta \ge 0$, comparing $P_N$ against $\sigma_D$ at $\beta = t N = \tau D$ ($\tau := t / \bar{m} \ge 0$) gives
$$
\prod_{r=1}^k \left(\mathbb{E}_{\tilde{\mu}_r \otimes \tilde{\mu}_r}\!\left[e^{t w_r \langle U, V \rangle}\right]\right)^{\lambda_r N} = \mathbb{E}_{P_N \otimes P_N}\!\left[e^{\tau D \langle X, Y \rangle}\right] \ge \mathbb{E}_{\sigma_D \otimes \sigma_D}\!\left[e^{\tau D \langle U, V \rangle}\right].
$$
Taking $\frac{1}{D}\ln$ and letting $N \to \infty$ (so $D = \bar{m} N \to \infty$), the Laplace asymptotic $\lim_{D\to\infty} \frac{1}{D}\ln \mathbb{E}_{\sigma_D}[e^{\tau D U_D}] = b(\tau) := \sup_{u \in (-1, 1)} [\tau u + \frac{1}{2}\ln(1 - u^2)]$ yields
$$
\frac{1}{\bar{m}} \sum_{r=1}^k \lambda_r \ln \mathbb{E}_{\tilde{\mu}_r \otimes \tilde{\mu}_r}\!\left[e^{t w_r \langle U, V \rangle}\right] \ge b(\tau).
$$
Consequently, the dual objective divided by $\bar{m}$ is at most $\tau s - b(\tau) \le \sup_{\tau \ge 0}(\tau s - b(\tau)) = -\frac{1}{2}\ln(1 - s^2)$ for every $(t, \psi_1, \dots, \psi_k)$. Dividing by $\ln 2$ completes the proof. $\square$

## Verification

All symbolic identities, finite-$d$ bounds, quadrature checks, critical thresholds, and numerical comparisons were independently verified by the reproducible Python script `code/verify_iterated_delsarte_schur.py`, which exits with status `0`:

- **Check 1 (Claim 1):** Verified boundary identities $\Phi(\alpha, \alpha) = -\frac{1}{2}\log_2(1 - \alpha^2)$, $\Phi(\alpha, 1) = f_{\mathrm{KL}}(\arccos \alpha)$, and exact derivative $\partial_u \Phi(\alpha, u)$; verified the explicit Riccati bounds $0 \le r_j(u) - r_+(x_j, u) \le \frac{\kappa L}{(1-\kappa)(d-2)}$ at $d \in \{200, 1000\}$; verified exact Gauss–Jacobi quadrature of $f_0 = m_k a_k Q_k(t)^2$, nonnegativity of all Gegenbauer coefficients $c_\ell \ge 0$, and the ratio formula $F_{k, d}(u)/f_0$ at $(d, k) \in \{(12, 3), (24, 5)\}$; verified large-$d$ convergence at $d = 10000$ to within $2.6 \times 10^{-4}$ of $\Phi(\alpha, 1/2)$.
- **Check 2 (Claims 2 & 4):** Computed to 10 digits: $\alpha_{\mathrm{CSW}} = 0.3432502606$ ($69.924978^\circ$), $\Phi(\alpha_{\mathrm{CSW}}, 1/2) = 0.1377644665$, $\alpha_{\mathrm{match}} = 0.4496244793$ ($63.280407^\circ$), $\alpha_{\mathrm{KL}} = 0.4802979065$ ($61.295139^\circ$). Verified $R_{\mathrm{IDS}}(\alpha) = f_{\mathrm{KL}}(\arccos \alpha)$ to $10^{-12}$ on a 400-point grid in $(0, \alpha_{\mathrm{match}}]$ and exact Schur-orbit identities.
- **Check 3 (Claim 3):** Verified exact closed-form polynomial bound $M_0(d) = \frac{1}{3}d^4 + \frac{1}{2}d^3 - \frac{1}{3}d^2 - \frac{1}{2}d$ at $s = 1/2$ (yielding $1596 \ge \tau(E_8) = 240$ at $d = 8$, and $6.998 \times 10^7$ at $d = 120$, versus $4.196 \times 10^8$ for a degree-$30$ 2-point Delsarte LP on $[-1, 0] \cup \{1/2\}$) and verified $d^{1/s + 2}$ scaling at $s = 1/2, 1/3$.
- **Check 4 (Claim 2b):** Verified $R_{\mathrm{band}}(\alpha, \beta) < 0.400944$ across tested band gaps, $R_{\mathrm{band}}(0, 0.49) = 0.206246 < R_{\mathrm{CSW}}$, and exact collapse $R_{\mathrm{band}}(\alpha, \alpha^+) = 0.4009442331\ldots$ for $\alpha \le 0.29017$.
- **Check 5 (Claim 5):** Verified exact Sinkhorn dual optimization on an asymmetric 12-point constellation on $S^2$ ($E_{\mathrm{cc}} / (3 \ln 2) = 0.143631 \le R_{\mathrm{CSW}}$) and confirmed Jensen nonpositivity and $K_t$-energy comparison against $\sinh(t)/t$ at all 160 tilting points.

## Novelty Check

We reviewed `problems/kissing-number-high-dim.md`, all five prior attempts in `attempts/kissing-number-high-dim/` (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-wave-kissing.md`, `2026-12-03-codex-attack-kissing.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-kl-exponent-check.md`), and the primary literature on spherical codes and forbidden inner products: Kabatiansky–Levenshtein (1978), Delsarte–Goethals–Seidel (1977), Cohn–Zhao (2014), Bukh (2016), Balla–Dräxler–Keevash–Sudakov (2018), Jiang–Tidor–Yao–Zhang–Zhao (2021), and Boyvalenkov–Dragnev–Hardin–Saff–Stoyanova on $T$-avoiding codes.

- Delsarte–Goethals–Seidel (1977) bounds spherical codes with finitely many distinct inner products in *all* of $[-1, 1)$ (both positive and negative), while Bukh (2016) and Balla–Dräxler–Keevash–Sudakov (2018) require all negative inner products to be bounded strictly away from $0$ ($[-1, -\beta]$ with $\beta > 0$). By contrast, Claim 3 handles **arbitrary continuous nonpositive inner products $[-1, 0]$** (including $0$, where $D_d$ already has $\Theta(d^2)$ vectors so linear bounds fail), and Claim 4 operates in the **exponential regime $[-1, \alpha] \cup \{1/2\}$** ($\alpha > 0$) where polynomial methods cannot apply.
- The Levenshtein–Kabatiansky extremal polynomial itself is classical (1978), and its binary-code off-diagonal distance-distribution analogue was studied by Ashikhmin–Barg–Litsyn (2000). The elementary Riccati contraction proof of the exact two-term closed form $\Phi(\alpha, u)$, the optimal-stopping iterated Delsarte–Schur bound $R_{\mathrm{IDS}}(\alpha)$ with its sharp KL-matching threshold $\alpha_{\mathrm{match}} = 0.449624\ldots$ and CSW-impossibility threshold $\alpha_{\mathrm{CSW}} = 0.343250\ldots$, the pigeonhole power-tower proof of the Zero-Rate Theorem for $[-1, 0] \cup S_+$, and the Sinkhorn–Jensen extension of `2026-12-02-codex-open-codes.md` appear to be new.

## Dead Ends

1. **Beating the unrestricted classical KL bound $0.400944\ldots$ via one-step coupled Delsarte + slicing:** Applying Claim 2(b) without a gap ($\beta \downarrow \alpha$) gives $\inf_{\alpha \in (0, 1/2)} \max_{s \in [\alpha, 1/2]} [\Phi(\alpha, s) + f_{\mathrm{KL}}^{\mathrm{opt}}(\arccos\frac{1/2 - s^2}{1 - s^2})]$. Because $\Phi(\alpha, \alpha) = -\frac{1}{2}\log_2(1 - \alpha^2)$ cancels $+\frac{1}{2}\log_2(1 - \alpha^2)$ in $f_{\mathrm{KL}}^{\mathrm{opt}}$ identically for all $\alpha \le 0.29017\ldots$, the maximizer sits at the left endpoint $s = \alpha$ and recovers $0.4009442331\ldots$ with zero improvement. Beating $0.400944\ldots$ for *unrestricted* kissing codes requires exploiting joint 3-point positive-semidefinite coupling (as in Bachoc–Vallentin / level-2 Delsarte hierarchies) rather than a shell-by-shell decoupled 2-point bound.
2. **Single- and multilevel concatenated spherical codes with algebraic-geometry (TVZ) outer codes:** Even pairing Tsfasman–Vlăduţ–Zink outer codes (or the idealized Singleton bound $1 - \delta$) with inner spherical codes attaining the Kabatiansky–Levenshtein upper bound yields at most $0.0495$ bits/dim (single-level) and $0.0975$ bits/dim (continuous infinite-level generalized concatenation), far below $R_{\mathrm{CSW}} = 0.207519$, because Hamming-metric outer bounds discard the Euclidean inner-product geometry across blocks.
3. **Generalizing `2026-12-02-codex-open-codes.md` via asymmetric / constant-composition product ensembles:** As proved in Claim 5, breaking vertex-transitivity, varying block dimensions and energy weights, and enforcing constant-composition constraints cannot raise the reciprocal-average-conflict rate above $R_{\mathrm{CSW}}$.

## What Remains Open

1. **The frozen problem (`InfoTheory.Problems.KissingNumberHighDim.Statement`):** Whether $\limsup_{d\to\infty} \frac{1}{d}\log_2 \tau(d) > \log_2(2/\sqrt{3})$ remains open. By Claim 2(a) and Claim 4(c), any sequence of kissing codes beating CSW must populate the band $[\alpha_{\mathrm{CSW}}, 1/2] = [0.343250\ldots, 0.5]$ with off-diagonal mass at least $2^{-(0.137764 + o(1))d}$ and cannot have an inner-product gap $(\alpha, 1/2)$ for any $\alpha < 0.343250\ldots$ (nor a continuous band gap such as $(0, 0.49)$).
2. **Sharp polynomial exponent in Claim 3(a):** For $[-1, 0] \cup \{1/2\}$, the root system $D_d$ gives $\Omega(d^2)$ while Claim 3(a) proves $O(d^4)$. Determining whether the true maximum is $\Theta(d^2)$, and whether $[-1, 0] \cup S_+$ (Claim 3(b)) is always polynomial rather than merely subexponential, remains open.
3. **Coupling iterated Delsarte–Schur with 3-point SDP:** Extending the closed-form Riccati analysis of Claim 1 to coupled 3-point Bachoc–Vallentin matrices could yield a fully analytic, non-numerical proof beating $0.400944\ldots$ for unrestricted kissing codes.

## References

- Prior attempts in this repository: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-wave-kissing.md`, `2026-12-03-codex-attack-kissing.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-kl-exponent-check.md`.
- Verification code: `code/verify_iterated_delsarte_schur.py`.
- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," *Problems of Information Transmission*, 14(1):1–17, 1978.
- P. Delsarte, J. M. Goethals, and J. J. Seidel, "Spherical codes and designs," *Geometriae Dedicata*, 6(3):363–388, 1977.
- A. Ashikhmin, A. Barg, and S. Litsyn, "New upper bounds on generalized weights," *IEEE Trans. Inform. Theory*, 45(4):1258–1263, 1999; "Estimates of the distance distribution of codes and designs," *J. Combin. Theory Ser. A*, 92(1):1–16, 2000.
- H. Cohn and Y. Zhao, "Sphere packing bounds via spherical codes," *Duke Mathematical Journal*, 163(10):1965–2002, 2014.
- B. Bukh, "Bounds on equiangular lines and on related spherical codes," *SIAM J. Discrete Math.*, 30(1):549–554, 2016.
- I. Balla, F. Dräxler, P. Keevash, and B. Sudakov, "Equiangular lines and spherical codes in Euclidean space," *Inventiones Mathematicae*, 211:179–212, 2018.
- Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, "Equiangular lines with a fixed angle," *Annals of Mathematics*, 194(3):729–743, 2021.
