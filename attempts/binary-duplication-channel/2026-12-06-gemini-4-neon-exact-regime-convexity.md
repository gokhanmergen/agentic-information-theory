---
problem: binary-duplication-channel
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove that the geometric binary duplication capacity $C_{\mathrm{dup}}(p)$ is strongly convex ($C_{\mathrm{dup}}''(p) > 1/\ln 2 > 1.4426$ bits) across the **entire** exact-capacity regime $(0, p_*]$ and onto an open extension $(0, p_* + \epsilon)$ beyond the dual attainability threshold $p_* \in (421/1000, 211/500)$, closing the gap between the previously known small-$p$ neighborhood $(0, \epsilon_0)$ and the local threshold neighborhood $(p_* - \epsilon_*, p_* + \epsilon_*)$. The curvature proof is purely analytical on $(0, 2/25]$ and uses a self-contained, standard-library-only outward-rounded `Decimal` interval certificate on $[2/25, 422/1000]$ (which also independently certifies $421/1000 < p_* < 211/500$ without external interval libraries).

In the high-duplication limit $p \uparrow 1$ ($q = 1 - p \downarrow 0$), we establish an exact birth-process derivative and universal $\lambda^{-2}$ bound for shifted-Poisson mutual information, prove its uniform second-order Charlier expansion $I(K; K + \mathrm{Pois}(\lambda)) = \frac{v}{2\lambda} + \frac{v - v^2 - \frac{2}{3} m_3}{4\lambda^2} + O(\epsilon m^6 \lambda^{-5/2})$, and deduce the exact second-order high-duplication expansion $F(P, 1-q) = F_\Gamma(P) + \beta(P) q + \frac{\kappa(P)}{2} q^2 + O_P(q^{5/2}(\ln(1/q))^6)$ for every exponential-tail prior $P$ omitting run lengths $r \in \{2, 3\}$, together with an integration-by-parts identity eliminating the third posterior moment $m_3(G)$. Numerical computations for the Gamma-channel optimizer $P_\Gamma$ give $P_\Gamma(2) = P_\Gamma(3) = P_\Gamma(4) = 0$ with large KKT slacks and $\kappa_\Gamma \approx +0.07876$ nats, matching the fixed-prior optimizer curvatures $\partial_p^2 F(P_p, p) > 0$ across $(0, 1)$. Global convexity on the full interval $(0, 1)$ remains open.

## Approach

1. **Exact-capacity regime $(0, p_*]$:** On $(0, p_*]$, `2026-12-03-codex-attack-duplication.md` proved that $c(p) := (\ln 2) C_{\mathrm{dup}}(p)$ equals the zero-intercept Cheraghchi–Ribeiro dual bound $U(p) = (z(p) - h(p))/(1 - p) = -\ln\rho(p)/(1 - p)$ (purely analytically on $(0, 1/4]$ and via interval certificate on $[1/4, p_*]$). To prove $U''(p) > 1$ throughout $(0, p_*]$:
   - Near zero, we use the moment representation $Q_p^*(s) = Q_p^*(1)\mathbb{E}[T^{s-1}]\rho^{s-1}$ ($T \in [0, 1]$) and Chebyshev's order inequality to bound $\mathbb{E}_{Q^*}[S(S+1)]/\mathbb{E}_{Q^*}[S] \le 2/(1 - \rho)$, together with an exact substitution bounding $-g_p''(s) \le s(s+1)\ln 2 + (s+1)/q^2$. Every resulting term in a lower bound on $U''(p)$ is monotone on $(0, 2/25]$, giving a purely analytical proof of $U''(p) > 2 > 1$ on $(0, 2/25]$.
   - On $[2/25, 422/1000]$, we use outward-rounded `Decimal` interval arithmetic built exclusively from Python's standard library (`ROUND_FLOOR`/`ROUND_CEILING` on $+,-,\times,/$, with Taylor-certified $\exp$ and $\ln$) and second-order midpoint Taylor enclosures for $g_p, g_p', g_p''$ (using the midpoint series for $g_p'''$ and the analytic fourth-derivative bound) to certify $U''(p) > 1$ over 275 adaptive subintervals.
   - Gluing with $C^1$ regularity (`2026-12-02-codex-open-entropy.md`) and the threshold curvature transfer (`2026-12-03-codex-scheduled.md`) extends strong convexity to $(0, p_* + \epsilon)$.

2. **High-duplication regime $p \uparrow 1$:** Using the exact Gamma–Poisson randomization $S \mid (R=r, G=t) \sim r + \mathrm{Pois}(\frac{p}{q} t)$ from `2026-12-02-codex-sync-duplication.md`, we expand the shifted-Poisson likelihood ratio $L_k(Z) = (Z)_k/\lambda^k$ in the orthogonal Charlier polynomials $C_j(Z; \lambda)$ of $\mathrm{Pois}(\lambda)$. Retaining the factor $\epsilon = \Pr(K > 0)$ in all remainders and integrating over $G$ with an adaptive support cutoff $m(q) = \Theta(\ln(1/q))$ gives the exact $O(q^2)$ expansion of fixed-prior rates $F(P, 1-q)$ whenever $P(2) = P(3) = 0$. Exploiting the exponential-family structure of $R \mid G = t$ in $\theta = \ln t$ yields an integration-by-parts identity reducing $\kappa(P)$ to first and second posterior moments alone.

## Claims

Throughout, work in nats per input bit: $c(p) = (\ln 2) C_{\mathrm{dup}}(p)$, $q = 1 - p$, $h(p) = -p\ln p - q\ln q$. Write $g_p(s)$ for the Cheraghchi–Ribeiro log-binomial inverse function
$$g_p(s) = \int_0^1 \frac{1 - (1+pt)^{-s} + (1-t)^{s-1}[1 - (1-pt)^{-s}]}{-t\ln(1-t)}\,dt \qquad (s \ge 1),$$
let $z(p) > h(p)$ be the unique root of $\sum_{s \ge 1} \exp(g_p(s) - z(p) s) = 1$, set $\rho(p) = \exp(h(p) - z(p))$, $Q_p^*(s) = \exp(g_p(s) - z(p)s)$, and $U(p) = (z(p) - h(p))/q = -\ln\rho(p)/q$. Let $\Psi(p) = \sum_{s \ge 1} \exp(g_p(s) - h(p)s)(2p)^s$, whose unique root in $(0, 1/2)$ is $p_*$.

1. **[proved]** *(Purely analytical convexity on $(0, 2/25]$.)* For every $p \in (0, 2/25]$, $U''(p) > 2 > 1$.
2. **[proved]** *(Pure-stdlib interval certificate on $[2/25, 422/1000]$.)* For every $p \in [2/25, 422/1000]$, $U''(p) > 1$ (certified lower bound $\ge 1.00002277$ across 275 subintervals covering $[2/25, 422/1000]$). Furthermore, $\Psi(421/1000) < 1 < \Psi(211/500)$, independently certifying $421/1000 < p_* < 211/500$ using only Python standard-library arithmetic.
3. **[proved]** *(Strong convexity on the entire exact-capacity regime and beyond.)* Contingent on exactness $c(p) = U(p)$ on $(0, p_*]$ (`2026-12-03-codex-attack-duplication.md`), $C^1$ regularity of $c$ (`2026-12-02-codex-open-entropy.md`), and local threshold strong convexity (`2026-12-03-codex-scheduled.md`), the function $p \mapsto c(p) - \frac{1}{2} p^2$ is strictly convex on $(0, p_* + \epsilon)$ for some $\epsilon > 0$. In particular, $C_{\mathrm{dup}}''(p) > 1/\ln 2 > 1.4426$ bits throughout $(0, p_*]$, and the proof on $(0, 2/25]$ is completely analytical.
4. **[proved]** *(Shifted-Poisson birth-process derivative and uniform second-order Charlier expansion.)* Let $K \ge 0$ be an integer random variable with law $\nu$, independent of $Z \sim \mathrm{Pois}(\lambda)$ ($\lambda > 0$), and put $Y = K + Z$ and $\pi_y(k) = \Pr(K = k \mid Y = y)$.
   - (a) If $\nu(0) > 0$ and $\mathbb{E}[K^2] < \infty$, then
     $$0 \le -\frac{d}{d\lambda} I(K; K+Z) = \mathbb{E}_Y\!\left[D(\pi_Y \| \pi_{Y+1})\right] \le \frac{\mathbb{E}[K^2]}{2}\,\mathbb{E}\!\left[\frac{1}{(Z+1)^2}\right] + \frac{e^{-\lambda}}{\lambda}\,\mathbb{E}[K] \le \frac{(1 + e^{-1})\,\mathbb{E}[K^2]}{\lambda^2}.$$
   - (b) There is an absolute constant $C_0 > 0$ such that for every integer $m \ge 1$, every law $\nu$ supported on $\{0, 1, \dots, m\}$ with $\epsilon = \Pr(K > 0)$, variance $v = \operatorname{Var}(K)$, and third central moment $m_3 = \mathbb{E}[(K - \mathbb{E}K)^3]$, and every $\lambda \ge 100 m^4$,
     $$\left|I(K; K+Z) - \frac{v}{2\lambda} - \frac{v - v^2 - \frac{2}{3} m_3}{4\lambda^2}\right| \le C_0\,\epsilon\, m^6 \lambda^{-5/2}.$$
5. **[proved]** *(Second-order high-duplication expansion and curvature identity.)* Let $P$ be any prior on $\mathbb{Z}_{\ge 1}$ with $P(1) > 0$, $P(2) = P(3) = 0$, and $P(r) \le C_1 e^{-c_0 r}$ for all $r \ge 1$ ($C_1, c_0 > 0$). Under $G \mid (R=r) \sim \mathrm{Gamma}(r, 1)$, let $\mu(t) = \mathbb{E}_P[R \mid G=t]$, $v(t) = \operatorname{Var}_P(R \mid G=t)$, and $m_3(t) = \mathbb{E}_P[(R - \mu(t))^3 \mid G=t]$. Then all expectations below are finite, the integration-by-parts identity
   $$\mathbb{E}_P\!\left[\frac{m_3(G)}{G^2}\right] = \mathbb{E}_P\!\left[\frac{v(G)}{G} - \frac{v(G)(\mu(G) - 2)}{G^2}\right]$$
   holds, and as $q = 1 - p \downarrow 0$ the fixed-prior rate $F(P, p) = I_P(R; S) / \mu_P$ satisfies
   $$F(P, 1 - q) = F_\Gamma(P) + \beta(P) q + \frac{\kappa(P)}{2} q^2 + O_P\!\left(q^{5/2}(\ln(1/q))^6\right),$$
   where $\beta(P) = \frac{1}{2\mu_P}\mathbb{E}_P[v(G)/G]$ and
   $$\kappa(P) = \frac{1}{\mu_P}\mathbb{E}_P\!\left[\frac{v(G)}{G} + \frac{v(G) - v(G)^2 - \frac{2}{3} m_3(G)}{2 G^2}\right] = \frac{1}{\mu_P}\mathbb{E}_P\!\left[\frac{2}{3}\frac{v(G)}{G} + \frac{v(G)(2\mu(G) - 1 - 3 v(G))}{6 G^2}\right].$$
   In particular, if $P_\Gamma(2) = P_\Gamma(3) = 0$, then the capacity satisfies the second-order lower bound $c(1 - q) \ge c_\Gamma + \beta q + \frac{\kappa_\Gamma}{2} q^2 + O(q^{5/2}(\ln(1/q))^6)$.
6. **[numerical-evidence]** *(Gamma optimizer slacks, positive curvature limit, and fixed-prior curvature across $(0, 1)$.)* Numerical optimization of the limiting Gamma channel ($R_{\max} = 130$, $1400$-node Gauss–Legendre quadrature in $u = \sqrt{t}$) gives $c_\Gamma \approx 0.1990810$ nats ($0.2872132$ bits), $\mu_\Gamma \approx 2.519659$, $\beta \approx 0.0880388$ nats ($0.1270132$ bits), and $\kappa_\Gamma \approx +0.0787576$ nats ($+0.1136232$ bits), with strictly negative KKT slacks at $r = 2, 3, 4$ ($-0.0780$, $-0.0254$, $-0.0012$ nats). Moreover, evaluating the exact fixed-prior second derivative $\partial_p^2 F(P_p, p)$ at the certified near-optimizers from `code/dup_certified_bounds.jsonl` yields strictly positive values everywhere from $15.891$ nats at $p = 0.05$ monotonically down to $0.08269$ nats at $p = 0.98$, smoothly approaching $\kappa_\Gamma \approx 0.07876$ nats.

## Details

### 1. Proof of Claim 1 (Analytic convexity on $(0, 2/25]$)

Implicit differentiation of $\sum_{s \ge 1} \exp(g_p(s) - z(p)s) = 1$ (justified for $p \in (0, 1/2)$ by the polynomial derivative bounds on $g_p^{(j)}(s)$ and exponential tail $Q_p^*(s) \le \rho(p)^s$ in `2026-12-03-codex-scheduled.md`, §1) gives
$$z'(p) = \frac{\mathbb{E}_{Q_p^*}[g_p'(S)]}{\mathbb{E}_{Q_p^*}[S]}, \qquad z''(p) = \frac{\mathbb{E}_{Q_p^*}[g_p''(S)] + \mathbb{E}_{Q_p^*}[(g_p'(S) - S z'(p))^2]}{\mathbb{E}_{Q_p^*}[S]}.$$
Since $-h(p)/q = (p/q)\ln p + \ln q$, two direct differentiations give $(-h(p)/q)' = (\ln p)/q^2$ and $(-h(p)/q)'' = (q + 2p\ln p)/(p q^3)$. Hence, dropping the nonnegative variance term in $z''(p)$,
$$U''(p) = \frac{z''(p)}{q} + \frac{2 z'(p)}{q^2} + \frac{2 z(p)}{q^3} + \frac{q + 2 p \ln p}{p q^3} \ge \frac{q + 2 p \ln p}{p q^3} + \frac{2 z(p)}{q^3} + \frac{2 z'(p)}{q^2} + \frac{\mathbb{E}_{Q_p^*}[g_p''(S)]}{q\,\mathbb{E}_{Q_p^*}[S]}. \tag{1}$$

We bound each term for $p \in (0, 2/25]$:

- **Lower bound on $z(p)$ and upper bound on $\rho(p)$:** By `2026-12-02-codex-scheduled.md` (§1), $g_p(s)$ is nondecreasing in $s$ for $p \le 1/2$. At $s = 1$,
  $$g_p(1) = -\int_0^1 \frac{2 p^2 t}{(1 - p^2 t^2)(-\ln(1-t))}\,dt \ge -\frac{2 p^2}{1 - p^2}\int_0^1 \frac{t}{-\ln(1-t)}\,dt = -\frac{2 p^2 \ln 2}{1 - p^2},$$
  using $\int_0^1 (1 - u)/(-\ln u)\,du = \ln 2$. Thus $1 = \sum_{s \ge 1} e^{g_p(s) - z s} \ge e^{g_p(1)} / (e^z - 1)$, giving
  $$z(p) \ge z_{\mathrm{lo}}(p) := \ln\!\left(1 + \exp\!\left(-\frac{2 p^2 \ln 2}{1 - p^2}\right)\right), \qquad \rho(p) = e^{h(p) - z(p)} \le \rho_{\mathrm{hi}}(p) := e^{h(p) - z_{\mathrm{lo}}(p)}.$$
- **Lower bound on $z'(p)$:** Differentiating $g_p(s)$ gives
  $$g_p'(s) = s \int_0^1 \frac{(1 + pt)^{-s-1} - (1-t)^{s-1}(1 - pt)^{-s-1}}{-\ln(1-t)}\,dt.$$
  For $s \ge 2$, $(s-1)/(s+1) \ge 1/3$, so the numerator is nonnegative whenever $f(t) := \ln\frac{1-pt}{1+pt} - \frac{1}{3}\ln(1-t) \ge 0$. Now $f(0) = 0$ and for $p \in (0, 2/25]$ and $t \in [0, 1)$,
  $$f'(t) = -\frac{2p}{1 - p^2 t^2} + \frac{1}{3(1-t)} \ge -\frac{2p}{1 - p^2} + \frac{1}{3} \ge -\frac{100}{621} + \frac{1}{3} > 0,$$
  so $g_p'(s) \ge 0$ for every $s \ge 2$. At $s = 1$, $g_p'(1) = -4p \int_0^1 \frac{t}{(1 - p^2 t^2)^2(-\ln(1-t))}\,dt \ge -\frac{4 p \ln 2}{(1 - p^2)^2}$. Since $0 < Q_p^*(1) \le 1 \le \mathbb{E}_{Q_p^*}[S]$,
  $$z'(p) \ge \frac{Q_p^*(1) g_p'(1)}{\mathbb{E}_{Q_p^*}[S]} \ge -\frac{4 p \ln 2}{(1 - p^2)^2}.$$
- **Upper bound on $\mathbb{E}_{Q_p^*}[-g_p''(S)] / \mathbb{E}_{Q_p^*}[S]$:** Differentiating once more gives
  $$-g_p''(s) = s(s+1) \int_0^1 \frac{t}{-\ln(1-t)}\left[(1+pt)^{-s-2} + (1-t)^{s-1}(1-pt)^{-s-2}\right] dt.$$
  In the first term, $(1+pt)^{-s-2} \le 1$ gives at most $s(s+1)\ln 2$. In the second term, $t/(-\ln(1-t)) \le 1$, and substituting $v = (1-t)/(1-pt)$ (with $1-pt = q/(1-pv)$ and $dt = -q\,dv/(1-pv)^2$) yields
  $$\int_0^1 (1-t)^{s-1}(1-pt)^{-s-2}\,dt = \frac{1}{q^2}\int_0^1 v^{s-1}(1 - pv)\,dv = \frac{1}{q^2}\left(\frac{1}{s} - \frac{p}{s+1}\right) \le \frac{1}{q^2 s}.$$
  Hence $0 \le -g_p''(s) \le s(s+1)\ln 2 + (s+1)/q^2$ for all $s \ge 1$ and $p \in (0, 1)$. By the moment representation of `2026-12-03-codex-attack-duplication.md` (Claim 1), $Q_p^*(s) = Q_p^*(1) m_{s-1} \rho^{s-1}$ where $m_{s-1} = \mathbb{E}[T^{s-1}]$ is nonincreasing in $s \ge 1$ because $T \in [0, 1]$. Setting $a_s = s\rho^{s-1} > 0$ and $f_s = s + 1$ (increasing), Chebyshev's inequality $\sum_{r,s \ge 1} a_r a_s (m_{r-1} - m_{s-1})(f_r - f_s) \le 0$ rearranges to
  $$\frac{\mathbb{E}_{Q_p^*}[S(S+1)]}{\mathbb{E}_{Q_p^*}[S]} = \frac{\sum_{s \ge 1} a_s m_{s-1} f_s}{\sum_{s \ge 1} a_s m_{s-1}} \le \frac{\sum_{s \ge 1} a_s f_s}{\sum_{s \ge 1} a_s} = \frac{2/(1-\rho)^3}{1/(1-\rho)^2} = \frac{2}{1 - \rho} \le \frac{2}{1 - \rho_{\mathrm{hi}}(p)}.$$
  Also $\mathbb{E}_{Q_p^*}[S+1]/\mathbb{E}_{Q_p^*}[S] = 1 + 1/\mathbb{E}_{Q_p^*}[S] \le 2$. Combining gives
  $$\frac{\mathbb{E}_{Q_p^*}[-g_p''(S)]}{q\,\mathbb{E}_{Q_p^*}[S]} \le \frac{1}{q}\left(\frac{2\ln 2}{1 - \rho_{\mathrm{hi}}(p)} + \frac{2}{q^2}\right).$$
- **Monotonicity and endpoint check:** Substituting these bounds and $2 z(p)/q^3 \ge 2 z_{\mathrm{lo}}(p)$ into (1) gives $U''(p) \ge \Phi(p)$, where
  $$\Phi(p) := \frac{q + 2 p \ln p}{p q^3} + 2 z_{\mathrm{lo}}(p) - \frac{8 p \ln 2}{q^2 (1 - p^2)^2} - \frac{1}{q}\left(\frac{2\ln 2}{1 - \rho_{\mathrm{hi}}(p)} + \frac{2}{q^2}\right).$$
  On $(0, 2/25]$, $\frac{d}{dp}\left(\frac{q + 2 p \ln p}{p q^3}\right) = \frac{-(1 - 5p)q + 6 p^2 \ln p}{p^2 q^4} < 0$, $z_{\mathrm{lo}}(p)$ is decreasing, and $h(p)$, $\rho_{\mathrm{hi}}(p)$, $1/q$, $p/(q^2(1-p^2)^2)$ are all increasing. Thus $\Phi$ is strictly decreasing on $(0, 2/25]$, so for every $p \in (0, 2/25]$,
  $$U''(p) \ge \Phi(2/25) = 2.0786967\ldots > 2 > 1. \qquad \square$$

### 2. Proof of Claim 2 (Pure-stdlib outward-rounded interval certificate on $[2/25, 422/1000]$)

The script `code/dup_convexity_and_high_dup.py` implements interval arithmetic `IV(lo, hi)` using exclusively Python's standard library `decimal.Decimal` with `ROUND_FLOOR` and `ROUND_CEILING` on $+, -, \times, /$. Transcendental evaluations `iv_exp` and `iv_ln` never rely on library transcendental rounding:
- `iv_exp_point(x)` scales $v = x/2^m$ to $|v| \le 1/4$, sums $\sum_{n=0}^N v^n/n!$ with Lagrange remainder $|R_N| \le 2|v|^{N+1}/(N+1)!$, and squares $m$ times.
- `iv_ln2` sums $2 \sum_{n=0}^M ((2n+1) 3^{2n+1})^{-1}$ with remainder $\le 9/(4(2M+3)3^{2M+3})$; `iv_ln_point(x)` reduces $x = 2^k v$ with $v \in [0.7, 1.4]$, sets $w = (v-1)/(v+1)$, and sums $2 \sum_{n=0}^M w^{2n+1}/(2n+1)$ with remainder $\le 2|w|^{2M+3}/((2M+3)(1-w^2))$.

For the power series $g_p(s) = s\ln s \cdot p + \sum_{k \ge 2} c_{k, s} p^k$ (`2026-12-03-codex-attack-duplication.md`, §5), $c_{k, s} = \binom{s+k-1}{k}((-1)^{k+1} J_{k,1} - J_{k,s})$ with $J_{2,s} = \ln(s+1) - \ln s$ and $J_{k+1,s} = J_{k,s} - J_{k,s+1}$. The script builds certified intervals for $c_{k, s}$ ($1 \le s \le 135$, $2 \le k \le 410$) at 230-digit working precision (tracking all cancellation rigorously) and evaluates $g_{p_m}^{(j)}(s)$ ($j \in \{0, 1, 2, 3\}$) at each subinterval midpoint $p_m$ at 65-digit working precision (sufficient to absorb the $\le 10^{32}$ peak of $\binom{s+k-1}{k} p^k$), with geometric tail majorant
$$\sum_{k > K} (k)_j |c_{k, s}| p_m^{k-j} \le \frac{2\ln 2\,\binom{s+K}{K+1} (K+1)_j p_m^{K+1-j}}{1 - p_m (s+K+1)/(K+2-j)}$$
whenever $r_j := p_m(s+K+1)/(K+2-j) < 1$ (valid since $k \mapsto (s+k)/(k+1-j)$ is nonincreasing for $s \ge 1$).

From the integral formula for $g_p^{(j)}(s)$ ($j \ge 2$), $t/(-\ln(1-t)) \le 1$, $(1+pt)^{-s-j} \le 1$, and $(1-t)^{s-1}(1-pt)^{-s-j} \le q^{-j-1}$ yield
$$|g_p^{(j)}(s)| \le M_j(s; q_{\min}) := \frac{s(s+1)\cdots(s+j-1)}{j-1}\left(1 + q_{\min}^{-j-1}\right) \qquad (j \ge 2)$$
for all $p \in [p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ ($q_{\min} = 1 - p_{\mathrm{hi}}$). Thus on $[p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ with half-width $\delta$:
$$g_p^{(j)}(s) \in g_{p_m}^{(j)}(s) + [-\delta, \delta] g_{p_m}^{(j+1)}(s) + [-\tfrac{1}{2}\delta^2, \tfrac{1}{2}\delta^2] M_{j+2}(s; q_{\min}) \qquad (j = 0, 1, 2).$$
Using $g_p(s) \le h(p)(s-1) \le h(p)s$ (from $T \in [0, 1]$), the output tail $s > S$ is dominated by $\bar{\rho}^s$ where $\bar{\rho} = \exp(h(p_{\mathrm{hi}}) - z_{\mathrm{lo}}) < 1$, giving closed-form geometric tail enclosures for $Z(p, z)$, $\mathbb{E}[S]$, $\mathbb{E}[g_p'(S)]$ (via $|g_p'(s)| \le s\ln s + p_{\mathrm{hi}} M_2(s) \le (1 + p_{\mathrm{hi}}(1+q_{\min}^{-3})) s(s+1)$), and $\mathbb{E}[g_p''(S)]$, while dropping the nonnegative tail of $\mathbb{E}[(g_p'(S) - S z'(p))^2]$ in the lower bound for $z''(p)$. Running `dup_convexity_and_high_dup.py` certifies:
- $\Psi(421/1000) \in [0.99909777, 0.99909879] < 1$ and $\Psi(211/500) \in [1.00656931, 1.00657059] > 1$;
- $U''(p) \ge 1.00002277 > 1$ across 275 adaptive subintervals partitioning $[2/25, 422/1000]$. $\square$

### 3. Proof of Claim 3 (Strong convexity on $(0, p_* + \epsilon)$)

By `2026-12-03-codex-attack-duplication.md` (Claims 2, 4, 5), $c(p) = U(p)$ for all $p \in (0, p_*]$ and $p_* < 211/500 = 422/1000$. By Claims 1 and 2, $U''(p) > 1$ for all $p \in (0, 422/1000]$, so $f(p) := c(p) - \frac{1}{2} p^2$ satisfies $f''(p) > 0$ on $(0, p_*]$, hence $f'$ is strictly increasing on $(0, p_*]$. By `2026-12-02-codex-open-entropy.md` (Claim 1), $c$ (and thus $f$) is $C^1$ on $(0, 1)$. By `2026-12-03-codex-scheduled.md` (Claim 1), $f$ is strictly convex on an open interval $(p_* - \epsilon, p_* + \epsilon)$, so $f'$ is strictly increasing on $(p_* - \epsilon, p_* + \epsilon)$. Since the two intervals overlap on $(p_* - \epsilon, p_*]$, $f'$ is strictly increasing on $(0, p_* + \epsilon)$, so $f$ is strictly convex on $(0, p_* + \epsilon)$. $\square$

### 4. Proof of Claim 4 (Shifted-Poisson birth derivative and second-order Charlier expansion)

Write $W_\lambda(y \mid k) = e^{-\lambda} \lambda^{y-k}/(y-k)!$ ($y \ge k$) and $Q_Y(y) = \sum_{k=0}^y \nu(k) W_\lambda(y \mid k)$.

**(a) Exact birth-process derivative and universal bound.** Since $\nu(0) > 0$, $Q_Y(y) \ge \nu(0) e^{-\lambda} \lambda^y/y! > 0$ for all $y \ge 0$, so $|\ln Q_Y(y)| = O_\lambda(1 + y \ln(y+2))$ locally uniformly on $\lambda \in (0, \infty)$. Together with $|\partial_\lambda W_\lambda(y \mid k)| \le W_\lambda(y-1 \mid k) + W_\lambda(y \mid k)$ and $\mathbb{E}[Y \ln(Y+2)] \le \mathbb{E}[Y^2] < \infty$, dominated convergence justifies termwise differentiation of $I(K; Y) = H(Y) - H(Z)$ using $\partial_\lambda W_\lambda(y \mid k) = W_\lambda(y-1 \mid k) - W_\lambda(y \mid k)$ (with $W_\lambda(y-1 \mid k) = 0$ for $y \le k$):
$$\frac{d}{d\lambda} I(K; Y) = \sum_{k \ge 0} \sum_{y \ge k} \nu(k)\big(W_\lambda(y-1 \mid k) - W_\lambda(y \mid k)\big)\ln\frac{W_\lambda(y \mid k)}{Q_Y(y)}.$$
Reindexing the first sum by $y \mapsto y + 1$ yields
$$\frac{d}{d\lambda} I(K; Y) = \sum_{y \ge 0} Q_Y(y) \sum_{k \le y} \pi_y(k) \ln\frac{\pi_{y+1}(k)}{\pi_y(k)} = -\mathbb{E}_Y\!\left[D(\pi_Y \| \pi_{Y+1})\right].$$
For each $y \ge 0$, $W_\lambda(y+1 \mid k) = \frac{\lambda}{y+1-k} W_\lambda(y \mid k)$ for $k \le y$, and $W_\lambda(y+1 \mid y+1) = e^{-\lambda}$, so
$$Q_Y(y+1) = Q_Y(y)\,\mathbb{E}_{\pi_y}\!\left[\frac{\lambda}{y+1-K}\right] + \nu(y+1) e^{-\lambda}.$$
Hence, setting $X_y := \frac{y+1}{y+1-K} = 1 + \frac{K}{y+1-K} \ge 1$ and $B_y := \frac{(y+1)\nu(y+1) e^{-\lambda}}{\lambda Q_Y(y)} \ge 0$,
$$D(\pi_y \| \pi_{y+1}) = \ln\big(\mathbb{E}_{\pi_y}[X_y] + B_y\big) - \mathbb{E}_{\pi_y}[\ln X_y] = \ln\mathbb{E}_{\pi_y}[X_y] - \mathbb{E}_{\pi_y}[\ln X_y] + \ln\!\left(1 + \frac{B_y}{\mathbb{E}_{\pi_y}[X_y]}\right).$$
Using $\ln \mathbb{E}[X_y] \le \mathbb{E}[X_y] - 1$, $u - \ln(1+u) \le u^2/2$ for $u = \frac{K}{y+1-K} \ge 0$, and $\ln(1 + B_y/\mathbb{E}[X_y]) \le B_y$ (since $\mathbb{E}[X_y] \ge 1$), we obtain
$$D(\pi_y \| \pi_{y+1}) \le \frac{1}{2}\,\mathbb{E}_{\pi_y}\!\left[\frac{K^2}{(y+1-K)^2}\right] + \frac{(y+1)\nu(y+1)e^{-\lambda}}{\lambda Q_Y(y)}.$$
Multiplying by $Q_Y(y)$ and summing over $y \ge 0$ (where $y - K = Z \sim \mathrm{Pois}(\lambda)$ is independent of $K$, and $Q_Y(y)$ cancels in the second term) yields
$$0 \le -\frac{d}{d\lambda} I(K; K+Z) \le \frac{\mathbb{E}[K^2]}{2}\,\mathbb{E}\!\left[\frac{1}{(Z+1)^2}\right] + \frac{e^{-\lambda}}{\lambda}\,\mathbb{E}[K].$$
Finally, $\frac{1}{(Z+1)^2} \le \frac{2}{(Z+1)(Z+2)}$ has Poisson expectation $\frac{2(1 - e^{-\lambda}(1+\lambda))}{\lambda^2} \le \frac{2}{\lambda^2}$, $\lambda e^{-\lambda} \le e^{-1}$ gives $e^{-\lambda}/\lambda \le e^{-1}/\lambda^2$, and $\mathbb{E}[K] \le \mathbb{E}[K^2]$ for integer $K \ge 0$, completing (a).

**(b) Second-order Charlier expansion.** Let $L_k(Z) = (Z)_k / \lambda^k$, $L_\nu(Z) = \sum_{k=0}^m \nu(k) L_k(Z)$, $\Delta_k = L_k(Z) - 1$, $\Delta_\nu = L_\nu(Z) - 1$, and $\phi(u) = u\ln u - u + 1$. By the divergence chain rule (`2026-12-02-codex-sync-duplication.md`, §3),
$$I(K; K+Z) = \mathbb{E}\!\left[\sum_{k=0}^m \nu(k)\phi(1 + \Delta_k) - \phi(1 + \Delta_\nu)\right].$$
Taylor expansion at $u = 1$, together with finiteness at $u = 0$ and sub-quintic growth as $u \to \infty$, gives an absolute constant $C > 0$ such that
$$\phi(u) = \frac{1}{2}(u-1)^2 - \frac{1}{6}(u-1)^3 + \frac{1}{12}(u-1)^4 + R_5(u), \qquad |R_5(u)| \le C |u-1|^5 \quad (\forall u \ge 0).$$
Define the orthogonal Charlier polynomials $C_j(Z; \lambda)$ via the generating function $e^{-\lambda t}(1+t)^Z = \sum_{j=0}^\infty C_j(Z; \lambda) t^j / j!$. Explicitly, $C_0 = 1$, $C_1 = Z - \lambda$, $C_2 = (Z-\lambda)^2 - Z$, and $\mathbb{E}[C_j C_\ell] = j! \lambda^j \delta_{j,\ell}$. Multiplying by $e^{\lambda t}$ gives $\sum_{k=0}^\infty L_k(Z) (\lambda t)^k/k! = (1+t)^Z$, so equating coefficients of $t^k$ yields the exact identity
$$L_k(Z) = 1 + \sum_{j=1}^k \binom{k}{j} \frac{C_j(Z; \lambda)}{\lambda^j}. \tag{2}$$
Note that $\Delta_0 \equiv 0$, so $\Delta_\nu = \sum_{k=1}^m \nu(k)\Delta_k$. Split $\Delta_k = A_k + B_k$, where $A_k = k \frac{C_1}{\lambda} + \binom{k}{2} \frac{C_2}{\lambda^2}$ and $B_k = \sum_{j=3}^k \binom{k}{j} \frac{C_j}{\lambda^j}$.

Now assume $\lambda \ge 100 m^4$ and $1 \le k \le m$. Set $E = \{|Z - \lambda| \le \lambda^{5/8}\}$; by Poisson Chernoff bounds, $\Pr(E^c) \le 2\exp(-\frac{1}{3}\lambda^{1/4})$. Since $L_k(Z) \le (Z/\lambda)^k = (1 + (Z-\lambda)/\lambda)^k \le \exp(\frac{k}{\lambda}(Z-\lambda))$ and $10k/\lambda \le 1/10$,
$$\mathbb{E}[L_k(Z)^{10}] \le \exp\!\left(\lambda(e^{10k/\lambda} - 1 - 10k/\lambda)\right) \le \exp(100 k^2/\lambda) \le e,$$
so $\mathbb{E}[|\Delta_k|^{10}] \le 2^{12}$. Write $L_k(Z) = \prod_{i=0}^{k-1}(1 + X_i)$ with $X_i = (Z - \lambda - i)/\lambda$. On $E$, $\sum_{i=0}^{k-1} |X_i| \le k(\lambda^{-3/8} + m\lambda^{-1}) \le 2m\lambda^{-3/8} < 1/2$, whence $|\Delta_k| \le 2\sum_{i=0}^{k-1} |X_i| \le 2k(|Z-\lambda| + k)/\lambda$. Using $\mathbb{E}[|Z-\lambda|^{2r}] = O_r(\lambda^r)$ on $E$ and Cauchy–Schwarz against $\Pr(E^c)^{1/2}$ on $E^c$ yields $\mathbb{E}[|\Delta_k|^5] \le C' m^5 \lambda^{-5/2}$. Since $\Delta_0 = 0$, both $\sum_k \nu(k)\mathbb{E}[|\Delta_k|^5]$ and (by Jensen on $\Delta_\nu = \epsilon \sum_{k \ge 1} (\nu(k)/\epsilon)\Delta_k$) $\mathbb{E}[|\Delta_\nu|^5]$ are bounded by $C' \epsilon m^5 \lambda^{-5/2}$.

Similarly, on $E$ the elementary symmetric polynomial expansion of $\prod_{i=0}^{k-1}(1+X_i)$ gives
$$B_k = -\binom{k}{2}(k-2)\frac{Z-\lambda}{\lambda^2} + \frac{\sum_{0 \le i < j < k} i j}{\lambda^2} + \sum_{r=3}^k e_r(X_0, \dots, X_{k-1}),$$
so $|B_k| \le C''(k^3 |Z-\lambda| \lambda^{-2} + k^4 \lambda^{-2} + k^3(|Z-\lambda|+k)^3 \lambda^{-3})$ on $E$, yielding $\|B_k\|_4 \le C''' k^3 \lambda^{-3/2}$, while $\|A_k\|_4 \le C''' k \lambda^{-1/2}$ and $\|A_k - k C_1/\lambda\|_4 \le C''' k^2 \lambda^{-1}$. Applying Hölder's inequality to $(A_k + B_k)^3 - A_k^3$ and $(k C_1/\lambda + (\Delta_k - k C_1/\lambda))^4 - (k C_1/\lambda)^4$ (and identically to $\Delta_\nu$, preserving the factor $\epsilon$), every omitted term is bounded by $O(\epsilon m^6 \lambda^{-5/2})$. The exact leading expectations from (2) and $\mathbb{E}[C_1^2] = \lambda$, $\mathbb{E}[C_2^2] = 2\lambda^2$, $\mathbb{E}[C_1^3] = \lambda$, $\mathbb{E}[C_1^2 C_2] = \mathbb{E}[(C_2 + C_1 + \lambda) C_2] = 2\lambda^2$, $\mathbb{E}[C_1^4] = 3\lambda^2 + \lambda$ are:
- Quadratic: $\frac{1}{2}\big(\frac{\operatorname{Var}(K)}{\lambda} + \frac{2\operatorname{Var}(\binom{K}{2})}{\lambda^2}\big) + O(\epsilon m^6 \lambda^{-3})$,
- Cubic: $-\frac{1}{6\lambda^2}\big[\mathbb{E}[K^3] - \mu^3 + 6\big(\mathbb{E}[K^2\binom{K}{2}] - \mu^2\mathbb{E}[\binom{K}{2}]\big)\big] + O(\epsilon m^6 \lambda^{-5/2})$,
- Quartic: $+\frac{1}{4\lambda^2}(\mathbb{E}[K^4] - \mu^4) + O(\epsilon m^5 \lambda^{-5/2})$,

where $\mu = \mathbb{E}[K]$. In the coefficient of $\lambda^{-2}$, the fourth moment $\mathbb{E}[K^4]$ has total weight $\frac{1}{4} - \frac{1}{2} + \frac{1}{4} = 0$, and collecting the remaining moments simplifies algebraically to
$$\frac{1}{4}(\mathbb{E}[K^2] - \mu^2) - \frac{1}{4}(\mathbb{E}[K^2] - \mu^2)^2 - \frac{1}{6}(\mathbb{E}[K^3] - 3\mu\mathbb{E}[K^2] + 2\mu^3) = \frac{v - v^2 - \frac{2}{3} m_3}{4}.$$
This proves Claim 4(b). $\square$

### 5. Proof of Claim 5 (High-duplication second-order expansion and IBP identity)

Let $Q_P(t) = \sum_{r \ge 1} P(r) h_r(t)$ with $h_r(t) = t^{r-1} e^{-t}/(r-1)!$, and $F_P(t) = e^t Q_P(t) = \sum_{r \ge 1} P(r) t^{r-1}/(r-1)!$. Since $P(r) \le C_1 e^{-c_0 r}$, $F_P$ is entire of exponential type $\le e^{-c_0}$ and $Q_P(t) \le C_1 e^{-c_0} e^{-(1 - e^{-c_0}) t}$.

**Finiteness and IBP identity.** Because $P(2) = P(3) = 0$, every $r \in \operatorname{supp}(P) \setminus \{1\}$ has $r \ge 4$, so $\mathbb{E}[G^{-2} \mid R=r] = 1/((r-1)(r-2)) \le 1$. By Jensen and Hölder, $v(t)^2 \le \mathbb{E}[(R-1)^4 \mid G=t]$, $|m_3(t)| \le 8\mathbb{E}[(R-1)^3 \mid G=t]$, and $v(t)\mu(t) \le \mathbb{E}[(R-1)^2 + (R-1)^3 \mid G=t]$, so all expectations in Claim 5 are finite. Under the posterior $\pi_t(r) \propto (P(r)/(r-1)!) e^{(r-1)\ln t}$ (an exponential family in $\theta = \ln t$ with cumulant generating function $\ln F_P(e^\theta)$), successive differentiation gives $\mu(t) - 1 = t (\ln F_P(t))'$, $v(t) = t \mu'(t)$, and $m_3(t) = t v'(t)$, while $Q_P'(t) = Q_P(t)((\mu(t)-1)/t - 1)$. Thus
$$\mathbb{E}_P\!\left[\frac{m_3(G)}{G^2}\right] = \int_0^\infty \frac{Q_P(t)}{t}\,v'(t)\,dt = \left[\frac{Q_P(t) v(t)}{t}\right]_0^\infty - \int_0^\infty v(t)\,\frac{d}{dt}\!\left(\frac{Q_P(t)}{t}\right) dt.$$
As $t \downarrow 0$, $Q_P(t) v(t) \le \sum_{r \ge 4} P(r)(r-1)^2 h_r(t) = O(t^3)$, so $Q_P(t) v(t)/t = O(t^2) \to 0$; as $t \to \infty$, $Q_P(t) v(t) = O((1+t^2) e^{-(1-e^{-c_0})t}) \to 0$. Using $(Q_P(t)/t)' = (Q_P(t)/t)((\mu(t)-2)/t - 1)$ gives $\mathbb{E}_P[m_3(G)/G^2] = \mathbb{E}_P[v(G)/G - v(G)(\mu(G)-2)/G^2]$, and substituting into $\kappa(P)$ yields the second expression.

**Second-order expansion.** By `2026-12-02-codex-sync-duplication.md` (eq. (1)), $I_P(R; S) = I_P(R; G) + J_p(P)$, where $J_p(P) = I_P(R; S \mid G) = \int_0^\infty Q_P(t) I(R; S \mid G=t)\,dt$ and $S \mid (R=r, G=t) \sim r + \mathrm{Pois}(\frac{p}{q} t)$. Fix $\theta = \frac{1}{2}(1 - e^{-c_0}) > 0$ and set $C_* = \max(12/\theta, 3/\ln(4/e), 3/c_0)$ and $m = m(q) = \lceil C_* \ln(1/q) \rceil$. Let $a_m = P(R \le m) = 1 - O(q^3)$ and $P^{\le m}(r) = P(r)/a_m$ ($r \le m$). By `2026-12-02-codex-sync-duplication.md` (eq. (6)),
$$0 \le J_p(P) - a_m J_p(P^{\le m}) \le \frac{q}{2p}\sum_{r > m} r P(r) = O(q^4 \ln(1/q)).$$
For $P^{\le m}$, set $t_0 = q^{3/4}$; then for small $q$ and all $t \ge t_0$, $\lambda = \frac{p}{q} t \ge \frac{1}{2} q^{-1/4} \ge 100 m^4$.
- On $t \in (0, t_0]$: $Q_{P^{\le m}}(t) \epsilon_m(t) = a_m^{-1} \sum_{4 \le r \le m} P(r) h_r(t) \le \frac{1}{6 a_m} t^3$ and $Q_{P^{\le m}}(t) \ge P(1) e^{-t}$, so $\epsilon_m(t) = O(t^3)$ uniformly in $m$. Hence $I_{P^{\le m}}(R; S \mid G=t) \le H(R \mid G=t) \le H_2(\epsilon_m(t)) + \epsilon_m(t) \ln m = O(t^3(|\ln t| + \ln m))$, whose integral over $(0, q^{3/4}]$ is $O(q^3 |\ln q|)$.
- On $t \in [t_0, \infty)$: applying Claim 4(b) to $K = R - 1 \mid (G = t)$ gives remainder at most $C_0 m^6 (q/p)^{5/2} \int_{t_0}^\infty Q_{P^{\le m}}(t) \epsilon_m(t) t^{-5/2}\,dt$. Splitting at $t = 1$ (using $Q_{P^{\le m}}(t)\epsilon_m(t) \le C t^3$ on $[t_0, 1]$ and $\epsilon_m(t) \le 1$ on $[1, \infty)$) bounds the integral by a constant independent of $m, q$, so the total remainder is $O(q^{5/2}(\ln(1/q))^6)$.
- Substituting $1/\lambda = (q/t)(1 + q + O(q^2))$ and $1/\lambda^2 = (q^2/t^2)(1 + O(q))$ and restoring the $(0, t_0]$ integral of the main terms (an error of $O(q t_0^3 + q^2 t_0^2) = O(q^{13/4})$) gives
  $$a_m J_p(P^{\le m}) = a_m \mu_{P^{\le m}}\!\left(\beta(P^{\le m}) q + \frac{\kappa(P^{\le m})}{2} q^2\right) + O\!\left(q^{5/2}(\ln(1/q))^6\right).$$
- Finally, compare the integrals for $a_m Q_{P^{\le m}}$ and $Q_P$ by splitting at $T_m = m/4$. For $t \ge T_m$, $\int_{T_m}^\infty h_r(t)\,dt \le e^{-\theta T_m}(1-\theta)^{-r}$ implies the tail integrals of all moments through order $4$ are $O(e^{-\theta m/4}) = O(q^3)$. For $0 < t \le T_m$ and $r > m$, $h_r(t) \le e^{-t}(et/(r-1))^{r-1} \le e^{-t}(e/4)^{r-1}$ and $t^{r-1} \le t^3 (m/4)^{r-4}$ give $\delta_j(t) := \sum_{r > m} P(r)(r-1)^j h_r(t) \le C t^3 e^{-t}(e/4)^m$; since $Q_P(t) \ge a_m Q_{P^{\le m}}(t) \ge P(1) e^{-t}$, the $e^{-t}$ cancels on dividing, so the discrepancy between the posterior moment integrals on $(0, T_m]$ is $O((e/4)^m) = O(q^3)$. Dividing by $\mu_P$ proves Claim 5. $\square$

### 6. Numerical Evidence for Claim 6

In `code/dup_convexity_and_high_dup.py`, the Gamma channel $G \mid R=r \sim \mathrm{Gamma}(r, 1)$ is solved on $R \le 130$ with $1400$-node Gauss–Legendre quadrature in $u = \sqrt{t}$ on $[0, \sqrt{240}]$ (all row integrals equal $1$ to $12$ decimals). Dinkelbach + Blahut–Arimoto yields:
- $c_\Gamma \approx 0.1990810$ nats ($0.2872132$ bits), $\mu_\Gamma \approx 2.519659$,
- $\beta \approx 0.0880388$ nats ($0.1270132$ bits), $\kappa_\Gamma \approx +0.0787576$ nats ($+0.1136232$ bits; IBP check discrepancy $2.78 \times 10^{-16}$),
- KKT slacks $D(h_r \| Q_\Gamma) - c_\Gamma r$ for $r = 1, \dots, 8$: `[0.0, -0.078007, -0.025430, -0.001216, 0.0, -0.004591, -0.006678, -0.005433]`.

Selected values of the exact fixed-prior second derivative $\partial_p^2 F(P_p, p)$ at the certified near-optimizers stored in `code/dup_certified_bounds.jsonl` (in nats):

| $p$ | $0.05$ | $0.10$ | $0.25$ | $0.42$ | $0.50$ | $0.60$ | $0.75$ | $0.90$ | $0.95$ | $0.98$ | $1^-$ ($\kappa_\Gamma$) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\partial_p^2 F(P_p, p)$ | $15.8915$ | $6.8744$ | $1.9305$ | $0.7846$ | $0.5399$ | $0.3422$ | $0.1786$ | $0.1099$ | $0.0919$ | $0.0827$ | $0.0788$ |

## Verification

Run the standalone verification and certification script from the repository root:

```sh
python3 attempts/binary-duplication-channel/code/dup_convexity_and_high_dup.py
```

It exits with status `0` (zero warnings, runtime ~87 s) and checks:
1. **Claim 1 endpoint:** Outward-rounded `Decimal` enclosure of $\Phi(2/25)$ is $[2.07869672531, 2.07869672531] > 2$.
2. **Claim 2 interval certificates (pure stdlib `decimal`):**
   - $\Psi(421/1000) \in [0.999097770368, 0.999098781349] < 1$ and $\Psi(211/500) \in [1.00656931334, 1.00657058403] > 1$;
   - $U''(p) \ge 1.00002277 > 1$ across 275 adaptive subintervals partitioning $[2/25, 422/1000]$ (minimum attained on $[0.4219921875, 0.422]$).
3. **Claim 4 numerical checks:** Birth-process derivative matches central finite differences to relative error $\le 1.31 \times 10^{-7}$ across 20 $(\nu, \lambda)$ tests; max ratio to the tight bound in Claim 4(a) is $0.7585 \le 1$; the Charlier expansion error times $\lambda^3$ stabilizes cleanly at $\lambda = 200, 400, 800$.
4. **Claim 5 numerical checks:** For $P = 0.73\delta_1 + 0.22\delta_5 + 0.05\delta_{11}$, the IBP identity matches to $-2.00 \times 10^{-15}$, and $F(P, 1-q) - (F_\Gamma(P) + \beta(P) q + \frac{1}{2}\kappa(P) q^2)$ equals $+1.331 \times 10^{-7}, +1.658 \times 10^{-8}, +2.069 \times 10^{-9}, +2.583 \times 10^{-10}$ at $q = 0.02, 0.01, 0.005, 0.0025$ (constant $q^3$ ratio $+0.0165$).
5. **Claim 6 computation:** Gamma-channel solution ($R_{\max} = 130$) and fixed-prior curvatures $\partial_p^2 F(P_p, p)$ at 10 certified points from `code/dup_certified_bounds.jsonl`.

No Lean 4 formalization was attempted; the frozen `Statement` asks for global convexity on $(0, 1)$, which remains open above $p_* + \epsilon$.

## Dead Ends

1. **Pointwise convexity of the dual integrand $\Phi_s(p) = (g_p(s) - h(p)s)/q$:** Because $U(p) = \sup_Q \big(\frac{H(Q)}{q\mathbb{E}_Q[S]} + \frac{\mathbb{E}_Q[\Phi_S(p)]}{\mathbb{E}_Q[S]}\big)$ and $H(Q)/q$ is convex in $p$, convexity of $\Phi_s(p)$ for all $s$ (or of the objective at fixed $Q = Q_p^*$) would have yielded a three-line global proof of $U''(p) > 0$ on $(0, 1)$. However, $\Phi_s''(p)$ turns negative around $p \approx 0.15$, and even the fixed-$Q_p^*$ curvature $U''(p) - \operatorname{Var}_{Q_p^*}(g_p'(S) - S z'(p))/(q \mathbb{E}_{Q_p^*}[S])$ turns negative near $p \approx 0.32$. The positive variance term from the variation of $Q_p^*$ with $p$ is essential above $p \approx 0.32$.
2. **Universal fixed-input degradedness / convexity:** As already ruled out by the counterexample $P = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$ in `2026-12-02-codex-open-entropy.md`, $p \mapsto I_P(R; S_p)$ is not convex for arbitrary $P$, so no black-box channel-mixture degradedness proof can establish global convexity.
3. **Turning $\kappa_\Gamma > 0$ into a rigorous proof of strict convexity on $(1 - \epsilon, 1)$:** By the chord-touching lemma, strict convexity on $(1 - \epsilon, 1)$ would follow from $\lim_{p \uparrow 1} \partial_p^2 F(P_p, p) = \kappa_\Gamma > 0$. Although $\partial_p^2 f_K(\frac{p}{q} t) = \frac{1}{p^2 q^2}\frac{d}{d\lambda}(\lambda^2 f_K'(\lambda)) - \frac{2\lambda}{p^2 q} f_K'(\lambda)$ isolates the leading $1/q$ cancellation cleanly and Claim 4(a) gives a sharp universal bound on the second term, the first term $\frac{d}{d\lambda}(\lambda^2 f_K'(\lambda))$ still exhibits two levels of cancellation among the exact terms of $f_K''(\lambda)$ for unbounded $K$, and proving a rigorous uniform bound on $\partial_p^2 J_p(P_p)$ for the moving infinite-support optimizers $P_p$ (plus certifying $P_\Gamma(2) = P_\Gamma(3) = 0$ and $\kappa_\Gamma > 0$ from a Gamma-channel duality certificate via Landau–Kolmogorov derivative bounds) was not completed here.

## Novelty Check

We read all nine prior attempts in `attempts/binary-duplication-channel/`, Mitzenmacher (2008), Cheraghchi–Ribeiro (2019, arXiv:1806.06218v2), Iyengar–Siegel–Wolf (2016), Kovačević (arXiv:2607.28281), and Bouette–Pearson–Con–Ribeiro (arXiv:2608.01433), and ran web searches on `"sticky channel" OR "geometric duplication channel" capacity convexity Cheraghchi Ribeiro` and `"shifted Poisson" OR "Poisson noise" "mutual information" asymptotic expansion "1/\lambda^2" OR "third central moment" OR "skewness"`.
- Prior convexity results for $C_{\mathrm{dup}}(p)$ covered only an unspecified small neighborhood $(0, \epsilon_0)$ (`2026-12-02-codex-scheduled.md`), an unspecified local neighborhood $(p_* - \epsilon_*, p_* + \epsilon_*)$ (`2026-12-03-codex-scheduled.md`), and discrete grid triples (`2026-11-30-claude-opus-5-5-certified-bounds.md`). Strong convexity on the entire exact-capacity regime $(0, p_*]$ (and $(0, p_* + \epsilon)$), with a purely analytical proof on $(0, 2/25]$ and a stdlib-only interval certificate on $[2/25, 422/1000]$, is new.
- Prior high-duplication analysis (`2026-12-02-codex-sync-duplication.md`) stopped at first order $c_\Gamma + \beta(1-p) + o(1-p)$ with $O_m(\lambda^{-1/2})$ error in $\lambda I(K; K+Z)$. The exact second-order Charlier expansion with explicit $\frac{v - v^2 - \frac{2}{3} m_3}{4\lambda^2}$ term and $\epsilon$-weighted remainder, the universal $\lambda^{-2}$ birth-process derivative bound, the $O(q^2)$ high-duplication expansion for priors omitting $\{2, 3\}$, and the IBP formula for $\kappa(P)$ are new.

## What Remains Open

1. **Convexity on $[p_* + \epsilon, 1)$ (and global convexity in the frozen Lean `Statement`):** Convexity is now proved on $(0, p_* + \epsilon)$ ($p_* > 0.421$). Proving convexity on $[p_* + \epsilon, 1)$ remains open. Two concrete next steps are:
   - Near $p = 1$: rigorously certify $P_\Gamma(2) = P_\Gamma(3) = 0$ and $\kappa_\Gamma > 0$ from a Gamma-channel duality gap, and prove $\liminf_{p \uparrow 1} \partial_p^2 F(P_p, p) > 0$ to obtain strict convexity on $(1 - \epsilon_1, 1)$.
   - On the compact interior $[p_* + \epsilon, 1 - \epsilon_1]$: our numerics show $\partial_p^2 F(P_p, p) > 0.08$ everywhere; because $\partial_p^2 F(P, p)$ is a functional of the output law $Q = P W_p$ alone via the Yule generator $\mathcal{L} Q(s) = (s-1)Q(s-1) - s Q(s)$, a quantitative continuity bound in $D(Q \| \tilde{Q})$ could potentially turn finite grid duality certificates into interval convexity on compact subintervals.
2. **Exact capacity formula above $p_*$:** For $p > p_*$, $c(p) < U(p)$ and the optimal support has infinite complement; no closed-form expression for $C_{\mathrm{dup}}(p)$ or $C_\Gamma$ is known.

## References

- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, 2008.
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related channels," *IEEE Trans. Inf. Theory*, vol. 65, no. 11, pp. 6950–6974, 2019 (arXiv:1806.06218v2).
- A. R. Iyengar, P. H. Siegel, and J. K. Wolf, "On the capacity of channels with timing synchronization errors," *IEEE Trans. Inf. Theory*, vol. 62, no. 2, pp. 793–810, 2016.
- M. Kovačević, "The capacity of a family of sticky channels," arXiv:2607.28281, 2026.
- C. Bouette, S. Pearson, R. Con, and J. Ribeiro, "Capacity of additive-noise sticky channels," arXiv:2608.01433, 2026.
- Prior attempts consulted in full:
  - `2026-11-28-claude-opus-5-5-convexity-numerics.md`
  - `2026-11-30-claude-opus-5-5-certified-bounds.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-02-codex-sync-duplication.md`
  - `2026-12-03-codex-attack-duplication.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md`
