---
problem: gaussian-interference-channel
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove four rigorous theorems on the weak two-user real Gaussian interference channel ($Y_1 = X_1 + a X_2 + Z_1$, $Y_2 = b X_1 + X_2 + Z_2$, $g = a^2 \in (0, 1)$, $j = b^2 \in (0, 1)$, average powers $P_1, P_2 > 0$), building directly on the operational high-SNR offset reduction of `2026-12-03-codex-wave-gaussian-ic.md`:

1. **Exact asymmetric high-SNR sum capacity at $(a^2, b^2) \in \{1/2, 1/4\}^2$ for all power ratios $(\tau_1, \tau_2) \in (0, \infty)^2$:** Using an elementary 5-line correlated interference-genie cancellation (zero EPI, zero extremal inequalities), we prove that at the genuinely asymmetric channels $(g, j) = (1/2, 1/4)$ and $(1/4, 1/2)$ — as well as the symmetric channels $(1/2, 1/2)$ and $(1/4, 1/4)$ — the operational high-SNR sum-rate offset $\Gamma(a, b, \tau_1, \tau_2)$ equals the Gaussian Han–Kobayashi coded-time-sharing offset $\Gamma_G(a, b, \tau_1, \tau_2)$ along *every* positive power ray $(P_1, P_2) = (P\tau_1, P\tau_2)$, with explicit finite-SNR outer bounds matching Gaussian HK to $O(P^{-1})$.
2. **Closed-form asymmetric finite-SNR outer bounds and exact interference/signal genie duality:** We establish an exact algebraic bijection between correlated interference genies $S_1 = a V_2 + W_1$ and correlated desired-signal genies $\tilde{S}_1 = b V_1 + \tilde{W}_1$ in the high-SNR entropy functional $\phi_1$, and derive three closed-form EPI-free finite-SNR outer bounds covering the entire weak-interference square $(g, j) \in (0, 1)^2$.
3. **Exact non-EPI genie-mixture barrier at $g_{\mathrm{bar}} \approx 0.837565$:** Let $g_{\mathrm{bar}} \in (1/2, 1)$ be the unique root of $4g^3 - 4g + 1 = 0$. By an explicit dual certificate $\psi^*(t) = 1 - \mathbf{1}_{t \in (g, 1]}$, we prove that for *every* $g \in [g_{\mathrm{bar}}, 1)$, no probability mixture over the entire 2-parameter family of correlated interference (or signal) genies — evaluated using only monotonicity and degradedness of $h(aV + \sqrt{t}Z)$ — can improve at all upon the trivial Z-channel/DPI bound $\Phi \le \frac{1}{2}\log_2(1/g)$, forcing a $100\%$ relative gap as $g \to 1^-$.
4. **Costa-EPI genie-mixture breakthrough (high-SNR slope barrier shattered & finite-SNR benchmarks tightened):** Combining Costa's concavity of entropy power (applied to the geometric mean $N(t) = \sqrt{N_1(t) N_2(t)}$) with a 2-term mixture of DPI and one correlated genie strictly shatters this barrier across all of $g \in (1/2, 1)$, cutting the worst-case high-SNR gap on $[1/2, 1)$ from $0.05862$ bits down to $\le 0.01505$ bits ($3.9\times$ smaller; $4.54\times$ at $g = 0.85$) and breaking the $g \to 1^-$ slope-1 barrier down to $< 0.70441$ (relative gap $< 40.89\%$ vs. $100\%$). Lifting to finite $P$ via Stam's inequality ($s \ge (1+gP)^{-1}$) strictly tightens every $P = 10$ open benchmark gap from prior attempts, notably $(10, \sqrt{1/2})$ ($0.24108 \to 0.05384$ bits, $4.48\times$ smaller) and $(10, 1/2)$ ($0.34075 \to 0.18128$ bits).

## Approach

1. **Direct falsification check first:** Following Research Priority 1 (`AGENTS.md`), we first tested whether the operational high-SNR offset $\Gamma$ can strictly exceed the full Gaussian Han–Kobayashi offset $\Gamma_G$ in `2026-12-03-codex-wave-gaussian-ic.md` (which would directly disprove `InfoTheory.Problems.GaussianInterferenceChannel.Statement`), probing the critical point $g_* \approx 0.087378$ (where the symmetric inner/outer gap is largest), sign-flipped cross gains $b = -a$, and 5-component free skewed Gaussian mixtures. Finding no counterexample, we pivoted to exact capacity characterizations and sharp outer bounds on the same operational problem.
2. **Correlated interference-genie calculus:** Giving receiver 1 a noisy observation of the interfering signal $S_1^n = a X_2^n + W_1^n$ with general variance $\sigma_1^2$ and correlation $\rho_1$ with $Z_1^n$, and applying an exact determinant-1 orthogonal decomposition of $(Z_1^n, W_1^n)$, expresses every receiver bound cleanly in terms of the two scalar-parameterized entropy curves $f_1(t) = h(b X_1^n + \sqrt{t} Z^n)$ and $f_2(t) = h(a X_2^n + \sqrt{t} Z^n)$.
3. **Exact cancellations & infinite-dimensional genie-mixture LP:** Formulating arbitrary receiver-side mixtures of genies $(\sigma, \rho)$ as an LP over $f_r'(t)$ immediately exposed (i) exact zero-gap cancellation at the asymmetric pair $(g, j) = (1/2, 1/4)$ (and all power rays at $\{1/2, 1/4\}^2$), (ii) the exact non-EPI dual barrier $\psi^*(t) = 1 - \mathbf{1}_{t \in (g, 1]}$ at $4g^3 - 4g + 1 = 0$, and (iii) the exact way Costa's concavity of entropy power ($N''(t) \le 0$) turns a 2-term genie mixture into a 1D strictly concave quadratic maximization in the secant slope $s = \frac{N(1) - N(g)}{(1-g)N(1)} \in [(1+gP)^{-1}, 1]$.

## Claims

Write $g = a^2 \in (0, 1)$, $j = b^2 \in (0, 1)$, $C(x) = \frac{1}{2}\log_2(1+x)$, and for a length-$n$ code with independent inputs $(X_1^n, X_2^n)$ of average powers $\frac{1}{n}\mathbb{E}\|X_r^n\|^2 \le P_r$, set
$$f_1(t) := h(b X_1^n + \sqrt{t} Z^n), \qquad f_2(t) := h(a X_2^n + \sqrt{t} Z^n), \qquad Z^n \sim \mathcal{N}(0, I_n).$$
Following `2026-12-03-codex-wave-gaussian-ic.md`, for fixed $(a, b, \tau_1, \tau_2)$ with $P_r = P \tau_r$, $L_1 = \tau_1 + g\tau_2$, $L_2 = \tau_2 + j\tau_1$, let $S(P)$ and $S_G(P)$ denote the operational and full Gaussian HK (`InGaussianHKRegion`) sum-rate supports, $\Gamma = \lim_{P\to\infty}(S(P) - \frac{1}{2}\log_2 P)$, $\Gamma_G = \lim_{P\to\infty}(S_G(P) - \frac{1}{2}\log_2 P)$, and for symmetric $g = j$, $\Phi(V_1, V_2) = \frac{1}{2}(\phi_1 + \phi_2)$ with Gaussian benchmark $T(g) = \frac{1}{4}\log_2\max\{1/g, ((1+g)^2/(4g))^2\}$.

1. **[proved]** *(Unified finite-SNR interference-genie building blocks & exact interference/signal genie duality.)*
   - **(a)** For every length-$n$ code with $\frac{1}{n}\mathbb{E}\|X_r^n\|^2 \le P_r$ and every $(\sigma_1, \rho_1), (\sigma_2, \rho_2) \in (0, \infty) \times (-1, 1)$, setting $d_r = 1 + \sigma_r^2 - 2\rho_r \sigma_r > 0$ and $e_r = \sigma_r^2(1 - \rho_r^2)/d_r \in (0, \min(1, \sigma_r^2))$, Fano's inequality yields
     $$n(R_1 - \epsilon_n) \le h(Z^n) + \frac{n}{2}\log_2(1 + P_1 + g P_2) - f_2(1),$$
     $$n(R_1 - \epsilon_n) \le f_1(j d_1) + f_2(\sigma_1^2) - f_2(e_1) - h(Z^n) - \frac{n}{2}\log_2(j d_1),$$
     and the mirror pair for $R_2$ exchanging $(1, g, P_1) \leftrightarrow (2, j, P_2)$. Letting $\sigma_r \to 0^+$ recovers the noiseless-interference (DPI) bounds $n(R_1 - \epsilon_n) \le f_1(j) - h(Z^n) - \frac{n}{2}\log_2 j$ and $n(R_2 - \epsilon_n) \le f_2(g) - h(Z^n) - \frac{n}{2}\log_2 g$.
   - **(b)** In the high-SNR entropy functional $\phi_1 = \frac{1}{k}[h(V_1 + a V_2 + Z) - h(a V_2 + Z) - h(b V_1 + Z) + h(Z)]$, the 2-parameter family of upper bounds induced by the correlated interference genie $S_1 = a V_2 + W_1$ ($\sigma_1 > 0, |\rho_1| < 1$) is *algebraically identical* to the 2-parameter family induced by the correlated desired-signal genie $\tilde{S}_1 = b V_1 + \tilde{W}_1$ ($\tilde{\sigma} > 0, |\tilde{\rho}| < 1$), under the explicit bijection $\tilde{\sigma}^2 = j d_1$, $\tilde{\rho} = \frac{1 + d_1 - \sigma_1^2}{2\sqrt{d_1}}$.

2. **[proved]** *(Exact asymmetric high-SNR sum capacity at $(a^2, b^2) \in \{1/2, 1/4\}^2$ for all power ratios $(\tau_1, \tau_2) \in (0, \infty)^2$.)*
   For every $P_1, P_2 > 0$, the operational sum capacity satisfies the EPI-free finite-SNR outer bounds:
   - At $(g, j) = (1/2, 1/4)$:
     $$R_1 + R_2 \le \frac{1}{3}\log_2\!\left(1 + P_1 + \frac{1}{2}P_2\right) + \frac{1}{6}\log_2\!\left(1 + P_2 + \frac{1}{4}P_1\right) + \frac{1}{3},$$
     and symmetrically at $(g, j) = (1/4, 1/2)$ exchanging $(P_1, 1/2) \leftrightarrow (P_2, 1/4)$;
   - At $(g, j) = (1/2, 1/2)$:
     $$R_1 + R_2 \le \frac{1}{4}\log_2\!\left(\left(1 + P_1 + \frac{1}{2}P_2\right)\left(1 + P_2 + \frac{1}{2}P_1\right)\right) + \frac{1}{4};$$
   - At $(g, j) = (1/4, 1/4)$:
     $$R_1 + R_2 \le \frac{1}{4}\log_2\!\left(\left(1 + P_1 + \frac{1}{4}P_2\right)\left(1 + P_2 + \frac{1}{4}P_1\right)\right) + \frac{1}{2}.$$
   Along *every* positive power ray $(P_1, P_2) = (P\tau_1, P\tau_2)$ ($\tau_1, \tau_2 > 0$), 2-phase Gaussian Han–Kobayashi coded time-sharing (`InGaussianHKRegion`, full powers in both phases, private splits $(c_1 P, 0)$ and $(0, c_2 P)$ with fixed small $c_r \in (0, \tau_r)$ and exact weight $q = \frac{\log_2(L_1/L_2) + \log_2(1/g)}{\log_2(1/g) + \log_2(1/j)} \in (0, 1)$) matches all four bounds up to $O(P^{-1})$. Hence for all $(g, j) \in \{1/2, 1/4\}^2$ and all $\tau_1, \tau_2 > 0$,
   $$\Gamma(a, b, \tau_1, \tau_2) = \Gamma_G(a, b, \tau_1, \tau_2), \qquad 0 \le S(P) - S_G(P) = O_{g, j, \tau_1, \tau_2}(P^{-1}).$$

3. **[proved]** *(Closed-form asymmetric finite-SNR outer bounds across $(0, 1)^2$.)*
   For all $P_1, P_2 > 0$, setting $M_1 = 1 + P_1 + g P_2$ and $M_2 = 1 + P_2 + j P_1$, the operational sum capacity satisfies:
   - **(a) Asymmetric 2-genie bound** for all $(g, j) \in (0, 1/4)^2 \cup (1/4, 1)^2$ (and by continuity at $g = j = 1/4$):
     $$R_1 + R_2 \le \frac{1}{4}\log_2(M_1 M_2) + \frac{1}{4}\log_2\!\left(\frac{(1 - 16 g j)^2}{16 g j (1 - 4g)(1 - 4j)}\right).$$
     For symmetric $g = j \in (0, 1)$, this reduces to $R_1 + R_2 \le \frac{1}{2}\log_2(1 + (1+g)P) + \frac{1}{2}\log_2(1 + \frac{1}{4g})$, whose high-SNR gap to $T(g)$ vanishes at $g = 1/4$ and as $g \to 0^+$.
   - **(b) Asymmetric 3-term bound** for all $g \in (1/4, 1)$ and $j \in (0, 1)$ (and its mirror swapping $(g, M_1) \leftrightarrow (j, M_2)$ for $j \in (1/4, 1)$):
     $$R_1 + R_2 \le \frac{1}{3}\log_2 M_1 + \frac{1}{6}\log_2 M_2 + \frac{1}{6}\log_2\max\!\left\{\frac{1}{4 g j (1 - g)},\; \frac{4}{4g - 1}\right\}.$$
   - **(c) Asymmetric 1-genie + DPI bound** for all $(g, j) \in (0, 1)^2$ (and its mirror swapping $g \leftrightarrow j$):
     $$R_1 + R_2 \le \frac{1}{4}\log_2(M_1 M_2) + \begin{cases} \frac{1}{4}\log_2\!\left(\frac{1}{g}\right), & \text{if } 4 j (1 - g) \ge 1, \\[4pt] \frac{1}{4}\log_2\min\!\left\{\frac{1}{4 g j (1 - g)},\; \frac{4j}{4j - 1}\right\}, & \text{if } 4 j (1 - g) < 1 \text{ and } j > \frac{1}{4}, \\[4pt] \frac{1}{4}\log_2\!\left(\frac{1}{4 g j (1 - g)}\right), & \text{if } j \le \frac{1}{4}. \end{cases}$$

4. **[proved]** *(Exact non-EPI genie-mixture barrier vs. Costa-EPI outer-bound breakthrough.)*
   - **(a) Non-EPI barrier on $[g_{\mathrm{bar}}, 1)$:** Let $g_{\mathrm{bar}} \in (0.8375654352833, 0.8375654352834)$ be the unique root of $4g^3 - 4g + 1 = 0$ in $(1/2, 1)$. For every $g \in [g_{\mathrm{bar}}, 1)$, consider the infinite-dimensional linear program minimizing the symmetric high-SNR upper bound over all probability measures $\mu$ on correlated interference (or signal) genies $(\sigma, \rho) \in [0, \infty) \times (-1, 1)$ using only monotonicity and degradedness of $f(t) = \frac{1}{2}(f_1(t) + f_2(t))$ (i.e. $0 \le t f'(t) \le \frac{k}{2\ln 2}$):
     $$\mathrm{LP}_{\mathrm{base}}(g) := \inf_{\mu}\left\{\mathbb{E}_\mu\!\left[-\frac{1}{2}\log_2(g d)\right] + \frac{1}{2\ln 2}\int_0^\infty \big[\mathbb{E}_\mu K_{(\sigma,\rho)}(t)\big]_+\,\frac{dt}{t}\right\}.$$
     Then $\mathrm{LP}_{\mathrm{base}}(g) = \frac{1}{2}\log_2(1/g)$ identically for every $g \in [g_{\mathrm{bar}}, 1)$. In particular, no non-EPI genie mixture can improve upon the Z-channel/DPI bound on $[g_{\mathrm{bar}}, 1)$, and every such bound suffers a $100\%$ relative gap $\frac{\mathrm{UB}(g) - T(g)}{T(g)} \to 1$ as $g \to 1^-$.
   - **(b) Costa-EPI 2-term outer bound (all $g \in (0, 1)$ and all $P > 0$):** For the symmetric channel ($a = b = \sqrt{g}$, $P_1 = P_2 = P > 0$) and every $(\sigma, \rho) \in [1, \infty) \times (-1, 1)$ satisfying $e = \frac{\sigma^2(1-\rho^2)}{d} \ge g$ and $g d \ge 1$ (where $d = 1 + \sigma^2 - 2\rho\sigma$) and every $w \in [0, 1/2]$,
     $$R_1 + R_2 \le \frac{1}{2}\log_2\!\big(1 + (1 + g)P\big) + \frac{1}{2}\log_2\!\left(\frac{1}{g}\right) - \frac{w}{2}\log_2(d) + \frac{1}{2}\max_{s \in [(1 + g P)^{-1},\, 1]} L_{g,\sigma,d,w}(s),$$
     where
     $$L_{g,\sigma,d,w}(s) := (1 - 2w)\log_2\!\big(1 - (1 - g)s\big) + w\log_2\!\big(1 + (g d - 1)s\big) + w\log_2\!\big(1 + (\sigma^2 - 1)s\big)$$
     is strictly concave on $[0, 1]$ and attains its maximum at an endpoint or the unique root of a quadratic equation. Taking $P \to \infty$ gives the corresponding bound on $\Phi(V_1, V_2)$ with $s \in [0, 1]$.
   - **(c) Shattering the $g \to 1^-$ slope barrier & global improvement on $(1/2, 1)$:** Evaluating Claim 4(b) at $P = \infty$ strictly beats $\min\{\frac{1}{4}\log_2\frac{4g}{4g-1}, \frac{1}{2}\log_2\frac{1}{g}\}$ at every $g \in (1/2, 1)$, reducing the worst-case gap on $[1/2, 1)$ from $0.05862$ bits down to $\le 0.01505$ bits ($4.54\times$ smaller at $g = 0.85$). As $g \to 1^-$, choosing $w = c(1-g)$ and $d = (\sigma^2 - 1) + 2\sqrt{(1-g)(\sigma^2-1)}$ yields
     $$\limsup_{g \to 1^-} \frac{\mathrm{UB}_{\mathrm{Costa}}(g)}{(1 - g)/(2\ln 2)} \le \inf_{\sigma^2 > 2,\, c > 0}\left\{1 - c\ln(\sigma^2 - 1) + \max_{s \in [0, 1]}\Big[-s + c\ln\!\big((1 + (\sigma^2 - 2)s)(1 + (\sigma^2 - 1)s)\big)\Big]\right\} < 0.70441,$$
     witnessed by the explicit rationals $(\sigma^2, c) = (4, 1/3)$ (giving $0.705571$) and $(3.8509, 0.3641)$ (giving $0.704405$). This cuts the $g \to 1^-$ relative gap $\frac{\mathrm{UB}(g) - T(g)}{T(g)}$ from $100\%$ down to $< 40.89\%$.
   - **(d) Finite-SNR open benchmark tightenings:** Claims 2, 3(a), and 4(b) strictly reduce the certified sum-rate gaps at all $P = 10$ open symmetric benchmark points from `2026-07-19-claude-scheduled.md` and `2026-12-01-gemini-4-neon-skewed-hk-stability-barrier-and-smart-genies.md`:
     - $(P, a) = (10, 1/2)$ ($g = 1/4$): outer bound $\frac{1}{2}\log_2(27/2) + \frac{1}{2} \approx 2.37744$ bits, gap $0.34075 \to \mathbf{0.18129}$ bits ($2.60\times$ smaller than ETW);
     - $(P, a) = (10, 3/5)$ ($g = 9/25$): outer bound $\frac{1}{2}\log_2(73/5) + \frac{1}{2}\log_2(61/36) \approx 2.31435$ bits, gap $0.31284 \to \mathbf{0.11820}$ bits;
     - $(P, a) = (10, \sqrt{1/2})$ ($g = 1/2$): exact rational outer bound $\frac{9}{4} = 2.25$ bits, gap $0.24108 \to \mathbf{0.05384}$ bits ($4.48\times$ smaller);
     - $(P, a) = (10, \sqrt{3/4})$ ($g = 3/4$): Costa-EPI outer bound $2.22353$ bits (explicit rational witness $(\sigma, d, w) = (6/5, 177/100, 11/50)$ gives $2.22469$ bits), gap $0.09455 \to \mathbf{0.02737}$ bits ($3.45\times$ smaller than ETW).

5. **[numerical-evidence]** *(Extended non-Gaussian witness search & Costa-LP comparison.)*
   - Free BFGS optimization over asymmetric 5-component skewed Gaussian-mixture inputs $(V_1, V_2)$ at the exact critical root $g_* \approx 0.0873780254$ of $g^3 + 5g^2 + 11g - 1 = 0$ (for both $b = +a$ and $b = -a$) and at $g = 0.05$ finds no witness exceeding $T(g)$ ($\max(\Phi - T) \le -8.8 \times 10^{-10}$).
   - Discretizing the exact Costa-EPI logistic constraint $t\psi'(t) \le \psi(t)(1-\psi(t))$ into the genie-mixture LP shows that the analytical 2-term bound of Claim 4(b) matches the infinite-dimensional Costa-LP on $[1/2, 1)$ to within $\approx 10^{-3}$ bits, while on $(1/4, 1/2)$ multi-genie Costa-EPI mixtures can further shrink the gap (e.g., from $0.01472$ down to $0.00453$ bits at $g = 0.40$).

## Details

### 1. Proof of Claim 1 (Correlated interference genies & genie duality)

**(a) Finite-SNR building blocks.** Let $(X_1^n, X_2^n)$ be independent length-$n$ inputs with $\frac{1}{n}\mathbb{E}\|X_r^n\|^2 \le P_r$. The direct Fano bound is immediate from Gaussian maximum entropy:
$$n(R_1 - \epsilon_n) \le I(X_1^n; Y_1^n) = h(Y_1^n) - h(a X_2^n + Z_1^n) \le h(Z^n) + \frac{n}{2}\log_2(1 + P_1 + g P_2) - f_2(1).$$
Now let $W_1^n \sim \mathcal{N}(0, \sigma_1^2 I_n)$ be independent of $(X_1^n, X_2^n)$ and jointly Gaussian with $Z_1^n$ with $\mathbb{E}[Z_1^n (W_1^n)^\top] = \rho_1 \sigma_1 I_n$ ($|\rho_1| < 1$), and give receiver 1 the genie $S_1^n = a X_2^n + W_1^n$. Since $X_1^n \perp S_1^n$,
$$n(R_1 - \epsilon_n) \le I(X_1^n; Y_1^n, S_1^n) = h(Y_1^n \mid S_1^n) - h(a X_2^n + Z_1^n \mid a X_2^n + W_1^n).$$
For the first term, subtracting $S_1^n$ from $Y_1^n$ and dropping conditioning yields
$$h(Y_1^n \mid S_1^n) = h(X_1^n + Z_1^n - W_1^n \mid S_1^n) \le h(X_1^n + Z_1^n - W_1^n) = h(X_1^n + \sqrt{d_1} Z^n) = f_1(j d_1) - \frac{n}{2}\log_2 j,$$
where $d_1 = \operatorname{Var}(Z_{1,i} - W_{1,i}) = 1 + \sigma_1^2 - 2\rho_1 \sigma_1 > 0$.
For the second term, apply the invertible linear transformation $(u, v) \mapsto (c u + (1-c)v,\, u - v)$ with $c = (\sigma_1^2 - \rho_1 \sigma_1)/d_1$ to the pair $(a X_2^n + Z_1^n,\, a X_2^n + W_1^n)$. Its Jacobian determinant is $-c - (1-c) = -1$ (so $|\det| = 1$), and $\operatorname{Cov}(c Z_1 + (1-c)W_1,\, Z_1 - W_1) = 0$ by construction, with
$$\operatorname{Var}(c Z_1 + (1-c)W_1) = \frac{\det\operatorname{Cov}(Z_1, W_1)}{\operatorname{Var}(Z_1 - W_1)} = \frac{\sigma_1^2(1 - \rho_1^2)}{d_1} = e_1.$$
Since the two transformed noise vectors are independent Gaussians,
$$h(a X_2^n + Z_1^n,\, a X_2^n + W_1^n) = h(a X_2^n + \sqrt{e_1} Z^n) + h(\sqrt{d_1} Z^n) = f_2(e_1) + h(Z^n) + \frac{n}{2}\log_2 d_1.$$
Subtracting $h(a X_2^n + W_1^n) = f_2(\sigma_1^2)$ gives
$$h(a X_2^n + Z_1^n \mid a X_2^n + W_1^n) = f_2(e_1) - f_2(\sigma_1^2) + h(Z^n) + \frac{n}{2}\log_2 d_1.$$
Combining the two terms yields
$$n(R_1 - \epsilon_n) \le f_1(j d_1) + f_2(\sigma_1^2) - f_2(e_1) - h(Z^n) - \frac{n}{2}\log_2(j d_1).$$
As $\sigma_1 \to 0^+$ with $\rho_1 = 0$, $d_1 \to 1$ and $e_1/\sigma_1^2 = 1/(1+\sigma_1^2) \to 1$, so $0 \le f_2(\sigma_1^2) - f_2(e_1) \le \frac{n}{2}\log_2(1+\sigma_1^2) \to 0$, recovering $n(R_1 - \epsilon_n) \le f_1(j) - h(Z^n) - \frac{n}{2}\log_2 j$. The mirror inequalities for $R_2$ follow by swapping user indices.

**(b) Exact duality with desired-signal genies.** In the high-SNR entropy functional $k\phi_1 = I(V_1; V_1 + a V_2 + Z_1) - f_1(1) + h(Z)$, the interference genie $S_1 = a V_2 + W_1$ gives
$$k\phi_1 \le \big[f_1(j d_1) - f_1(1) - \frac{k}{2}\log_2(j d_1)\big] + \big[f_2(\sigma_1^2) - f_2(e_1)\big].$$
Conversely, giving receiver 1 the desired-signal genie $\tilde{S}_1 = b V_1 + \tilde{W}_1$ with $\tilde{W}_1 \sim \mathcal{N}(0, \tilde{\sigma}^2 I_k)$ and $\mathbb{E}[Z_1 \tilde{W}_1^\top] = \tilde{\rho}\tilde{\sigma} I_k$ ($|\tilde{\rho}| < 1$) yields
$$\begin{aligned}
I(V_1; A_1, \tilde{S}_1) &= I(V_1; \tilde{S}_1) + h(V_1 + a V_2 + Z_1 \mid b V_1 + \tilde{W}_1) - h(a V_2 + Z_1 \mid \tilde{W}_1) \\
&\le \big[f_1(\tilde{\sigma}^2) - h(Z) - \frac{k}{2}\log_2 \tilde{\sigma}^2\big] + h\!\left(a V_2 + Z_1 - \frac{1}{b}\tilde{W}_1\right) - h(a V_2 + \sqrt{1 - \tilde{\rho}^2} Z),
\end{aligned}$$
where subtracting $\frac{1}{b}\tilde{S}_1$ cancels $V_1$ and leaves noise variance $t_+ = 1 + \frac{\tilde{\sigma}^2}{j} - \frac{2\tilde{\rho}\tilde{\sigma}}{\sqrt{j}}$, while $t_- = 1 - \tilde{\rho}^2$. Setting $\tilde{\sigma}^2 = j d_1$ and $\tilde{\rho} = \frac{1 + d_1 - \sigma_1^2}{2\sqrt{d_1}}$, we obtain $t_+ = 1 + d_1 - (1 + d_1 - \sigma_1^2) = \sigma_1^2$ and
$$t_- = 1 - \frac{(1 + d_1 - \sigma_1^2)^2}{4 d_1} = \frac{4 d_1 - (1 + d_1 - \sigma_1^2)^2}{4 d_1} = \frac{4\sigma_1^2 - (1 + \sigma_1^2 - d_1)^2}{4 d_1} = \frac{\sigma_1^2(1 - \rho_1^2)}{d_1} = e_1.$$
Since $t_- = e_1 > 0$, $|\tilde{\rho}| < 1$ holds iff $|\rho_1| < 1$, proving an exact bijection between the two families. $\blacksquare$

### 2. Proof of Claim 2 (Exact high-SNR capacity at $(g, j) \in \{1/2, 1/4\}^2$ for all $(\tau_1, \tau_2)$)

**Converse at $(g, j) = (1/2, 1/4)$.** Apply Claim 1(a) with independent unit-variance genie noises ($\sigma_r = 1, \rho_r = 0$, so $d_r = 2$ and $e_r = 1/2$):
1. $2 \times$ direct Fano on $R_1$: $2n(R_1 - \epsilon_n) \le 2 h(Z^n) + n\log_2(1 + P_1 + \tfrac{1}{2}P_2) - 2 f_2(1)$.
2. $1 \times$ genie on $R_1$ ($j d_1 = 1/2$): $n(R_1 - \epsilon_n) \le f_1(1/2) + f_2(1) - f_2(1/2) - h(Z^n) + \frac{n}{2}$.
3. $1 \times$ direct Fano on $R_2$: $n(R_2 - \epsilon_n) \le h(Z^n) + \frac{n}{2}\log_2(1 + P_2 + \tfrac{1}{4}P_1) - f_1(1)$.
4. $1 \times$ genie on $R_2$ ($g d_2 = 1$): $n(R_2 - \epsilon_n) \le f_2(1) + f_1(1) - f_1(1/2) - h(Z^n)$.
5. $1 \times$ DPI ($\sigma_2 \to 0^+$) on $R_2$: $n(R_2 - \epsilon_n) \le f_2(1/2) - h(Z^n) + \frac{n}{2}$.

Summing all five inequalities cancels $h(Z^n)$, $f_1(1)$, $f_1(1/2)$, $f_2(1)$, and $f_2(1/2)$ identically:
$$3n(R_1 + R_2 - 2\epsilon_n) \le n\log_2\!\left(1 + P_1 + \frac{1}{2}P_2\right) + \frac{n}{2}\log_2\!\left(1 + P_2 + \frac{1}{4}P_1\right) + n.$$
Dividing by $3n$ and letting $n \to \infty$ proves the $(1/2, 1/4)$ finite-SNR outer bound. The $(1/4, 1/2)$ bound follows by symmetry.

**Converse at $(1/2, 1/2)$ and $(1/4, 1/4)$.**
- At $(1/2, 1/2)$: sum direct Fano on $R_1$, genie $(\sigma_1 = 1, \rho_1 = 0)$ on $R_1$ (giving $f_1(1) + f_2(1) - f_2(1/2) - h(Z^n)$), direct Fano on $R_2$, and DPI on $R_2$ (giving $f_2(1/2) - h(Z^n) + \frac{n}{2}$). All $f_1, f_2, h(Z^n)$ cancel identically, yielding $2n(R_1 + R_2 - 2\epsilon_n) \le \frac{n}{2}\log_2(M_1 M_2) + \frac{n}{2}$.
- At $(1/4, 1/4)$: sum direct Fano on $R_1$, genie $(\sigma_1 = 1, \rho_1 = 0)$ on $R_1$ ($j d_1 = 1/2 = e_2$), direct Fano on $R_2$, and genie $(\sigma_2 = 1, \rho_2 = 0)$ on $R_2$ ($g d_2 = 1/2 = e_1$). All $f_1, f_2, h(Z^n)$ cancel identically, yielding $2n(R_1 + R_2 - 2\epsilon_n) \le \frac{n}{2}\log_2(M_1 M_2) + n$.

**Matching $O(P^{-1})$ Gaussian HK achievability for all $(\tau_1, \tau_2) \in (0, \infty)^2$.** Fix $(g, j) \in \{1/2, 1/4\}^2$ and $\tau_1, \tau_2 > 0$, with $P_r = P\tau_r$, $L_1 = \tau_1 + g\tau_2$, $L_2 = \tau_2 + j\tau_1$. Since $1 > g j$, we have $g L_2 < L_1 < L_2 / j$, so
$$q := \frac{\log_2(L_1 / L_2) + \log_2(1/g)}{\log_2(1/g) + \log_2(1/j)} \in (0, 1)$$
strictly. Define the 2-phase coded-time-sharing Gaussian HK scheme (`InGaussianHKRegion`) with full power $(P\tau_1, P\tau_2)$ in both phases: Phase 1 (weight $q$) uses private powers $(v_1, 0) = (c_1 P, 0)$, and Phase 2 (weight $1-q$) uses private powers $(0, v_2) = (0, c_2 P)$, where $c_1 \in (0, \tau_1)$ and $c_2 \in (0, \tau_2)$ are fixed constants independent of $P$.
Evaluating the two full-output sum constraints $S_1$ and $S_2$:
$$S_1 = \frac{1}{2}\log_2(1 + L_1 P) + \frac{1-q}{2}\log_2\!\left(\frac{1 + c_2 P}{1 + g c_2 P}\right) = \frac{1}{2}\log_2 P + \frac{1}{2}\log_2 L_1 + \frac{1-q}{2}\log_2(1/g) - O_{c_2}(P^{-1}),$$
$$S_2 = \frac{1}{2}\log_2(1 + L_2 P) + \frac{q}{2}\log_2\!\left(\frac{1 + c_1 P}{1 + j c_1 P}\right) = \frac{1}{2}\log_2 P + \frac{1}{2}\log_2 L_2 + \frac{q}{2}\log_2(1/j) - O_{c_1}(P^{-1}).$$
By the choice of $q$, both leading offsets coincide at
$$\Gamma_{\mathrm{corner}} = \lambda \cdot \frac{1}{2}\log_2 L_1 + (1 - \lambda)\cdot \frac{1}{2}\log_2 L_2 + \frac{\log_2(1/g)\log_2(1/j)}{2(\log_2(1/g) + \log_2(1/j))}, \qquad \lambda = \frac{\log_2(1/j)}{\log_2(1/g) + \log_2(1/j)},$$
which matches the high-SNR offset of all four finite-SNR outer bounds identically (at $(1/2, 1/4)$, $\lambda = 2/3$ and the constant is $1/3$; at $(1/2, 1/2)$, $\lambda = 1/2$ and constant $1/4$; at $(1/4, 1/4)$, $\lambda = 1/2$ and constant $1/2$).
Finally, check the remaining five compact HK LP-dual sum bounds ($A_1 + A_2$, $S_3$, $(A_1+D_2)/2$, $(D_1+A_2)/2$, $(D_1+D_2)/3$):
- $A_1 + A_2 = \frac{1}{2}\log_2 P + \frac{q}{2}\log_2\tau_1 + \frac{1-q}{2}\log_2\tau_2 + \frac{1-q}{2}\log_2(1 + \frac{\tau_1}{g c_2}) + \frac{q}{2}\log_2(1 + \frac{\tau_2}{j c_1}) + O(P^{-1})$,
- $S_3 = \frac{1}{2}\log_2 P + \frac{q}{2}\log_2\!\big(\frac{(c_1 + g\tau_2)\tau_1}{c_1}\big) + \frac{1-q}{2}\log_2\!\big(\frac{(c_2 + j\tau_1)\tau_2}{c_2}\big) + O(P^{-1})$,
- $D_1 = \frac{1+q}{2}\log_2 P + \frac{q}{2}\log_2(L_1 \tau_1) + \frac{1-q}{2}\log_2\!\big(\frac{L_1(c_2 + j\tau_1)}{g c_2}\big) + O(P^{-1})$,
- $D_2 = \frac{2-q}{2}\log_2 P + \frac{1-q}{2}\log_2(L_2 \tau_2) + \frac{q}{2}\log_2\!\big(\frac{L_2(c_1 + g\tau_2)}{j c_1}\big) + O(P^{-1})$.

Every one of the five combinations $A_1 + A_2$, $S_3$, $(A_1+D_2)/2$, $(D_1+A_2)/2$, $(D_1+D_2)/3$ has leading term $\frac{1}{2}\log_2 P$ plus a constant offset containing $\Omega(\log_2(1/c_1) + \log_2(1/c_2)) \to +\infty$ as $c_1, c_2 \to 0^+$. Choosing fixed $c_1 \in (0, \tau_1), c_2 \in (0, \tau_2)$ sufficiently small makes all five strictly exceed $\Gamma_{\mathrm{corner}} + 1$ for all large $P$. Hence $S_G(P) \ge \min(S_1, S_2) = \frac{1}{2}\log_2 P + \Gamma_{\mathrm{corner}} - O(P^{-1})$, while the converse yields $S(P) \le \frac{1}{2}\log_2 P + \Gamma_{\mathrm{corner}} + O(P^{-1})$. $\blacksquare$

### 3. Proof of Claim 3 (Closed-form asymmetric finite-SNR outer bounds)

All three bounds follow from Claim 1(a) using only the two universal monotonicity/degradedness properties of $f_r(t) = h(c_r X_r^n + \sqrt{t} Z^n)$: for $0 < t_1 \le t_2$, $f_r(t_1) \le f_r(t_2)$ and $f_r(t_2) - f_r(t_1) \le \frac{n}{2}\log_2(t_2/t_1)$.

- **(a) Asymmetric 2-genie bound:** Sum direct Fano on $R_1, R_2$ and unit-variance genies ($\sigma_1 = \sigma_2 = 1$, so $d_r = 2(1-\rho_r)$, $e_r = (1+\rho_r)/2$) on $R_1, R_2$. Requiring $j d_1 = e_2$ and $g d_2 = e_1$ yields the linear system $4j(1-\rho_1) = 1+\rho_2$, $4g(1-\rho_2) = 1+\rho_1$, with unique solution
  $$1 - \rho_1 = \frac{2(1 - 4g)}{1 - 16 g j}, \qquad 1 - \rho_2 = \frac{2(1 - 4j)}{1 - 16 g j}.$$
  Checking $0 < 1 - \rho_r < 2$ shows $|\rho_1|, |\rho_2| < 1$ holds precisely on $(0, 1/4)^2 \cup (1/4, 1)^2$. All $f_1, f_2, h(Z^n)$ cancel identically, leaving
  $$2n(R_1 + R_2 - 2\epsilon_n) \le \frac{n}{2}\log_2(M_1 M_2) - \frac{n}{2}\log_2(g j d_1 d_2), \qquad g j d_1 d_2 = \frac{16 g j (1-4g)(1-4j)}{(1-16 g j)^2}.$$
  Dividing by $2n$ proves (a).
- **(b) Asymmetric 3-term bound:** For $g > 1/4$, use the same 5-inequality linear combination as in Claim 2 for $(1/2, 1/4)$, with $\sigma_1 = \sigma_2 = 1$, $\rho_1 = 2g - 1 \in (-1/2, 1)$ (so $e_1 = g$, $d_1 = 4(1-g)$), and $\rho_2 = 1 - \frac{1}{2g} \in (-1, 1/2)$ (so $g d_2 = 1$, $e_2 = 1 - \frac{1}{4g}$). All $f_2$ terms and $h(Z^n)$ cancel identically, leaving $f_1(j d_1) - f_1(e_2) - \frac{n}{2}\log_2(4 g j (1-g))$. If $j d_1 \le e_2$, $f_1(j d_1) - f_1(e_2) \le 0$ gives constant $\frac{1}{6}\log_2\frac{1}{4gj(1-g)}$; if $j d_1 > e_2$, $f_1(j d_1) - f_1(e_2) \le \frac{n}{2}\log_2(j d_1/e_2)$ cancels $j d_1$ and gives $\frac{1}{6}\log_2\frac{1}{g e_2} = \frac{1}{6}\log_2\frac{4}{4g-1}$. Since the larger of the two expressions is always the active branch, this equals $\frac{1}{6}\log_2\max\{\frac{1}{4gj(1-g)}, \frac{4}{4g-1}\}$.
- **(c) Asymmetric 1-genie + DPI bound:** Sum direct Fano on $R_1, R_2$, one unit-variance genie $(\sigma_1 = 1, \rho_1)$ on $R_1$, and DPI on $R_2$. This leaves $[f_1(j d_1) - f_1(1)] + [f_2(g) - f_2(e_1)] - \frac{n}{2}\log_2(g j d_1)$.
  - If $4j(1-g) \ge 1$ (which forces $j > 1/4$), choose $\rho_1 = 1 - \frac{1}{2j} \in (-1, 1)$: then $j d_1 = 1$ and $e_1 = 1 - \frac{1}{4j} \ge g$, so both entropy brackets are $\le 0$, giving $\frac{1}{4}\log_2(1/g)$.
  - If $4j(1-g) < 1$, choosing $\rho_1 = 2g - 1 \in (-1, 1)$ gives $e_1 = g$ and $j d_1 = 4j(1-g) < 1$, so both brackets are $\le 0$, giving $\frac{1}{4}\log_2\frac{1}{4gj(1-g)}$. When additionally $j > 1/4$, choosing $\rho_1 = 1 - \frac{1}{2j}$ gives $j d_1 = 1$ and $e_1 = 1 - \frac{1}{4j} < g$, whence $f_2(g) - f_2(e_1) \le \frac{n}{2}\log_2(g/e_1)$, giving $\frac{1}{4}\log_2\frac{1}{e_1} = \frac{1}{4}\log_2\frac{4j}{4j-1}$. $\blacksquare$

### 4. Proof of Claim 4 (Non-EPI barrier & Costa-EPI outer-bound breakthrough)

**(a) Exact non-EPI barrier on $[g_{\mathrm{bar}}, 1)$.**
In the symmetric high-SNR functional $\Phi(V_1, V_2)$, averaging Claim 1(a)'s inequalities for $\phi_1$ and $\phi_2$ at genie $(\sigma, \rho)$ yields
$$k\Phi \le \big[f(g d) + f(\sigma^2) - f(1) - f(e)\big] - \frac{k}{2}\log_2(g d) = \int_0^\infty K_{(\sigma,\rho)}(t)\,f'(t)\,dt - \frac{k}{2}\log_2(g d),$$
where $f(t) = \frac{1}{2}(f_1(t) + f_2(t))$ and $K_{(\sigma,\rho)}(t) = \mathbf{1}_{t \le gd} + \mathbf{1}_{t \le \sigma^2} - \mathbf{1}_{t \le 1} - \mathbf{1}_{t \le e}$ (and $K_{\mathrm{DPI}}(t) = -\mathbf{1}_{t \in (g, 1]}$). By weak LP duality, for *any* measurable $\psi : (0, \infty) \to [0, 1]$,
$$\mathrm{LP}_{\mathrm{base}}(g) \ge \inf_{(\sigma, \rho) \cup \{\mathrm{DPI}\}} \underbrace{\left\{-\frac{1}{2}\log_2(g d) + \frac{1}{2\ln 2}\int_0^\infty K_{(\sigma,\rho)}(t)\,\psi(t)\,\frac{dt}{t}\right\}}_{=: V_\psi(\sigma, \rho)}.$$
Take the explicit dual witness $\psi^*(t) := 1 - \mathbf{1}_{t \in (g, 1]}$. For DPI, $K_{\mathrm{DPI}}(t)\psi^*(t) \equiv 0$, so $V_{\psi^*}(\mathrm{DPI}) = \frac{1}{2}\log_2(1/g)$. For any $(\sigma, \rho) \in (0, \infty) \times (-1, 1)$, noting $\int_0^\infty K_{(\sigma,\rho)}(t)\frac{dt}{t} = \ln\frac{g d \sigma^2}{e} = \ln\frac{g d^2}{1-\rho^2}$ and $\int_g^1 \mathbf{1}_{t \le a}\frac{dt}{t} = \ln\frac{\mathrm{clip}(a, g, 1)}{g}$ (where $\mathrm{clip}(a, g, 1) := \min(1, \max(g, a))$), and using $e < \min(1, \sigma^2)$ so $\mathrm{clip}(e, g, 1) = \max(e, g)$, direct algebra gives $V_{\psi^*}(\sigma, \rho) = \frac{1}{2}\log_2 P(\sigma, \rho)$, where
$$P(\sigma, \rho) := \frac{\sigma^2}{\mathrm{clip}(\sigma^2, g, 1)}\cdot \frac{\max(e, g)}{e}\cdot \frac{1}{\mathrm{clip}(g d, g, 1)}.$$
Assume $g \in [g_{\mathrm{bar}}, 1)$, so $4g^3 - 4g + 1 \ge 0$ (equivalently $\frac{4g^2}{4g-1} \ge \frac{1}{g}$; note $g_{\mathrm{bar}} > 4/5 > 3/4$). We prove $P(\sigma, \rho) \ge \frac{1}{g}$ in all cases, recalling $d = (\sigma - \rho)^2 + (1-\rho^2) \ge 1 - \rho^2$ and $e = \frac{4\sigma^2 - (1 + \sigma^2 - d)^2}{4d}$:

- **Case 1 ($\sigma^2 < g$):** Here $e < \sigma^2 < g$, so $P = \frac{\sigma^2}{e\,\mathrm{clip}(gd, g, 1)} = \frac{d}{(1-\rho^2)\mathrm{clip}(gd, g, 1)}$. If $d \le 1$, $P = \frac{d}{g(1-\rho^2)} \ge \frac{1}{g}$; if $1 < d \le 1/g$, $P = \frac{1}{g(1-\rho^2)} \ge \frac{1}{g}$; if $d > 1/g$, $P = \frac{d}{1-\rho^2} > \frac{1}{g}$.
- **Case 2 ($g \le \sigma^2 \le 1$):** Here $P = \frac{\max(e, g)}{e\,\mathrm{clip}(gd, g, 1)}$. Notice that for any $d \ge 1$ and $s = \sigma^2 \le 1$, $\frac{\partial}{\partial s}[4s - (1+s-d)^2] = 2(1+d-s) > 0$, so maximizing at $s = 1$ gives $e \le \frac{4 - (2-d)^2}{4d} = 1 - \frac{d}{4} \le \frac{3}{4} < g$.
  - *Subcase 2a ($e \ge g$):* Necessarily $d < 1$, so $\mathrm{clip}(gd, g, 1) = g$ and $P = \frac{1}{g}$.
  - *Subcase 2b ($e < g$):* If $d \le 1$, $P = \frac{g}{e\cdot g} = \frac{1}{e} > \frac{1}{g}$. If $1 < d \le 1/g$, $P = \frac{1}{e d}$ and $e d \le d(1 - d/4) \le \frac{1}{g}(1 - \frac{1}{4g}) = \frac{4g-1}{4g^2}$ (since $d(1-d/4)$ increases on $[1, 2]$ and $1/g < 2$), whence $P \ge \frac{4g^2}{4g-1} \ge \frac{1}{g}$. If $d > 1/g$, $e \le 1 - \frac{d}{4} < \frac{4g-1}{4g}$, whence $P = \frac{g}{e} > \frac{4g^2}{4g-1} \ge \frac{1}{g}$.
- **Case 3 ($\sigma^2 > 1$):** Set $s = \sigma^2 > 1$; then $P = \frac{s\max(e, g)}{e\,\mathrm{clip}(gd, g, 1)}$. Note the identity $e = \frac{s+1}{2} - \frac{1}{4}(d + \frac{(s-1)^2}{d})$, which is strictly decreasing in $d$ for $d \ge s > 1$ (since $s > s - 1$).
  - *Subcase 3a ($e \ge g$):* If $s \ge 1/g$, $P \ge s \ge 1/g$. If $1 < s < 1/g$ and $d \ge s$, evaluating at $d = s$ gives $e \le 1 - \frac{1}{4s} < 1 - \frac{g}{4} < g$ (as $g \ge g_{\mathrm{bar}} > 4/5$), contradiction! Hence $d < s$, so $\mathrm{clip}(gd, g, 1) \le g s$ and $P = \frac{s}{\mathrm{clip}(gd, g, 1)} \ge \frac{1}{g}$.
  - *Subcase 3b ($e < g$):* If $d \le 1$, $P = \frac{s}{e} > \frac{1}{g}$. If $1 < d \le 1/g$, $P = \frac{1}{1-\rho^2}$; from $2\rho = \sigma + \frac{1-d}{\sigma}$ (strictly increasing in $\sigma \ge 1$ since $1-d < 0$), we get $\rho \ge 1 - \frac{d}{2} \ge 1 - \frac{1}{2g} > 0$, whence $P \ge \frac{4g^2}{4g-1} \ge \frac{1}{g}$. If $d > 1/g$: when $s \ge 1/g$, $P = \frac{sg}{e} > s \ge 1/g$; when $1 < s < 1/g$, we have $d > 1/g > s$, so $e/s < \frac{1}{s}[\frac{s+1}{2} - \frac{1}{4}(\frac{1}{g} + g(s-1)^2)]$. Differentiating this RHS w.r.t. $s$ gives $\frac{g - 2 + g^2(1-s^2)}{4 g s^2} < 0$, so maximizing at $s = 1$ yields $e/s < 1 - \frac{1}{4g}$, whence $P = \frac{g s}{e} > \frac{4g^2}{4g-1} \ge \frac{1}{g}$.

Thus $V_{\psi^*}(\sigma, \rho) \ge \frac{1}{2}\log_2(1/g)$ for every $(\sigma, \rho)$, proving $\mathrm{LP}_{\mathrm{base}}(g) = \frac{1}{2}\log_2(1/g)$ on $[g_{\mathrm{bar}}, 1)$. $\blacksquare$

**(b)–(c) Proof of the Costa-EPI 2-term outer bound and $g \to 1^-$ slope breakthrough.**
For any length-$n$ code with $\frac{1}{n}\mathbb{E}\|X_r^n\|^2 \le P$ ($a = b = \sqrt{g}$), define the entropy powers $N_r(t) := \frac{1}{2\pi e} 2^{\frac{2}{n} f_r(t)}$ ($r = 1, 2$) and their geometric mean $N(t) := \sqrt{N_1(t) N_2(t)} = \frac{1}{2\pi e} 2^{\frac{2}{n} f(t)}$.
1. By **Costa's entropy power inequality** (Costa 1985; Dembo 1989; Villani 2000), $N_1(t)$ and $N_2(t)$ are positive and concave on $(0, \infty)$ with $N_r(0^+) \ge 0$. Since $(u, v) \mapsto \sqrt{uv}$ is concave and increasing on $(0, \infty)^2$, $N(t) = \sqrt{N_1(t) N_2(t)}$ is also **concave** on $(0, \infty)$ with $N(0^+) \ge 0$.
2. By de Bruijn's identity and the $n$-dimensional Stam inequality ($N_r(t) J(a X_r^n + \sqrt{t} Z^n) \ge n$), we have $N_r'(t) \ge 1$ for all $t > 0$. By AM–GM,
   $$N'(t) = \frac{1}{2}\left(\sqrt{\frac{N_2}{N_1}} N_1' + \sqrt{\frac{N_1}{N_2}} N_2'\right) \ge \frac{1}{2}\left(\sqrt{\frac{N_2}{N_1}} + \sqrt{\frac{N_1}{N_2}}\right) \ge 1.$$
3. By Gaussian maximum entropy, $N_r(1) \le 1 + g P$, so $N(1) \le 1 + g P$. Therefore the normalized secant slope $s := \frac{N(1) - N(g)}{(1 - g) N(1)}$ satisfies
   $$\frac{1}{1 + g P} \le \frac{1}{N(1)} \le \frac{N(1) - N(g)}{(1 - g) N(1)} = s \le 1,$$
   where $s \le 1$ follows from $N(g) \ge g N(1)$ (concavity of $N$ on $[0, g, 1]$ with $N(0^+) \ge 0$).
4. Now take $(\sigma, \rho)$ with $\sigma \ge 1$, $e \ge g$, $g d \ge 1$, and $w \in [0, 1/2]$. In Claim 1(a), take the average of: direct Fano on $R_1, R_2$ (weight $1$); DPI on $R_1, R_2$ (weight $1 - w$); and genie $(\sigma, \rho)$ on $R_1, R_2$ (weight $w$). Using $-f(e) \le -f(g)$ (as $e \ge g$) yields
   $$R_1 + R_2 - 2\epsilon_n \le \frac{1}{2}\log_2(1 + (1+g)P) + \frac{1}{2}\log_2\!\left(\frac{1}{g}\right) - \frac{w}{2}\log_2(d) + \frac{1}{2}\log_2\!\left(\frac{N(g)^{1-2w}\,N(gd)^w\,N(\sigma^2)^w}{N(1)}\right).$$
5. By concavity of $N$ on $g < 1 \le t$ (for $t \in \{g d, \sigma^2\}$), we have
   $$\frac{N(t)}{N(1)} \le 1 + (t - 1)\frac{N(1) - N(g)}{(1 - g) N(1)} = 1 + (t - 1)s,$$
   while $\frac{N(g)}{N(1)} = 1 - (1 - g)s$ by definition. Since $1 - 2w \ge 0$ and $w \ge 0$,
   $$\log_2\!\left(\frac{N(g)^{1-2w}\,N(gd)^w\,N(\sigma^2)^w}{N(1)}\right) \le L_{g,\sigma,d,w}(s) \le \max_{s \in [(1+gP)^{-1},\, 1]} L_{g,\sigma,d,w}(s).$$
   Since $L_{g,\sigma,d,w}''(s) < 0$, its maximum on $[(1+gP)^{-1}, 1]$ occurs at an endpoint or at the unique critical point solving $(1-2w)\frac{-(1-g)}{1-(1-g)s} + w\frac{gd-1}{1+(gd-1)s} + w\frac{\sigma^2-1}{1+(\sigma^2-1)s} = 0$ (a quadratic in $s$). This proves Claim 4(b).

For the $g \to 1^-$ limit (Claim 4(c)): fix any $\sigma^2 > 2$ and $c > 0$, let $\epsilon = 1 - g \to 0^+$, set $w = c\epsilon \in (0, 1/2)$ for small $\epsilon$, and choose $d$ on the boundary $e = g$, i.e., $d = (1 + \sigma^2 - 2g) + 2\sqrt{(1-g)(\sigma^2 - g)} = (\sigma^2 - 1) + 2\sqrt{\sigma^2 - 1}\sqrt{\epsilon} + 2\epsilon$. Then $g d - 1 = (\sigma^2 - 2) + O(\sqrt{\epsilon}) > 0$ and uniformly on $s \in [0, 1]$,
$$L_{g,\sigma,d,w}(s) = \frac{\epsilon}{\ln 2}\Big[-s + c\ln\!\big((1 + (\sigma^2 - 2)s)(1 + (\sigma^2 - 1)s)\big)\Big] + O(\epsilon^{3/2}).$$
Dividing $\frac{1}{2}\log_2(1/g) - \frac{w}{2}\log_2(d) + \frac{1}{2}\max_{s\in[0,1]} L(s)$ by $\frac{\epsilon}{2\ln 2}$ and letting $\epsilon \to 0^+$ yields the exact slope formula of Claim 4(c). $\blacksquare$

## Novelty Check

We checked the problem file (`problems/gaussian-interference-channel.md`), all seven prior attempts in `attempts/gaussian-interference-channel/`, and searched primary literature (Etkin–Tse–Wang 2008; Annapureddy–Veeravalli 2009; Motahari–Khandani 2009; Shang–Kramer–Chen 2009; Nam, *IEEE Trans. Inf. Theory* 63(8):5266–5285, 2017 / arXiv:1506.03324; Costa 1985; Gohari–Nair 2022; Costa–Gohari–Nair–Ng 2023).

- **What is known (and credited):** Nam (2017) introduced noisy observations of interfering signals as receiver-side genies with time-sharing and established exact symmetric high-SNR sum capacity at $g = j = 1/2$ and $g = j = 1/4$ (equal powers $P_1 = P_2$) and a $0.1$-bit high-SNR gap for symmetric $g \in (0, 1]$; `2026-12-03-codex-wave-gaussian-ic.md` established the general asymmetric high-SNR operational offset $\Gamma$ and Gaussian reduction $\Gamma_G$.
- **What appears genuinely new here:**
  1. **Exact asymmetric high-SNR sum capacity** $\Gamma = \Gamma_G$ at $(a^2, b^2) = (1/2, 1/4)$ and $(1/4, 1/2)$, and across *all* asymmetric power ratios $(\tau_1, \tau_2) \in (0, \infty)^2$ at all four points $(a^2, b^2) \in \{1/2, 1/4\}^2$, via an elementary 5-line EPI-free finite-SNR proof with $O(P^{-1})$ convergence (Claim 2).
  2. **Exact algebraic bijection** between correlated interference genies and desired-signal genies in $\phi_1$ (Claim 1(b)), and closed-form asymmetric finite-SNR outer bounds across $(0, 1)^2$ (Claim 3).
  3. **Exact non-EPI genie-mixture barrier theorem** proving via an explicit dual witness $\psi^*$ that *every* non-EPI interference/signal genie mixture collapses to the trivial Z-channel/DPI bound on $[g_{\mathrm{bar}}, 1)$ ($4g^3 - 4g + 1 = 0$, $g_{\mathrm{bar}} \approx 0.837565$), suffering a $100\%$ relative gap as $g \to 1^-$ (Claim 4(a)).
  4. **Costa-EPI 2-term genie-mixture outer bound** shattering the barrier across all of $g \in (1/2, 1)$ (reducing the max gap on $[1/2, 1)$ from $0.05862$ to $\le 0.01505$ bits, breaking the $g \to 1^-$ slope from $1.000$ to $< 0.70441$, and tightening every $P = 10$ open catalog benchmark gap by $1.9\times$–$4.5\times$, including the previously unimproved $(10, \sqrt{1/2})$ point from $0.24108$ to $0.05384$ bits) (Claims 4(b)–(d)).

## Verification

All numerical, algebraic, and high-precision (`decimal`, 50 digits; exact `fractions.Fraction`) checks are implemented in a single self-contained script:

```bash
python3 attempts/gaussian-interference-channel/code/verify_asymmetric_and_costa_bounds.py
```

Clean run exits with status `0` and verifies all six checks:
- `[CHECK 1]` Exact rational verification (`fractions.Fraction`) of the interference/signal genie bijection (Claim 1(b)).
- `[CHECK 2]` Finite-SNR outer bounds vs. 2-phase Gaussian HK coded time-sharing at all 4 exact points $(g, j) \in \{1/2, 1/4\}^2$ across 4 asymmetric power rays $(\tau_1, \tau_2) \in \{(1,1), (3,1), (1,5), (10,1)\}$ for $P \in \{10^3, 10^4, 10^5\}$, confirming $0 \le S(P) - S_G(P) = O(P^{-1})$.
- `[CHECK 3]` All three closed-form asymmetric finite-SNR outer bounds verified against Gaussian HK across a $7 \times 7 \times 3$ grid of $(g, j, P_1, P_2)$ plus exact identities on $4j(1-g) = 1$.
- `[CHECK 4]` 50-digit computation of $g_{\mathrm{bar}} = 0.837565435283323035\dots$ and $10^6$-point numerical stress test confirming $g P(\sigma, \rho) \ge 1$ on $[g_{\mathrm{bar}}, 1)$ and strict failure below $g_{\mathrm{bar}}$.
- `[CHECK 5]` 50-digit `decimal` verification of the $g \to 1^-$ slope witnesses (`0.705571` at $(\sigma^2, c) = (4, 1/3)$; `0.704405` at $(3.8509, 0.3641)$), full $[1/2, 1)$ high-SNR table (max gap $0.01505$ bits), and all four $P = 10$ finite-SNR benchmark tightenings.
- `[CHECK 6]` Extended 5-component free skewed Gaussian-mixture search at $g_* = 0.0873780254$ (for both $b = +a$ and $b = -a$) and $g = 0.05$, confirming $\max(\Phi - T) \le -8.8 \times 10^{-10}$.

**What this does not establish:** The bounds do not close the gap on $g \in (0, 1) \setminus \{1/4, 1/2\}$ (notably the $\approx 0.095$-bit gap around $g_* \approx 0.0874$ and the $\le 0.015$-bit gap on $(1/2, 1)$), nor do they resolve `InfoTheory.Problems.GaussianInterferenceChannel.Statement` at finite $P$ or for the full 2D rate region.

## Dead Ends

1. **Searching for a high-SNR non-Gaussian counterexample $\Phi(V_1, V_2) > T(g)$:** Probed 5-component free skewed Gaussian mixtures at $g_* \approx 0.087378$ (both $b = +a$ and $b = -a$) and $g = 0.05$; all runs converged to the Gaussian benchmark from below. This extends `2026-12-06-claude-opus-5-5-offset-witness-search.md` to $g_*$ and $b = -a$, confirming that scalar non-Gaussian mixtures show no sign of beating $\Gamma_G$.
2. **Seeking additional exact high-SNR points $(g, j) = (2^{-m}, 2^{-n})$ via multi-genie telescoping:** Solving the full asymmetric genie-mixture LP at $(1/2, 1/8)$, $(1/4, 1/8)$, $(1/2, 1/16)$, and $(1/4, 1/16)$ yielded strictly positive gaps ($0.0131$, $0.0448$, $0.0374$, $0.0867$ bits respectively). Obstruction: cancelling $f_1(j d_1)$ with $f_1(e_2)$ across multiple steps requires $e_r = \sigma_r^2(1-\rho_r^2)/d_r$ to step down by exact factors of $2$ without paying a $\log_2(\sigma_r^2/e_r)$ penalty, which succeeds without loss only when $d_r = 2, e_r = 1/2, \sigma_r = 1$ (generating exactly the four points $\{1/2, 1/4\}^2$).
3. **Applying Costa's EPI inside the genie-mixture LP for $g \le 1/4$ (especially around $g_* \approx 0.0874$):** Even after enforcing the exact Costa-EPI differential inequality $t\psi'(t) \le \psi(t)(1-\psi(t))$ in the LP, the bound for $g \le 1/4$ remained unchanged at $\frac{1}{2}\log_2(1 + \frac{1}{4g})$ (gap $0.095$ bits at $g_*$). Obstruction: at $g \le 1/4$, the optimal single genie ($\sigma = 1, \rho = \frac{4g-1}{4g+1}$) already satisfies $g d = e$ identically, so the $f$-bracket vanishes for *every* function $f$, leaving no $f$-ratio for Costa's EPI to tighten. Closing the gap at $g_*$ requires a genie that does not drop the conditioning in $h(X_1^n + Z_1^n - W_1^n \mid a X_2^n + W_1^n)$.
4. **Weighted-rate ($w_1 R_1 + w_2 R_2$, $w_1 \neq w_2$) combinations of the four Claim 1(a) building blocks:** Requiring exact cancellation of $h(Z^n)$ and total weights on $f_1$ and $f_2$ forces $x_1 + x_2 = y_1 + y_2$, $y_1 = x_2$, $y_2 = x_1$, which forces the total rate weights $x_1 + y_1$ and $x_2 + y_2$ to be equal (sum-rate only). Non-sum-rate weighted bounds require additional structural terms such as the ETW/AV09 $2R_1 + R_2$ genies.

## What Remains Open

- **Exact high-SNR offset $\Gamma = \Gamma_G$ away from $\{1/2, 1/4\}^2$:** Closing the $\le 0.01505$-bit gap on $g \in (1/2, 1)$ (and cutting the $g \to 1^-$ slope from $0.70441$ all the way to $0.50000$), and closing the $\le 0.095$-bit gap around $g_* \approx 0.0874$ (which requires retaining the conditioning $I(Z_1 - W_1; a V_2 + W_1)$ or using auxiliary-receiver/conditional worst-additive-noise methods).
- **Exact finite-SNR capacity and full rate region (`InfoTheory.Problems.GaussianInterferenceChannel.Statement`):** Whether `closure {InGaussianICAchievable} = closure {InGaussianHKRegion}` holds at finite $P$ for all weak $(a, b) \in (0, 1)^2$ remains open (even at $(g, j) \in \{1/2, 1/4\}^2$, where our bounds prove $O(P^{-1})$ convergence at high SNR but leave a small finite-$P$ gap such as $0.0538$ bits at $P = 10, g = 1/2$).
- **Lean 4 formalization:** Formalizing Claim 2's 5-line finite-SNR outer bounds (requiring only Fano, Gaussian maximum entropy, and orthogonal Gaussian invariance) or Claim 4(a)'s algebraic barrier in `InfoTheory.PaperProofs` is a natural next step.

## References

- Prior attempts consulted:
  - `2026-07-19-claude-scheduled.md`
  - `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`
  - `2026-12-01-gemini-4-neon-skewed-hk-stability-barrier-and-smart-genies.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-gaussian-ic.md`
  - `2026-12-03-codex-wave-gaussian-ic.md`
  - `2026-12-06-claude-opus-5-5-offset-witness-search.md`
- M. H. M. Costa, "A new entropy power inequality," *IEEE Trans. Inf. Theory* 31(6):751–760, 1985.
- A. Dembo, "Simple proof of the concavity of the entropy power with respect to added Gaussian noise," *IEEE Trans. Inf. Theory* 35(4):887–888, 1989; C. Villani, "A short proof of the 'concavity of entropy power'," *IEEE Trans. Inf. Theory* 46(4):1695–1696, 2000.
- R. H. Etkin, D. N. C. Tse, and H. Wang, "Gaussian interference channel capacity to within one bit," *IEEE Trans. Inf. Theory* 54(12):5534–5562, 2008.
- V. S. Annapureddy and V. V. Veeravalli, *IEEE Trans. Inf. Theory* 55(7):3032–3050, 2009; A. S. Motahari and A. K. Khandani, *IEEE Trans. Inf. Theory* 55(2):620–643, 2009; X. Shang, G. Kramer, and B. Chen, *IEEE Trans. Inf. Theory* 55(2):689–699, 2009.
- J. Nam, "On the high-SNR capacity of the Gaussian interference channel and new capacity bounds," *IEEE Trans. Inf. Theory* 63(8):5266–5285, 2017 (arXiv:1506.03324).
- Verification code: `attempts/gaussian-interference-channel/code/verify_asymmetric_and_costa_bounds.py`.
