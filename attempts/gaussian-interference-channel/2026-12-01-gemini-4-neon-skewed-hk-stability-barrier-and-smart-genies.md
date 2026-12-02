---
problem: gaussian-interference-channel
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove four structural results on the weak two-user real Gaussian interference channel ($Y_1 = X_1 + a X_2 + Z_1$, $Y_2 = b X_1 + X_2 + Z_2$, $Z_i \sim \mathcal{N}(0,1)$, average power $P$):

1. **Exact global ceiling of single-phase Gaussian Han–Kobayashi (`InGaussianHKBasic`):** By a 6-line sum-of-squares identity, every symmetric or asymmetric single-phase Gaussian HK split at $a = b \in (0, 1)$ satisfies $R_1 + R_2 \le \tfrac12\log_2(1 + P + a^2 P) + \log_2\!\big(\tfrac{1+a^2}{2a}\big)$, attained uniquely at the interior private power $v_{S_1}^*(a) = \tfrac{1-a^2}{a^2(1+a^2)}$ whenever $S_1$ is the unique binding constraint.
2. **Strict suboptimality of Gaussian inputs for constant-power two-sided HK & sign-of-$ab$ Hermite phase transition:** Generalizing Liu (2022) from the Z-IC to the symmetric two-sided GIC, we derive the exact $k$-th order Hermite second variation at $v_{S_1}^*(a)$ and prove that opposite-sign skewness ($k=3$, $V_2 \stackrel{d}{=} -V_1$) destabilizes $(a, +a)$ for all $a \in (a_{\mathrm{skew}}, 1)$ ($a_{\mathrm{skew}} \approx 0.59574$), whereas for $(a, -a)$ ($ab < 0$) every odd order $k \ge 3$ is strictly stable by Jensen's inequality and every order $k \ge 3$ is strictly stable throughout the window $a \in (a_{\mathrm{skew}}, a_{\mathrm{kurt}}) \approx (0.59574, 0.69108)$. Using outward-rounded `mpmath.iv` quadrature with certified Gaussian tail bounds, we certify an explicit **pure 2-point skewed binary** private input ($q = 1/10, v = 17/40$) paired with Gaussian common inputs that beats the global ceiling of all of `InGaussianHKBasic(4/5, 4/5, 10, 10)` by at least **$+0.00549$ bits**, and a 2-component Gaussian mixture witness at $a = 13/20 \in (a_{\mathrm{skew}}, a_{\mathrm{kurt}})$, $P = 100$ beating `InGaussianHKBasic` by at least **$+0.000538$ bits**.
3. **Universal power-control stability barriers:** We prove analytically for *all* $(a, P) \in (0,1)\times(0,\infty)$ that whenever either Gaussian TIN or the interior ceiling $S_1(v_{S_1}^*)$ beats TDM $C(2P)$, the Gaussian split is strictly Hermite-stable at *every* order $k \ge 3$ — explaining quantitatively why power-controlled coded time-sharing (`InGaussianHKRegion`, the revised Lean statement) escapes every constant-power Hermite instability.
4. **Closed-form EPI-free $2R_1+R_2$ smart-genie outer bound & certified benchmark tightening:** Optimizing a 4-parameter smart genie for $2R_1+R_2$ yields a parameter-free closed-form bound (an explicit specialization of Annapureddy–Veeravalli 2009 Thm 2 proved in 6 lines with zero EPI/extremal inequalities), which together with the AV09/MK09/SKC09 sum-rate smart genie strictly reduces the certified open gaps of prior attempts at $(P,a) = (1, 1/2)$ ($0.0760 \to 0.0228$ bits, $3.34\times$ smaller), $(1, \sqrt{1/2})$ ($0.0760 \to 0.0556$ bits), and $(10, 1/2)$ ($0.4722 \to 0.3408$ bits).

## Approach

1. **Auditing the revised frozen Lean statement:** Following the statement-fix documented in `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`, `InGaussianHKRegion` is now Gaussian HK with coded time-sharing $Q$ and power control ($\mathcal{R}_{\mathrm{HK\text{-}GS}}$). We tested whether non-Gaussian signaling — specifically (i) Hermite-perturbed and skewed binary/2-GMM private inputs $(V_1, V_2)$ paired with Gaussian common inputs $(U_1, U_2)$, and (ii) variance/mean-modulated Gaussian-mixture $U_2$ (randomized power control where $U_2$ carries information) — can strictly beat either constant-power `InGaussianHKBasic` or full `InGaussianHKRegion`.
2. **Exact algebraic stability vs. TDM crossing:** Analyzing the exact $k$-th order Ornstein–Uhlenbeck/Hermite expansion of all seven compact HK bounds revealed both the closed-form global ceiling of `InGaussianHKBasic` (via $\min(S_1, S_2)$) and an exact algebraic separation between the TDM-beating regime ($a \le 1/\sqrt{3}$ for interior splits; $2a^2(1+a^2 P) \le 1$ for TIN) and the Hermite-unstable regime ($a > a_{\mathrm{skew}} \approx 0.59574$), as well as a sharp sensitivity to the sign of $ab$ in the $k=3$ cross term.
3. **Outward-rounded `mpmath.iv` certification:** To eliminate all $O(\epsilon^3)$ asymptotic caveats and floating-point quadrature doubts, we implemented a rigorous 1D Gaussian-mixture differential entropy enclosure (`certify_gmm_entropy_bits`) using midpoint $+ \frac{h^3}{3} f''([x_i, x_{i+1}])$ Taylor interval enclosures on $[-L, L]$ plus an exact analytical Gaussian tail bound on $|x| \ge L$.
4. **Outer-bound tightening on symmetric weak GIC:** Prior attempts (`2026-07-19-claude-scheduled.md` and `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`) evaluated only the Etkin–Tse–Wang (ETW 2008) outer bound on the open weak-interference points. We systematically evaluated and optimized correlated smart-genie bounds for $R_1+R_2$ and $2R_1+R_2$, discovering that the $2R_1+R_2$ smart genie admits an exact, EPI-free closed-form evaluation at $(s_1, r_2, s_2) = (a, \sqrt{1-a^2}, 1)$ that strictly beats both ETW and the sum-rate smart genie in moderate interference.

## Claims

1. **[proved]** *(Exact global ceiling of single-phase Gaussian HK `InGaussianHKBasic`.)* For every $a \in (0, 1)$ and $P > 0$, every rate pair $(R_1, R_2) \in \mathrm{InGaussianHKBasic}(a, a, P, P)$ (over all symmetric and asymmetric splits $p_{1c}+p_{1p} \le P$, $p_{2c}+p_{2p} \le P$) satisfies
   $$R_1 + R_2 \le G_{\mathrm{ceil}}(a, P) := \frac{1}{2}\log_2(1 + P + a^2 P) + \log_2\!\left(\frac{1 + a^2}{2a}\right).$$
   Equality holds at the symmetric interior split $p_{1p} = p_{2p} = v_{S_1}^*(a) := \frac{1 - a^2}{a^2(1 + a^2)}$, $p_{jc} = P - v_{S_1}^*(a)$ whenever $v_{S_1}^*(a) \le P$ and $S_1(v_{S_1}^*) \le \min(2 A_1(v_{S_1}^*), S_3(v_{S_1}^*))$.

2. **[proved]** *(Exact $k$-th order Hermite stability & sign-of-$ab$ phase transition at $v_{S_1}^*(a)$.)* Let $a \in (0, 1)$, $b \in \{+a, -a\}$, and suppose $P > v_{S_1}^*(a)$ with $S_1(v_{S_1}^*) < \min(2 A_1(v_{S_1}^*), S_3(v_{S_1}^*))$. Let $a_{\mathrm{skew}} \in (0.595744694174, 0.595744694175)$ be the unique root in $(0,1)$ of $(1+a^2)^3 = 4(1-a^3)^2$, and $a_{\mathrm{kurt}} \in (0.691080494640, 0.691080494641)$ be the unique root in $(0,1)$ of $(1+a^2)^4 = 8(1-a^4)^2$. Perturbing $(V_1, V_2)$ around $\mathcal{N}(0, v_{S_1}^*)$ in the $k$-th Hermite mode ($k \ge 3$, mean $0$, variance $v_{S_1}^*$) with amplitudes $(\epsilon_1, \epsilon_2)$ while keeping $U_1, U_2 \sim \mathcal{N}(0, P - v_{S_1}^*)$ Gaussian yields:
   - **(a) Instability for $ab > 0$ ($b = +a$):** For every $a \in (a_{\mathrm{skew}}, 1)$ and every $P > v_{S_1}^*(a)$ satisfying $\frac{1}{4} > \frac{(1-a^3)^2}{(1+a^2)^3} + \frac{(1-a^3)^2}{[a^2(1+a^2)(1+P+a^2 P)]^3}$, opposite-sign $k = 3$ (skewed) perturbations $\epsilon_2 = -\epsilon_1$ strictly increase both $S_1$ and $S_2$ (to order $\epsilon^2$), establishing strict local suboptimality of Gaussian signaling in constant-power single-phase HK.
   - **(b) Odd-order stability for $ab < 0$ ($b = -a$):** For *every* $a \in (0, 1)$, *every* $P > v_{S_1}^*(a)$, and *every* odd order $k \ge 3$, the $k$-th order quadratic form of $S_1 + S_2$ is strictly negative definite (by Jensen's inequality $\frac{1+a^{2k}}{2} > (\frac{1+a^2}{2})^k$).
   - **(c) Sign-of-$ab$ separation window:** For *every* $a \in (a_{\mathrm{skew}}, a_{\mathrm{kurt}})$ and sufficiently large $P$, the Gaussian optimum $v_{S_1}^*(a)$ is strictly Hermite-unstable for $(a, +a)$ (at $k=3$) yet strictly Hermite-stable at *every* order $k \ge 3$ (both odd and even) for $(a, -a)$.

3. **[proved]** *(Explicit `mpmath.iv`-certified finite-amplitude counterexamples to constant-power Gaussian HK on the two-sided symmetric GIC.)*
   - **(a) Pure skewed binary witness at $(a, b, P_1, P_2) = (4/5, 4/5, 10, 10)$:** Take $v = 17/40$, $q = 1/10$, $U_1, U_2 \sim \mathcal{N}(0, 383/40)$ i.i.d., $V_1 \in \{+3\sqrt{17/40}, -\tfrac{1}{3}\sqrt{17/40}\}$ with probabilities $(1/10, 9/10)$, and $V_2 \stackrel{d}{=} -V_1$ independent. This single-phase HK distribution satisfies $\mathbb{E}[X_j^2] = 10$ exactly and achieves an `mpmath.iv`-certified sum rate $R_1 + R_2 \in [2.10162553, 2.10164008]$ bits, strictly exceeding the exact global ceiling $G_{\mathrm{ceil}}(4/5, 10) = \tfrac{1}{2}\log_2(87/5) + \log_2(41/40) \in [2.09613161, 2.09613162]$ of `InGaussianHKBasic(4/5, 4/5, 10, 10)` by at least **$+0.0054939$ bits**.
   - **(b) Sign-of-$ab$ window witness at $(a, b, P_1, P_2) = (13/20, 13/20, 100, 100)$ ($13/20 \in (a_{\mathrm{skew}}, a_{\mathrm{kurt}})$):** Take $v = v_{S_1}^*(13/20) = 92400/96161$, $q = 1/5$, $\alpha = 7/10$, $U_1, U_2 \sim \mathcal{N}(0, 100 - v)$, and opposite-sign 2-component Gaussian mixtures $V_1 \sim \tfrac{1}{5}\mathcal{N}(2\sqrt{\alpha v}, (1-\alpha)v) + \tfrac{4}{5}\mathcal{N}(-\tfrac{1}{2}\sqrt{\alpha v}, (1-\alpha)v)$, $V_2 \stackrel{d}{=} -V_1$. This achieves an `mpmath.iv`-certified sum rate $R_1 + R_2 \in [3.71165115, 3.71165418]$ bits, strictly exceeding $G_{\mathrm{ceil}}(13/20, 100) \in [3.71111269, 3.71111270]$ by at least **$+0.0005384$ bits**.

4. **[proved]** *(Universal power-control Hermite-stability barriers.)* For all $(a, P) \in (0, 1) \times (0, \infty)$:
   - **(a) TIN stability barrier:** Whenever Gaussian TIN achieves at least the TDM sum rate $C(2P) = \tfrac{1}{2}\log_2(1 + 2P)$ (equivalently, $2 a^2(1 + a^2 P) \le 1$), Gaussian TIN is strictly Hermite-stable ($Q_k \prec 0$) for *every* order $k \ge 3$ and *every* $(\epsilon_1, \epsilon_2) \ne (0, 0)$.
   - **(b) Interior $S_1$-optimum stability barrier:** Whenever $v_{S_1}^*(a) \le P$ and the single-phase ceiling beats TDM ($G_{\mathrm{ceil}}(a, P) \ge C(2P)$), we necessarily have $a \le 1/\sqrt{3} < a_{\mathrm{skew}}$ (with equality only at $(a, P) = (1/\sqrt{3}, 3/2)$), and consequently $v_{S_1}^*(a)$ is strictly Hermite-stable ($Q_{S_1}^{(k)} \prec 0$) for *every* order $k \ge 3$ and *every* $(\epsilon_1, \epsilon_2) \ne (0, 0)$. In particular, for all $a \in (a_{\mathrm{gold}}, 1)$ where $a_{\mathrm{gold}} = \sqrt{\sqrt{5}-2} = \phi^{-3/2} \approx 0.485868$, TDM strictly beats $G_{\mathrm{ceil}}(a, P)$ for all $P > \frac{1-a^2}{a^4+4a^2-1}$.

5. **[proved]** *(Closed-form EPI-free $2R_1+R_2$ smart-genie outer bound & certified open-grid gap tightening.)* For every $a \in (0, 1)$ and $P > 0$, the symmetric real GIC sum capacity satisfies both the AV09/MK09/SKC09 smart-genie bound
   $$C_{\mathrm{sum}}(a, P) \le U_{\mathrm{SG}}(a, P) := \inf_{\substack{|\rho|<1,\ \eta > 0 \\ a^2\eta^2 \le 1-\rho^2}} \log_2\!\left(1 + \frac{P}{\eta^2} + \frac{P(\eta-\rho)^2}{\eta^2(a^2 P + 1 - \rho^2)}\right)$$
   and the parameter-free, closed-form $2R_1+R_2$ smart-genie outer bound (a closed-form specialization of Annapureddy–Veeravalli 2009 Thm 2 proved without EPI or extremal inequalities):
   $$C_{\mathrm{sum}}(a, P) \le U_{\mathrm{SG},21}^*(a, P) := \frac{2}{3}\left[C\!\left(\frac{P}{1+a^2 P}\right) + C\!\left(a^2 P^2 + P\left(2 + \frac{\big(a - \sqrt{1-a^2}\big)^2}{a^2}\right)\right)\right].$$
   In particular, $U_{\mathrm{SG},21}^*(\sqrt{1/2}, 1) = \tfrac{1}{3}\log_2(35/6) \approx 0.848107$ and $U_{\mathrm{SG},21}^*(3/5, 10) = \tfrac{1}{3}\log_2(38179/207) \approx 2.509002$. Combined with explicit rational $\rho$ witnesses for $U_{\mathrm{SG}}$, these bounds certify strict gap reductions over ETW at $(1, 1/2)$ ($0.07600 \to 0.02276$ bits), $(1, \sqrt{1/2})$ ($0.07600 \to 0.05563$ bits), $(10, 1/2)$ ($0.47222 \to 0.34075$ bits), and $(10, 3/5)$ ($0.36669 \to 0.31284$ bits).

6. **[heuristic]** *(Empirical stability of `InGaussianHKRegion` with coded time-sharing and power control.)* Across 600 single-phase symmetric optima up to $P = 10^6$, 229 strictly interior optima are Hermite-unstable, yet $0/229$ beat TDM (`check_interior_hermite.py`). Across 60 optimized 2-phase coded-swap Gaussian HK points ($P \in [10, 10^4]$, $a \in [0.2, 0.8]$), $0/60$ are Hermite-unstable (`check_general_hermite.py`), and skewed binary coded-swap inputs never beat `InGaussianHKRegion` (`test_skewed_vs_full_hk.py`). Similarly, on 10 weak Z-IC test points, 2- and 3-component variance/mean-modulated Gaussian-mixture $U_2$ inputs never beat Costa's Gaussian Noiseberg region (`explore_nongauss_zic.py`).

## Details

### 1. Exact global ceiling of `InGaussianHKBasic` (Claim 1)

Let $a \in (0, 1)$, $P > 0$, and take any feasible single-phase Gaussian split $(p_{1c}, p_{1p}, p_{2c}, p_{2p}) \ge 0$ with $p_j := p_{jc} + p_{jp} \le P$. Set $v_1 = p_{1p}$, $v_2 = p_{2p}$, $N_1 = 1 + a^2 v_2$, and $N_2 = 1 + a^2 v_1$. The third and fourth compact HK inequalities in `InGaussianHKBasic(a, a, P, P)` read:
$$R_1 + R_2 \le S_1 = \frac{1}{2}\log_2\!\frac{1 + p_1 + a^2 p_2}{1 + a^2 v_2} + \frac{1}{2}\log_2\!\frac{1 + v_2 + a^2 v_1}{1 + a^2 v_1},$$
$$R_1 + R_2 \le S_2 = \frac{1}{2}\log_2\!\frac{1 + p_2 + a^2 p_1}{1 + a^2 v_1} + \frac{1}{2}\log_2\!\frac{1 + v_1 + a^2 v_2}{1 + a^2 v_2}.$$
Using $p_1, p_2 \le P$ gives
$$S_1 \le \frac{1}{2}\log_2(1 + P + a^2 P) + \frac{1}{2}\log_2\!\frac{1 + v_2 + a^2 v_1}{(1 + a^2 v_1)(1 + a^2 v_2)},$$
$$S_2 \le \frac{1}{2}\log_2(1 + P + a^2 P) + \frac{1}{2}\log_2\!\frac{1 + v_1 + a^2 v_2}{(1 + a^2 v_1)(1 + a^2 v_2)}.$$
By symmetry between users 1 and 2, assume without loss of generality that $0 \le v_1 \le v_2$. Since $a^2 < 1$, we have $(1 + v_1 + a^2 v_2) \le (1 + v_2 + a^2 v_1)$, so
$$\min(S_1, S_2) \le \frac{1}{2}\log_2(1 + P + a^2 P) + \frac{1}{2}\log_2\!\left[\frac{1}{1 + a^2 v_1}\!\left(1 + \frac{v_1}{1 + a^2 v_2}\right)\right].$$
Since $v_1 \ge 0$ and $v_2 \ge v_1$, $1 + \frac{v_1}{1 + a^2 v_2} \le 1 + \frac{v_1}{1 + a^2 v_1} = \frac{1 + (1 + a^2)v_1}{1 + a^2 v_1}$. Applying the exact sum-of-squares identity
$$\frac{(1 + a^2)^2}{4 a^2} - \frac{1 + (1 + a^2)v}{(1 + a^2 v)^2} = \frac{\big(a^2(1 + a^2)v - (1 - a^2)\big)^2}{4 a^2 (1 + a^2 v)^2} \ge 0$$
yields
$$\min(S_1, S_2) \le \frac{1}{2}\log_2(1 + P + a^2 P) + \frac{1}{2}\log_2\!\left(\frac{(1 + a^2)^2}{4 a^2}\right) = G_{\mathrm{ceil}}(a, P).$$
Equality holds at $v_1 = v_2 = v_{S_1}^*(a) = \frac{1 - a^2}{a^2(1 + a^2)}$ and $p_1 = p_2 = P$ whenever $v_{S_1}^*(a) \le P$ and the other compact HK bounds ($2 A_1, S_3$) are not smaller at $v_{S_1}^*(a)$. In particular, direct evaluation verifies strict slack of $2 A_1$ and $S_3$ at $(a, P) = (4/5, 10)$ ($v_{S_1}^* = 225/656 \approx 0.34299$, $S_1 = 2.09613 < S_3 = 2.66659 < 2 A_1 = 3.20163$) and at $(a, P) = (13/20, 100)$ ($v_{S_1}^* = 92400/96161 \approx 0.96089$, $S_1 = 3.71111 < S_3 = 4.97476 < 2 A_1 = 6.17243$). $\blacksquare$

### 2. Exact $k$-th order Hermite variation & sign-of-$ab$ phase transition (Claim 2)

Fix $a \in (0, 1)$, $b = \sigma a$ with $\sigma \in \{+1, -1\}$, $U_1, U_2 \sim \mathcal{N}(0, P - v)$ independent, and let $V_1, V_2$ be independent smooth perturbations of $\mathcal{N}(0, v)$ with exact mean $0$, exact variance $v$, and $k$-th normalized Hermite coefficients $(\epsilon_1, \epsilon_2)$ ($k \ge 3$) — constructed via the standard smooth cutoff/tilted family $p_{V_j}(x) \propto \phi_v(x)\exp(\epsilon_j \chi_R(x) H_k(x/\sqrt{v})/\sqrt{k!} + c_{j1} x + c_{j2} x^2)$ as $R \to \infty$ (Liu 2022, §III), so $p_{V_j} > 0$ everywhere, $\mathbb{E}[V_j] = 0$, $\mathbb{E}[V_j^2] = v$, and all Hermite coefficients of order $\ne k$ are $O(\epsilon^2)$.

By the Ornstein–Uhlenbeck action on Hermite polynomials, for any linear combination $W = c_1 V_1 + c_2 V_2 + G$ with independent $G \sim \mathcal{N}(0, \tau^2)$ and total variance $D = (c_1^2 + c_2^2)v + \tau^2$, the $k$-th normalized Hermite coefficient of $W$ is $(c_1^k \epsilon_1 + c_2^k \epsilon_2)(v/D)^{k/2} + O(\epsilon^2)$, and hence
$$h(W) - h(\mathcal{N}(0, D)) = -D_{\mathrm{KL}}\!\big(p_W \,\|\, \mathcal{N}(0, D)\big) = -\frac{(c_1^k \epsilon_1 + c_2^k \epsilon_2)^2}{2\ln 2}\left(\frac{v}{D}\right)^k + O(\epsilon^3).$$
Substituting into $S_1 = h(U_1 + a U_2 + V_1 + a V_2 + Z_1) - h(a V_2 + Z_1) + h(V_2 + b V_1 + Z_2) - h(b V_1 + Z_2)$ and $S_2$ (mirror) yields, for $\overline{S} := \frac{1}{2}(S_1 + S_2)$:
$$(2\ln 2)\,\Delta\overline{S} = \left(\frac{a^2 v}{1 + a^2 v}\right)^k (\epsilon_1^2 + \epsilon_2^2) - \frac{1}{2}\left[\left(\frac{v}{1 + v + a^2 v}\right)^k + \left(\frac{v}{1 + P + a^2 P}\right)^k\right]\!\Big((\epsilon_1 + a^k \epsilon_2)^2 + ((\sigma a)^k \epsilon_1 + \epsilon_2)^2\Big) + O(\epsilon^3).$$
At the interior optimum $v = v_{S_1}^*(a) = \frac{1 - a^2}{a^2(1+a^2)}$, we have the exact rational simplifications
$$\frac{a^2 v^*}{1 + a^2 v^*} = \frac{1 - a^2}{2}, \qquad \frac{v^*}{1 + (1 + a^2)v^*} = \frac{1 - a^2}{1 + a^2}.$$
Now evaluate the quadratic form $q_{k,\sigma}(\epsilon_1, \epsilon_2) := (\epsilon_1 + a^k \epsilon_2)^2 + ((\sigma a)^k \epsilon_1 + \epsilon_2)^2$:
- **When $\sigma^k = +1$** (all $k$ if $b = +a$; even $k$ if $b = -a$): $q_{k,+}(\epsilon_1, \epsilon_2) = (1 + a^{2k})(\epsilon_1^2 + \epsilon_2^2) + 4 a^k \epsilon_1 \epsilon_2$, whose minimum eigenvalue on the unit circle is $2(1 - a^k)^2$, attained at $\epsilon_2 = -\epsilon_1$ (opposite-sign perturbations!). Notice also that when $\sigma^k = +1$ and $\epsilon_2 = -\epsilon_1$, the individual terms $S_1$ and $S_2$ receive the *identical* second variation $\Delta S_1 = \Delta S_2 = \Delta \overline{S}$:
  $$\frac{2\ln 2}{\epsilon_1^2 (1 - a^2)^k}\,\Delta S_1 = \frac{1}{2^{k-1}} - \frac{(1 - a^k)^2}{(1 + a^2)^k} - \frac{(1 - a^k)^2}{\big(a^2(1+a^2)(1 + P + a^2 P)\big)^k}.$$
  For $k = 3$ and $b = +a$, the leading sign is positive iff $(1 + a^2)^3 > 4(1 - a^3)^2$, i.e. $a \in (a_{\mathrm{skew}}, 1)$. Since $S_1(v^*) < \min(2 A_1(v^*), S_3(v^*))$, sufficiently small $\epsilon_1$ strictly increases $\min(2 A_1, S_1, S_2, S_3)$, proving Claim 2(a).
- **When $\sigma^k = -1$** ($b = -a$ and $k$ odd): $q_{k,-}(\epsilon_1, \epsilon_2) = (\epsilon_1 + a^k \epsilon_2)^2 + (-a^k \epsilon_1 + \epsilon_2)^2 = (1 + a^{2k})(\epsilon_1^2 + \epsilon_2^2)$ — the cross terms $\pm 2 a^k \epsilon_1 \epsilon_2$ cancel identically! Dropping the negative $O(P^{-k})$ term,
  $$\frac{2\ln 2}{(\epsilon_1^2 + \epsilon_2^2)(1 - a^2)^k}\,\Delta\overline{S} < \frac{1}{2^k} - \frac{1 + a^{2k}}{2(1 + a^2)^k} = \frac{1}{(1 + a^2)^k}\left[\left(\frac{1 + a^2}{2}\right)^k - \frac{1^k + (a^2)^k}{2}\right] < 0$$
  for *every* $a \in (0, 1)$ and *every* odd $k \ge 3$, by strict convexity of $x \mapsto x^k$ (Jensen's inequality). This proves Claim 2(b).
- **Even orders $k \ge 4$ for $b = -a$:** For fixed $a \in (0, 1)$, $f_k(a) := 2\big(\frac{1+a^2}{2}\big)^k - (1 - a^k)^2$ is strictly decreasing in $k$ (since $0 < \frac{1+a^2}{2} < 1$ and $1 - a^k$ increases with $k$). Hence whenever $a < a_{\mathrm{kurt}}$ (where $f_4(a) < 0$), we have $f_k(a) \le f_4(a) < 0$ for *every* even $k \ge 4$. Combined with Claim 2(b), for $a \in (a_{\mathrm{skew}}, a_{\mathrm{kurt}})$ the quadratic form of $\overline{S}$ at $v_{S_1}^*(a)$ is strictly negative definite for *every* $k \ge 3$ at $(a, -a)$, while strictly positive along $\epsilon_2 = -\epsilon_1$ at $k = 3$ for $(a, +a)$. This proves Claim 2(c). $\blacksquare$

### 3. Certified finite-amplitude counterexamples (Claim 3)

For any $a \in (0, 1)$, $P > 0$, $v \in (0, P)$, $q \in (0, 1/2)$, and $\alpha \in (0, 1]$, define $d^2 = \alpha v$, $\sigma_g^2 = (1-\alpha)v$, $m_1 = \sqrt{\frac{1-q}{q}} d$, $m_2 = -\sqrt{\frac{q}{1-q}} d$, and let
$$U_1, U_2 \sim \mathcal{N}(0, P - v), \qquad V_1 \sim q\,\mathcal{N}(m_1, \sigma_g^2) + (1-q)\,\mathcal{N}(m_2, \sigma_g^2), \qquad V_2 \stackrel{d}{=} -V_1$$
be mutually independent (at $\alpha = 1$, $\sigma_g^2 = 0$, so $V_1$ is pure 2-point binary on $\{m_1, m_2\}$). Direct arithmetic verifies $\mathbb{E}[V_j] = q m_1 + (1-q)m_2 = 0$ and $\mathbb{E}[V_j^2] = q m_1^2 + (1-q) m_2^2 + \sigma_g^2 = \alpha v + (1-\alpha)v = v$, so $\mathbb{E}[X_j^2] = P$ exactly.

**Symmetry reduction of all 7 compact HK bounds:** Setting $\tilde{U}_1 = -U_2, \tilde{V}_1 = -V_2, \tilde{U}_2 = -U_1, \tilde{V}_2 = -V_1, \tilde{Z}_1 = -Z_2$ yields $(\tilde{U}_1, \tilde{V}_1, \tilde{U}_2, \tilde{V}_2, \tilde{Z}_1) \stackrel{d}{=} (U_1, V_1, U_2, V_2, Z_1)$ and $-Y_2 = (\tilde{U}_1 + \tilde{V}_1) + a(\tilde{U}_2 + \tilde{V}_2) + \tilde{Z}_1 \stackrel{d}{=} Y_1$. Hence $A_2 = A_1$, $S_2 = S_1$, $I(X_2, U_1; Y_2 | U_2) = I(X_1, U_2; Y_1 | U_1) = S_3/2$, and $D_1 = D_2 = S_1 + S_3/2$. Consequently, the symmetric pair $(R, R)$ with $2R = \min(2 A_1, S_1, S_3)$ satisfies all 7 compact HK inequalities (since $3R \le S_1 + S_3/2$ is implied by $2R \le \min(S_1, S_3)$) and is operationally achievable by Han–Kobayashi (Chong–Motani–Garg 2008; El Gamal–Kim Thm 6.4).

Every differential entropy appearing in $A_1, S_1, S_3$ is the differential entropy of a 2- or 4-component 1D Gaussian mixture $p(x) = \sum_{j=1}^K w_j \phi_{\sigma_j}(x - \mu_j)$ with $\sigma_j \ge 1$. Our script `code/wave1-nit/certify_wave1_nit.py` certifies each entropy rigorously in `mpmath.iv` (`dps = 35`):
- **Interior $[-L, L]$:** Partitioned into $N$ equal intervals $[x_i, x_{i+1}]$ of half-width $h = L/N$, midpoint $m_i$. By Taylor's theorem for $f(x) = -p(x)\ln p(x) \in C^\infty(\mathbb{R})$,
  $$\int_{m_i - h}^{m_i + h} f(x)\,dx = 2 h f(m_i) + \frac{h^3}{3} f''(\xi_i), \qquad f''(x) = -p''(x)(\ln p(x) + 1) - \frac{(p'(x))^2}{p(x)},$$
  evaluated in outward-rounded interval arithmetic over $[x_i, x_{i+1}]$.
- **Tail $|x| \ge L$:** With $L \ge \max_j |\mu_j| + 12 \sigma_{\max}$ and $C_0 = (\sqrt{2\pi}\sigma_{\min})^{-1}$, we certify $q(L) := C_0 e^{-U^2/2} < e^{-1}$ (where $U = (L - M)/\sigma_{\max} \ge 12$), so $0 \le -p(x)\ln p(x) \le -q(x)\ln q(x)$ on $|x| \ge L$. Using $\int_U^\infty e^{-u^2/2}\,du \le U^{-1} e^{-U^2/2}$ and $\int_U^\infty u^2 e^{-u^2/2}\,du \le (U + U^{-1}) e^{-U^2/2}$ gives the exact enclosure
  $$\int_{|x|\ge L} (-p(x)\ln p(x))\,dx \in \left[0,\; 2\sigma_{\max} C_0 e^{-U^2/2}\!\left(\frac{1}{2}\!\left(U + \frac{1}{U}\right) + \frac{|\ln C_0|}{U}\right)\right].$$

Certified outputs (`certify_wave1_nit.py`, 4.68 s):
- **Witness 1** ($(a, b, P_1, P_2) = (4/5, 4/5, 10, 10)$, $v = 17/40, q = 1/10, \alpha = 1$, $N = 1500$):
  - $G_{\mathrm{ceil}}(4/5, 10) \in [2.09613161021,\; 2.09613161022]$,
  - $2 A_1 \in [3.16519450,\; 3.16520965]$, $S_3 \in [2.63855070,\; 2.63856565]$,
  - $S_1 = S_2 \in [2.10162553226,\; 2.10164007638]$,
  - **Certified excess over all of `InGaussianHKBasic`:** $[+0.005493922,\; +0.005508467]$ bits.
- **Witness 2** ($(a, b, P_1, P_2) = (13/20, 13/20, 100, 100)$, $v = 92400/96161, q = 1/5, \alpha = 7/10$, $N = 2500$):
  - $G_{\mathrm{ceil}}(13/20, 100) \in [3.71111269365,\; 3.71111269366]$,
  - $2 A_1 \in [6.17724333,\; 6.17724664]$, $S_3 \in [4.97957342,\; 4.97957664]$,
  - $S_1 = S_2 \in [3.71165115792,\; 3.71165417701]$,
  - **Certified excess over all of `InGaussianHKBasic`:** $[+0.000538464,\; +0.000541484]$ bits. $\blacksquare$

### 4. Universal power-control stability barriers (Claim 4)

**Proof of Claim 4(a) (TIN stability barrier).** At $v = P$ (TIN), all three sum bounds coincide at $2 C(P/(1+a^2 P))$ and the $k$-th order Hermite quadratic form is
$$Q_k = \left(\frac{a^2 P}{1 + a^2 P}\right)^k I_2 - \frac{1}{2}\left(\frac{P}{1 + P + a^2 P}\right)^k \begin{pmatrix} 1+a^{2k} & 2 a^k \\ 2 a^k & 1+a^{2k} \end{pmatrix}$$
(for $b = +a$; for $b = -a$ and odd $k$, the off-diagonal vanishes, making the minimum eigenvalue strictly larger). The minimum eigenvalue of the subtracted matrix is $(1 - a^k)^2$, so $Q_k \prec 0$ iff
$$\left(\frac{a^2(1 + P + a^2 P)}{1 + a^2 P}\right)^k < (1 - a^k)^2.$$
Now suppose Gaussian TIN beats or matches TDM: $2 C(P/(1+a^2 P)) \ge C(2P) \iff (1 + \frac{P}{1+a^2 P})^2 \ge 1 + 2P \iff 2 a^2(1 + a^2 P) \le 1$. Then $\frac{1}{1 + a^2 P} \ge 2 a^2$, so
$$\frac{a^2(1 + P + a^2 P)}{1 + a^2 P} = a^2 + 1 - \frac{1}{1 + a^2 P} \le 1 - a^2.$$
For every $a \in (0, 1)$ and every $k \ge 3$, we have $(1 - a^2)^k \le (1 - a^2)^3$ and $(1 - a^k)^2 \ge (1 - a^3)^2$, while the exact polynomial factorization
$$(1 - a^3)^2 - (1 - a^2)^3 = a^2(1 - a)\big[(1 - a^2)(2a + 2) + (1 - a)\big] > 0$$
shows $(1 - a^2)^k < (1 - a^k)^2$ strictly for all $k \ge 3$. Hence $Q_k \prec 0$ for every $k \ge 3$. $\blacksquare$

**Proof of Claim 4(b) (Interior $S_1$-optimum stability barrier).** Multiplying $G_{\mathrm{ceil}}(a, P) \ge C(2P)$ (i.e. $(1 + (1+a^2)P)\frac{(1+a^2)^2}{4 a^2} \ge 1 + 2P$) by $4 a^2$ and rearranging gives
$$(1 - a^2)^2 = (1 + a^2)^2 - 4 a^2 \ge \big(8 a^2 - (1 + a^2)^3\big)P.$$
Using the exact factorization $8 t - (1 + t)^3 = (1 - t)(t^2 + 4 t - 1)$ (with $t = a^2 \in (0, 1)$) and cancelling $(1 - a^2) > 0$, we obtain
$$G_{\mathrm{ceil}}(a, P) \ge C(2P) \iff (a^4 + 4 a^2 - 1)\,P \le 1 - a^2.$$
The polynomial $t^2 + 4t - 1$ has unique positive root $t_{\mathrm{gold}} = \sqrt{5} - 2 = \phi^{-3}$, so for $a > a_{\mathrm{gold}} = \sqrt{\sqrt{5}-2}$, $G_{\mathrm{ceil}}(a, P) < C(2P)$ for all $P > \frac{1-a^2}{a^4+4a^2-1}$.
Moreover, if $a^2 \ge 1/3$, then $a^4 + 4 a^2 - 1 \ge a^4 + a^2 = a^2(1 + a^2) > 0$, so $G_{\mathrm{ceil}}(a, P) \ge C(2P)$ forces
$$P \le \frac{1 - a^2}{a^4 + 4 a^2 - 1} \le \frac{1 - a^2}{a^2(1 + a^2)} = v_{S_1}^*(a),$$
with strict inequality unless $a^2 = 1/3$ and $P = 3/2 = v_{S_1}^*(1/\sqrt{3})$. Thus whenever $v_{S_1}^*(a) \le P$ and $G_{\mathrm{ceil}}(a, P) \ge C(2P)$, we must have $a \le 1/\sqrt{3}$. At $a = 1/\sqrt{3}$, since $3\sqrt{3} = \sqrt{27} > 5$, we have $a^3 < 1/5$ and hence
$$4(1 - a^3)^2 > 4\!\left(\frac{4}{5}\right)^2 = \frac{64}{25} > \frac{64}{27} = \left(\frac{4}{3}\right)^3 = (1 + a^2)^3.$$
By monotonicity of $(1+a^2)^3$ (increasing) and $4(1-a^3)^2$ (decreasing) on $(0, 1)$, $f_3(a) = 2(\frac{1+a^2}{2})^3 - (1-a^3)^2 < 0$ for all $a \in (0, 1/\sqrt{3}]$. Since $f_k(a)$ is strictly decreasing in $k$ for $k \ge 3$, $f_k(a) < 0$ for all $k \ge 3$, so $Q_{S_1}^{(k)} \prec 0$ for every $k \ge 3$. $\blacksquare$

### 5. Smart-genie outer bounds & closed-form EPI-free $2R_1+R_2$ bound (Claim 5)

1. **Sum-rate smart genie ($U_{\mathrm{SG}}$; AV09/MK09/SKC09):** Give $S_1 = X_1 + \eta W_1$ to Rx 1 and $S_2 = X_2 + \eta W_2$ to Rx 2, with $W_i \sim \mathcal{N}(0, 1)$ and $\mathbb{E}[Z_i W_i] = \rho \in (-1, 1)$. By Fano's inequality,
   $$n(R_1 + R_2 - \epsilon_n) \le h(Y_1^n|S_1^n) + h(Y_2^n|S_2^n) - h(S_1^n|X_1^n) - h(S_2^n|X_2^n) + \big[h(S_2^n) - h(a X_2^n + \tilde{Z}_1^n)\big] + \big[h(S_1^n) - h(a X_1^n + \tilde{Z}_2^n)\big],$$
   where $\tilde{Z}_i \sim \mathcal{N}(0, 1-\rho^2)$. When $a^2 \eta^2 \le 1 - \rho^2$, each bracketed difference $h(a X_j^n + a\eta W_j^n) - h(a X_j^n + \tilde{Z}_{3-j}^n) - n\log a$ is maximized by i.i.d. Gaussian $X_j^n$ (by EPI), and $h(Y_i^n|S_i^n)$ is maximized by Gaussian $(X_1, X_2)$. Simplifying the Gaussian conditional variance ratio gives
   $$R_1 + R_2 \le \log_2\!\left(1 + \frac{P}{\eta^2} + \frac{P(\eta - \rho)^2}{\eta^2(a^2 P + 1 - \rho^2)}\right).$$
   *(Remark on the complementary regime $a^2\eta^2 \ge 1 - \rho^2$: by data processing $h(a X_j^n + a\eta W_j^n) - h(a X_j^n + \tilde{Z}_{3-j}^n) \le h(a\eta W_j^n) - h(\tilde{Z}_{3-j}^n)$, canceling $h(S_i^n|X_i^n)$ and yielding $\log_2\!\big(1 + \frac{a^2 P}{1-\rho^2} + \frac{P(a\eta - a\rho)^2}{(1-\rho^2)(a^2 P + a^2\eta^2)}\big)$, which matches $U_{\mathrm{SG}}$ continuously at $a^2\eta^2 = 1-\rho^2$ and is nondecreasing in $\eta$ for $a\eta > a\rho$.)*

2. **Closed-form EPI-free $2R_1+R_2$ smart-genie bound ($U_{\mathrm{SG},21}^*$):** Give Copy 1A nothing, Copy 1B the interfering codeword $X_2^n$, and Receiver 2 the genie $S_2^n = a X_2^n + N_2^n$ with $N_2 \sim \mathcal{N}(0, 1)$ i.i.d. and $\mathbb{E}[Z_2 N_2] = \sqrt{1 - a^2}$ (valid for all $a \in (0, 1)$). Then $Z_2 | N_2 \sim \mathcal{N}(\sqrt{1-a^2}\,N_2,\, a^2)$, so $h(a X_1^n + Z_2^n | N_2^n) = h(a X_1^n + a Z_1^n)$ identically! Summing Fano's three terms:
   $$\begin{aligned}
   n(2R_1 + R_2 - \epsilon_n) &\le I(X_1^n; Y_1^n) + I(X_1^n; Y_1^n, X_2^n) + I(X_2^n; Y_2^n, S_2^n) \\
   &= \big[h(Y_1^n) - h(a X_2^n + Z_1^n)\big] + \big[h(a X_1^n + a Z_1^n) - n\log a - h(Z_1^n)\big] \\
   &\quad + \big[h(a X_2^n + N_2^n) - h(N_2^n) + h(Y_2^n | S_2^n) - h(a X_1^n + Z_2^n | N_2^n)\big] \\
   &= h(Y_1^n) + h(Y_2^n | S_2^n) - h(Z_1^n) - h(N_2^n) - n\log a,
   \end{aligned}$$
   because **both** non-Gaussian entropy pairs cancel identically ($h(a X_2^n + N_2^n) = h(a X_2^n + Z_1^n)$ and $h(a X_1^n + a Z_1^n) = h(a X_1^n + Z_2^n | N_2^n)$)! Applying only the Gaussian maximum-entropy bound to $h(Y_1^n)$ and $h(Y_2^n | S_2^n)$:
   $$\operatorname{Var}(Y_{1G}) = 1 + P + a^2 P, \qquad \operatorname{Var}(Y_{2G} | S_{2G}) = 1 + P + a^2 P - \frac{(aP + \sqrt{1-a^2})^2}{1 + a^2 P} = \frac{a^2 + P(1 + 2a^2 - 2a\sqrt{1-a^2}) + a^4 P^2}{1 + a^2 P}.$$
   Since $1 - 2a\sqrt{1-a^2} = (a - \sqrt{1-a^2})^2$, dividing the product $\operatorname{Var}(Y_{1G})\operatorname{Var}(Y_{2G}|S_{2G})$ by $a^2$ and grouping $\frac{1+P+a^2 P}{1+a^2 P} = 1 + \frac{P}{1+a^2 P}$ gives
   $$2R_1 + R_2 \le C\!\left(\frac{P}{1+a^2 P}\right) + C\!\left(a^2 P^2 + P\left(2 + \frac{\big(a - \sqrt{1-a^2}\big)^2}{a^2}\right)\right).$$
   By user symmetry, the same bound holds for $R_1 + 2R_2$; adding and dividing by $3$ yields $R_1 + R_2 \le U_{\mathrm{SG},21}^*(a, P)$. $\blacksquare$

**Certified benchmark table** (`certify_wave1_nit.py`, all entries outward-rounded in `mpmath.iv`):

| $(P, a)$ | Inner (scheme) | ETW (prior) | $U_{\mathrm{SG}}$ (rational $\rho$) | $U_{\mathrm{SG},21}^*$ | Best outer | Old gap $\to$ New gap |
|---|---|---|---|---|---|---|
| $(1, 1/2)$ | $0.84800$ (TIN) | $0.92400$ | **$0.87075$** ($637/1000$) | $0.92288$ | $0.87075$ | $0.07600 \to \mathbf{0.02276}$ |
| $(1, \sqrt{1/2})$ | $0.79248$ (TDM) | $0.86848$ | $0.96027$ ($472/1000$) | **$0.84811$** ($\frac{1}{3}\log_2\frac{35}{6}$) | $0.84811$ | $0.07600 \to \mathbf{0.05563}$ |
| $(10, 1/2)$ | $2.19616$ (TDM) | $2.66838$ | **$2.53691$** ($377/1000$) | $2.54336$ | $2.53691$ | $0.47222 \to \mathbf{0.34075}$ |
| $(10, 3/5)$ | $2.19616$ (TDM) | $2.56285$ | $2.68059$ ($272/1000$) | **$2.50900$** ($\frac{1}{3}\log_2\frac{38179}{207}$) | $2.50900$ | $0.36669 \to \mathbf{0.31284}$ |
| $(10, \sqrt{1/2})$ | $2.19616$ (TDM) | **$2.43723$** | $2.89461$ ($193/1000$) | $2.52159$ | $2.43723$ | $0.24108 \to 0.24108$ |

## Novelty check

We checked the problem file (`problems/gaussian-interference-channel.md`), both prior attempts (`2026-07-19-claude-scheduled.md`, `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`), and searched the published literature via web search for: (i) non-Gaussian suboptimality in Han–Kobayashi (Abbe–Zheng 2012; Dytso–Tuninetti–Devroye 2016; Costa–Nair–Ng–Wang 2020; Liu arXiv:2209.00163, 2022; Costa–Gohari–Nair–Ng ISIT 2023), (ii) sign-of-$ab$ dependence in non-Gaussian HK, and (iii) genie-aided outer bounds (Kramer 2004; Etkin–Tse–Wang 2008; Etkin 2009; Shang–Kramer–Chen 2009; Motahari–Khandani 2009; Annapureddy–Veeravalli 2009; Nam IEEE TIT 2017, arXiv:1506.03324; Gohari–Nair IEEE TIT 2022).

- **What is known (and credited):** The sum-rate smart genie $U_{\mathrm{SG}}$ is AV09/MK09/SKC09; the general $2R_1+R_2$ smart-genie framework is AV09 Thm 2; constant-power Hermite instability of Gaussian HK on the *Z-interference channel* is Liu (2022); constant-power non-Gaussian gains for *TIN* are Abbe–Zheng (2012).
- **What appears genuinely new here:**
  1. The 6-line exact global sum-rate ceiling $G_{\mathrm{ceil}}(a, P)$ for all symmetric and asymmetric splits of single-phase Gaussian HK `InGaussianHKBasic(a, a, P, P)` (Claim 1).
  2. Extending Liu (2022)'s constant-power Gaussian HK suboptimality to the **symmetric two-sided GIC** via opposite-sign $k = 3$ skewness, with explicit **`mpmath.iv`-certified finite-amplitude witnesses** (pure 2-point skewed binary at $(4/5, 4/5, 10, 10)$ beating all of `InGaussianHKBasic` by $> 0.00549$ bits; 2-GMM at $(13/20, 13/20, 100, 100)$), and the **exact sign-of-$ab$ Hermite phase-transition window** $(a_{\mathrm{skew}}, a_{\mathrm{kurt}}) \approx (0.59574, 0.69108)$ where $(a, +a)$ is unstable while $(a, -a)$ is stable at every order $k \ge 3$ (Claims 2–3).
  3. The exact universal **power-control Hermite-stability barrier theorems** for TIN and for the interior $S_1$-optimum across all $(a, P) \in (0, 1) \times (0, \infty)$, proving algebraically why TDM / power-controlled time-sharing always preempts Hermite instability (Claim 4).
  4. The parameter-free, EPI-free 6-line closed-form $U_{\mathrm{SG},21}^*(a, P)$ specialization of AV09 Thm 2 and the `mpmath.iv`-certified gap reductions on the catalog's open benchmark grid (Claim 5).

## Verification

All verification scripts live in `attempts/gaussian-interference-channel/code/wave1-nit/` and were independently re-run cleanly after final edits:

1. **Main rigorous `mpmath.iv` certification (`dps = 35`):**
   ```bash
   .venv/bin/python attempts/gaussian-interference-channel/code/wave1-nit/certify_wave1_nit.py
   ```
   Exits `0` in ~4.7 s. Verifies:
   - `[CHECK 0]` Self-test of `certify_gmm_entropy_bits` on $\mathcal{N}(0, 2.5)$: exact value $2.70805963262432$ strictly inside $[2.70803488386, 2.70808362032]$ (width $4.87 \times 10^{-5}$).
   - `[CHECK 1]` Certified 15-digit enclosures of $a_{\mathrm{gold}}$, $1/\sqrt{3}$, $a_{\mathrm{skew}}$, $a_{\mathrm{kurt}}$ and strict ordering $a_{\mathrm{gold}} < 1/\sqrt{3} < a_{\mathrm{skew}} < 13/20 < a_{\mathrm{kurt}}$.
   - `[CHECK 2]` Witness 1 at $(4/5, 4/5, 10, 10)$: certified separation $[+0.005493922, +0.005508466]$ bits.
   - `[CHECK 3]` Witness 2 at $(13/20, 13/20, 100, 100)$: certified separation $[+0.000538464, +0.000541483]$ bits.
   - `[CHECK 4]` Certified benchmark outer bounds, exact closed forms $\tfrac{1}{3}\log_2(35/6)$ and $\tfrac{1}{3}\log_2(38179/207)$ to $< 10^{-25}$, and certified gap reductions.
   - `[CHECK 5]` All three algebraic identities (SOS ceiling, TIN barrier, interior barrier) verified to $< 10^{-30}$.
2. **Heuristic stability scans:**
   - `.venv/bin/python attempts/gaussian-interference-channel/code/wave1-nit/check_interior_hermite.py` (229 strictly interior Hermite-unstable single-phase optima across $P \le 10^6$; $0$ beating TDM).
   - `.venv/bin/python attempts/gaussian-interference-channel/code/wave1-nit/check_general_hermite.py` ($0/60$ Hermite-unstable 2-phase coded-swap Gaussian HK optima).
   - `.venv/bin/python attempts/gaussian-interference-channel/code/wave1-nit/test_skewed_vs_full_hk.py` and `.venv/bin/python attempts/gaussian-interference-channel/code/wave1-nit/explore_nongauss_zic.py` (negative checks against `InGaussianHKRegion` and Costa's Noiseberg region).

**What this does not establish:** Claims 2–3 refute Gaussian optimality only for *single-phase constant-power* HK (`InGaussianHKBasic`), not for `InGaussianHKRegion` (which allows coded time-sharing and power control). Claim 4 proves Hermite stability for TIN and the interior $S_1$-optimum whenever they beat TDM, and Claim 6 provides numerical evidence for 2-phase coded swaps, but global optimality of `InGaussianHKRegion` (`InfoTheory.Problems.GaussianInterferenceChannel.Statement`) remains open.

## Dead ends

1. **Beating `InGaussianHKRegion` (coded time-sharing + power control) with skewed binary or $M$-PAM private inputs:** Tested both single-phase and 2-phase coded-swap HK with $M$-PAM ($M \le 16$) and skewed binary private inputs (`test_skewed_vs_full_hk.py`). Obstruction: wherever the private-input interference-to-noise ratio is large enough for Hermite instability or discrete-constellation shaping gains to overcome Gaussian shaping loss ($a > a_{\mathrm{skew}} \approx 0.5957$ for interior splits, or $v > (1-a^2)/a^4$), power-controlled TDM or asymmetric coded swaps (setting $P_{1p} = 0$ in phase 1 and $P_{2p} = 0$ in phase 2) strictly dominate and push the optimal Gaussian operating point into the Hermite-stable region (Claim 4). Note also an early grid-resolution artifact at $(P=10000, a=0.15)$ where a coarse linear $v$-grid missed the optimal $v^* = 4.085$, creating a spurious apparent $6$-PAM win that vanished immediately upon exact 1D optimization.
2. **Beating Costa's Noiseberg region on the weak Z-IC via randomized power control ($K$ inside $U_2$):** Tested 2-component scale mixtures ($v_0 = 0, v_1 = P_2/\epsilon$) and 3-component location-scale mixtures for $X_2 | U_2$ (`explore_nongauss_zic.py`), hoping the extra $I(K; Y_1) > 0$ term would beat public time-sharing $Q$. Obstruction: when $K$ is hidden inside $U_2$, User 1 cannot condition its power $P_1$ on $K$, whereas Noiseberg varies $P_1(q)$ jointly with $(P_{2c}(q), P_{2p}(q))$ across $Q$, and the joint power-control water-filling gain always outweighed $I(K; Y_1)$ across all 10 tested regimes.
3. **Imposing $\beta_1 = \beta_2$ in Kramer (2004) Theorem 2's EPI outer bound:** For symmetric GIC, Kramer's EPI parametrization gives $R_1 \le \min(C(\beta_1 P), \tfrac{1}{2}\log_2\frac{1+P+a^2 P}{1+\beta_2 a^2 P})$ and its mirror. Setting $\beta_1 = \beta_2$ yields a tantalizingly tight bound ($0.8410$ at $(1,\sqrt{1/2})$, $2.3726$ at $(10,\sqrt{1/2})$), *but is invalid* for general codes: even when $R_1 = R_2$ via time-sharing, the code can be asymmetric in each time-sharing phase, and $h \mapsto 2^{2h/n}$ is convex so Jensen goes the wrong way. Maximizing honestly over $(\beta_1, \beta_2) \in [0, 1]^2$ attains $(\beta_1, \beta_2) = (1, (1+a^2 P)^{-1})$ and collapses back to the Z-channel bound $U_Z$.
4. **Extending `U_SG` and `U_SG_21` into the complementary DPI regimes ($a^2\eta^2 > 1-\rho^2$, $s_1^2 > 1-r_2^2$, $s_2^2 > 1$):** Although data processing validly extends both smart-genie bounds past the EPI threshold (and matches continuously at the boundary), the resulting objective is nondecreasing in the genie noise variance past the boundary, so the DPI branch never strictly improves on the EPI branch (nor does it close the $\approx 1$-bit gap at $a^2 = P^{-1/3}$ as $P \to \infty$, which requires receiver-side interfering-signal genies as in Nam 2017).

## References

- Prior attempts consulted: `2026-07-19-claude-scheduled.md`, `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`.
- V. S. Annapureddy and V. V. Veeravalli, "Gaussian interference networks: sum capacity in the low-interference regime and new outer bounds on the capacity region," *IEEE Trans. Inf. Theory* 55(7):3032–3050, 2009.
- A. S. Motahari and A. K. Khandani, "Capacity bounds for the Gaussian interference channel," *IEEE Trans. Inf. Theory* 55(2):620–643, 2009.
- X. Shang, G. Kramer, and B. Chen, "A new outer bound and the noisy-interference sum-rate capacity for Gaussian interference channels," *IEEE Trans. Inf. Theory* 55(2):689–699, 2009.
- R. H. Etkin, D. N. C. Tse, and H. Wang, "Gaussian interference channel capacity to within one bit," *IEEE Trans. Inf. Theory* 54(12):5534–5562, 2008.
- G. Kramer, "Outer bounds on the capacity of Gaussian interference channels," *IEEE Trans. Inf. Theory* 50(3):581–586, 2004.
- J. Nam, "On the high-SNR capacity of the Gaussian interference channel and new capacity bounds," *IEEE Trans. Inf. Theory* 63(8):5266–5285, 2017 (arXiv:1506.03324).
- J. Liu, "Stability of the Gaussian stationary point in the Han–Kobayashi region for Z-interference channels," arXiv:2209.00163, 2022.
- M. Costa, A. Gohari, C. Nair, and D. Ng, "A proof of the noiseberg conjecture for the Gaussian Z-interference channel," *Proc. IEEE ISIT*, 2023.
- E. Abbe and L. Zheng, "A coordinate system for Gaussian networks," *IEEE Trans. Inf. Theory* 58(2):721–733, 2012.
- H.-F. Chong, M. Motani, H. K. Garg, and H. El Gamal, "On the Han–Kobayashi region for the interference channel," *IEEE Trans. Inf. Theory* 54(7):3188–3195, 2008; A. El Gamal and Y.-H. Kim, *Network Information Theory*, CUP, 2011, Thm 6.4.
- Verification code: `attempts/gaussian-interference-channel/code/wave1-nit/certify_wave1_nit.py`, `check_interior_hermite.py`, `check_general_hermite.py`, `explore_nongauss_zic.py`, `test_skewed_vs_full_hk.py`.
