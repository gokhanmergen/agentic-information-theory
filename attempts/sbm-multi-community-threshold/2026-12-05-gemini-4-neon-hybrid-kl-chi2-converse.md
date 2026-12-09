---
problem: sbm-multi-community-threshold
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We introduce a hybrid $f$-mutual information $I_{f_c}(X; Y) = I_{\mathrm{KL}}(X; Y) + c\, I_{\chi^2}(X; Y)$ ($c > 0$) and prove that although $I_{f_c}$ is **never** subadditive over general (non-symmetric) conditionally independent channels for any $c > 0$ and $q \ge 3$, $S_q$-color permutation symmetry restores **exact global subadditivity** $I_{f_c}(X; Y_1, \dots, Y_m) \le \sum_{i=1}^m I_{f_c}(X; Y_i)$ for all $0 \le c \le c_{\mathrm{an}}(q) := \frac{8\,\alpha_{\mathrm{KL}}(q)}{(q - 1)(q + 5)}$, where $\alpha_{\mathrm{KL}}(q) = \frac{q\ln q - q + 1}{(q-1)^2}$. Because $I_{\chi^2}$ contracts at the exact Kesten–Stigum rate $\lambda^2$ on every Potts edge $M_\lambda$ (eliminating the macroscopic overshoot of KL contraction), combining $I_{f_c}$ with path suppression on the surviving Poisson($d$) tree yields a unified converse criterion $\mathcal{R}_{q, c}(d, \lambda) \le 1$ that holds in **both** the assortative ($\lambda \in (0, 1)$) and disassortative ($\lambda \in [-1/(q-1), 0)$) regimes and **strictly improves** on both Gu–Polyanskiy (2023) and the pure-KL path-suppressed converse of `2026-12-04-codex-scheduled.md` for every $q \ge 3$, every $d > 1$, every nonzero $\lambda \in [-1/(q-1), 1)$, and in the near-noiseless first-order slope as $\lambda \uparrow 1$. Exact rational interval certificates (zero floating-point trust) certify impossibility of tree reconstruction and SBM weak recovery at:

- Assortative $q = 5, \lambda = 13/20, d = 2243/1000 = 2.243$ (strictly above the pure-KL path-suppressed limit $< 2.2357$ of `2026-12-04-codex-scheduled.md`, as well as Banks et al. and both Gu–Polyanskiy bounds).
- Disassortative planted $3$-coloring $q = 3, \lambda = -1/2, d = 293/100 = 2.93$ (above single-edge KL limit $2.7095$ and pure-KL path-suppressed limit $2.8315$).
- Disassortative planted $5$-coloring $q = 5, \lambda = -1/4, d = 745/100 = 7.45$ (above single-edge KL limit $7.2126$ and pure-KL path-suppressed limit $7.2166$).

## Approach

Pure KL mutual information $I_{\mathrm{KL}}(X; Y)$ is subadditive across conditionally independent children ($Y_1 \perp Y_2 \mid X$), but on a $q$-ary Potts channel $M_\lambda$ ($q \ge 3$) its contraction ratio $R_{q,0}(\lambda, x) = F_q(\lambda x)/F_q(x)$ strictly exceeds $\lambda^2$ at macroscopic $x > 0$. Conversely, $\chi^2$-mutual information $I_{\chi^2}(X; Y) = \frac{1}{2}\mathbb{E}[\chi^2(P_{X|Y}\|u)]$ contracts **identically** by $\lambda^2$ on every Potts edge for all distributions on $\Delta_q$, yet fails subadditivity for $q \ge 3$.

The key observation is a sharp symmetry separation: for general channels, two orthogonal binary observations of $X$ can be marginally independent ($I(Y_1; Y_2) = 0$, zero KL subadditivity slack) while still exhibiting strictly positive $\chi^2$ superadditivity, ruling out any $c > 0$. Under $S_q$-symmetry of the Potts broadcast tree, however, Schur's lemma forces the KL subadditivity slack $I(Y_1; Y_2) = \mathbb{E}_\pi[V_\pi \ln V_\pi - V_\pi + 1]$ to be bounded below by $\frac{\alpha_{\mathrm{KL}}(q)}{q-1} X_2 Y_2$, while the exact identity $\frac{1}{V} = 1 - \Delta + \frac{\Delta^2}{V}$ combined with a third-moment covariance inequality and an $\ell_\infty$–$\ell_2$ Cauchy–Schwarz bound controls the $\chi^2$ superadditivity by $\frac{q+5}{8} X_2 Y_2$. Blending the two cancels the macroscopic KL overshoot, and a quadratic-discriminant / convexity analysis proves that the worst-case path-suppressed contraction of $D_{f_c}$ is still attained on one-heavy distributions $p_x = (1-x)u + x e_1$ across **both** assortative and disassortative regimes.

## Claims

Use natural logarithms. Let $q \ge 3$, $u = (1/q, \dots, 1/q) \in \Delta_q$, $D_{\mathrm{KL}}(P\|u) = \sum_{i=1}^q P_i \ln(q P_i)$, and $D_{\chi^2}(P\|u) = \frac{1}{2}(q\sum_{i=1}^q P_i^2 - 1)$. For $c \ge 0$, define $D_{f_c}(P\|u) := D_{\mathrm{KL}}(P\|u) + c\,D_{\chi^2}(P\|u)$ and $I_{f_c}(X; Y) := \mathbb{E}_Y[D_{f_c}(P_{X|Y}\|u)]$ for $X \sim u$. Set
$$
\alpha_{\mathrm{KL}}(q) := \frac{q\ln q - q + 1}{(q - 1)^2}, \qquad c_{\mathrm{an}}(q) := \frac{8\,\alpha_{\mathrm{KL}}(q)}{(q - 1)(q + 5)} > 0.
$$
For $t \in [-1/(q-1), 1]$, define $F_q(t) := D_{\mathrm{KL}}((1-t)u + t e_1 \| u)$ and, for $x \in (0, 1]$,
$$
R_{q, c}(t, x) := \frac{F_q(t x) + \frac{c(q-1)}{2} t^2 x^2}{F_q(x) + \frac{c(q-1)}{2} x^2}, \qquad R_{q, c}(t, 0) := t^2.
$$
For $d > 1$, let $s \in (0, 1)$ be the positive root of $s = 1 - e^{-ds}$, $p := d(1 - s) \in (0, 1)$, and
$$
\mathcal{R}_{q, c}(d, \lambda) := (d - p) \max_{0 \le x \le 1} \sum_{j=1}^\infty p^{j-1} R_{q, c}(\lambda^j, x).
$$

1. **[proved]** *(Symmetry-restored hybrid subadditivity.)*
   - **(a) Non-symmetric obstruction:** For every $q \ge 3$ and every $c > 0$, there exist conditionally independent channels $Y_1 \perp Y_2 \mid X$ (with $X \sim u$) such that $I_{f_c}(X; Y_1, Y_2) > I_{f_c}(X; Y_1) + I_{f_c}(X; Y_2)$.
   - **(b) $S_q$-symmetric subadditivity:** For every $q \ge 3$, every $0 \le c \le c_{\mathrm{an}}(q)$, every $m \ge 2$, and every collection of conditionally independent $S_q$-symmetric channels $Y_1, \dots, Y_m$ given $X \sim u$,
     $$
     I_{f_c}(X; Y_1, \dots, Y_m) \le \sum_{i=1}^m I_{f_c}(X; Y_i),
     $$
     with a strict quadratic deficit $I_{f_c}(X; Y_1) + I_{f_c}(X; Y_2) - I_{f_c}(X; Y_1, Y_2) \ge \varepsilon_q I_{\chi^2}(X; Y_1) I_{\chi^2}(X; Y_2)$ for an explicit $\varepsilon_q > 0$ even at $c = c_{\mathrm{an}}(q)$.

2. **[proved]** *(Universal 1-heavy extremality for assortative and disassortative path-suppressed contraction.)*
   For every $q \ge 3$, every $0 \le c \le c_{\mathrm{an}}(q)$, every $p \in [0, 1)$ (including $p = 0$ for single-edge contraction), and every $\lambda \in [-1/(q-1), 1) \setminus \{0\}$,
   $$
   \sup_{P \in \Delta_q \setminus \{u\}} \frac{\sum_{j=1}^\infty p^{j-1} D_{f_c}(P M_{\lambda^j} \| u)}{D_{f_c}(P \| u)}
   = \max_{0 \le x \le 1} \sum_{j=1}^\infty p^{j-1} R_{q, c}(\lambda^j, x).
   $$

3. **[proved]** *(Strictly stronger non-reconstruction and SBM converse everywhere.)*
   Let $q \ge 3$, $d = (a + (q-1)b)/q > 1$, $\lambda = (a - b)/(q d) \in [-1/(q-1), 1) \setminus \{0\}$, and $0 < c \le c_{\mathrm{an}}(q)$.
   - **(a) Non-reconstruction and no weak recovery:** If $\mathcal{R}_{q, c}(d, \lambda) \le 1$, then the $q$-state Potts model on the Poisson($d$) Galton–Watson tree has non-reconstruction, and the symmetric $q$-community SBM $(a, b)$ has no weak recovery in expected permutation-aligned overlap. In the assortative case ($\lambda > 0$), strict inequality $\mathcal{R}_{q, c}(d, \lambda) < 1$ implies mutual contiguity with $G(n, d/n)$ (via Mossel–Sly–Sohn 2024/2025).
   - **(b) Strict universal dominance:** $\mathcal{R}_{q, c}(d, \lambda) < \mathcal{R}_{q, 0}(d, \lambda) < d\,\eta_{\mathrm{KL}}(M_\lambda)$ for every $q \ge 3$, $d > 1$, $\lambda \in [-1/(q-1), 1) \setminus \{0\}$, and $c \in (0, c_{\mathrm{an}}(q)]$. Hence the certified no-recovery degree strictly exceeds both the single-edge KL bound and the pure-KL path-suppressed bound of `2026-12-04-codex-scheduled.md` at every parameter point.
   - **(c) Near-noiseless slope improvement:** As $\varepsilon = -\ln \lambda \downarrow 0$ with $d = 1 + \kappa \varepsilon$, the first-order no-recovery slope $\kappa_q(c)$ uniquely solves $2 \max_{0 \le x \le 1} \int_0^\infty R_{q, c}(e^{-t}, x)\,\kappa_q(c) e^{-\kappa_q(c) t}\,dt = 1$ and satisfies $\gamma_q < \kappa_q(0) < \kappa_q(c) < 2$ for every $q \ge 3$ and $c \in (0, c_{\mathrm{an}}(q)]$.
   - **(d) Exact rational certificates:** Pure exact `Fraction` interval arithmetic certifies $\mathcal{R}_{q, c}(d, \lambda) < 1$ at:
     - Assortative $q = 5, \lambda = 13/20, d = 2243/1000, c = 1/20$ ($\mathcal{R}_{5,c} < 99999/100000$; pure-KL path-suppressed bound is $\ge 1.003799 > 1$ at $x = 9/20$).
     - Disassortative planted $3$-coloring $q = 3, \lambda = -1/2, d = 293/100, c = 1619/10000$ ($\mathcal{R}_{3,c} < 9999/10000$; pure-KL path-suppressed bound is $\ge 1.040922 > 1$ at $x = 1$).
     - Disassortative planted $5$-coloring $q = 5, \lambda = -1/4, d = 745/100, c = 1/20$ ($\mathcal{R}_{5,c} < 9999/10000$; pure-KL path-suppressed bound is $\ge 1.032465 > 1$ at $x = 1$).

4. **[conjectural]** *(Sharp $S_q$-symmetric $\chi^2$ sub-multiplicativity.)*
   For all $q \ge 2$ and all $p, r \in \Delta_q$,
   $$
   \mathbb{E}_{\pi \in S_q}\!\left[\frac{\sum_{i=1}^q p_i^2 r_{\pi(i)}^2}{\sum_{i=1}^q p_i r_{\pi(i)}}\right] \le \left(\sum_{i=1}^q p_i^2\right)\left(\sum_{i=1}^q r_i^2\right),
   $$
   equivalently $1 + \chi^2(X; Y_1, Y_2) \le (1 + \chi^2(X; Y_1))(1 + \chi^2(X; Y_2))$ for all conditionally independent $S_q$-symmetric channels. This holds with an elementary identity for $q = 2$ (proved in Details), fails for cyclic $\mathbb{Z}_4$ symmetry and non-symmetric channels, and passes adversarial optimization to machine precision ($< 10^{-16}$) for $q = 3, 4, 5$. If proved in full, it immediately upgrades $c_{\mathrm{an}}(q)$ to $\frac{2\,\alpha_{\mathrm{KL}}(q)}{q-1}$ (improving $c_{\mathrm{an}}(5)$ from $0.0506$ to $0.1265$, and $d$ at $q=5, \lambda=13/20$ to $\approx 2.253$).
   **Note (2026-12-08):** proved for every $q \ge 2$, even with only one channel symmetric, in `2026-12-08-claude-opus-5-5-chi2-submultiplicativity.md` (swap coupling + two weighted Chebyshev steps); the upgraded constant $2\alpha_{\mathrm{KL}}(q)/(q-1)$ certifies $d = 2.252$ (not $2.253$) at $q=5,\lambda=13/20$ with $c=1/8$.

## Details

### 1. Proof of Claim 1 (Non-symmetric obstruction and $S_q$-symmetric hybrid subadditivity)

**Part (a) (Non-symmetric obstruction for all $q \ge 3$ and all $c > 0$).**
For any $q \ge 3$, define $v = (1, -1, 0, \dots, 0)$ and $w = (1, 1, -2, 0, \dots, 0) \in \mathbb{R}^q$. Then $\sum_x v_x = \sum_x w_x = \sum_x v_x w_x = 0$, while $\sum_x v_x^2 w_x^2 = 2 > 0$. Fix $\varepsilon \in (0, 1/2)$ and define conditionally independent binary channels $Y_1, Y_2 \in \{\pm 1\}$ given $X \sim u$ by $W_1(y_1 \mid x) = \frac{1 + y_1 \varepsilon v_x}{2}$ and $W_2(y_2 \mid x) = \frac{1 + y_2 \varepsilon w_x}{2}$. Then for every $(y_1, y_2) \in \{\pm 1\}^2$,
$$
\Pr(Y_1 = y_1, Y_2 = y_2) = \frac{1}{q} \sum_{x=1}^q \frac{(1 + y_1 \varepsilon v_x)(1 + y_2 \varepsilon w_x)}{4} = \frac{1}{4} = \Pr(Y_1 = y_1)\Pr(Y_2 = y_2),
$$
so $Y_1$ and $Y_2$ are marginally independent: $I(Y_1; Y_2) = 0$ and thus $I_{\mathrm{KL}}(X; Y_1, Y_2) = I_{\mathrm{KL}}(X; Y_1) + I_{\mathrm{KL}}(X; Y_2)$ identically. Meanwhile, because $\Pr(Y_1 = y_1, Y_2 = y_2) = 1/4$,
$$
1 + 2 I_{\chi^2}(X; Y_1, Y_2) = \frac{1}{q} \sum_{x=1}^q \sum_{y_1, y_2 \in \{\pm 1\}} \frac{(1 + y_1 \varepsilon v_x)^2 (1 + y_2 \varepsilon w_x)^2}{4} = \frac{1}{q}\sum_{x=1}^q (1 + \varepsilon^2 v_x^2)(1 + \varepsilon^2 w_x^2),
$$
whereas $2 I_{\chi^2}(X; Y_1) = \frac{\varepsilon^2}{q}\sum_x v_x^2$ and $2 I_{\chi^2}(X; Y_2) = \frac{\varepsilon^2}{q}\sum_x w_x^2$. Subtracting gives
$$
I_{\chi^2}(X; Y_1, Y_2) - I_{\chi^2}(X; Y_1) - I_{\chi^2}(X; Y_2) = \frac{\varepsilon^4}{2q}\sum_{x=1}^q v_x^2 w_x^2 = \frac{\varepsilon^4}{q} > 0,
$$
so $I_{f_c}(X; Y_1, Y_2) - I_{f_c}(X; Y_1) - I_{f_c}(X; Y_2) = c\,\varepsilon^4/q > 0$ for every $c > 0$.

**Part (b) ($S_q$-symmetric subadditivity for $0 \le c \le c_{\mathrm{an}}(q)$).**
By induction on $m$ (since $(Y_1, \dots, Y_{m-1})$ is $S_q$-symmetric and conditionally independent of $Y_m$ given $X$), it suffices to prove the $m = 2$ case. Let $\mu_1, \mu_2$ be the $S_q$-invariant marginal laws on $\Delta_q$ of the posteriors $P_1 = P_{X|Y_1}$ and $P_2 = P_{X|Y_2}$. Under the product law $\mu_1 \otimes \mu_2$, the joint density of $(P_1, P_2)$ is $V(P_1, P_2) := q\langle P_1, P_2 \rangle$, and given $(P_1, P_2)$ with $V > 0$, the joint posterior is $P_{12}(i) = P_1(i) P_2(i)/\langle P_1, P_2 \rangle$. Hence
$$
I_{f_c}(X; Y_1, Y_2) - I_{f_c}(X; Y_1) - I_{f_c}(X; Y_2) = \iint_{\Delta_q \times \Delta_q} \big[K_{\mathrm{KL}}^{\mathrm{sym}}(p, r) + c\,K_{\chi^2}^{\mathrm{sym}}(p, r)\big]\,d\mu_1(p)\,d\mu_2(r),
$$
where $K_{\mathrm{KL}}^{\mathrm{sym}}(p, r)$ and $K_{\chi^2}^{\mathrm{sym}}(p, r)$ are the orbit-averaged values on single $S_q$-orbits $\bar{\delta}_p, \bar{\delta}_r$. Thus it suffices to fix deterministic $p, r \in \Delta_q$ and prove $K_{\mathrm{KL}}^{\mathrm{sym}}(p, r) + c\,K_{\chi^2}^{\mathrm{sym}}(p, r) \le 0$.

Set $u_i = q p_i$, $v_j = q r_j$, $x_i = u_i - 1$, $y_j = v_j - 1$, so $\sum_i x_i = \sum_j y_j = 0$, $X_2 := \frac{1}{q}\sum_i x_i^2 = 2 D_{\chi^2}(p\|u) \in [0, q-1]$, and $Y_2 := \frac{1}{q}\sum_j y_j^2 = 2 D_{\chi^2}(r\|u) \in [0, q-1]$. Let $\pi \sim \mathrm{Unif}(S_q)$ and define
$$
V_\pi := q\langle p, \pi r \rangle = \frac{1}{q}\sum_{i=1}^q u_i v_{\pi(i)} = 1 + \Delta_\pi, \qquad \Delta_\pi := \frac{1}{q}\sum_{i=1}^q x_i y_{\pi(i)}, \qquad M_\pi := \frac{1}{q}\sum_{i=1}^q u_i^2 v_{\pi(i)}^2.
$$
By $S_q$-invariance (Schur's lemma on $\mathbf{1}^\perp$), $\mathbb{E}_\pi[\Delta_\pi] = 0$ and $\mathbb{E}_\pi[\Delta_\pi^2] = \frac{X_2 Y_2}{q - 1}$.

*Step 1 (KL subadditivity slack).* By the chain rule and conditional independence $Y_1 \perp Y_2 \mid X$,
$$
-K_{\mathrm{KL}}^{\mathrm{sym}}(p, r) = I(Y_1; Y_2) = \mathbb{E}_\pi\big[V_\pi \ln V_\pi - V_\pi + 1\big].
$$
For $v > 0$, Taylor's theorem with integral remainder gives
$$
\frac{v\ln v - v + 1}{(v - 1)^2} = \int_0^1 \frac{1 - t}{1 + t(v - 1)}\,dt,
$$
which is strictly decreasing in $v \in [0, \infty)$ (extending continuously to $1$ at $v = 0$ and $1/2$ at $v = 1$). Since $V_\pi = q\langle p, \pi r\rangle \le q$,
$$
-K_{\mathrm{KL}}^{\mathrm{sym}}(p, r) \ge \alpha_{\mathrm{KL}}(q)\,\mathbb{E}_\pi[\Delta_\pi^2] = \frac{\alpha_{\mathrm{KL}}(q)}{q - 1}\,X_2 Y_2.
$$

*Step 2 (Exact decomposition of $2 K_{\chi^2}^{\mathrm{sym}}(p, r)$).* Direct evaluation yields
$$
2 K_{\chi^2}^{\mathrm{sym}}(p, r) = \mathbb{E}_\pi\!\left[\mathbf{1}_{V_\pi > 0}\,\frac{M_\pi}{V_\pi}\right] - (1 + X_2 + Y_2).
$$
Whenever $V_\pi = 0$, nonnegativity of $u_i, v_{\pi(i)}$ forces $u_i v_{\pi(i)} = 0$ for all $i$, so $M_\pi = 0$. Therefore the algebraic identity $\frac{1}{V} = 1 - \Delta + \frac{\Delta^2}{V}$ gives, for **every** $\pi \in S_q$ (including $V_\pi = 0$),
$$
\mathbf{1}_{V_\pi > 0}\,\frac{M_\pi}{V_\pi} = M_\pi - M_\pi \Delta_\pi + \mathbf{1}_{V_\pi > 0}\,\frac{M_\pi}{V_\pi}\,\Delta_\pi^2.
$$
Taking expectations over $\pi \in S_q$:
1. **First term:** $\mathbb{E}_\pi[M_\pi] = (\frac{1}{q}\sum_i u_i^2)(\frac{1}{q}\sum_j v_j^2) = (1 + X_2)(1 + Y_2) = 1 + X_2 + Y_2 + X_2 Y_2$.
2. **Second term ($-\mathbb{E}_\pi[M_\pi \Delta_\pi]$):** Write $P_k = \sum_i p_i^k$, $R_k = \sum_j r_j^k$ ($P_1 = R_1 = 1$), $A_\pi = \sum_i p_i^2 r_{\pi(i)}^2 = q^{-3} M_\pi$, $B_\pi = \sum_i p_i r_{\pi(i)} = q^{-1} V_\pi$. Expanding over $\pi \in S_q$,
   $$
   \mathbb{E}_\pi[A_\pi B_\pi] = \frac{1}{q} P_3 R_3 + \frac{1}{q(q-1)}(P_2 - P_3)(R_2 - R_3),
   \qquad
   \mathbb{E}_\pi[B_\pi^2] = \frac{1}{q} P_2 R_2 + \frac{1}{q(q-1)}(1 - P_2)(1 - R_2).
   $$
   Setting $\Delta_P := P_3 - P_2^2 \ge 0$ and $\Delta_R := R_3 - R_2^2 \ge 0$ (by Cauchy–Schwarz $P_3 P_1 \ge P_2^2$, $R_3 R_1 \ge R_2^2$), a direct expansion gives the exact factorization
   $$
   q(q-1)\big(\mathbb{E}_\pi[A_\pi B_\pi] - P_2 R_2\,\mathbb{E}_\pi[B_\pi^2]\big)
   = q\,\Delta_P \Delta_R + \Delta_P R_2 (q R_2 - 1) + \Delta_R P_2 (q P_2 - 1) \ge 0,
   $$
   since $q P_2 = 1 + X_2 \ge 1$ and $q R_2 = 1 + Y_2 \ge 1$. Multiplying by $q^3$ yields $\mathbb{E}_\pi[M_\pi V_\pi] \ge (1 + X_2)(1 + Y_2)\mathbb{E}_\pi[V_\pi^2] = (1 + X_2)(1 + Y_2)(1 + \frac{X_2 Y_2}{q-1})$, and hence
   $$
   -\mathbb{E}_\pi[M_\pi \Delta_\pi] = \mathbb{E}_\pi[M_\pi] - \mathbb{E}_\pi[M_\pi V_\pi] \le -(1 + X_2)(1 + Y_2)\,\frac{X_2 Y_2}{q - 1}.
   $$
3. **Third term:** Whenever $V_\pi > 0$,
   $$
   \frac{M_\pi}{V_\pi} = \frac{\sum_i u_i^2 v_{\pi(i)}^2}{\sum_i u_i v_{\pi(i)}} \le \max_i (u_i v_{\pi(i)}) \le \|u\|_\infty \|v\|_\infty.
   $$
   For every $k \in [q]$, Cauchy–Schwarz on the remaining $q-1$ coordinates of $x$ (which sum to $-x_k$) gives $q X_2 = x_k^2 + \sum_{i \ne k} x_i^2 \ge x_k^2 + \frac{x_k^2}{q-1} = \frac{q}{q-1} x_k^2$, so $x_k \le \sqrt{(q-1)X_2}$ and $\|u\|_\infty \le 1 + s a$, where $s := \sqrt{q-1}$, $a := \sqrt{X_2} \in [0, s]$, $b := \sqrt{Y_2} \in [0, s]$. Similarly $\|v\|_\infty \le 1 + s b$, so
   $$
   \mathbb{E}_\pi\!\left[\mathbf{1}_{V_\pi > 0}\,\frac{M_\pi}{V_\pi}\,\Delta_\pi^2\right] \le (1 + s a)(1 + s b)\,\frac{X_2 Y_2}{q - 1}.
   $$

Combining all three terms gives
$$
2 K_{\chi^2}^{\mathrm{sym}}(p, r) \le X_2 Y_2 \left[1 + \frac{(1 + s a)(1 + s b) - (1 + a^2)(1 + b^2)}{q - 1}\right].
$$
Expanding the numerator,
$$
(1 + s a)(1 + s b) - (1 + a^2)(1 + b^2) = (s a - a^2) + (s b - b^2) + (s^2 a b - a^2 b^2) \le \frac{s^2}{4} + \frac{s^2}{4} + \frac{s^4}{4} = \frac{q - 1}{2} + \frac{(q - 1)^2}{4},
$$
with **strict** inequality for all $(a, b) \in [0, s]^2$ because simultaneous equality requires $a = b = s/2$ and $ab = s^2/2$, whereas $(s/2)^2 = s^2/4 < s^2/2$. In fact, maximizing $f(a, b) = s(a+b) + s^2 ab - a^2 - b^2 - a^2 b^2$ on $[0, s]^2$ leaves a strictly positive gap $\delta_q := \frac{q+5}{4} - \max_{a,b\in[0,s]}[1 + \frac{f(a,b)}{q-1}] > 0$. Thus
$$
K_{\chi^2}^{\mathrm{sym}}(p, r) \le \left(\frac{q + 5}{8} - \frac{\delta_q}{2}\right) X_2 Y_2.
$$
Comparing with Step 1, for every $0 \le c \le c_{\mathrm{an}}(q) = \frac{8\,\alpha_{\mathrm{KL}}(q)}{(q-1)(q+5)}$,
$$
K_{\mathrm{KL}}^{\mathrm{sym}}(p, r) + c\,K_{\chi^2}^{\mathrm{sym}}(p, r) \le \left(-\frac{\alpha_{\mathrm{KL}}(q)}{q-1} + c\,\frac{q+5}{8} - \frac{c\,\delta_q}{2}\right) X_2 Y_2 \le -\frac{c\,\delta_q}{2}\,X_2 Y_2 = -2 c\,\delta_q\, D_{\chi^2}(p\|u)\,D_{\chi^2}(r\|u),
$$
and for $c = 0$ the slack is already $\frac{\alpha_{\mathrm{KL}}(q)}{q-1} X_2 Y_2$. Integrating over $\mu_1 \otimes \mu_2$ completes Claim 1(b) with $\varepsilon_q = 2 c\,\delta_q > 0$ for $c > 0$ (and $\frac{4\alpha_{\mathrm{KL}}(q)}{q-1}$ for $c = 0$).

---

### 2. Proof of Claim 2 (Universal 1-heavy extremality for both $\lambda > 0$ and $\lambda < 0$)

Fix $q \ge 3$, $0 \le c \le c_{\mathrm{an}}(q)$, $p \in [0, 1)$, and $\lambda \in (-1/(q-1), 1) \setminus \{0\}$ (the endpoint $\lambda = -1/(q-1)$ follows at the end by uniform continuity of $D_{f_c}(P M_{\lambda^j}\|u)$ on $\Delta_q$ as $\lambda \downarrow -1/(q-1)$). Set
$$
S(P) := \sum_{j=1}^\infty p^{j-1} D_{f_c}(P M_{\lambda^j} \| u), \qquad \mu := \sup_{P \in \Delta_q \setminus \{u\}} \frac{S(P)}{D_{f_c}(P \| u)}.
$$
Since $R_{q, c}(t, 0) = t^2$ and $\left.\frac{d}{dx}\right|_{x=0^+} R_{q, c}(t, x) = \frac{1}{1+c}\frac{q-2}{3} t^2(1 - t) > 0$ for every $t \in (-1/(q-1), 1) \setminus \{0\}$, we have $\mu > \sum_{j=1}^\infty p^{j-1} \lambda^{2j}$. Define $\Phi(P) := S(P) - \mu\,D_{f_c}(P \| u)$ on the compact simplex $\Delta_q$, so $\max_{\Delta_q} \Phi = 0 = \Phi(u)$. If $\Phi$ achieves $0$ only at $u$, then $\mu$ is approached along a sequence $P^{(n)} \to u$, which gives $\mu = \sum_{j=1}^\infty p^{j-1} \lambda^{2j}$ — contradicting $\mu > \sum_{j=1}^\infty p^{j-1}\lambda^{2j}$. Hence $\Phi$ attains its maximum $0$ at some $P^* \in \Delta_q \setminus \{u\}$.

Up to an additive constant, $\Phi(P) = \sum_{i=1}^q \phi(P_i)$, where
$$
\phi(z) := \sum_{j=1}^\infty p^{j-1}(c_j + \lambda^j z)\ln(c_j + \lambda^j z) - \mu z \ln z - \frac{\beta}{2} z^2,
\quad c_j := \frac{1 - \lambda^j}{q} > 0, \quad \beta := c q \!\left(\mu - \sum_{j=1}^\infty p^{j-1}\lambda^{2j}\right) \ge 0.
$$
Because $\lambda \in (-1/(q-1), 1)$, every $c_j + \lambda^j z$ is bounded uniformly away from $0$ on $z \in [0, 1]$ (indeed $c_j + \lambda^j z \ge \min(c_j, c_j + \lambda^j) \ge \frac{1 + (q-1)\lambda}{q} > 0$ for $\lambda < 0$ and $\ge \frac{1-\lambda}{q} > 0$ for $\lambda > 0$). Thus the series and quadratic terms are $C^\infty$ on $[0, 1]$, while $-\mu z\ln z$ has derivative $+\infty$ as $z \downarrow 0$. Consequently, if $P^*$ had any zero coordinate $P^*_r = 0$ and a positive coordinate $P^*_s > 0$, perturbing $(P^*_r, P^*_s) \mapsto (t, P^*_s - t)$ for tiny $t > 0$ changes $\Phi$ by $+\mu t\ln(1/t) + O(t) > 0$, contradicting $\Phi(P^*) = 0$. Therefore $P^* \in \mathrm{int}(\Delta_q)$ is strictly interior.

Let $\psi(z) := \phi'(z)$ on $(0, 1)$. By Lagrange multipliers and the second-order necessary condition at the interior maximum $P^*$, all coordinates $P^*_i$ satisfy $\psi(P^*_i) = \text{const}$, and **at most one** coordinate $P^*_i$ can satisfy $\psi'(P^*_i) > 0$ (if two coordinates had $\psi' > 0$, perturbing them by $\pm \delta$ yields a strictly positive second variation). It therefore suffices to show that $h(z) := z \psi'(z)$ has **at most one** sign change on $(0, 1)$, from negative to positive; then $\psi$ is strictly decreasing on $(0, z_*]$ (so at most one root of $\psi(z) = \text{const}$ lies in $(0, z_*]$) and strictly increasing on $[z_*, 1)$ (where at most one coordinate of $P^*$ can sit), forcing $P^*$ to have at most two distinct coordinate values with the larger occurring once — i.e. $P^*$ is 1-heavy.

Compute
$$
h(z) = z \psi'(z) = \sum_{j=1}^\infty p^{j-1} g_j(z) - \mu - \beta z, \qquad g_j(z) := \frac{\lambda^{2j} z}{c_j + \lambda^j z},
$$
noting $h(0) = -\mu < 0$ and $g_j''(z) = -\frac{2\lambda^{3j} c_j}{(c_j + \lambda^j z)^3}$.

- **Case 1: Assortative ($\lambda \in (0, 1)$).**
  Every $g_j''(z) < 0$ on $[0, 1]$, so $h$ is **strictly concave** on $[0, 1]$. Since $h(0) < 0$, $h$ has at most one zero in $(0, 1)$ (from $-$ to $+$) whenever $h(1) > 0$. To prove $h(1) > 0$, note first that for every $t \in (0, 1)$ and $s \in [0, 1)$, with $F_q''(s) = \frac{q-1}{(1+(q-1)s)(1-s)}$,
  $$
  \frac{F_q''(t s)}{F_q''(s)} - 1 = \frac{(1 - t) s \big[(q - 2) - (q - 1)(1 + t) s\big]}{(1 + (q-1) t s)(1 - t s)}.
  $$
  Set $\kappa := 1 + c q = 1 + \delta$. We claim that for all $s \in [0, 1]$ and $t \in (0, 1)$,
  $$
  \kappa\left(\frac{F_q''(t s)}{F_q''(s)} - 1\right) \le \frac{q}{1 + (q-1) t} - 1 = \frac{(q-1)(1-t)}{1 + (q-1)t}.
  $$
  Canceling $(1-t) > 0$ and cross-multiplying, this is equivalent to $Q(s) := A s^2 + B s + C \ge 0$, where $C = q - 1 > 0$, $A = (q-1)[\kappa(1 + q t) + \delta(q-1) t^2] > 0$, and $B = -(q-2)[\kappa + \delta(q-1) t]$. Its discriminant is
  $$
  B^2 - 4 A C = \big[(q-2)^2 \kappa^2 - 4(q-1)^2 \kappa\big] + 2(q-1)\kappa\big[(q-2)^2\delta - 2 q(q-1)\big] t + (q-1)^2 \delta\big[(q-2)^2\delta - 4(q-1)\big] t^2.
  $$
  Since $\alpha_{\mathrm{KL}}(q) < \frac{1}{2}$ for $q \ge 3$, we have $\delta = c q \le q c_{\mathrm{an}}(q) < \frac{4q}{(q-1)(q+5)} \le \frac{3}{4} < 3$ and $\frac{4q}{(q-1)(q+5)} < \frac{4(q-1)}{(q-2)^2}$ (equivalent to $7q^2 - 13q + 5 > 0$, true for all $q \ge 2$). Thus every bracket in $B^2 - 4 A C$ is strictly negative, so $Q(s) > 0$ for all $s \in \mathbb{R}$. Integrating $F_q''(t s) < \frac{1}{\kappa}\big(\frac{q}{1+(q-1)t} + \delta\big) F_q''(s)$ twice from $0$ to $x$ (using $F_q(0) = F_q'(0) = 0$) and applying the $c = 0$ 1-heavy theorem of Gu–Polyanskiy (Prop. 17) gives
  $$
  (1 + c q)\,\eta_{\mathrm{KL}}(M_t) - c q t^2 < \frac{q t^2}{1 + (q-1) t} \qquad \forall\, t \in (0, 1).
  $$
  Setting $t = \lambda^j$, multiplying by $p^{j-1}$, summing over $j \ge 1$, and using $\mu \le \sum_{j=1}^\infty p^{j-1}\eta_{\mathrm{KL}}(M_{\lambda^j})$ (since $D_{f_c}(P M_t\|u) \le \max(\eta_{\mathrm{KL}}(M_t), t^2) D_{f_c}(P\|u) = \eta_{\mathrm{KL}}(M_t) D_{f_c}(P\|u)$) yields
  $$
  h(1) = \sum_{j=1}^\infty p^{j-1}\frac{q \lambda^{2j}}{1 + (q-1)\lambda^j} - (1 + c q)\mu + c q \sum_{j=1}^\infty p^{j-1}\lambda^{2j} > 0.
  $$

- **Case 2: Disassortative ($\lambda \in (-1/(q-1), 0)$).**
  Write $a = |\lambda| \in (0, \frac{1}{q-1}] \subset (0, \frac{1}{2}]$. Every odd term $g_{2m-1}''(z) > 0$ on $[0, 1]$. For $j = 1$, $c_1 - a z \le c_1 = (1+a)/q$, so $g_1''(z) = \frac{2 a^3 c_1}{(c_1 - a z)^3} \ge \frac{2 a^3}{c_1^2} = \frac{2 q^2 a^3}{(1 + a)^2}$. For every even $j = 2m \ge 2$, $c_{2m} + a^{2m} z \ge c_{2m} = (1 - a^{2m})/q \ge (1 - a^2)/q$, so
  $$
  \sum_{m=1}^\infty p^{2m-1}(-g_{2m}''(z)) \le \frac{2 q^2}{(1 - a^2)^2}\sum_{m=1}^\infty a^{6m} = \frac{2 q^2 a^6}{(1 - a^2)^2(1 - a^6)}.
  $$
  The ratio of this negative sum to $g_1''(z)$ is at most $\frac{a^3(1+a)^2}{(1-a^2)^2(1-a^6)} = \frac{a^3}{(1-a)^2(1-a^6)} \le \frac{(1/2)^3}{(1/2)^2(1-1/64)} = \frac{32}{63} < 1$ for all $q \ge 3$ and $a \in (0, 1/2]$. Hence $h''(z) = \sum_{j=1}^\infty p^{j-1} g_j''(z) > 0$ everywhere on $[0, 1]$: $h$ is **strictly convex** on $[0, 1]$ with $h(0) = -\mu < 0$, so $h$ has at most one zero in $(0, 1)$ (crossing from $-$ to $+$).

In both cases $P^*$ is 1-heavy, proving Claim 2.

---

### 3. Proof of Claim 3 (Tree non-reconstruction, strict universal dominance, near-noiseless slope, and exact certificates)

**Part (a) (Non-reconstruction and SBM converse).**
Following the surviving-tree path-compression framework of `2026-12-04-codex-scheduled.md`: on survival of the Poisson($d$) Galton–Watson tree, the infinite lines of descent form a Galton–Watson tree with offspring count $K \sim \mathrm{Pois}(ds)$ conditioned on $K \ge 1$, having $\Pr(K = 1) = d(1-s) = p$ and $\mathbb{E}[K] = d$. Compressing degree-1 chains gives a branching tree whose offspring counts have law $K \mid K \ge 2$ with mean $\mu_B = (d - p)/(1 - p)$ and i.i.d. geometric path lengths $L$ with $\Pr(L = j) = (1 - p) p^{j-1}$ ($j \ge 1$), independent of the spins.

Let $I_{f_c}^{(k)}$ be the hybrid mutual information between a branching root spin and the spins at branching generation $k$ (given the compressed tree geometry), and let $J_{f_c}^{(k)} = I_{f_c}(\sigma_{\mathrm{parent}}; Y)$ be the hybrid mutual information across one random-length outgoing path $Y = (L, \text{depth-}k \text{ subtree})$. By $S_q$-symmetry of the Potts broadcast, Claim 2 gives
$$
\mu_B J_{f_c}^{(k)} = \frac{d-p}{1-p}\,\mathbb{E}_{P, L}\big[D_{f_c}(P M_{\lambda^L}\|u)\big] \le \mathcal{R}_{q, c}(d, \lambda)\,I_{f_c}^{(k)}.
$$
By Claim 1(b), conditioning on offspring count $m \ge 2$ and applying the strict quadratic deficit on the first two children plus subadditivity on the remaining $m - 2$ children yields
$$
I_{f_c}^{(k+1)} + \varepsilon_q \big(J_{\chi^2}^{(k)}\big)^2 \le \mu_B J_{f_c}^{(k)} \le \mathcal{R}_{q, c}(d, \lambda)\,I_{f_c}^{(k)}.
$$
Since $D_{\mathrm{KL}}(P\|u) \le 2 D_{\chi^2}(P\|u)$ (from $t\ln t - t + 1 \le (t - 1)^2$ for $t \ge 0$), we have $I_{f_c} \le (2 + c) I_{\chi^2}$, so $J_{\chi^2}^{(k)} \ge \frac{1}{2+c} J_{f_c}^{(k)} \ge \frac{1}{(2+c)\mu_B} I_{f_c}^{(k+1)}$. Thus
$$
I_{f_c}^{(k+1)} + \frac{\varepsilon_q}{(2+c)^2 \mu_B^2}\big(I_{f_c}^{(k+1)}\big)^2 \le \mathcal{R}_{q, c}(d, \lambda)\,I_{f_c}^{(k)}.
$$
When $\mathcal{R}_{q, c}(d, \lambda) \le 1$, the nonnegative sequence $I_{f_c}^{(k)}$ decreases to $0$, hence $I_{\mathrm{KL}}^{(k)} \le I_{f_c}^{(k)} \to 0$. As in `2026-12-04-codex-scheduled.md`, data processing from depth-$n$ original leaves to branching generation $k$ implies non-reconstruction on the Poisson($d$) tree; Mossel–Sly–Sohn (2025, Theorem 2.1) (and Gu–Polyanskiy 2023 for disassortative tree-to-graph non-recovery) gives impossibility of weak recovery in the symmetric SBM, and in the assortative case $\mathcal{R}_{q, c}(d, \lambda) < 1$ persists at slightly larger $d$ by continuity, giving mutual contiguity via Mossel–Sly–Sohn (2024/2025, Theorem 1.1).

**Part (b) (Strict universal dominance).**
Let $x_* \in [0, 1]$ maximize $G_c(x) := \sum_{j=1}^\infty p^{j-1} R_{q, c}(\lambda^j, x)$. Since $G_c'(0^+) = \frac{q-2}{3(1+c)}\sum_{j=1}^\infty p^{j-1}\lambda^{2j}(1 - \lambda^j) > 0$, we have $x_* > 0$ and $G_c(x_*) > G_c(0) = \sum_{j=1}^\infty p^{j-1}\lambda^{2j}$. Writing $A = \sum_{j=1}^\infty p^{j-1} F_q(\lambda^j x_*)$, $B = \sum_{j=1}^\infty p^{j-1}\lambda^{2j}$, $D = F_q(x_*) > 0$, and $E = \frac{q-1}{2} x_*^2 > 0$, the inequality $\frac{A + c B E}{D + c E} > B$ rearranges directly to $A > B D$, which implies for every $c > 0$:
$$
G_c(x_*) = \frac{A + c B E}{D + c E} < \frac{A}{D} = G_0(x_*) \le \max_{0 \le x \le 1} G_0(x).
$$
Multiplying by $(d - p)$ gives $\mathcal{R}_{q, c}(d, \lambda) < \mathcal{R}_{q, 0}(d, \lambda)$ strictly for all $q \ge 3, d > 1, \lambda \in [-1/(q-1), 1)\setminus\{0\}, c > 0$.

**Part (c) (Near-noiseless slope).**
With $\lambda = e^{-\varepsilon}$ and $d = 1 + \kappa \varepsilon$ ($\varepsilon \downarrow 0$), exactly as in `2026-12-04-codex-scheduled.md` Section 3, $1 - p = \kappa \varepsilon + O(\varepsilon^2)$, $\mu_B \to 2$, $\varepsilon L \Rightarrow \mathrm{Exp}(\kappa)$, and uniform continuity of $R_{q, c}(t, x) = t^2\frac{H_q(tx) + c(q-1)/2}{H_q(x) + c(q-1)/2}$ on $[0, 1]^2$ gives $\mathcal{R}_{q, c}(1+\kappa\varepsilon, e^{-\varepsilon}) \to r_{q, c}(\kappa) := 2\max_{0 \le x \le 1} \mathbb{E}[R_{q, c}(e^{-E/\kappa}, x)]$ ($E \sim \mathrm{Exp}(1)$). By the exact same strict inequality as Part (b) applied to $A = \mathbb{E}[F_q(e^{-E/\kappa} x_*)]$, $B = \mathbb{E}[e^{-2E/\kappa}] = \frac{\kappa}{\kappa+2}$, we have $r_{q, c}(\kappa) < r_{q, 0}(\kappa)$ strictly for every $\kappa > 0$ and $c > 0$; since $r_{q, c}$ is continuous and strictly increasing in $\kappa$ with $r_{q, c}(2) > 1$ (positive derivative at $x = 0^+$), its unique root $\kappa_q(c)$ satisfies $\kappa_q(0) < \kappa_q(c) < 2$.

**Part (d) (Exact rational certificates).**
Notice that $H_q(t) := F_q(t)/t^2 = \int_0^1 (1 - v) F_q''(v t)\,dv$ is **convex on the entire closed interval $[-1/(q-1), 1]$** (because $(1+(q-1)s)(1-s)$ is positive and concave on $(-1/(q-1), 1)$, so its reciprocal $F_q''$ is convex there, and $H_q$ extends continuously to both endpoints). Therefore on any subinterval $[lo, hi] \subset [0, 1]$:
- $H_q(x) \ge H_{\mathrm{lo}}$ via either its midpoint tangent or (when $H_q'(lo) \ge 0$) monotonicity $H_q(x) \ge H_q(lo)$;
- For every $j \le K$, $H_q(\lambda^j x) \le \max(H_q(\lambda^j lo), H_q(\lambda^j hi))$ by convexity of $H_q$ on $[\min(\lambda^j lo, \lambda^j hi), \max(\lambda^j lo, \lambda^j hi)] \subset [-1/(q-1), 1]$;
- For the tail $j > K$, letting $r = |\lambda|^{K+1}$, convexity gives $H_q(\lambda^j x) \le \max(H_q(-r), H_q(r))$ uniformly for all $j > K$ and $x \in [0, 1]$, giving an exact geometric tail bound of order $p^K \lambda^{2(K+1)}/(1 - p\lambda^2)$ valid for **both** $\lambda > 0$ and $\lambda < 0$.

Running exact `Fraction` interval arithmetic (`verify_hybrid_kl_chi2_converse.py`) certifies all three parameter points in Claim 3(d).

---

### 4. Note on Claim 4 ($q = 2$ proof and sharpness of $c_{\mathrm{an}}(q)$)

For $q = 2$, writing $p = (\frac{1+x}{2}, \frac{1-x}{2})$ and $r = (\frac{1+y}{2}, \frac{1-y}{2})$ with $x, y \in [-1, 1]$, a direct calculation gives
$$
\|p\|_2^2\|r\|_2^2 - \mathbb{E}_{\pi \in S_2}\!\left[\frac{\sum_{i=1}^2 p_i^2 r_{\pi(i)}^2}{\sum_{i=1}^2 p_i r_{\pi(i)}}\right]
= \frac{x^2 y^2 (3 - x^2 - y^2 - x^2 y^2)}{4(1 - x^2 y^2)} \ge 0.
$$
For $q = 3, 4, 5$, equality in Claim 4 is attained on uniform face centers $p = \frac{1}{k}\mathbf{1}_A, r = \frac{1}{m}\mathbf{1}_B$ with $k + m > q$, and adversarial optimization over $\Delta_q \times \Delta_q$ gives maximum excess $< 10^{-16}$. Notice that Claim 4 fails when $S_q$ is replaced by the cyclic subgroup $\mathbb{Z}_4$ (e.g., $p = (0.5012, 0.0002, 0.4698, 0.0289)$, $r = (0.0007, 0.2378, 0.4265, 0.3350)$ gives LHS $= 0.16969 > 0.16574 =$ RHS) and fails for non-symmetric channels even with uniform $P_X$. Thus any proof for $q \ge 3$ must genuinely use the full $S_q$-invariance (as our Step 2 proof of Claim 1(b) does via $\mathbb{E}_\pi[A_\pi B_\pi] \ge P_2 R_2 \mathbb{E}_\pi[B_\pi^2]$).

## Verification

Run `python3 attempts/sbm-multi-community-threshold/code/verify_hybrid_kl_chi2_converse.py` from the repository root. The script executes cleanly with exit code 0 and verifies:
- **Part 1 (exact rational certificates, zero floating-point trust):**
  - $c_{\mathrm{an}}(3) \in [0.16197961, 0.16197962]$, $c_{\mathrm{an}}(4) \in [0.08379185, 0.08379186]$, $c_{\mathrm{an}}(5) \in [0.05058987, 0.05058988]$, $c_{\mathrm{an}}(6) \in [0.03345779, 0.03345780]$.
  - Assortative $q = 5, \lambda = 13/20, d = 2243/1000, c = 1/20$: certified $\mathcal{R}_{5,c} < 99999/100000$ across 279 dyadic intervals (while pure-KL path-suppressed bound at $x = 9/20$ is certified $\ge 1.003799 > 1.003$).
  - Disassortative $q = 3, \lambda = -1/2, d = 293/100, c = 1619/10000$: certified $\mathcal{R}_{3,c} < 9999/10000$ across 23 dyadic intervals (pure-KL path-suppressed bound at $x = 1$ is $\ge 1.040922$).
  - Disassortative $q = 5, \lambda = -1/4, d = 745/100, c = 1/20$: certified $\mathcal{R}_{5,c} < 9999/10000$ across 14 dyadic intervals (pure-KL path-suppressed bound at $x = 1$ is $\ge 1.032465$).
- **Part 2:** Exact verification of the non-symmetric orthogonal-channel counterexample for $q = 3, 4, 5, 6$ ($I(Y_1; Y_2) = 0$ to $10^{-17}$, $I_{\chi^2}$ excess $= \varepsilon^4/q > 0$).
- **Part 3:** 2,400 random $S_q$-orbit pair checks for $q = 3, 4, 5$ verifying the third-moment covariance inequality, hybrid subadditivity at $c_{\mathrm{an}}(q)$, and the conjectural $\chi^2$ sub-multiplicativity bound.
- **Part 4:** Near-noiseless slopes $\kappa_q(0) \to \kappa_q(c_{\mathrm{an}}(q))$: $q=3$: $1.963125 \to 1.968520$ ($+0.005395$); $q=4$: $1.912710 \to 1.920379$ ($+0.007669$); $q=5$: $1.868446 \to 1.876237$ ($+0.007791$); $q=6$: $1.831109 \to 1.838343$ ($+0.007234$).

**Novelty check:** We searched the primary literature on non-linear log-Sobolev inequalities and tree reconstruction for the Potts model — specifically Gu–Polyanskiy (CMP 2023, COLT 2023), Polyanskiy–Wu (2017), Abbe–Boix-Adserà (2020), Banks–Moore–Neeman–Netrapalli (COLT 2016), Mossel–Sly–Sohn (Ann. Probab. 2025; arXiv:2406.15957v2), and all prior repository attempts (`2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-sbm.md`, `2026-12-03-codex-attack-sbm.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-sol-lit-audit.md`) — via searches on `"subadditive" "chi-squared" "KL" "Potts"`, `"f-divergence" "subadditive" "symmetric channels" "Potts"`, and `"Gu" "Polyanskiy" "Proposition 17" "disassortative"`. Standard $f$-divergence tree-reconstruction bounds require channel-independent subadditivity (restricting power divergences to $\alpha \in [1/2, 1]$ where KL is extremal). Exploiting $S_q$-color symmetry to make $I_{\mathrm{KL}} + c\,I_{\chi^2}$ subadditive for an explicit positive $c_{\mathrm{an}}(q) > 0$, proving universal 1-heavy extremality for the hybrid path-suppressed operator in both assortative and disassortative regimes, and strictly improving the pure-KL path-suppressed converse everywhere appear to be new.

## Dead ends

1. **Power $f_\alpha$-divergences ($f_\alpha(t) = (t^\alpha - 1 - \alpha(t-1))/(\alpha(\alpha-1))$):** Global subadditivity holds only for $\alpha \in [1/2, 1]$, where KL ($\alpha = 1$) already achieves the tightest 1-heavy contraction ratio; pushing $\alpha > 1$ fails global subadditivity without symmetry.
2. **Nonlinear Poisson($d$) KL-only contraction $\Phi_{q,d,\lambda}(u) = \sup\{I(\sigma_0; Y_1, \dots, Y_D) : I(\sigma_v; Y_v) \le u\}$:** Because erasure dilution $(1-\alpha)\delta_u + \alpha \bar{\delta}_{p_x}$ lets $\alpha \to 0$ with $u = \alpha F_q(x) \to 0$, the small-$u$ slope $\lim_{u\downarrow 0} \Phi(u)/u$ reverts to the linear bound $d\,\eta_{\mathrm{KL}}(M_\lambda)$, giving zero threshold improvement near $u = 0$.
3. **Proving Claim 4 ($\chi^2$ sub-multiplicativity) via Bruhat-order monotonicity or cyclic averaging:** Swapping inversions to increase $\langle p, \pi r\rangle$ does *not* monotonically increase $(\sum p_i^2 r_{\pi(i)}^2)/\langle p, \pi r\rangle$ (failing on $\sim 20\%$–$39\%$ of random inversions for $q = 3, 4, 5$), and cyclic $\mathbb{Z}_4$-averaging fails outright. While the Laplace-transform inequality $\mathbb{E}_\pi[A_\pi e^{-t B_\pi}] \le P_2 R_2 \mathbb{E}_\pi[B_\pi e^{-t B_\pi}]$ held across all 7,500 random tests at $t \in [0.1, 100]$, we only proved its $t = 0$ derivative ($\mathbb{E}_\pi[A_\pi B_\pi] \ge P_2 R_2 \mathbb{E}_\pi[B_\pi^2]$), which sufficed for Claim 1(b) without resolving Claim 4 in full.
4. **Reaching Kesten–Stigum or resolving $q \ge 5$ exact SBM threshold:** Because $R_{q, c}(t, x)$ still has strictly positive derivative $\frac{q-2}{3(1+c)} t^2(1-t) > 0$ at $x = 0^+$ for all $q \ge 3$ and finite $c$, any linear contraction bound of this form stops strictly below Kesten–Stigum for $q \ge 3$ and does not resolve the exact $q \ge 5$ condensation threshold or provide a Lean proof of the frozen $q = 4$ statement.

## References

- Prior attempts `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-sbm.md`, `2026-12-03-codex-attack-sbm.md`, `2026-12-04-codex-scheduled.md`, and `2026-12-05-sol-lit-audit.md`.
- Y. Gu and Y. Polyanskiy, "Non-linear Log-Sobolev Inequalities for the Potts Semigroup and Applications to Reconstruction Problems," *Commun. Math. Phys.* **404**, 769–831, 2023.
- Y. Gu and Y. Polyanskiy, "Uniqueness of BP fixed point for the Potts model and applications to community detection," *Proc. 36th COLT*, PMLR **195**, 2023.
- J. Banks, C. Moore, J. Neeman, and P. Netrapalli, "Information-theoretic thresholds for community detection in sparse networks," *Proc. 29th COLT*, PMLR **49**, 383–416, 2016.
- E. Mossel, A. Sly, and Y. Sohn, "Exact phase transitions for stochastic block models and reconstruction on trees," *Ann. Probab.* **53**(3), 967–1018, 2025.
- E. Mossel, A. Sly, and Y. Sohn, "Weak recovery, hypothesis testing, and mutual information in stochastic block models and planted factor graphs," arXiv:2406.15957v2, 2025.
- A. Sly, "Reconstruction for the Potts model," *Ann. Probab.* **39**(4), 1365–1406, 2011.
- E. Abbe and E. Boix-Adserà, "Subadditivity beyond trees and the chi-squared mutual information," *Proc. 33rd COLT*, PMLR **125**, 2020.
