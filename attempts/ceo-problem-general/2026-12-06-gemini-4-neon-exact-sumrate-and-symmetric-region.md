---
problem: ceo-problem-general
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We determine the **exact operational sum-rate distortion function** of the two-agent binary symmetric CEO problem ($X \sim \mathrm{Bern}(1/2)$, $W_1 = \mathrm{BSC}(p_1)$, $W_2 = \mathrm{BSC}(p_2)$ with $0 < p_1 \le p_2 < 1/2$, Hamming distortion) for **all** $(p_1, p_2) \in (0, 1/2)^2$ and **all** $D \in [\min(p_1, p_2), 1/2]$:
$$R_{\mathrm{sum}}^*(p_1, p_2, D) = R_{\text{1-agent}}(p_1, D) := 1 - h_2\!\left(\frac{D - p_1}{1 - 2p_1}\right).$$
Consequently, for **symmetric channels** ($p_1 = p_2 = p \in (0, 1/2)$), we **completely resolve** the two-dimensional operational rate-distortion region for every $p \in (0, 1/2)$ and every $D \in [0, 1/2]$, proving that it coincides everywhere with the closure of the Berger–Tung inner bound: infeasible for $D < p$, and $\{(R_1, R_2) \in \mathbb{R}_{\ge 0}^2 : R_1 + R_2 \ge R_{\text{1-agent}}(p, D)\}$ for $D \in [p, 1/2]$. This closes every remaining open regime on the symmetric slice of `InfoTheory.Problems.CeoProblemGeneral.Statement` — including the high-noise regime $p \ge p_* = \frac{1 - 1/\sqrt{3}}{2} \approx 0.211325$ (where the log-loss relaxation is strictly loose near $D = 1/2$) and the minimum-distortion boundary $D = p$ (where the classical Berger–Tung outer bound is strictly loose for $p > 0.2525$).

The proof bypasses both the Courtade–Weissman log-loss relaxation and the classical Berger–Tung outer bound. It combines a single-letterization of the operational sum rate conditioned on $X^{-i}$ (in the spirit of Wagner–Anantharam 2008) with a new elementary **Two-Variable Power-Sum Inequality** for independent mean-zero random variables, $\mathbb{E}[|S_1|^{2m}] + \mathbb{E}[|S_2|^{2m}] \ge (\mathbb{E}[|S_1 + S_2|])^{2m}$ for every integer $m \ge 1$. Summing term-by-term over the positive power series of $g_\rho(s) := \psi(s) - \psi(\rho s)$ yields a **Separable Bias Inequality** whose output $h_2(\bar{d}) - h_2((\bar{d} - p_1)/(1 - 2p_1))$ cancels the $h_2(\bar{d})$ term from Fano's inequality identically.

## Approach

Prior attempts established that the Berger–Tung minimum sum rate equals $R_{\text{1-agent}}(p_1, D)$ everywhere (`2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, `2026-12-03-codex-wave-ceo.md`), while also showing that both standard operational converse tools fail on the symmetric slice:
- Fano + Courtade–Weissman log-loss relaxation fails near $D = 1/2$ for all $p \ge p_* \approx 0.211325$ (`2026-11-26-gemini-4-neon.md`, `2026-12-03-codex-wave-ceo.md`) and near $D = p$ for all $p \in (0, 1/2)$.
- The classical Berger–Tung outer bound fails strictly at $D = p$ for $q = 2p(1-p) > \frac{3}{2}\log_2 3 - 2$ (e.g., $p = 1/3$, `2026-12-03-codex-attack-ceo.md`, Claim 3).

Why did both fail? Under log-loss, Fano replaces the $L^1$ Hamming advantage $\mathbb{E}[|B_i|]$ by the $L^2$-like entropy drop $\mathbb{E}[\psi(B_i)]$, which strictly over-credits two symmetric BSC descriptions whose posterior biases cancel half the time and double half the time. Meanwhile, the classical Berger–Tung outer bound drops the long Markov chain, allowing hidden common randomness between the two sensors.

Our key observation is that decomposing the operational $n$-letter mutual information via the hidden source $X^n$ and conditioning each coordinate $i$ on $X^{-i}$ preserves the **exact single-letter long Markov chain** $M_1 - Y_{1,i} - X_i - Y_{2,i} - M_2$ while **completely eliminating the cross-term $I(U_1; U_2)$**:
$$\frac{1}{n} I(Y_1^n, Y_2^n; M_1, M_2) \ge \big(1 - h_2(\bar{d})\big) + \frac{1}{n} \sum_{i=1}^n \mathbb{E}_{X^{-i}}\Big[I(Y_{1,i}; M_1 \mid X_i, X^{-i}) + I(Y_{2,i}; M_2 \mid X_i, X^{-i})\Big].$$
Conditioned on $X^{-i} = x^{-i}$, the bracket equals $\mathbb{E}[g_{\rho_1}(S_1)] + \mathbb{E}[g_{\rho_2}(S_2)]$ for independent mean-zero posterior $Y_j$-biases $S_1, S_2 \in [-1, 1]$, where $g_\rho(s) = \psi(s) - \psi(\rho s)$ has strictly positive even Taylor coefficients. Proving $\mathbb{E}[|S_1|^{2m}] + \mathbb{E}[|S_2|^{2m}] \ge (\mathbb{E}[|S_1 + S_2|])^{2m}$ for every $m \ge 1$ immediately yields $\mathbb{E}[g_{\rho_1}(S_1)] + \mathbb{E}[g_{\rho_2}(S_2)] \ge g_{\rho_1}(\mathbb{E}[|S_1 + (\rho_2/\rho_1) S_2|])$, which is convex in the conditional distortion $d_{i, x^{-i}}$ and cancels $h_2(\bar{d})$ identically upon averaging.

## Claims

Notation: $h_2(x) := -x \log_2 x - (1 - x) \log_2(1 - x)$ (with $h_2(0) = h_2(1) = 0$), $\psi(s) := 1 - h_2\!\left(\frac{1 + s}{2}\right)$ for $s \in [-1, 1]$, $\rho_j := 1 - 2p_j \in (0, 1)$, $g_\rho(s) := \psi(s) - \psi(\rho s)$, and
$$R_{\text{1-agent}}(p, D) := 1 - h_2\!\left(\frac{D - p}{1 - 2p}\right) \qquad (D \in [p, 1/2]).$$

1. **[proved]** *(Scalar Inequality)* For every odd integer $r \ge 1$ (and in fact every real $r \ge 18$) and every $y \in (0, 1]$,
   $$\Phi(y, r) := \left(1 + \frac{1 - (1 + y)^{-1/r}}{y}\right)^r \big(1 + y^r\big) \ge 2.$$
   Equivalently, with $\alpha_r(t) := \left(\frac{1 + t}{2}\right)^{1 + 1/r}$ and $\beta_r(t) := \frac{1 - t^2}{\left(\frac{(1+t)^r + (1-t)^r}{2}\right)^{1/r}}$, we have $\beta_r(t) \le 2\big(1 - \alpha_r(t)\big)$ for all $t \in [0, 1)$.

2. **[proved]** *(Two-Variable Power-Sum Inequality)* Let $q = 2m$ ($m \in \mathbb{Z}_{\ge 1}$) be any positive even integer, and let $S_1, S_2$ be independent finite-support (or bounded) real-valued random variables with $\mathbb{E}[S_1] = \mathbb{E}[S_2] = 0$. Then
   $$\mathbb{E}\big[|S_1|^q\big] + \mathbb{E}\big[|S_2|^q\big] \ge \big(\mathbb{E}[|S_1 + S_2|]\big)^q.$$
   Moreover, if $S_1, S_2 \in [-1, 1]$ are independent and mean-zero, then $\mathbb{E}[|S_1 + S_2|] \le 1$.

3. **[proved]** *(Separable Bias Inequality)* Let $0 < \rho_2 \le \rho_1 < 1$, and let $S_1, S_2 \in [-1, 1]$ be independent finite-support (or bounded) mean-zero random variables. Then
   $$\mathbb{E}\big[g_{\rho_1}(S_1)\big] + \mathbb{E}\big[g_{\rho_2}(S_2)\big] \ge g_{\rho_1}\!\left(\mathbb{E}\!\left[\left|S_1 + \frac{\rho_2}{\rho_1} S_2\right|\right]\right).$$
   More generally, for any even power series $g(s) = \sum_{m=1}^{\infty} c_m s^{2m}$ with $c_m \ge 0$ converging on $[-1, 1]$, $\mathbb{E}[g(S_1)] + \mathbb{E}[g(S_2)] \ge g(\mathbb{E}[|S_1 + S_2|])$.

4. **[proved]** *(Exact Operational Sum-Rate Distortion Function for All $(p_1, p_2)$)* Let $0 < p_1 \le p_2 < 1/2$ and $D \in [0, 1/2]$.
   - If $D < p_1$, no triple $(R_1, R_2, D)$ is operationally achievable (`IsCEOAchievable` is false).
   - If $D \in [p_1, 1/2]$, every operationally achievable triple $(R_1, R_2, D)$ satisfies
     $$R_1 + R_2 \ge R_{\text{1-agent}}(p_1, D) = 1 - h_2\!\left(\frac{D - p_1}{1 - 2p_1}\right).$$
   Since $(R_{\text{1-agent}}(p_1, D), 0, D)$ is operationally achievable (by single-sensor noisy source coding on $Y_1^n$ alone) and belongs to `InCEOBergerTungClosure`, the exact operational minimum sum rate equals the Berger–Tung minimum sum rate $R_{\text{1-agent}}(p_1, D)$ for every $0 < p_1 \le p_2 < 1/2$ and every $D \in [p_1, 1/2]$. Furthermore, for every weight $\mu \ge 1$, the operational minimum of $R_1 + \mu R_2$ equals $R_{\text{1-agent}}(p_1, D)$.

5. **[proved]** *(Complete Resolution of the Symmetric Binary CEO Problem)* For every $p \in (0, 1/2)$ (setting $p_1 = p_2 = p$), every $D \in [0, 1/2]$, and all $R_1, R_2 \in \mathbb{R}$, the operational rate-distortion region coincides identically with the closure of the Berger–Tung inner bound:
   - for $D < p$, neither `IsCEOAchievable` nor `InCEOBergerTungClosure` holds;
   - for $D \in [p, 1/2]$,
     $$\mathtt{IsCEOAchievable}(p, p, R_1, R_2, D) \iff \mathtt{InCEOBergerTungClosure}(p, p, R_1, R_2, D) \iff R_1 \ge 0,\; R_2 \ge 0,\; R_1 + R_2 \ge R_{\text{1-agent}}(p, D).$$

6. **[proved]** *(Direct Elementary Converse at the Symmetric Endpoint $D = p$)* Independently of Claims 1–3, the same $X^{-i}$-conditioned decomposition combined with the elementary Bayes-error product bound $\delta \ge 2(1 - q) \mathbb{E}[a(V_1)] \mathbb{E}[b(V_2)]$ yields an explicit finite-$\varepsilon$ bound for every blocklength-$n$ code at distortion $\le p + \varepsilon$ ($0 < \varepsilon \le 1/2 - p$):
   $$R_1 + R_2 + 2\varepsilon \ge 1 - h_2(p + \varepsilon) + h_2(p) - h_2\!\left(\min\!\left(\frac{1}{2}, \sqrt{\frac{\varepsilon}{2(1 - 2p)}}\right)\right) \xrightarrow{\varepsilon \to 0^+} 1.$$

## Details

### Proof of Claim 1

First verify the algebraic equivalence. Set $u := \frac{1 + t}{2} \in [1/2, 1)$ and $y := \frac{1 - u}{u} \in (0, 1]$, so $u = \frac{1}{1+y}$, $1 - u = \frac{y}{1+y}$, and $1 - t^2 = 4u(1-u)$. Then
$$\left(\frac{(1+t)^r + (1-t)^r}{2}\right)^{1/r} = 2^{1 - 1/r}\big(u^r + (1 - u)^r\big)^{1/r},$$
so
$$\beta_r(t) \le 2\big(1 - \alpha_r(t)\big) \iff \frac{2^{1/r} u(1 - u)}{\big(u^r + (1 - u)^r\big)^{1/r}} \le 1 - u^{1 + 1/r}.$$
Dividing by $u > 0$, substituting $u = \frac{1}{1+y}$, and raising both positive sides to the $r$-th power gives
$$\frac{2 y^r}{1 + y^r} \le \big(1 + y - (1 + y)^{-1/r}\big)^r \iff \Phi(y, r) = \left(1 + \frac{1 - (1 + y)^{-1/r}}{y}\right)^r \big(1 + y^r\big) \ge 2.$$

Let $s(y, r) := \frac{1 - (1 + y)^{-1/r}}{y}$ and $A(y, r) := (1 + s(y, r))^r$ for $y \in (0, 1]$, $r \ge 1$. Since $f(y) = (1 + y)^{-1/r}$ satisfies $f''(y) = \frac{1}{r}(1 + \frac{1}{r})(1 + y)^{-2 - 1/r} > 0$, $f$ is strictly convex on $[0, 1]$ with $f(0) = 1$, so $s(y, r) = \frac{f(0) - f(y)}{y}$ is strictly decreasing in $y \in (0, 1]$. Hence $A(y, r)$ is strictly decreasing in $y$ while $1 + y^r$ is strictly increasing in $y$.

We now establish $\Phi(y, r) \ge 2$ in three cases.

**Case 1 ($r = 1$).** Direct algebra gives $s(y, 1) = \frac{1}{1 + y}$, hence $\Phi(y, 1) = \left(1 + \frac{1}{1+y}\right)(1 + y) = 2 + y > 2$ for all $y \in (0, 1]$.

**Case 2 (all real $r \ge 18$).** Set $y_0 := \left(\frac{3}{5r}\right)^{1/r} \in (0, 1)$.

- *Subcase 2a ($y \in [y_0, 1]$).* By monotonicity of $A(\cdot, r)$ and $1 + y^r$,
  $$\ln \Phi(y, r) \ge r \ln\big(2 - 2^{-1/r}\big) + \ln\!\left(1 + \frac{3}{5r}\right).$$
  Since $e^{-z} \le 1 - z + \frac{z^2}{2}$ for all $z \ge 0$, setting $z = \frac{\ln 2}{r}$ yields $2 - 2^{-1/r} \ge 1 + \frac{a}{r}$ where $a := \ln 2 - \frac{(\ln 2)^2}{2r} \in (0, \ln 2)$. Using $\ln(1 + x) \ge x - \frac{x^2}{2}$ for all $x \ge 0$,
  $$r \ln\!\left(1 + \frac{a}{r}\right) \ge a - \frac{a^2}{2r} = \ln 2 - \frac{(\ln 2)^2}{2r} - \frac{a^2}{2r} \ge \ln 2 - \frac{(\ln 2)^2}{r},$$
  and $\ln\!\left(1 + \frac{3}{5r}\right) \ge \frac{3}{5r} - \frac{9}{50 r^2}$. Thus
  $$\ln \Phi(y, r) \ge \ln 2 + \frac{0.6 - (\ln 2)^2}{r} - \frac{0.18}{r^2}.$$
  Since $\ln 2 < 0.6932$, we have $0.6 - (\ln 2)^2 > 0.1194$, so $0.1194 r - 0.18 > 0$ for every $r \ge 2$ (a fortiori $r \ge 18$), giving $\Phi(y, r) > 2$.

- *Subcase 2b ($y \in (0, y_0]$).* By monotonicity of $A(\cdot, r)$ and $1 + y^r > 1$, $\ln \Phi(y, r) > r \ln(1 + s(y_0, r))$. Put $t := \frac{\ln(5r/3)}{r} > 0$ so $y_0 = e^{-t}$, and define $L(y) := \frac{\ln(1 + y)}{y} = \int_0^1 \frac{du}{1 + u y}$ on $(0, 1]$.
  - Differentiating under the integral gives $L'(y) < 0$ and $L''(y) > 0$, so $L$ is strictly decreasing and strictly convex on $(0, 1]$.
  - Since $\frac{d}{dr} \ln y_0(r) = \frac{\ln(5r/3) - 1}{r^2} > 0$ for all $r > \frac{3e}{5} \approx 1.631$, $y_0(r)$ is strictly increasing on $[18, \infty)$. Because $\left(\frac{4}{5}\right)^{18} = \frac{68719476736}{3814697265625} < \frac{1}{30}$, we have $y_0(r) \ge y_0(18) = (1/30)^{1/18} > \frac{4}{5}$, hence
    $$L(y_0) < L(4/5) = \frac{5}{4}\ln\!\left(\frac{9}{5}\right) < 0.7348 \implies L(y_0)^2 < 0.540.$$
  - By convexity of $L$, its tangent at $y = 1$ (with $L(1) = \ln 2$, $L'(1) = \frac{1}{2} - \ln 2$) gives
    $$L(y_0) \ge \ln 2 + \left(\ln 2 - \frac{1}{2}\right)(1 - y_0) \ge \ln 2 + \left(\ln 2 - \frac{1}{2}\right)\frac{t}{1 + t},$$
    using $1 - y_0 = 1 - e^{-t} \ge \frac{t}{1 + t}$ (from $e^t \ge 1 + t$).
  - Let $z := \frac{y_0 L(y_0)}{r} = \frac{\ln(1 + y_0)}{r} > 0$. From $z - \frac{z^2}{2} \le 1 - e^{-z} \le z$ and $y_0 < 1$, we get $\frac{L(y_0)}{r} - \frac{L(y_0)^2}{2r^2} \le s(y_0, r) \le \frac{L(y_0)}{r}$. Using $\ln(1 + s) \ge s - \frac{s^2}{2}$,
    $$\begin{aligned}
    r \ln\big(1 + s(y_0, r)\big) &\ge r s(y_0, r) - \frac{r}{2} s(y_0, r)^2 \ge L(y_0) - \frac{L(y_0)^2}{r} \\
    &> \ln 2 + \frac{1}{r}\left[\left(\ln 2 - \frac{1}{2}\right)\frac{\ln(5r/3)}{1 + \ln(5r/3)/r} - 0.540\right].
    \end{aligned}$$
  - On $[18, \infty)$, $\ln(5r/3)$ is increasing and $\frac{\ln(5r/3)}{r}$ is decreasing, so the bracket is strictly increasing in $r$. At $r = 18$, $(\ln 2 - \frac{1}{2})\frac{\ln 30}{1 + (\ln 30)/18} - 0.540 > 0.5525 - 0.540 > 0$. Hence $\Phi(y, r) > 2$.

**Case 3 (odd integers $r \in \{3, 5, 7, 9, 11, 13, 15, 17\}$).** For each such $r$ and a finite partition $0 = y_0 < y_1 < \dots < y_K = 1$, monotonicity gives $\Phi(y, r) \ge A(y_k, r)(1 + y_{k-1}^r)$ on $[y_{k-1}, y_k]$. Notice that
$$A(y_b, r)(1 + y_a^r) > 2 \iff (1 + y_b)^{-1/r} < 1 + y_b - y_b \left(\frac{2}{1 + y_a^r}\right)^{1/r},$$
which is certified with **exact rational arithmetic** (zero floating-point error) by exhibiting rationals $\alpha > 0$ and $\beta := 1 + y_b - y_b \alpha > 0$ such that
$$\alpha^r > \frac{2}{1 + y_a^r} \qquad \text{and} \qquad \beta^r (1 + y_b) > 1.$$
Using the partitions
- $r = 3$: $\{0, \frac{43}{100}, \frac{73}{100}, 1\}$,
- $r = 5$: $\{0, \frac{6}{10}, \frac{9}{10}, 1\}$,
- $r = 7$: $\{0, \frac{7}{10}, 1\}$, $r = 9$: $\{0, \frac{75}{100}, 1\}$, $r = 11$: $\{0, \frac{79}{100}, 1\}$, $r = 13$: $\{0, \frac{82}{100}, 1\}$, $r = 15$: $\{0, \frac{84}{100}, 1\}$, $r = 17$: $\{0, \frac{85}{100}, 1\}$,

all 18 subintervals are certified by exact `fractions.Fraction` comparisons in `code/verify_exact_ceo_sumrate.py`. This proves Claim 1. $\square$

### Proof of Claim 2

**Step 1 (Reduction to two-atom mean-zero laws).** Every finite-support mean-zero probability law $\mu$ on $\mathbb{R}$ is a finite convex combination of at-most-two-atom mean-zero laws. Indeed, if $|\mathrm{supp}(\mu)| = 1$ then $\mu = \delta_0$. Otherwise, $\mu$ has an atom $-a < 0$ with mass $w_- > 0$ and an atom $+b > 0$ with mass $w_+ > 0$; let $\nu$ be the two-atom mean-zero law with weights $p_- = \frac{b}{a+b}$ at $-a$ and $p_+ = \frac{a}{a+b}$ at $+b$, and set $\lambda := \min(w_-/p_-, w_+/p_+) \in (0, 1]$. If $\lambda = 1$ then $\mu = \nu$; otherwise $(\mu - \lambda \nu)/(1 - \lambda)$ is a mean-zero probability law with strictly smaller support, and induction on $|\mathrm{supp}(\mu)|$ completes the decomposition.

Now let $q = 2m \ge 2$ and fix any $\kappa \ge 0$. Define the functional
$$L_\kappa(\mu_1, \mu_2) := \mathbb{E}_{\mu_1}[|S_1|^q] + \mathbb{E}_{\mu_2}[|S_2|^q] - \kappa\, \mathbb{E}_{\mu_1 \otimes \mu_2}[|S_1 + S_2|].$$
Because $L_\kappa$ is bilinear in $(\mu_1, \mu_2)$, expressing $\mu_1 = \sum_k \lambda_k \nu_{1,k}$ and $\mu_2 = \sum_\ell \gamma_\ell \nu_{2,\ell}$ as finite convex combinations of at-most-two-atom mean-zero laws gives $L_\kappa(\mu_1, \mu_2) = \sum_{k,\ell} \lambda_k \gamma_\ell L_\kappa(\nu_{1,k}, \nu_{2,\ell})$. If the power-sum inequality holds for all at-most-two-atom mean-zero pairs $(\nu_1, \nu_2)$, then for every such pair and every $\kappa \ge 0$,
$$L_\kappa(\nu_1, \nu_2) \ge \big(\mathbb{E}[|S_1 + S_2|]\big)^q - \kappa\, \mathbb{E}[|S_1 + S_2|] \ge \inf_{u \ge 0} (u^q - \kappa u) =: -\phi_q(\kappa).$$
Averaging yields $L_\kappa(\mu_1, \mu_2) \ge -\phi_q(\kappa)$ for all finite-support mean-zero $(\mu_1, \mu_2)$. Setting $\kappa = q t^{q-1}$ with $t := \mathbb{E}_{\mu_1 \otimes \mu_2}[|S_1 + S_2|]$ gives $\kappa t - \phi_q(\kappa) = t^q$, proving $\mathbb{E}[|S_1|^q] + \mathbb{E}[|S_2|^q] \ge (\mathbb{E}[|S_1 + S_2|])^q$ for all finite-support mean-zero laws (and by approximation, for all bounded mean-zero laws).

**Step 2 (Proof for two-atom mean-zero laws).** Suppose $S_1 \in \{-a_1, b_1\}$ and $S_2 \in \{-a_2, b_2\}$ with $a_1, b_1, a_2, b_2 \ge 0$. If $a_1 = 0$ or $b_1 = 0$, then $S_1 = 0$ a.s., and the inequality reduces to Jensen's inequality $\mathbb{E}[|S_2|^q] \ge (\mathbb{E}[|S_2|])^q$. Similarly if $a_2 = 0$ or $b_2 = 0$. Assume $a_1, b_1, a_2, b_2 > 0$. Set
$$p_j := \frac{b_j}{a_j + b_j} \in (0, 1), \qquad q_j := 1 - p_j = \frac{a_j}{a_j + b_j} \in (0, 1), \qquad x_j := p_j a_j = q_j b_j > 0.$$
Then
$$\mathbb{E}[|S_1 + S_2|] = p_1 p_2 (a_1 + a_2) + q_1 q_2 (b_1 + b_2) + p_1 q_2 |b_2 - a_1| + q_1 p_2 |b_1 - a_2|.$$

- *Case A: $(b_2 - a_1)(b_1 - a_2) \le 0$.* If $b_2 \ge a_1$ and $b_1 \le a_2$, direct cancellation yields
  $$\mathbb{E}[|S_1 + S_2|] = x_1(p_2 - q_2 + q_2 - p_2) + x_2(p_1 + q_1 + q_1 + p_1) = 2x_2 = \mathbb{E}[|S_2|],$$
  so $(\mathbb{E}[|S_1 + S_2|])^q = (\mathbb{E}[|S_2|])^q \le \mathbb{E}[|S_2|^q] \le \mathbb{E}[|S_1|^q] + \mathbb{E}[|S_2|^q]$ by Jensen. The case $b_2 \le a_1, b_1 \ge a_2$ is symmetric.

- *Case B: $(b_2 - a_1)(b_1 - a_2) > 0$.* Replacing $(S_1, S_2)$ by $(-S_1, -S_2)$ if necessary (which preserves both sides), assume $b_2 > a_1$ and $b_1 > a_2$. Direct simplification gives
  $$\mathbb{E}[|S_1 + S_2|] = x_1(p_2 - q_2 + 1) + x_2(p_1 - q_1 + 1) = 2(p_2 x_1 + p_1 x_2).$$
  Meanwhile, since $a_j = x_j / p_j$ and $b_j = x_j / (1 - p_j)$,
  $$\mathbb{E}[|S_j|^q] = p_j a_j^q + (1 - p_j) b_j^q = c_j x_j^q, \qquad c_j := p_j^{-(q-1)} + (1 - p_j)^{-(q-1)}.$$
  Let $r := q - 1 = 2m - 1$ (an odd integer $\ge 1$) and $q' := \frac{q}{q-1} = 1 + \frac{1}{r}$. By Hölder's inequality,
  $$\big(2(p_2 x_1 + p_1 x_2)\big)^q \le \left[2^{q'} \left(p_2^{q'} c_1^{-1/r} + p_1^{q'} c_2^{-1/r}\right)\right]^r \big(c_1 x_1^q + c_2 x_2^q\big).$$
  Write $t_j := 2p_j - 1 \in (-1, 1)$, so $p_j = \frac{1 + t_j}{2}$ and $1 - p_j = \frac{1 - t_j}{2}$. Substituting gives
  $$2^{q'} c_j^{-1/r} = \frac{2^{1 + 1/r} p_j (1 - p_j)}{\big(p_j^r + (1 - p_j)^r\big)^{1/r}} = \frac{1 - t_j^2}{\left(\frac{(1 + t_j)^r + (1 - t_j)^r}{2}\right)^{1/r}} = \beta_r(|t_j|),$$
  and $p_j^{q'} = \alpha_r(t_j) \le \alpha_r(|t_j|)$. Thus the bracket is bounded above by
  $$\alpha_r(|t_2|) \beta_r(|t_1|) + \alpha_r(|t_1|) \beta_r(|t_2|).$$
  Let $\xi_j := \alpha_r(|t_j|) \in [0, 1]$ and $\eta_j := \beta_r(|t_j|) \in [0, 1]$ (note $\beta_r(t) \le 1 - t^2 \le 1$ because $((1+t)^r + (1-t)^r)/2 \ge 1$ by convexity of $u \mapsto u^r$). By Claim 1, $\eta_j \le 2(1 - \xi_j)$ for $j = 1, 2$. We verify $\xi_2 \eta_1 + \xi_1 \eta_2 \le 1$ in four elementary cases:
  - if $\xi_1 \le 1/2$ and $\xi_2 \le 1/2$: $\xi_2 \eta_1 + \xi_1 \eta_2 \le \frac{1}{2}\cdot 1 + \frac{1}{2}\cdot 1 = 1$;
  - if $\xi_1 \ge 1/2$ and $\xi_2 \le 1/2$: $\xi_2 \eta_1 + \xi_1 \eta_2 \le 2 \xi_2 (1 - \xi_1) + \xi_1 \le (1 - \xi_1) + \xi_1 = 1$;
  - if $\xi_1 \le 1/2$ and $\xi_2 \ge 1/2$: symmetrically $\le 1$;
  - if $\xi_1 \ge 1/2$ and $\xi_2 \ge 1/2$: $\xi_2 \eta_1 + \xi_1 \eta_2 \le 2\xi_2(1-\xi_1) + 2\xi_1(1-\xi_2) = 1 - 4(\xi_1 - \frac{1}{2})(\xi_2 - \frac{1}{2}) \le 1$.

  Hence the bracket is at most $1$, giving $\big(2(p_2 x_1 + p_1 x_2)\big)^q \le c_1 x_1^q + c_2 x_2^q = \mathbb{E}[|S_1|^q] + \mathbb{E}[|S_2|^q]$.

**Step 3 (Proof of $\mathbb{E}[|S_1 + S_2|] \le 1$ for $S_1, S_2 \in [-1, 1]$).** By the bilinear two-atom reduction above, it suffices to check two-atom laws $a_j, b_j \in [0, 1]$. In Case A, $\mathbb{E}[|S_1 + S_2|] = \mathbb{E}[|S_j|] \le 1$. In Case B, $x_j = p_j a_j = (1 - p_j) b_j \le \min(p_j, 1 - p_j)$, so $\mathbb{E}[|S_1 + S_2|] = 2(p_2 x_1 + p_1 x_2) \le 2 p_2 \min(p_1, 1 - p_1) + 2 p_1 \min(p_2, 1 - p_2) \le 1$ (which is the same four-case check with $\xi_j = p_j$, $\eta_j = 2\min(p_j, 1 - p_j) \le \min(1, 2(1 - p_j))$). $\square$

### Proof of Claim 3

For every $s \in [-1, 1]$, the standard Maclaurin expansion of binary entropy yields
$$\psi(s) = 1 - h_2\!\left(\frac{1 + s}{2}\right) = \frac{1}{\ln 2} \sum_{m=1}^{\infty} \frac{s^{2m}}{2m(2m - 1)},$$
with uniform convergence on $[-1, 1]$ (including $s = \pm 1$, since $\sum_{m=1}^\infty \frac{1}{2m(2m-1)} = \ln 2$). Hence
$$g_\rho(s) = \psi(s) - \psi(\rho s) = \frac{1}{\ln 2} \sum_{m=1}^{\infty} \frac{1 - \rho^{2m}}{2m(2m - 1)} s^{2m}, \qquad s \in [-1, 1].$$
All coefficients $c_m(\rho) := \frac{1 - \rho^{2m}}{2m(2m - 1) \ln 2}$ are strictly positive for $\rho \in (0, 1)$.

Let $\lambda := \rho_2 / \rho_1 \in (0, 1]$ and $\widetilde{S}_2 := \lambda S_2 \in [-1, 1]$. For every $m \ge 1$,
$$1 - \rho_2^{2m} \ge \lambda^{2m} - \rho_2^{2m} = (1 - \rho_1^{2m}) \lambda^{2m},$$
so term-by-term comparison gives $g_{\rho_2}(s) \ge g_{\rho_1}(\lambda s)$ pointwise for all $s \in [-1, 1]$. Applying Claim 2 to each even power $2m$ for the independent mean-zero variables $S_1, \widetilde{S}_2 \in [-1, 1]$ (with $\mathbb{E}[|S_1 + \widetilde{S}_2|] \in [0, 1]$) and summing over $m \ge 1$ (justified by uniform convergence / nonnegativity of terms):
$$\begin{aligned}
\mathbb{E}[g_{\rho_1}(S_1)] + \mathbb{E}[g_{\rho_2}(S_2)]
&\ge \mathbb{E}[g_{\rho_1}(S_1)] + \mathbb{E}[g_{\rho_1}(\widetilde{S}_2)] \\
&= \sum_{m=1}^{\infty} c_m(\rho_1) \Big(\mathbb{E}[S_1^{2m}] + \mathbb{E}[\widetilde{S}_2^{2m}]\Big) \\
&\ge \sum_{m=1}^{\infty} c_m(\rho_1) \big(\mathbb{E}[|S_1 + \widetilde{S}_2|]\big)^{2m} = g_{\rho_1}\!\left(\mathbb{E}[|S_1 + \widetilde{S}_2|]\right). \qquad \square
\end{aligned}$$

### Proof of Claim 4

The infeasibility for $D < p_1$ follows from the single-letter Bayes error $D_{\min}(p_1, p_2) = p_1$ (`2026-11-26-gemini-4-neon.md`, Claim 1). At $D = 1/2$, $R_{\text{1-agent}}(p_1, 1/2) = 0 \le R_1 + R_2$ is trivial. Now fix $D \in [p_1, 1/2)$ and suppose $(R_1, R_2, D)$ is operationally achievable (`IsCEOAchievable`). Let $\varepsilon \in (0, \frac{1}{2} - D)$ be arbitrary. By definition, there exist $n \ge 1$ and deterministic maps $enc_1 : \{0, 1\}^n \to \mathrm{Fin}\, M_1$, $enc_2 : \{0, 1\}^n \to \mathrm{Fin}\, M_2$, $dec : \mathrm{Fin}\, M_1 \times \mathrm{Fin}\, M_2 \to \{0, 1\}^n$ with $M_j = \max(1, \lfloor 2^{n(R_j + \varepsilon)} \rfloor) \le 2^{n(R_j + \varepsilon)}$ such that $M_1 = enc_1(Y_1^n)$, $M_2 = enc_2(Y_2^n)$, $\hat{X}^n = dec(M_1, M_2)$ achieve average Hamming distortion
$$\bar{d} := \frac{1}{n} \sum_{i=1}^n \Pr(X_i \neq \hat{X}_i) \in [p_1, D + \varepsilon] \subset [p_1, 1/2).$$

**Step 1 (Decomposition via $X^n$).** Since $(M_1, M_2)$ is a deterministic function of $(Y_1^n, Y_2^n)$ and $(Y_1^n, M_1) \perp (Y_2^n, M_2) \mid X^n$:
$$\begin{aligned}
n(R_1 + R_2 + 2\varepsilon) &\ge \log_2 M_1 + \log_2 M_2 \ge H(M_1) + H(M_2) \ge H(M_1, M_2) \\
&= I(Y_1^n, Y_2^n; M_1, M_2) = I(X^n, Y_1^n, Y_2^n; M_1, M_2) \\
&= I(X^n; M_1, M_2) + I(Y_1^n, Y_2^n; M_1, M_2 \mid X^n) \\
&= I(X^n; M_1, M_2) + I(Y_1^n; M_1 \mid X^n) + I(Y_2^n; M_2 \mid X^n).
\end{aligned}$$

**Step 2 (Fano bound on $I(X^n; M_1, M_2)$).** Writing $d_i := \Pr(X_i \neq \hat{X}_i)$ and using subadditivity, data processing, $H(X_i \mid \hat{X}_i) = H(X_i \oplus \hat{X}_i \mid \hat{X}_i) \le h_2(d_i)$, and concavity of $h_2$:
$$\frac{1}{n} I(X^n; M_1, M_2) = 1 - \frac{1}{n} H(X^n \mid M_1, M_2) \ge 1 - \frac{1}{n} \sum_{i=1}^n H(X_i \mid \hat{X}_i) \ge 1 - \frac{1}{n} \sum_{i=1}^n h_2(d_i) \ge 1 - h_2(\bar{d}).$$

**Step 3 ($X^{-i}$-conditioned single-letterization).** Because $Y_{j,1}, \dots, Y_{j,n}$ are conditionally independent given $X^n$, $H(Y_j^n \mid X^n) = \sum_{i=1}^n H(Y_{j,i} \mid X^n)$. By subadditivity $H(Y_j^n \mid M_j, X^n) \le \sum_{i=1}^n H(Y_{j,i} \mid M_j, X^n)$, so
$$\frac{1}{n}\Big(I(Y_1^n; M_1 \mid X^n) + I(Y_2^n; M_2 \mid X^n)\Big) \ge \frac{1}{n} \sum_{i=1}^n \mathbb{E}_{X^{-i}}\Big[I(Y_{1,i}; M_1 \mid X_i, X^{-i}) + I(Y_{2,i}; M_2 \mid X_i, X^{-i})\Big].$$

Fix any $i \in \{1, \dots, n\}$ and any realization $x^{-i} \in \{0, 1\}^{n-1}$. Conditioned on $X^{-i} = x^{-i}$:
- $(X_i, Y_{1,i}, Y_{2,i})$ has the exact single-letter binary CEO law ($X_i \sim \mathrm{Bern}(1/2)$, independent $\mathrm{BSC}(p_1)$, $\mathrm{BSC}(p_2)$).
- Since $Y_1^{-i} \sim W_1^{\otimes (n-1)}(\cdot \mid x^{-i})$ and $Y_2^{-i} \sim W_2^{\otimes (n-1)}(\cdot \mid x^{-i})$ are independent of each other and of $(X_i, Y_{1,i}, Y_{2,i})$, we have the exact single-letter long Markov chain
  $$M_1 - Y_{1,i} - X_i - Y_{2,i} - M_2 \qquad (\text{given } X^{-i} = x^{-i}).$$
- Let $P_j(m_j) := \Pr(M_j = m_j \mid X^{-i} = x^{-i})$ and $s_j(m_j) := 2\Pr(Y_{j,i} = 1 \mid M_j = m_j, X^{-i} = x^{-i}) - 1 \in [-1, 1]$ (for $P_j(m_j) > 0$). Draw $S_1 = s_1(\tilde{M}_1)$ and $S_2 = s_2(\tilde{M}_2)$ independently from $P_1 \otimes P_2$. Then $\mathbb{E}[S_1] = \mathbb{E}[S_2] = 0$, and because $M_j - Y_{j,i} - X_i$ given $x^{-i}$:
  $$I(Y_{j,i}; M_j \mid X_i, X^{-i} = x^{-i}) = I(Y_{j,i}; M_j \mid x^{-i}) - I(X_i; M_j \mid x^{-i}) = \mathbb{E}[\psi(S_j) - \psi(\rho_j S_j)] = \mathbb{E}[g_{\rho_j}(S_j)].$$
- By conditional independence $M_1 \perp M_2 \mid (X_i, x^{-i})$ and $2\Pr(X_i = 1 \mid M_j = m_j, x^{-i}) - 1 = \rho_j s_j(m_j)$,
  $$\Pr(X_i = 1, m_1, m_2 \mid x^{-i}) - \Pr(X_i = 0, m_1, m_2 \mid x^{-i}) = P_1(m_1) P_2(m_2)\big(\rho_1 s_1(m_1) + \rho_2 s_2(m_2)\big).$$
  Since $\hat{X}_i = (dec(M_1, M_2))_i$ is a function of $(M_1, M_2)$, its conditional error $d_{i, x^{-i}} := \Pr(X_i \neq \hat{X}_i \mid X^{-i} = x^{-i}) \in [p_1, 1]$ satisfies
  $$1 - 2 d_{i, x^{-i}} \le \sum_{m_1, m_2} P_1(m_1) P_2(m_2) \big|\rho_1 s_1(m_1) + \rho_2 s_2(m_2)\big| = \rho_1\, \mathbb{E}\!\left[\left|S_1 + \frac{\rho_2}{\rho_1} S_2\right|\right].$$
  Hence $\frac{(1 - 2 d_{i, x^{-i}})_+}{\rho_1} \in [0, 1]$ satisfies $\frac{(1 - 2 d_{i, x^{-i}})_+}{\rho_1} \le \mathbb{E}[|S_1 + (\rho_2/\rho_1) S_2|]$.

Applying Claim 3 and monotonicity of $g_{\rho_1}$ on $[0, 1]$:
$$I(Y_{1,i}; M_1 \mid X_i, x^{-i}) + I(Y_{2,i}; M_2 \mid X_i, x^{-i}) = \mathbb{E}[g_{\rho_1}(S_1)] + \mathbb{E}[g_{\rho_2}(S_2)] \ge g_{\rho_1}\!\left(\frac{(1 - 2 d_{i, x^{-i}})_+}{\rho_1}\right).$$

**Step 4 (Convexity, Jensen, and exact cancellation).** On $[0, 1)$, $g_{\rho_1}'(s) = \frac{1}{\ln 2}(\operatorname{atanh}(s) - \rho_1 \operatorname{atanh}(\rho_1 s)) \ge 0$ and $g_{\rho_1}''(s) = \frac{1 - \rho_1^2}{(\ln 2)(1 - s^2)(1 - \rho_1^2 s^2)} > 0$, so $g_{\rho_1}$ is convex and nondecreasing on $[0, 1]$. Since $d \mapsto \frac{(1 - 2d)_+}{\rho_1}$ is convex on $[p_1, 1]$ with values in $[0, 1]$, their composition $G(d) := g_{\rho_1}\!\left(\frac{(1 - 2d)_+}{\rho_1}\right)$ is convex on $[p_1, 1]$. Averaging over $i$ and $X^{-i}$ by Jensen's inequality (noting $\frac{1}{n} \sum_i \mathbb{E}[d_{i, X^{-i}}] = \bar{d} \in [p_1, 1/2)$):
$$\frac{1}{n}\Big(I(Y_1^n; M_1 \mid X^n) + I(Y_2^n; M_2 \mid X^n)\Big) \ge G(\bar{d}) = \psi\!\left(\frac{1 - 2\bar{d}}{\rho_1}\right) - \psi(1 - 2\bar{d}) = h_2(\bar{d}) - h_2\!\left(\frac{\bar{d} - p_1}{1 - 2p_1}\right).$$
Adding Step 2 cancels $h_2(\bar{d})$ identically:
$$R_1 + R_2 + 2\varepsilon \ge \big(1 - h_2(\bar{d})\big) + \left(h_2(\bar{d}) - h_2\!\left(\frac{\bar{d} - p_1}{1 - 2p_1}\right)\right) = 1 - h_2\!\left(\frac{\bar{d} - p_1}{1 - 2p_1}\right) \ge 1 - h_2\!\left(\frac{D + \varepsilon - p_1}{1 - 2p_1}\right),$$
using monotonicity of $h_2$ on $[0, 1/2]$ and $\bar{d} \le D + \varepsilon < 1/2$. Letting $\varepsilon \to 0^+$ yields $R_1 + R_2 \ge R_{\text{1-agent}}(p_1, D)$. Finally, for any $\mu \ge 1$, $R_1 + \mu R_2 = (R_1 + R_2) + (\mu - 1) R_2 \ge R_{\text{1-agent}}(p_1, D)$, attained by $(R_{\text{1-agent}}(p_1, D), 0)$. $\square$

### Proof of Claim 5

Take $p_1 = p_2 = p \in (0, 1/2)$ and $D \in [0, 1/2]$.
- If $D < p$, neither `IsCEOAchievable` nor `InCEOBergerTungClosure` holds (by Claim 1 of `2026-11-26-gemini-4-neon.md`).
- Suppose $D \in [p, 1/2]$.
  - *Converse:* If `IsCEOAchievable` holds, then $R_1 \ge 0$, $R_2 \ge 0$, and $R_1 + R_2 \ge R_{\text{1-agent}}(p, D)$ by Claim 4.
  - *BT achievability:* If $R_1 \ge 0$, $R_2 \ge 0$, and $R_1 + R_2 \ge R := R_{\text{1-agent}}(p, D)$, then $(R_1, R_2, D) \in \mathtt{InCEOBergerTungInner} \subseteq \mathtt{InCEOBergerTungClosure}$ by time-sharing ($|Q| = 2$, $\alpha = \min(1, R_1/R)$ when $R > 0$) between the two single-sensor BSC test channels $U_1 = Y_1 \oplus \mathrm{Bern}(r), U_2 = \mathrm{const}$ and $U_1 = \mathrm{const}, U_2 = Y_2 \oplus \mathrm{Bern}(r)$ with $r = \frac{D - p}{1 - 2p}$ (`2026-11-26-gemini-4-neon.md`, Proof of Claim 4).
  - *Operational achievability:* Every point in `InCEOBergerTungClosure` is operationally achievable by Berger–Tung coding — and here even more simply by time-sharing standard point-to-point single-sensor noisy source coding on the first $\lfloor \alpha n \rfloor$ coordinates (sensor 1) and the remaining $n - \lfloor \alpha n \rfloor$ coordinates (sensor 2), without any Slepian–Wolf binning.
  - *Equivalence:* Since every operationally achievable point satisfies $R_1 + R_2 \ge R_{\text{1-agent}}(p, D)$, which implies `InCEOBergerTungClosure`, which implies `IsCEOAchievable`, all three conditions are equivalent. $\square$

### Proof of Claim 6

For $p_1 = p_2 = p$, $q = 2p(1-p)$, and a single-letter long Markov chain $V_1 - Y_1 - X - Y_2 - V_2$ with estimator $g(V_1, V_2) \in \{0, 1\}$, set $\delta := \Pr(Y_1 = Y_2 \neq g(V_1, V_2)) = \frac{1-q}{1-2p}(D - p)$, $a(v_1) := \min_b P(Y_1 = b \mid V_1 = v_1)$, and $b(v_2) := \min_b P(Y_2 = b \mid V_2 = v_2)$. Because $P(Y_1 = b, Y_2 = b, v_1, v_2) = 2(1 - q) P(v_1) P(v_2) P(Y_1 = b \mid v_1) P(Y_2 = b \mid v_2)$, choosing $b^* = 1 - g(v_1, v_2)$ gives
$$\delta \ge 2(1 - q) \sum_{v_1, v_2} P(v_1) P(v_2) a(v_1) b(v_2) = 2(1 - q) \mathbb{E}[a(V_1)] \mathbb{E}[b(V_2)].$$
Thus $\min(\mathbb{E}[a(V_1)], \mathbb{E}[b(V_2)]) \le \min\!\left(\frac{1}{2}, \sqrt{\frac{\delta}{2(1 - q)}}\right)$. Assuming $\mathbb{E}[a(V_1)] \le \mathbb{E}[b(V_2)]$ WLOG,
$$I(Y_1; V_1 \mid X) + I(Y_2; V_2 \mid X) \ge H(Y_1 \mid X) - H(Y_1 \mid V_1) \ge h_2(p) - h_2\!\left(\min\!\left(\frac{1}{2}, \sqrt{\frac{\delta}{2(1 - q)}}\right)\right).$$
Since $\delta \mapsto h_2(\min(1/2, \sqrt{c \delta}))$ is concave on $[0, \infty)$ (derivative $\frac{\sqrt{c}}{2\sqrt{\delta}} \log_2 \frac{1 - \sqrt{c\delta}}{\sqrt{c\delta}}$ is strictly decreasing on $(0, \frac{1}{4c})$ and $0$ beyond), averaging over $(i, X^{-i})$ via Jensen with $\bar{\delta} \le \frac{1-q}{1-2p} \varepsilon$ and adding Step 2 ($1 - h_2(p + \varepsilon)$) yields Claim 6. $\square$

## Verification

All computational and exact-arithmetic checks are implemented in `attempts/ceo-problem-general/code/verify_exact_ceo_sumrate.py` (exits with status `0`):
1. **Exact rational certificate (Claim 1, Case 3):** All 18 subintervals covering $r \in \{3, 5, 7, 9, 11, 13, 15, 17\}$ are verified using exact Python `fractions.Fraction` arithmetic (zero floating-point error).
2. **Analytic constants (Claim 1, Case 2):** Verifies $(4/5)^{18} < 1/30$ in exact `Fraction` arithmetic, Region 1 coefficient $0.6 - (\ln 2)^2 = 0.119547 > 0.119$, and Region 2 margin at $r = 18$ ($+0.012695 > 0$).
3. **Scalar dense grid check:** Confirms $\Phi(y, r) \ge 2$ and $\beta_r(t) \le 2(1 - \alpha_r(t))$ across $r \in [1, 200]$ and 4,000 grid points in $y, t$ (minimum gaps $+2.82 \times 10^{-9}$ and $0.0$).
4. **Multi-atom stress tests (Claims 2–3):**
   - Power-Sum Inequality tested on 5,000 random multi-atom ($k \in \{2, 3, 6, 10\}$) mean-zero pairs for $q \in \{2, 4, 6, 8, 12, 20\}$: 0 violations.
   - Separable Bias Inequality tested on 3,500 random multi-atom pairs across 7 symmetric and asymmetric $(\rho_1, \rho_2)$ pairs: 0 violations (minimum slack $+4.10 \times 10^{-5}$).
5. **End-to-end operational proof chain (Claim 4):** Verified every intermediate identity and inequality (decomposition via $X^n$, Fano, $X^{-i}$-conditioned single-letterization, exact bias formula for $I(Y_{j,i}; M_j \mid X_i, X^{-i})$, MAP advantage bound, Separable Bias step, Jensen step, and final sum-rate bound) on 150 explicit blocklength-$n$ ($n \in \{2, 3, 4\}$) deterministic CEO codes (random partitions, weight quantizers, parity/majority encoders) across both symmetric (including $p = 0.25, 0.35, 0.42 > p_*$) and asymmetric channels: all 150 passed to $10^{-11}$ (minimum final slack $0.0$).
6. **Lean 4 formalization:** Not yet formalized in Lean 4; the frozen statement `InfoTheory.Problems.CeoProblemGeneral.Statement` also includes the strictly asymmetric individual-rate tradeoff ($p_1 < p_2$, $R_1 + \mu R_2$ with $\mu \in (0, 1)$), which remains open (see What Remains Open).

## Novelty Check

We searched the literature via web search across *IEEE Trans. Inf. Theory*, *IEEE Trans. Commun.*, and arXiv (including Berger–Zhang–Viswanathan 1996, Wagner–Anantharam 2008, El Gamal–Kim 2011, Courtade–Weissman 2014, He et al. 2016, Nangir et al. 2018, and all six prior attempts in `attempts/ceo-problem-general/`).
- The exact operational sum-rate distortion function $R_{\mathrm{sum}}^*(p_1, p_2, D) = 1 - h_2(\frac{D - p_1}{1 - 2p_1})$ for the two-agent binary symmetric CEO problem under Hamming distortion — and the complete resolution of the full 2D symmetric operational rate-distortion region for all $p \in (0, 1/2)$ and $D \in [p, 1/2]$ — was previously open. Prior repo attempts proved the Berger–Tung inner sum rate (`2026-12-01`, `2026-12-03-codex-wave-ceo.md`), partial operational tightness on the log-loss regime $p < p_*$ near $D = 1/2$ (`2026-11-26`, `2026-12-03-codex-wave-ceo.md`), and asymmetric MGL decoupling on $[D_{\mathrm{MGL}}(p_1, p_2), 1/2]$ (`2026-11-26`).
- The Two-Variable Power-Sum Inequality $\mathbb{E}[|S_1|^{2m}] + \mathbb{E}[|S_2|^{2m}] \ge (\mathbb{E}[|S_1 + S_2|])^{2m}$ for independent mean-zero random variables has sharp constant $1$ (unlike Marcinkiewicz–Zygmund / Rosenthal bounds, which bound $\mathbb{E}[|S_1 + S_2|^q]$ rather than $(\mathbb{E}[|S_1 + S_2|])^q$ and carry growing constants) and was not found in our search.
- Note that `2026-12-03-codex-attack-ceo.md` Claim 3 showed that the classical Berger–Tung outer bound is strictly below $1$ at $D = p$ for $p > 0.2525$; our Claim 4 (and Claim 6) proves that the operational sum rate is nevertheless $1$ for all $p \in (0, 1/2)$, demonstrating that the Wagner–Anantharam $X^{-i}$-conditioned outer bound strictly improves upon the classical Berger–Tung outer bound for the binary symmetric Hamming CEO problem as well as the erasure CEO problem.

## Dead Ends

1. **Single-rectangle KL bound at intermediate distortion:** Before discovering the $X^{-i}$-conditioned Wagner–Anantharam decomposition, we tested whether a single rectangle $A \times B \subseteq \{0, 1\}^n \times \{0, 1\}^n$ under $Q = \mathrm{DSBS}(q)^{\otimes n}$ with conditional overlap $\frac{1}{n}\mathbb{E}[\mathrm{wt}(Y_1^n \wedge Y_2^n) \mid A \times B] \le \delta$ satisfies $-\frac{1}{n} \log_2 Q(A \times B) \ge R_{\text{1-agent}}(p, D)$. **Obstruction:** Already at $n = 1$, product-tilted distributions $P(y_1, y_2) \propto f(y_1) g(y_2) Q(y_1, y_2)$ strictly beat $R_{\text{1-agent}}(p, D)$ at intermediate $D$ (e.g., by $0.0454$ bits at $p = 0.2$, $\kappa = 3.35$), because a single rectangle drops the global mean-zero constraint on the posterior biases.
2. **Multi-letter Fourier degree-$\ge 3$ bounding via Chang / Level-$k$ inequalities:** Expressing $1 - 2D = \frac{1}{n}\sum_{i, m_1, m_2} |\mathbb{E}_X[X_i (T_{\rho_1}\mathbf{1}_{A_{m_1}})(X) (T_{\rho_2}\mathbf{1}_{B_{m_2}})(X)]|$ separates the degree-$1$ Berger–Tung term from higher odd-degree interactions. **Obstruction:** Bounding the degree-$3$ cross-term $\sum_{j \ne i} a_{m_1}(\{j\}) b_{m_2}(\{i, j\})$ via Level-1 and Level-2 inequalities against $\mu(A_{m_1})\mu(B_{m_2})$ loses an extra factor of $n$ (because aligned Hamming balls have $\langle T_\rho \mathbf{1}_A, T_\rho \mathbf{1}_B \rangle \gg \mu(A)\mu(B)$).
3. **Weighted-rate extension $R_1 + \mu R_2$ for $\mu \in (0, 1)$ when $p_1 < p_2$:** Applying the same decomposition to $n(R_1 + \mu R_2) \ge I(X^n; M_1, M_2) - (1 - \mu) I(X^n; M_2) + I(Y_1^n; M_1 \mid X^n) + \mu I(Y_2^n; M_2 \mid X^n)$ introduces the negative term $-(1 - \mu) I(X^n; M_2)$, which requires upper-bounding $I(X^n; M_2)$ jointly with the decoding constraint. Even in the noiseless limit $p_1 \to 0^+$, this is the open one-helper lossy source coding problem for DSBS under Hamming distortion.
4. **Attempting to prove Claim 1 via the quadratic Taylor bound $u^{1/r} \le 1 - \frac{1-u}{r} - \frac{1}{2r}(1 - \frac{1}{r})(1-u)^2$ or the trapezoid bound $1 + v + \dots + v^{r-1} \le r\frac{1 + v^{r-1}}{2}$:** Both fail for large $r$ near $u \approx 1/2$ (yielding $1.883$ and $1.961 < 2$ at $r = 200$) because $1 - u \approx 1/2$ is not small and the logarithmic mean $\frac{1-u}{\ln(1/u)}$ is strictly smaller than the arithmetic mean $\frac{1+u}{2}$. Switching to the exact logarithm $L(y) = \frac{\ln(1+y)}{y}$ and its convexity tangent at $y = 1$ eliminated the obstruction for all $r \ge 18$.

## What Remains Open

1. **Asymmetric individual-rate tradeoff ($0 < p_1 < p_2 < 1/2$, $D \in (p_1, 1/2)$, $0 < R_2 < 1$, $R_1 < R_{\text{1-agent}}(p_1, D)$):** Claim 4 resolves the sum-rate face $R_1 + R_2$ (and all weighted faces $R_1 + \mu R_2$ for $\mu \ge 1$) for all $p_1 < p_2$, while `2026-12-03-codex-wave-ceo.md` Claim 3 resolves the full 2D region at $D = p_1$. Resolving the full `InfoTheory.Problems.CeoProblemGeneral.Statement` now reduces entirely to determining whether Berger–Tung is tight for the strictly asymmetric helper regime $R_1 + \mu R_2$ with $\mu \in (0, 1)$ and $D \in (p_1, 1/2)$ (a noisy generalization of the open one-helper lossy DSBS problem).
2. **Real exponents $q \in (2, 19) \setminus 2\mathbb{Z}$ in Claim 2:** Claim 1 was proved for $r = 1$, odd integers $r \in \{3, \dots, 17\}$, and all real $r \ge 18$, which suffices for every even integer $q = 2m \ge 2$ (and all real $q \ge 19$). Numerical evidence indicates $\Phi(y, r) \ge 2$ for all real $r \ge 1$, so the Power-Sum Inequality likely holds for every real $q \ge 2$ (and in fact numerics suggest $q > 1$ for $M(q) \le 1$, though $\beta_r \le 2(1-\alpha_r)$ fails for $r < 1$).
3. **Lean 4 formalization of Claims 1–5:** Every step of Claims 1–5 (including the symmetric slice of `CeoProblemGeneral.Statement` and the exact sum-rate theorem for all $0 < p_1 \le p_2 < 1/2$) is completely elementary and self-contained, making it an ideal candidate for a formal Lean 4 proof in `lean/InfoTheory/PaperProofs/` and a standalone *IEEE Trans. Inf. Theory* manuscript.

## References

- Prior attempts consulted:
  - `attempts/ceo-problem-general/2026-11-26-gemini-4-neon.md`
  - `attempts/ceo-problem-general/2026-11-28-claude-opus-5-5-statement-text-audit.md`
  - `attempts/ceo-problem-general/2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`
  - `attempts/ceo-problem-general/2026-12-02-codex-open-network.md`
  - `attempts/ceo-problem-general/2026-12-03-codex-wave-ceo.md`
  - `attempts/ceo-problem-general/2026-12-03-codex-attack-ceo.md`
- T. Berger, Z. Zhang, and H. Viswanathan, "The CEO problem," *IEEE Trans. Inf. Theory*, vol. 42, no. 3, pp. 887–902, 1996.
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source coding," *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008.
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss," *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 740–761, 2014.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Section 12.4.
- X. He, X. Zhou, P. Komulainen, M. Juntti, and T. Matsumoto, "A lower bound analysis of Hamming distortion for a binary CEO problem with joint source-channel coding," *IEEE Trans. Commun.*, vol. 64, no. 1, pp. 343–353, 2016.
- M. Nangir, R. Asvadi, M. Ahmadian-Attari, and J. Chen, "Analysis and code design for the binary CEO problem under logarithmic loss," *IEEE Trans. Commun.*, vol. 66, no. 12, pp. 6003–6014, 2018.
