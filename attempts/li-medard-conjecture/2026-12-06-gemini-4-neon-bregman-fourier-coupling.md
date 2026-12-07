---
problem: li-medard-conjecture
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We introduce a **Bregman–Fourier coupling method** that couples the noisy posterior $T_\rho f(X)$ pointwise to the dictator-level target $s(X) = \frac{1 + \rho(2f(X)-1)}{2} \in \{\alpha, 1-\alpha\}$ and reduces $\Phi$-stability directly to the Walsh–Fourier weights $W_k(2f-1)$ via a single closed-form scalar test. We prove that this criterion is **exact (necessary and sufficient)** among all quadratic spectral certificates in $(g, T_\rho g)$, and we derive four unconditional, completely elementary, computer-free theorems with explicit dimension-free spectral deficits and dictator rigidity:

1. **One-sided Li–Médard extension for all $q \in [2, 3]$** and all $\alpha \in (0, 1/2)$, $n \ge 1$ (with $q = 3$ sharp for degree-2 spectral certificates and gap $\ge \frac{1}{4}\rho^2(1-\rho) W_{\ge 2}(2f-1)$).
2. **Symmetrized Li–Médard / $k$-player NICD for all $q \in [2, 5]$** and all $\alpha \in (0, 1/2)$, $n \ge 1$ — including **4-player and 5-player symmetric NICD** via the exact quartic spectral bound $(2\rho^2 + \rho^4) - \mathbb{E}[2(T_\rho g)^2 + (T_\rho g)^4] \ge \rho^2(1-\rho)^2 W_{\ge 2}(g)$ (with $q = 5$ sharp for degree-2 spectral certificates).
3. **One-sided Li–Médard for $q \in (1, 2)$** (the frozen conjecture's regime) on the exact closed-form region $q(x^{q-1} - 1) \ge (q - 1)(x - 1)$ where $x = (1-\alpha)/\alpha$ (e.g., $\rho \le 3/5$ at $q = 3/2$, $\rho \le 0.919499$ at $q = 7/4$, $\rho \le 0.998856$ at $q = 1.9$), plus full-$\rho$ coverage for degree-$\le 2$ functions (all $q \in (1, 2]$) and degree-$\le 3$ functions (all $q \in [3/2, 2]$).
4. **Balanced Courtade–Kumar** for all $\rho \le \rho_{\mathrm{CK}} \approx 0.46149125$ ($\alpha \ge 0.26925437$, in particular $\rho \le 23/50$), plus a pure Rolle-theorem cubic Hermite interpolation on $(2, 3)$ requiring neither Laguerre's rule nor strict positivity of $T_\rho f$.

None of these results uses hypercontractivity, reverse hypercontractivity, computer-assisted box decompositions, or the unrefereed external preprints (Yu 2026, OpenAI 2026).

## Approach

Prior attempts in this repository (`2026-11-28-claude-opus-5-5-yu-verification.md`, `2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md`, `2026-12-03-codex-wave-li-medard.md`, `2026-12-03-codex-attack-li-medard.md`) established that Lei Yu's arXiv:2611.00868v1 proof of the frozen Li–Médard statement relies on two heavy ingredients: reverse hypercontractivity plus CAS scalar certificates for $\rho \le 0.543$, and OpenAI's 651k-box interval-arithmetic Hellinger Proposition 3.5 for $\rho \ge \sqrt{184}/25 \approx 0.5426$. Meanwhile, `2026-12-04-codex-scheduled.md` proved that the mean and second moment $\mathbb{E}[(T_\rho f)^2]$ alone cannot imply the one-sided inequality for $q \in (1, 2)$.

Here we ask what becomes provable when one retains **both** degree-2 Fourier observables simultaneously — the noise stability $\mathbb{E}[g \cdot T_\rho g] = \sum_{k \ge 1} \rho^k W_k(g)$ **and** the second moment $\mathbb{E}[(T_\rho g)^2] = \sum_{k \ge 1} \rho^{2k} W_k(g)$ — by coupling $t(X) := T_\rho f(X) \in [0, 1]$ pointwise to the two-valued target $s(X) := \frac{1 + \rho g(X)}{2} \in \{\alpha, 1-\alpha\}$, where $g = 2f - 1 \in \{-1, 1\}$. Because $g$ is $\{-1, 1\}$-valued, $\Phi'(s(X))$ is an *exact* affine function of $g(X)$, so the linear Bregman term $-\mathbb{E}[\Phi'(s)(t - s)]$ evaluates *exactly* to $\frac{\Phi'(b)-\Phi'(p)}{4}\sum_{k \ge 2} (\rho - \rho^k) W_k(g)$, while the quadratic remainder $\mathbb{E}[(t - s)^2]$ evaluates *exactly* to $\frac{1}{4}\sum_{k \ge 2} (\rho - \rho^k)^2 W_k(g)$. Bounding the pointwise Bregman quotient $Q_\Phi(s, t)$ produces an immediate spectral inequality and turns out to be *exact* among all degree-2 spectral certificates in $(g, T_\rho g)$.

Throughout, $X \sim \mathrm{Uniform}(\{0,1\}^n)$, $\alpha \in (0, 1/2)$ is the BSC crossover probability, $\rho = 1 - 2\alpha \in (0, 1)$, $p := \alpha = \frac{1-\rho}{2}$, $b := 1 - \alpha = \frac{1+\rho}{2}$, $f : \{0,1\}^n \to \{0,1\}$ is balanced ($\mathbb{E}[f] = 1/2$), $g := 2f - 1 : \{0,1\}^n \to \{-1, 1\}$ has $\mathbb{E}[g] = 0$ and $g^2 \equiv 1$, $W_k(g) := \sum_{|S|=k} \hat{g}(S)^2$ is the level-$k$ Walsh–Fourier weight ($\sum_{k \ge 1} W_k(g) = 1$, $W_0(g) = 0$), and $W_{\ge 2}(g) := \sum_{k \ge 2} W_k(g) = 1 - W_1(g)$. Write $M_\Phi(\rho) := \frac{\Phi(p) + \Phi(b)}{2}$ and $M_q(\rho) := \frac{p^q + b^q}{2}$.

## Claims

1. **[proved]** *(Master Bregman–Fourier Coupling Theorem and Exact Optimality.)* Let $\Phi : [0, 1] \to \mathbb{R}$ be continuous on $[0, 1]$ and differentiable at $p, b$, and set
   $$Q_\Phi(s, t) := \frac{\Phi(t) - \Phi(s) - \Phi'(s)(t - s)}{(t - s)^2} \quad (t \neq s), \qquad M_\Phi^*(\rho) := \sup_{\substack{s \in \{p, b\} \\ t \in [0, 1],\, t \neq s}} Q_\Phi(s, t).$$
   - **(a) Spectral lower bound.** If $M_\Phi^*(\rho) < \infty$, then for every $n \ge 1$ and every balanced Boolean $f : \{0,1\}^n \to \{0,1\}$ with $g = 2f - 1$,
     $$M_\Phi(\rho) - \mathbb{E}[\Phi(T_\rho f)] \;\ge\; \frac{1}{4}\sum_{k \ge 2} (\rho - \rho^k)\Big[\big(\Phi'(b) - \Phi'(p)\big) - M_\Phi^*(\rho)(\rho - \rho^k)\Big] W_k(g).$$
     Whenever $\Phi'(b) - \Phi'(p) > 0$ and $\Phi'(b) - \Phi'(p) \ge \rho\, M_\Phi^*(\rho)$, every term $k \ge 2$ has a strictly positive coefficient, so $\mathbb{E}[\Phi(T_\rho f)] \le M_\Phi(\rho)$ with equality if and only if $f$ is a dictator or anti-dictator.
   - **(b) Exact optimality among degree-2 spectral certificates.** Suppose $\Phi$ is convex on $[0, 1]$ and differentiable at $p, b$. Then there exists a quadratic polynomial $H(g, u) = c_0 + c_1 g + c_2 u + \beta_1 g u + \beta_2 u^2$ satisfying both (i) $\Phi(\frac{1+u}{2}) \le H(g, u)$ for all $(g, u) \in \{-1, 1\} \times [-1, 1]$ and (ii) $c_0 + \beta_1 \rho^k + \beta_2 \rho^{2k} \le M_\Phi(\rho)$ for all integers $k \ge 1$ **if and only if** $\Phi'(b) - \Phi'(p) \ge \rho\, M_\Phi^*(\rho)$.

2. **[proved]** *(Unconditional One-Sided Li–Médard Inequality for All $q \in [2, 3]$.)* For every $n \ge 1$, every $\alpha \in (0, 1/2)$, every $q \in [2, 3]$, and every balanced Boolean $f : \{0,1\}^n \to \{0,1\}$ with $g = 2f - 1$,
   $$\frac{\alpha^q + (1-\alpha)^q}{2} - \mathbb{E}\big[(T_\rho f)^q\big] \;\ge\; \frac{q(q-1)}{8}\,\rho^2(1-\rho)\Big((1-\alpha)^{q-2} + \alpha^{q-2} - \big(1 - \tfrac{2}{3}\alpha\big)^{q-2}\Big) W_{\ge 2}(g) \;\ge\; 0,$$
   with equality if and only if $f$ is a signed dictator. At $q = 3$, this sharpens to
   $$\frac{\alpha^3 + (1-\alpha)^3}{2} - \mathbb{E}\big[(T_\rho f)^3\big] \;\ge\; \frac{1}{4}\,\rho^2(1-\rho)\, W_{\ge 2}(g).$$
   Moreover, $q = 3$ is the exact upper threshold for uniform-in-$\rho$ degree-2 spectral certificates of one-sided $t^q$: for every $q > 3$, $\lim_{\rho \to 1^-} \frac{q(b^{q-1} - p^{q-1})}{\rho\, M_{t^q}^*(\rho)} = \frac{2}{q - 1} < 1$.

3. **[proved]** *(Unconditional Symmetrized Li–Médard / $k$-Player NICD Inequality for All $q \in [2, 5]$.)* For every $n \ge 1$, every $\alpha \in (0, 1/2)$, every $q \in [2, 5]$, and every balanced Boolean $f : \{0,1\}^n \to \{0,1\}$ with $g = 2f - 1$,
   $$\alpha^q + (1-\alpha)^q - \mathbb{E}\big[(T_\rho f)^q + (1 - T_\rho f)^q\big] \;\ge\; c_{\mathrm{sym}}(q, \rho)\, W_{\ge 2}(g) \;\ge\; 0,$$
   with equality if and only if $f$ is a signed dictator, where $c_{\mathrm{sym}}(q, \rho) > 0$ is given explicitly in Details §3. At the integer NICD orders $q = 4$ and $q = 5$:
   - **(4-player symmetric NICD):** $\alpha^4 + (1-\alpha)^4 - \mathbb{E}[(T_\rho f)^4 + (1 - T_\rho f)^4] \ge \frac{1}{8}\rho^2(1-\rho)(5 + 3\rho)\, W_{\ge 2}(g)$.
   - **(Quartic spectral theorem and 5-player symmetric NICD):**
     $$(2\rho^2 + \rho^4) - \mathbb{E}\big[2(T_\rho g)^2 + (T_\rho g)^4\big] \;\ge\; \rho^2(1-\rho)^2\, W_{\ge 2}(g),$$
     and hence $\alpha^5 + (1-\alpha)^5 - \mathbb{E}[(T_\rho f)^5 + (1 - T_\rho f)^5] \ge \frac{5}{16}\rho^2(1-\rho)^2\, W_{\ge 2}(g)$.
   Moreover, $q = 5$ is the exact upper threshold for uniform-in-$\rho$ degree-2 spectral certificates of symmetrized $t^q + (1-t)^q$: for every $q > 5$, $\lim_{\rho \to 1^-} \frac{2q(b^{q-1} - p^{q-1})}{\rho\, M_{\mathrm{sym}, q}^*(\rho)} = \frac{4}{q - 1} < 1$.

4. **[proved]** *(Elementary One-Sided Li–Médard Theorem for $q \in (1, 2)$ and Low-Degree Coverage.)* Let $q \in (1, 2)$ and $x := \frac{1-\alpha}{\alpha} = \frac{1+\rho}{1-\rho} > 1$.
   - **(a) Dimension-free closed-form region.** The equation $q(x^{q-1} - 1) = (q-1)(x - 1)$ has a unique solution $x_*(q) \in (q^{\frac{1}{2-q}}, \infty)$, strictly increasing in $q$. Setting $\rho_*(q) := \frac{x_*(q) - 1}{x_*(q) + 1}$ (in particular $\rho_*(3/2) = 3/5$, $\rho_*(7/4) \approx 0.919499$, $\rho_*(1.9) \approx 0.998856$), the frozen one-sided Li–Médard inequality holds for every $n \ge 1$, every $\rho \in (0, \rho_*(q)]$, and every balanced Boolean $f$, with strict inequality for non-dictators and explicit spectral gap from Claim 1(a). By Claim 1(b), $\rho \le \rho_*(q)$ is the exact domain of degree-2 spectral certificates for one-sided $t^q$ ($1 < q < 2$).
   - **(b) Fixed-degree coverage.** For any balanced Boolean $f$ of Fourier degree $\le d$ (in particular any balanced function on $n \le d$ bits), the one-sided Li–Médard inequality holds at $(\alpha, q)$ whenever $q(b^{q-1} - p^{q-1}) \ge (q - 1) p^{q-2} \rho(1 - \rho^{d-1})$. In particular, this holds unconditionally for **all** $\alpha \in (0, 1/2)$ and **all** $q \in (1, 2]$ when $d \le 2$, and for **all** $\alpha \in (0, 1/2)$ and **all** $q \in [3/2, 2]$ when $d \le 3$.

5. **[proved]** *(Elementary Balanced Courtade–Kumar and Symmetrized Concave-Order Bounds.)*
   - **(a) Balanced Courtade–Kumar.** The equation $2 p^2 \ln\frac{1-p}{p} + (1 - 2p)\ln(1 - p) = 0$ has a unique root $p_{\mathrm{CK}} \in (0, 1/2)$ ($p_{\mathrm{CK}} \approx 0.26925437$, $\rho_{\mathrm{CK}} := 1 - 2p_{\mathrm{CK}} \approx 0.46149125$; in particular $\rho_{\mathrm{CK}} > 23/50$). For every $n \ge 1$, every $\rho \in (0, \rho_{\mathrm{CK}}]$, and every balanced Boolean $f$,
     $$\mathbb{E}[h(T_\rho f)] - h(\alpha) \;\ge\; \frac{1}{4\ln 2}\sum_{k \ge 2} (\rho - \rho^k)\left[2\ln\frac{1-\alpha}{\alpha} - \frac{-\ln(1-\alpha)}{\alpha^2}(\rho - \rho^k)\right] W_k(g) \;\ge\; 0,$$
     and $\rho \le \rho_{\mathrm{CK}}$ is the exact domain of degree-2 spectral certificates for $\Phi_{\mathrm{CK}}(t) = t\ln t + (1-t)\ln(1-t)$.
   - **(b) Symmetrized concave orders.** For $q \in (q_0, 1)$, where $q_0 \approx 0.60669638$ is the unique root in $(0, 1)$ of $q(1-q)2^{1-q} = 2^{1-q} - 1$, Claim 1 yields an explicit correlation interval $(0, \rho_{\mathrm{sym}}(q)]$ (e.g., $\rho \le 0.326323$ at $q = 7/8$) on which $\mathbb{E}[(T_\rho f)^q + (1 - T_\rho f)^q] \ge \alpha^q + (1-\alpha)^q$.

6. **[proved]** *(Pure Rolle-Theorem Cubic Hermite Transfer on $[2, 3]$.)* Fix $p \in (0, 1/2)$ and $q \in (2, 3)$. The unique cubic polynomial $P(t) = u_0 + u_1 t + u_2 t^2 + u_3 t^3$ satisfying $P(p) = p^q$, $P'(p) = q p^{q-1}$, $P(b) = b^q$, $P'(b) = q b^{q-1}$ satisfies $u_0 > 0$, $u_1 < 0$, $u_2 > 0$, $u_3 > 0$, and $P(t) - t^q \ge c\,\mathrm{dist}(t, \{p, b\})^2$ on $[0, 1]$ for a constant $c = c(p, q) > 0$. Consequently, every $[0, 1]$-valued random variable $V$ with $\mathbb{E}[V] = 1/2$ obeys
   $$M_q(\rho) - \mathbb{E}[V^q] \;\ge\; u_2\big(M_2(\rho) - \mathbb{E}[V^2]\big) + u_3\big(M_3(\rho) - \mathbb{E}[V^3]\big) + c\,\mathbb{E}\big[\mathrm{dist}(V, \{p, b\})^2\big].$$
   The proof uses only Rolle's theorem (four differentiations) and requires neither Laguerre's rule of signs nor strict positivity of $V$.

## Details

### 1. Proof of Claim 1 (Master Bregman–Fourier Coupling and Exact Optimality)

**(a) Spectral lower bound.** Fix a balanced $f : \{0,1\}^n \to \{0,1\}$, let $g = 2f - 1 \in \{-1, 1\}$, $u := T_\rho g \in [-1, 1]$, $t := T_\rho f = \frac{1 + u}{2} \in [0, 1]$, and $s := \frac{1 + \rho g}{2} \in \{p, b\}$. Define $\Delta_\rho := \rho g - u$, so that $t - s = -\frac{1}{2}\Delta_\rho$. Since $f$ is balanced, $\Pr(g = 1) = \Pr(g = -1) = 1/2$, whence $\mathbb{E}[\Phi(s)] = \frac{\Phi(b) + \Phi(p)}{2} = M_\Phi(\rho)$ and $\mathbb{E}[\Delta_\rho] = \rho\mathbb{E}[g] - \mathbb{E}[u] = 0$.

By definition of $Q_\Phi$ and $M_\Phi^*(\rho)$, for every $x \in \{0, 1\}^n$,
$$\Phi(s(x)) - \Phi(t(x)) = -\Phi'(s(x))\big(t(x) - s(x)\big) - Q_\Phi\big(s(x), t(x)\big)\big(t(x) - s(x)\big)^2 \;\ge\; -\Phi'(s(x))\big(t(x) - s(x)\big) - M_\Phi^*(\rho)\big(t(x) - s(x)\big)^2,$$
with equality when $t(x) = s(x)$. Because $g \in \{-1, 1\}$, we have the exact representation
$$\Phi'(s) = \frac{\Phi'(b) + \Phi'(p)}{2} + \frac{\Phi'(b) - \Phi'(p)}{2}\,g.$$
Multiplying by $-(t - s) = \frac{1}{2}\Delta_\rho$, taking expectations, and using $\mathbb{E}[\Delta_\rho] = 0$ and $g^2 = 1$ gives
$$-\mathbb{E}\big[\Phi'(s)(t - s)\big] = \frac{\Phi'(b) - \Phi'(p)}{4}\,\mathbb{E}[g \Delta_\rho] = \frac{\Phi'(b) - \Phi'(p)}{4}\,\mathbb{E}[\rho - g u].$$
Expanding $g = \sum_{|S| \ge 1} \hat{g}(S)\chi_S$ and $u = T_\rho g = \sum_{|S| \ge 1} \rho^{|S|}\hat{g}(S)\chi_S$ in the Walsh basis, Parseval's identity yields
$$\mathbb{E}[\rho - g u] = \sum_{k \ge 1} (\rho - \rho^k) W_k(g) = \sum_{k \ge 2} (\rho - \rho^k) W_k(g),$$
$$\mathbb{E}\big[(t - s)^2\big] = \frac{1}{4}\mathbb{E}\big[(\rho g - u)^2\big] = \frac{1}{4}\sum_{k \ge 1} (\rho - \rho^k)^2 W_k(g) = \frac{1}{4}\sum_{k \ge 2} (\rho - \rho^k)^2 W_k(g).$$
Combining these two identities proves the spectral lower bound in Claim 1(a).

If $\Phi'(b) - \Phi'(p) > 0$ and $\Phi'(b) - \Phi'(p) \ge \rho M_\Phi^*(\rho)$, then for every finite $k \ge 2$ we have $0 < \rho - \rho^k < \rho$. If $M_\Phi^*(\rho) > 0$ then $(\Phi'(b)-\Phi'(p)) - M_\Phi^*(\rho)(\rho - \rho^k) \ge M_\Phi^*(\rho)\rho^k > 0$; if $M_\Phi^*(\rho) \le 0$ then the bracket is at least $\Phi'(b) - \Phi'(p) > 0$. Thus every $k \ge 2$ carries a strictly positive coefficient. Hence $M_\Phi(\rho) - \mathbb{E}[\Phi(T_\rho f)] = 0$ forces $W_{\ge 2}(g) = 0$, so $g$ is a linear form $\sum_i c_i x_i$ with $g^2 \equiv 1$, which implies $c_i c_j = 0$ for all $i \neq j$ and $\sum_i c_i^2 = 1$, i.e., $g = \pm x_i$ (a signed dictator).

**(b) Exact optimality among degree-2 spectral certificates.** Suppose $\Phi$ is convex on $[0, 1]$ and differentiable at $p, b$, so $M_\Phi^*(\rho) \ge 0$ and $D_\Phi(\rho) := \frac{\Phi'(b) - \Phi'(p)}{4} \ge 0$.

- *Sufficiency:* If $\Phi'(b) - \Phi'(p) \ge \rho M_\Phi^*(\rho)$, set $\beta_2 := \frac{1}{4} M_\Phi^*(\rho) \ge 0$, $\beta_1 := D_\Phi(\rho) - 2\rho\beta_2$, $c_2 := \frac{\Phi'(b)+\Phi'(p)}{4}$, $c_1 := \frac{\Phi(b)-\Phi(p)}{2} - \rho c_2$, and $c_0 := M_\Phi(\rho) - \beta_1\rho - \beta_2\rho^2$. Then $H(g, \rho g) = \Phi(s)$ and $H(g, u) - \Phi(s) = \Phi'(s)(t - s) + 4\beta_2 (t - s)^2$, so (i) holds by definition of $M_\Phi^*(\rho)$, while $M_\Phi(\rho) - (c_0 + \beta_1 \rho^k + \beta_2 \rho^{2k}) = (\rho - \rho^k)\big[D_\Phi(\rho) - \beta_2(\rho - \rho^k)\big] \ge 0$ for all $k \ge 1$, establishing (ii).
- *Necessity:* Conversely, let $H(g, u) = c_0 + c_1 g + c_2 u + \beta_1 g u + \beta_2 u^2$ satisfy (i) and (ii). Setting $k = 1$ in (ii) gives $c_0 + \beta_1 \rho + \beta_2 \rho^2 \le M_\Phi(\rho)$, whereas averaging (i) at $(1, \rho)$ and $(-1, -\rho)$ gives $M_\Phi(\rho) = \frac{\Phi(b)+\Phi(p)}{2} \le \frac{H(1, \rho) + H(-1, -\rho)}{2} = c_0 + \beta_1 \rho + \beta_2 \rho^2$. Therefore $H(1, \rho) = \Phi(b)$ and $H(-1, -\rho) = \Phi(p)$. Since $u \mapsto H(\pm 1, u) - \Phi(\frac{1+u}{2})$ is nonnegative on $[-1, 1]$ and vanishes at the interior points $u = \pm \rho \in (-1, 1)$, differentiability of $\Phi$ at $p, b$ forces $\partial_u H(1, \rho) = \frac{1}{2}\Phi'(b)$ and $\partial_u H(-1, -\rho) = \frac{1}{2}\Phi'(p)$. Solving these four linear equations uniquely expresses $c_0, c_1, c_2, \beta_1$ in terms of $\beta_2$ by the exact formulas above, giving
  $$H(g, u) - \Phi\Big(\frac{1+u}{2}\Big) = (t - s)^2\big(4\beta_2 - Q_\Phi(s, t)\big),$$
  $$M_\Phi(\rho) - (c_0 + \beta_1 \rho^k + \beta_2 \rho^{2k}) = (\rho - \rho^k)\big[D_\Phi(\rho) - \beta_2(\rho - \rho^k)\big].$$
  Condition (i) is therefore equivalent to $4\beta_2 \ge M_\Phi^*(\rho)$ (which forces $\beta_2 \ge 0$ since $M_\Phi^*(\rho) \ge 0$). Condition (ii) for all $k \ge 2$ is equivalent to $D_\Phi(\rho) \ge \beta_2 \sup_{k \ge 2}(\rho - \rho^k) = \beta_2 \rho$, i.e., $4\beta_2 \le \frac{\Phi'(b)-\Phi'(p)}{\rho}$. Such a $\beta_2$ exists if and only if $\rho M_\Phi^*(\rho) \le \Phi'(b) - \Phi'(p)$. $\square$

---

### 2. Proof of Claim 2 (One-Sided Li–Médard for $q \in [2, 3]$)

Take $\Phi_q(t) = t^q$ with $q \in [2, 3]$, and put $\gamma := q - 2 \in [0, 1]$. By Taylor's theorem with integral remainder, for every $s \in \{p, b\}$ and $t \in [0, 1]$,
$$Q_{\Phi_q}(s, t) = \int_0^1 (1-\theta)\,\Phi_q''\big((1-\theta)s + \theta t\big)\,d\theta = q(q-1)\int_0^1 (1-\theta)\big((1-\theta)s + \theta t\big)^\gamma\,d\theta.$$
Because $\gamma \ge 0$, $u \mapsto u^\gamma$ is nondecreasing on $[0, 1]$, so $(1-\theta)s + \theta t \le (1-\theta)b + \theta = b + \theta p$ pointwise on $[0, 1]$. Thus
$$M_{\Phi_q}^*(\rho) = Q_{\Phi_q}(b, 1) = q(q-1)\int_0^1 (1-\theta)(b + \theta p)^\gamma\,d\theta.$$
On the other hand, since $b - p = \rho$,
$$\Phi_q'(b) - \Phi_q'(p) = q(b^{q-1} - p^{q-1}) = q(q-1)\rho\int_0^1 \big((1-\theta)b + \theta p\big)^\gamma\,d\theta.$$
Since $\gamma \in [0, 1]$, the function $u \mapsto u^\gamma$ is concave on $[0, \infty)$:
1. By concavity inside the first integral, $((1-\theta)b + \theta p)^\gamma \ge (1-\theta)b^\gamma + \theta p^\gamma$, so
   $$\int_0^1 \big((1-\theta)b + \theta p\big)^\gamma\,d\theta \;\ge\; \frac{b^\gamma + p^\gamma}{2}.$$
2. Applying Jensen's inequality to the concave function $u^\gamma$ with respect to the probability density $2(1-\theta)\,d\theta$ on $[0, 1]$ (whose mean of $b + \theta p$ is $b + \frac{p}{3} = 1 - \frac{2}{3}p$),
   $$\int_0^1 (1-\theta)(b + \theta p)^\gamma\,d\theta \;\le\; \frac{1}{2}\left(1 - \frac{2}{3}p\right)^\gamma.$$
Subtracting gives
$$\Phi_q'(b) - \Phi_q'(p) - \rho\, M_{\Phi_q}^*(\rho) \;\ge\; \frac{q(q-1)\rho}{2}\Big(b^\gamma + p^\gamma - \big(1 - \tfrac{2}{3}p\big)^\gamma\Big).$$
Because $u \mapsto u^\gamma$ is subadditive for $\gamma \in [0, 1]$, $b^\gamma + p^\gamma \ge (b + p)^\gamma = 1$, which is strictly greater than $(1 - \frac{2}{3}p)^\gamma$ for $\gamma \in (0, 1]$, and at $\gamma = 0$ we have $b^0 + p^0 - 1 = 1 > 0$. Applying Claim 1(a) with $\rho - \rho^k \le \rho$ inside the bracket and $\rho - \rho^k \ge \rho(1-\rho)$ outside gives the claimed uniform lower bound.

**Sharp $q = 3$ bound.** At $q = 3$, the exact identity $t^3 - s^3 - 3s^2(t-s) = (t-s)^2(t + 2s)$ yields $Q_{\Phi_3}(s, t) = t + 2s \le 1 + 2b = 2 + \rho$, while $\Phi_3'(b) - \Phi_3'(p) = 3(b^2 - p^2) = 3\rho$. Hence Claim 1(a) gives
$$M_3(\rho) - \mathbb{E}[(T_\rho f)^3] \;\ge\; \frac{1}{4}\sum_{k \ge 2} \rho^2(1 - \rho^{k-1})\Big[(1-\rho) + (2+\rho)\rho^{k-1}\Big] W_k(g).$$
For fixed $\rho \in (0, 1)$, the function $h(\tau) := (1-\tau)\big[(1-\rho) + (2+\rho)\tau\big]$ is concave in $\tau$ (quadratic coefficient $-(2+\rho) < 0$). Its infimum on $\tau = \rho^{k-1} \in (0, \rho]$ is therefore $\min\{h(0), h(\rho)\} = \min\{1-\rho, 1-\rho^3\} = 1-\rho$, yielding $M_3(\rho) - \mathbb{E}[(T_\rho f)^3] \ge \frac{1}{4}\rho^2(1-\rho) W_{\ge 2}(g)$.

**Sharpness of $q = 3$.** For any $q > 3$, $u \mapsto u^{q-2}$ is strictly increasing on $[0, 1]$, so $M_{\Phi_q}^*(\rho) = Q_{\Phi_q}(b, 1) = \frac{1 - b^q - q b^{q-1} p}{p^2}$. As $\rho \to 1^-$ ($p \to 0^+$, $b \to 1^-$), $\Phi_q'(b) - \Phi_q'(p) \to q$ while $Q_{\Phi_q}(b, 1) \to \frac{1}{2}\Phi_q''(1) = \frac{q(q-1)}{2}$, so the ratio approaches $\frac{2}{q-1} < 1$. By Claim 1(b), no degree-2 spectral certificate exists for $q > 3$ at $\rho$ close to $1$. $\square$

---

### 3. Proof of Claim 3 (Symmetrized Li–Médard / $k$-Player NICD for $q \in [2, 5]$)

Let $\Phi_{\mathrm{sym}, q}(t) := t^q + (1-t)^q$, so $M_{\Phi_{\mathrm{sym}, q}}(\rho) = p^q + b^q$ and $\Phi_{\mathrm{sym}, q}'(b) - \Phi_{\mathrm{sym}, q}'(p) = 2q(b^{q-1} - p^{q-1})$.

**Range $q \in [2, 3]$.** Summing Claim 2 applied to $f$ and to the balanced complement $1 - f$ (whose signed version $-g$ has the same Fourier weights $W_k(-g) = W_k(g)$) gives the inequality with $c_{\mathrm{sym}}(q, \rho) = \frac{q(q-1)}{4}\rho^2(1-\rho)\big(b^{q-2} + p^{q-2} - (1 - \frac{2}{3}p)^{q-2}\big) > 0$.

**Range $q \in [3, 5]$.** Put $\gamma := q - 2 \in [1, 3]$. By symmetry $Q_{\Phi_{\mathrm{sym}, q}}(p, t) = Q_{\Phi_{\mathrm{sym}, q}}(b, 1-t)$, so $M_{\Phi_{\mathrm{sym}, q}}^*(\rho) = \sup_{t \in [0, 1]} Q_{\Phi_{\mathrm{sym}, q}}(b, t)$, where
$$Q_{\Phi_{\mathrm{sym}, q}}(b, t) = q(q-1)\int_0^1 (1-\theta)\Big[\big((1-\theta)b + \theta t\big)^\gamma + \big((1-\theta)p + \theta(1-t)\big)^\gamma\Big]\,d\theta.$$
Because $\gamma \ge 1$, $u \mapsto u^\gamma$ is convex on $[0, 1]$. Thus $t \mapsto Q_{\Phi_{\mathrm{sym}, q}}(b, t)$ is convex on $[0, 1]$ and attains its maximum at an endpoint $t \in \{0, 1\}$. For every $\theta \in [0, 1]$, the pair $\big(1 - (1-\theta)p,\, (1-\theta)p\big)$ at $t = 1$ majorizes the pair $\big(1 - (1-\theta)b,\, (1-\theta)b\big)$ at $t = 0$ (equal sum $1$ and $p < b$), so convexity of $u^\gamma$ gives $Q_{\Phi_{\mathrm{sym}, q}}(b, 1) \ge Q_{\Phi_{\mathrm{sym}, q}}(b, 0)$. Hence $M_{\Phi_{\mathrm{sym}, q}}^*(\rho) = Q_{\Phi_{\mathrm{sym}, q}}(b, 1)$.

Now write $\Phi_{\mathrm{sym}, q}'(b) - \Phi_{\mathrm{sym}, q}'(p) - \rho\, Q_{\Phi_{\mathrm{sym}, q}}(b, 1) = q(q-1)\rho\, F(\gamma, p)$, where
$$F(\gamma, p) := \frac{2}{1 - 2p}\int_p^{1-p} x^\gamma\,dx - \int_0^1 u\big[(1 - u p)^\gamma + (u p)^\gamma\big]\,du = \int_0^1 x^\gamma\,d\nu_p(x),$$
after substituting $u = 1-\theta$ and changing variables $x = up$ and $x = 1 - up$ in the second integral. Here $\nu_p$ is the signed measure on $[0, 1]$ with density
$$\frac{d\nu_p}{dx} = \begin{cases} -x / p^2, & x \in [0, p), \\ 2 / (1 - 2p), & x \in [p, b], \\ -(1 - x) / p^2, & x \in (b, 1]. \end{cases}$$
Direct evaluation of the polynomials at $\gamma = 0$ and $\gamma = 3$ gives
$$\int_0^1 1\,d\nu_p(x) = 2 - \frac{1}{2} - \frac{1}{2} = 1,$$
$$\int_0^1 x^3\,d\nu_p(x) = \frac{2(b^4 - p^4)}{4(1 - 2p)} - \frac{p^3}{5} - \frac{1}{p^2}\left(\frac{1 - b^4}{4} - \frac{1 - b^5}{5}\right) = \left(\frac{1}{2} - p + p^2\right) - \left(\frac{1}{2} - p + \frac{3}{4}p^2\right) = \frac{p^2}{4}.$$
For any $\gamma \in [1, 3]$, the map $y \mapsto y^{\gamma/3}$ is concave on $[0, 1]$. Let $L(y) := A + B y$ be its secant line through $y_1 = p^3$ and $y_2 = b^3$:
$$B(\gamma, p) := \frac{b^\gamma - p^\gamma}{b^3 - p^3} > 0, \qquad A(\gamma, p) := p^\gamma - B(\gamma, p) p^3 = \frac{p^\gamma b^\gamma\big(b^{3-\gamma} - p^{3-\gamma}\big)}{b^3 - p^3} \ge 0.$$
By concavity of $y \mapsto y^{\gamma/3}$, we have $x^\gamma \ge A + B x^3$ for $x \in [p, b]$ (where $d\nu_p \ge 0$) and $x^\gamma \le A + B x^3$ for $x \in [0, p) \cup (b, 1]$ (where $d\nu_p \le 0$). Therefore $(x^\gamma - A - B x^3)\,d\nu_p(x) \ge 0$ everywhere on $[0, 1]$, and integrating yields
$$F(\gamma, p) \;\ge\; A(\gamma, p)\int_0^1 1\,d\nu_p + B(\gamma, p)\int_0^1 x^3\,d\nu_p = A(\gamma, p) + \frac{p^2}{4} B(\gamma, p) > 0.$$
Inserting this bound into Claim 1(a) gives Claim 3 for all $q \in [3, 5]$ with $c_{\mathrm{sym}}(q, \rho) = \frac{q(q-1)}{4}\rho^2(1-\rho)\big(A(q-2, \alpha) + \frac{\alpha^2}{4} B(q-2, \alpha)\big) > 0$.

**Exact quartic spectral theorem ($q = 5$) and $q = 4$.** In terms of $u = 2t - 1 = T_\rho g$ and $v = \rho g \in \{-\rho, +\rho\}$ ($v^2 = \rho^2$),
$$t^4 + (1-t)^4 = \frac{1 + 6 u^2 + u^4}{8}, \qquad t^5 + (1-t)^5 = \frac{1 + 10 u^2 + 5 u^4}{16} = \frac{1 + 5(2 u^2 + u^4)}{16}.$$
For any $c \ge 0$, the exact polynomial identity
$$(c v^2 + v^4) - (c u^2 + u^4) = -(2c v + 4 v^3)(u - v) - (u - v)^2(c + u^2 + 2 u v + 3 v^2)$$
together with $|u| \le 1$, $|v| = \rho$ (so $c + u^2 + 2 u v + 3 v^2 \le c + 1 + 2\rho + 3\rho^2$) and $-\mathbb{E}[(2cv + 4v^3)(u - v)] = (2c\rho + 4\rho^3)\mathbb{E}[g\Delta_\rho]$ yields
$$(c\rho^2 + \rho^4) - \mathbb{E}[c u^2 + u^4] \;\ge\; \sum_{k \ge 2} (\rho - \rho^k)\Big[(2c\rho + 4\rho^3) - (c + 1 + 2\rho + 3\rho^2)(\rho - \rho^k)\Big] W_k(g).$$
Setting $c = 2$ and $\tau = \rho^{k-1} \in (0, \rho]$, the factor multiplying $\rho^2 W_k(g)$ is $(1-\tau)\big[(1-\rho)^2 + (3 + 2\rho + 3\rho^2)\tau\big]$, which is concave in $\tau$ and hence minimized on $[0, \rho]$ at $\tau = 0$, giving $(1-\rho)^2$. This proves $(2\rho^2 + \rho^4) - \mathbb{E}[2u^2 + u^4] \ge \rho^2(1-\rho)^2 W_{\ge 2}(g)$ and the $q = 5$ gap $\frac{5}{16}\rho^2(1-\rho)^2 W_{\ge 2}(g)$. For $q = 4$, decomposing $6u^2 + u^4 = 4u^2 + (2u^2 + u^4)$ and adding Parseval's $4(\rho^2 - \mathbb{E}[u^2]) \ge 4\rho^2(1-\rho^2) W_{\ge 2}(g)$ gives $\frac{1}{8}\rho^2\big(4(1-\rho^2) + (1-\rho)^2\big) W_{\ge 2}(g) = \frac{1}{8}\rho^2(1-\rho)(5 + 3\rho) W_{\ge 2}(g)$.

**Sharpness of $q = 5$.** For any $q > 5$, $M_{\Phi_{\mathrm{sym}, q}}^*(\rho) = Q_{\Phi_{\mathrm{sym}, q}}(b, 1) \to \frac{1}{2}\Phi_{\mathrm{sym}, q}''(1) = \frac{q(q-1)}{2}$ as $\rho \to 1^-$, while $\Phi_{\mathrm{sym}, q}'(b) - \Phi_{\mathrm{sym}, q}'(p) \to 2q$, so the ratio tends to $\frac{4}{q-1} < 1$. By Claim 1(b), no degree-2 spectral certificate exists for $q > 5$ near $\rho = 1$. $\square$

---

### 4. Proof of Claim 4 (One-Sided $q \in (1, 2)$ Region and Fixed-Degree Coverage)

**(a) Dimension-free region.** Let $q \in (1, 2)$. Since $q - 2 \in (-1, 0)$, the map $u \mapsto u^{q-2}$ is strictly decreasing on $(0, 1]$. For every $s \in \{p, b\}$ and $t \in [0, 1]$, we have $(1-\theta)s + \theta t \ge (1-\theta)p$, so the integral remainder formula gives
$$Q_{\Phi_q}(s, t) = q(q-1)\int_0^1 (1-\theta)\big((1-\theta)s + \theta t\big)^{q-2}\,d\theta \;\le\; q(q-1) p^{q-2}\int_0^1 (1-\theta)^{q-1}\,d\theta = (q-1) p^{q-2} = Q_{\Phi_q}(p, 0).$$
Hence $M_{\Phi_q}^*(\rho) = (q-1) p^{q-2}$ exactly. Substituting $x = b / p = \frac{1+\rho}{1-\rho} > 1$ (so $\rho / p = x - 1$), the condition $\Phi_q'(b) - \Phi_q'(p) \ge \rho\, M_{\Phi_q}^*(\rho)$ divides by $p^{q-1} > 0$ to become
$$g_q(x) := q(x^{q-1} - 1) - (q-1)(x - 1) \;\ge\; 0.$$
Now $g_q(1) = 0$ and $g_q'(x) = (q-1)(q x^{q-2} - 1)$, which is strictly positive on $[1, q^{\frac{1}{2-q}})$ and strictly negative on $(q^{\frac{1}{2-q}}, \infty)$, with $\lim_{x \to \infty} g_q(x) = -\infty$. Hence $g_q$ has a unique root $x_*(q) > q^{\frac{1}{2-q}} > 1$, with $g_q(x) \ge 0$ iff $x \in (1, x_*(q)]$. Furthermore, for fixed $x > 1$, $q \mapsto q \frac{x^{q-1}-1}{q-1} = q \int_0^1 x^{(q-1)t}\ln x\,dt$ is strictly increasing on $(1, 2)$, so $x_*(q)$ and $\rho_*(q)$ are strictly increasing in $q$. At $q = 3/2$, $g_{3/2}(x) = \frac{3}{2}(\sqrt{x}-1) - \frac{1}{2}(x-1) = \frac{1}{2}(\sqrt{x}-1)(2-\sqrt{x})$, giving $x_*(3/2) = 4$ and $\rho_*(3/2) = 3/5$ ($\alpha = 1/5$). Claim 1(a)-(b) then yields both the inequality with spectral gap and exactness of $\rho \le \rho_*(q)$.

**(b) Fixed-degree coverage.** If $f$ has Fourier degree $\le d$, then $W_k(g) = 0$ for all $k > d$, and $\max_{2 \le k \le d} (\rho - \rho^k) = \rho(1 - \rho^{d-1})$. By Claim 1(a) and $M_{\Phi_q}^*(\rho) = (q-1) p^{q-2}$, the bracket is nonnegative for all $2 \le k \le d$ whenever
$$q(b^{q-1} - p^{q-1}) \;\ge\; (q-1) p^{q-2} \rho(1 - \rho^{d-1}).$$
- **Case $d = 2$:** Here $\rho(1 - \rho) = 2\rho p$, so dividing by $(q-1)p^{q-1}$ and setting $x = b/p > 1$ (where $2\rho = \frac{2(x-1)}{x+1}$) gives the equivalent inequality $q \frac{x^{q-1} - 1}{(q-1)(x-1)} \ge \frac{2}{x+1}$. Since $u \mapsto u^{q-2}$ is convex on $(0, \infty)$ for $q \in (1, 2)$, Jensen's inequality on $[1, x]$ gives $\frac{x^{q-1}-1}{(q-1)(x-1)} = \frac{1}{x-1}\int_1^x u^{q-2}\,du \ge \big(\frac{x+1}{2}\big)^{q-2}$. Multiplying by $q\frac{x+1}{2}$ yields $q\big(\frac{x+1}{2}\big)^{q-1} > q > 1$, proving the inequality for all $\alpha \in (0, 1/2)$ and all $q \in (1, 2]$.
- **Case $d = 3$, $q \in [3/2, 2]$:** By the monotonicity of $q \mapsto q\frac{x^{q-1}-1}{q-1}$ established in (a), it suffices to check $q = 3/2$. At $q = 3/2$ and $d = 3$, using $b - p = \rho$ and $1 - \rho^2 = 4pb$, the condition reduces to $3 \ge 4 p b (\sqrt{b/p} + 1) = 4(b^{3/2} p^{1/2} + b p)$. By AM–GM applied to $(b/3, b/3, b/3, p)$ with sum $1$, $b^3 p \le \frac{27}{256}$, so $b^{3/2} p^{1/2} \le \frac{3\sqrt{3}}{16}$; also $b p \le \frac{1}{4}$. Hence $4(b^{3/2} p^{1/2} + b p) \le \frac{3\sqrt{3}}{4} + 1 < 3$ (since $(\frac{3\sqrt{3}}{4})^2 = \frac{27}{16} < 4 = 2^2$). Thus the one-sided inequality holds for all $\alpha \in (0, 1/2)$ and all $q \in [3/2, 2]$ whenever $\deg(f) \le 3$. $\square$

---

### 5. Proof of Claim 5 (Balanced Courtade–Kumar and Symmetrized Concave Orders)

**(a) Balanced Courtade–Kumar.** Set $\Phi_{\mathrm{CK}}(t) := t\ln t + (1-t)\ln(1-t) = -(\ln 2)\, h(t)$, so $\Phi_{\mathrm{CK}}'(b) - \Phi_{\mathrm{CK}}'(p) = 2\ln\frac{b}{p}$ and $\Phi_{\mathrm{CK}}''(u) = \frac{1}{u(1-u)}$. Since $\Phi_{\mathrm{CK}}''$ is strictly convex on $(0, 1)$, symmetric around $1/2$, and strictly increasing in $|u - 1/2|$, the integral representation $Q_{\Phi_{\mathrm{CK}}}(b, t) = \int_0^1 (1-\theta)\Phi_{\mathrm{CK}}''((1-\theta)b + \theta t)\,d\theta$ is strictly convex in $t \in [0, 1]$, hence maximized at $t \in \{0, 1\}$. For every $\theta \in (0, 1)$, $1 - (1-\theta)p - \frac{1}{2} = \frac{1}{2} - (1-\theta)p > |(1-\theta)b - \frac{1}{2}|$ (verified in both cases $(1-\theta)b \ge 1/2$ and $(1-\theta)b < 1/2$ using $p < b$ and $p + b = 1$). Therefore $M_{\Phi_{\mathrm{CK}}}^*(\rho) = Q_{\Phi_{\mathrm{CK}}}(b, 1) = \frac{-\ln b}{p^2}$.

Thus Claim 1(a)-(b) gives the exact condition $\tilde{h}(p) := 2\ln\frac{1-p}{p} + \frac{1-2p}{p^2}\ln(1-p) \ge 0$. Differentiating yields
$$\tilde{h}'(p) = \frac{u(p)}{p^3(1-p)}, \qquad u(p) := 2(1-p)^2\big(-\ln(1-p)\big) - p.$$
Now $u(0) = 0$, $u'(p) = 1 - 2p + 4(1-p)\ln(1-p)$ with $u'(0) = 1 > 0$, $u(1/2) = \frac{\ln 2 - 1}{2} < 0$, and $u''(p) = -6 - 4\ln(1-p) \le -6 + 4\ln 2 < 0$ on $[0, 1/2]$. Hence $u$ is strictly concave on $[0, 1/2]$ and changes sign exactly once, from $+$ to $-$, at some $p_0 \in (0, 1/2)$. Therefore $\tilde{h}$ strictly increases from $\tilde{h}(0^+) = -\infty$ to $\tilde{h}(p_0)$ and strictly decreases from $\tilde{h}(p_0)$ to $\tilde{h}(1/2) = 0$, implying $\tilde{h}(p_0) > 0$ and a unique root $p_{\mathrm{CK}} \in (0, p_0)$ with $\tilde{h}(p) > 0$ on $(p_{\mathrm{CK}}, 1/2)$. Certified atanh-series rational arithmetic in `code/bregman_fourier_verify.py` verifies $\tilde{h}(27/100) > 0$ (i.e., $\rho = 23/50 < \rho_{\mathrm{CK}}$) and $p_{\mathrm{CK}} \in (0.269254, 0.2692545)$, so $\rho_{\mathrm{CK}} \in (0.461491, 0.461492)$.

**(b) Symmetrized concave orders.** For $q \in (0, 1)$, take the convex function $\Phi(t) := -(t^q + (1-t)^q)$, whose second derivative $\Phi''(u) = q(1-q)(u^{q-2} + (1-u)^{q-2})$ is again strictly convex, symmetric around $1/2$, and strictly increasing in $|u - 1/2|$. By the identical majorization argument, $M_\Phi^*(\rho) = Q_\Phi(b, 1) = \frac{(1-q)p^q + b^q + q p b^{q-1} - 1}{p^2}$, while $\Phi'(b) - \Phi'(p) = 2q(p^{q-1} - b^{q-1})$. As $\rho \to 0^+$, $\frac{\Phi'(b)-\Phi'(p)}{\rho} \to 2q(1-q)2^{2-q}$ and $M_\Phi^*(\rho) \to 4(2^{1-q} - 1)$, whose ratio exceeds $1$ iff $q(1-q)2^{1-q} > 2^{1-q} - 1$. The difference $\psi(q) := 2^{1-q}(q - q^2 - 1) + 1$ has $\psi(0) = -1$, $\psi(1) = 0$, and $\psi'(q) = 2^{1-q}\big(1 - 2q + (\ln 2)(q^2 - q + 1)\big)$, which is positive on $(0, 1/2]$ and switches sign once on $(1/2, 1)$ (since $\psi'(1) = \ln 2 - 1 < 0$), yielding a unique root $q_0 \in (0, 1)$ ($q_0 \approx 0.60669638$) above which Claim 1(a) holds on a nonempty interval $(0, \rho_{\mathrm{sym}}(q)]$. $\square$

---

### 6. Proof of Claim 6 (Pure Rolle-Theorem Cubic Hermite Transfer on $[2, 3]$)

Let $p \in (0, 1/2)$, $b = 1 - p$, and $q \in (2, 3)$. The Hermite interpolation system for $P(t) = u_0 + u_1 t + u_2 t^2 + u_3 t^3$ matching $t^q$ and its derivative at $p$ and $b$ is uniquely solvable because its Vandermonde–Hermite determinant is $(b - p)^4 > 0$. Set $R(t) := P(t) - t^q$ on $[0, \infty)$. Then $R(p) = R'(p) = R(b) = R'(b) = 0$, and for every $t > 0$,
$$R^{(4)}(t) = -q(q-1)(q-2)(q-3)\, t^{q-4} > 0.$$
Applying Rolle's theorem three times:
1. $R(p) = R(b) = 0$ gives $c_1 \in (p, b)$ with $R'(c_1) = 0$. Thus $R'$ vanishes at $p < c_1 < b$.
2. Applying Rolle to $R'$ on $[p, c_1]$ and $[c_1, b]$ gives $d_1 \in (p, c_1)$ and $d_2 \in (c_1, b)$ with $R''(d_1) = R''(d_2) = 0$.
3. Applying Rolle to $R''$ on $[d_1, d_2]$ gives $e_1 \in (d_1, d_2)$ with $R'''(e_1) = 0$.

Since $R^{(4)} > 0$ on $(0, \infty)$, $R'''$ is strictly increasing on $(0, \infty)$, so $e_1$ is its unique zero, with $R''' < 0$ on $(0, e_1)$ and $R''' > 0$ on $(e_1, \infty)$. Tracing signs back:
- $R'''(e_1) = 6 u_3 - q(q-1)(q-2) e_1^{q-3} = 0 \implies u_3 > 0$.
- $R''$ strictly decreases on $(0, e_1)$ and strictly increases on $(e_1, \infty)$ with zeros $d_1 < e_1 < d_2$, so $R'' > 0$ on $(0, d_1) \cup (d_2, \infty)$ and $R'' < 0$ on $(d_1, d_2)$. In particular, $2 u_2 = R''(0^+) > 0$ (since $q > 2$), $R''(p) > 0$, and $R''(b) > 0$.
- $R'$ strictly increases on $(0, d_1)$, strictly decreases on $(d_1, d_2)$, and strictly increases on $(d_2, \infty)$ with zeros $p < c_1 < b$ (where $p < d_1 < c_1 < d_2 < b$). Thus $R' < 0$ on $(0, p) \cup (c_1, b)$ and $R' > 0$ on $(p, c_1) \cup (b, \infty)$, so $u_1 = R'(0^+) < R'(p) = 0$.
- Consequently $R$ strictly decreases on $(0, p)$, strictly increases on $(p, c_1)$, strictly decreases on $(c_1, b)$, and strictly increases on $(b, \infty)$, with $R(p) = R(b) = 0$. Thus $R(t) > 0$ for all $t \in [0, \infty) \setminus \{p, b\}$ and $u_0 = R(0) > 0$.

Since $R''(p) > 0$ and $R''(b) > 0$, the ratio $R(t)/\mathrm{dist}(t, \{p, b\})^2$ extends continuously to a strictly positive function on $[0, 1]$, attaining a minimum $c = c(p, q) > 0$. Taking expectations of $R(V) \ge c\,\mathrm{dist}(V, \{p, b\})^2$ for any $[0, 1]$-valued mean-$1/2$ random variable $V$ and subtracting $\frac{R(p) + R(b)}{2} = 0$ cancels $u_0$ and $u_1$ and proves Claim 6. $\square$

## Verification

All exact algebraic identities, certified rational bounds, and exhaustive/large-$n$ hypercube checks are implemented in the standalone script `attempts/li-medard-conjecture/code/bregman_fourier_verify.py` (Python stdlib + NumPy; exits with status `0`). Specifically:

1. **Exact rational arithmetic (`fractions.Fraction`):** Verified the $q = 3$ Bregman factorization, the $q = 4$ and $q = 5$ symmetrized polynomial identities, the quartic Bregman factorization, the exact moments $\int_0^1 x^\gamma\,d\nu_p$ for $\gamma \in \{0, 1, 2, 3\}$, the exact $q = 3/2$ threshold $\rho_*(3/2) = 3/5$, the $d = 3, q = 3/2$ AM–GM inequality $27/16 < 4$, and a certified atanh-series rational enclosure proving $\rho_{\mathrm{CK}} \in (0.461491, 0.461492)$ (in particular $\rho = 23/50 < \rho_{\mathrm{CK}}$).
2. **Exhaustive hypercube verification ($n \in \{2, 3, 4\}$, all 12,946 balanced functions):** Verified the Parseval identities for $\mathbb{E}[g\Delta_\rho]$ and $\mathbb{E}[\Delta_\rho^2]$ and every explicit spectral lower bound in Claims 1–5 across $\rho \in \{0.05, 0.2, 0.45, 0.6, 0.75, 0.9, 0.97\}$ to within $10^{-12}$.
3. **Higher dimensions ($n \in \{5, 6, 7, 8\}$):** Verified Claims 2, 3, and 4 on $\mathrm{Maj}_3$, $\mathrm{Maj}_5$, $\mathrm{Maj}_7$, asymmetric subcube-plus-scattered functions, and random balanced functions via exact fast Walsh–Hadamard $T_\rho$.
4. **Rolle–Hermite and asymptotic sharpness checks:** Verified $u_0 > 0, u_1 < 0, u_2 > 0, u_3 > 0$, $R \ge 0$, $R''(p) > 0$, $R''(b) > 0$ on a $(q, p)$ grid, the $\rho \to 1^-$ ratios $\frac{2}{q-1}$ ($q > 3$) and $\frac{4}{q-1}$ ($q > 5$), and $q_0 \approx 0.60669638$.

## Dead Ends

1. **Naive $L^3$-norm dimension induction (two-point profile inequality).** Attempting to prove $\mathbb{E}[(T_\rho f)^3] \le M_3(\rho)$ by induction on $n$ via $\mathbb{E}[(T_\rho f)^3] = \frac{1+3\rho^2}{8}(\mathbb{E}[u^3] + \mathbb{E}[v^3]) + \frac{3(1-\rho^2)}{8}\mathbb{E}[u^2 v + u v^2]$ and Hölder's inequality $\mathbb{E}[u^2 v] \le \|u\|_3^2 \|v\|_3$ requires a profile $\psi : [0, 1] \to [0, 1]$ with $\psi(0) = 0$, $\psi(1) = 1$, and $(\psi^{1+2\rho^2})'' \le 0$. By concavity of $\psi^{1+2\rho^2}$, any such profile satisfies $\psi(1/2)^3 \ge 2^{-3/(1+2\rho^2)}$, which strictly exceeds $M_3(\rho) = (1+3\rho^2)/8$ for every $\rho \in (0, 1)$ (e.g., $0.25$ vs. $0.21875$ at $\rho = 1/2$). This exact obstruction shows why a scalar $L^3$-profile induction cannot capture dictator optimality without Fourier information.
2. **Extending the degree-2 spectral certificate beyond $q = 3$ (one-sided), $q = 5$ (symmetrized), or $\rho_*(q)$ ($1 < q < 2$).** Claim 1(b) proves rigorously that these three boundaries are *not* artifacts of loose estimation: they are the exact feasibility boundary of *all* quadratic spectral certificates in $(g, T_\rho g)$. Pushing beyond them — for example, to one-sided $q \in (1, 2)$ at $\rho > \rho_*(q)$, to one-sided $q = 4$, or to symmetrized $q \in \{6, 7, 8, 9\}$ — genuinely requires information beyond the two degree-2 observables $(\mathbb{E}[g T_\rho g], \mathbb{E}[(T_\rho g)^2])$, such as hypercontractivity, reverse hypercontractivity, or asymmetric Hellinger induction.
3. **Pure $L^q$-remainder bound for $1 < q < 2$.** For $q \in (1, 2)$, the Bregman remainder satisfies the $\rho$-independent bound $t^q - s^q - q s^{q-1}(t-s) \le |t-s|^q$ for all $s, t \ge 0$, avoiding the $p^{q-2}$ blowup as $p \to 0$. However, bounding $\mathbb{E}[|t-s|^q] \le \mathbb{E}[(t-s)^2]^{q/2}$ yields $W_{\ge 2}^{q/2}$ rather than $W_{\ge 2}$, which dominates the linear gain $\Theta(W_{\ge 2})$ near dictators ($W_{\ge 2} \to 0$).

## Novelty Check

We searched the literature via web queries and checked all nine prior attempts in `attempts/li-medard-conjecture/`:

- **Mossel & O'Donnell (2005)** proved dictator optimality for $k = 2, 3$ symmetric NICD (via Parseval) and showed $\mathrm{Maj}_3$ beats dictators at $k = 10$ (numerically, the threshold is $q \approx 9.8614$ at $\rho \approx 0.50$).
- **Li & Médard (2018/2021)** posed Conjecture 4.4 for one-sided $q \in [1, 2]$.
- **Barnes & Özgür (2020)** proved equivalence of balanced Courtade–Kumar and symmetrized Li–Médard via Laguerre's rule.
- **Yu (2021/2023, arXiv:2104.08740, *PTRF*)** studied general $\Phi$-stability using FKN-type improvements and optimization bounds, partially addressing Mossel–O'Donnell ($\alpha > 2$), Li–Médard ($1 < \alpha < 2$), and Courtade–Kumar ($\alpha = 1$).
- **Yu (2024/2026, arXiv:2410.10147, *Ann. Appl. Probab.*)** proved local optimality and computer-assisted global ranges for symmetrized $q \in [1.36, 2)$ and balanced Courtade–Kumar ($\rho \le 0.914$).
- **Yu (2026, arXiv:2611.00868v1)** proved one-sided $7/8$-stability (hence one-sided $q \in (1, 2)$) via reverse hypercontractivity + CAS checks ($\rho \le 0.543$) and OpenAI's Prop. 3.5 ($\rho \ge 0.5426$).
- **Prior repository attempts:** `2026-12-02-codex-open-entropy.md` established two-contact Hermite transfer from concave $a \in (0, 1)$ to $q \in (1, 2)$; `2026-12-03-codex-wave-li-medard.md` and `2026-12-03-codex-attack-li-medard.md` independently re-checked Yu's CAS bounds and extracted quantitative $7/8$-moment deficits; `2026-12-04-codex-scheduled.md` proved the failure of mean+second-moment relaxations and the sharp local near-dictator asymptotic remainder; `2026-12-06-claude-opus-5-5-small-n-exhaustive.md` gave numerical checks for $n \le 6$.

**What is new here (to the best of our search):**
1. The unified **Bregman–Fourier coupling inequality** (Claim 1(a)) together with its **exact necessary-and-sufficient optimality theorem** among all degree-2 spectral certificates in $(g, T_\rho g)$ (Claim 1(b)).
2. The completely elementary, computer-free, 6-line proofs with explicit spectral deficits of: (i) **one-sided dictator optimality for all $q \in [2, 3]$** (Claim 2), (ii) **symmetrized dictator optimality / NICD for all $q \in [2, 5]$** via the secant-concavity measure proof and the exact quartic inequality $(2\rho^2 + \rho^4) - \mathbb{E}[2(T_\rho g)^2 + (T_\rho g)^4] \ge \rho^2(1-\rho)^2 W_{\ge 2}(g)$ (Claim 3), (iii) the closed-form one-sided $q \in (1, 2)$ region $\rho \le \rho_*(q)$ and fixed-degree $d \le 2, 3$ theorems (Claim 4), and (iv) the 5-line balanced Courtade–Kumar proof up to $\rho_{\mathrm{CK}} \approx 0.46149125$ (Claim 5).
3. The pure Rolle-theorem cubic Hermite transfer on $[2, 3]$ avoiding Laguerre's rule (Claim 6).

We did not have full-text access to the journal version of Yu (2023, *PTRF*, arXiv:2104.08740) to verify whether $q \in [2, 5]$ symmetric NICD or $q \in [2, 3]$ one-sided stability already appeared there by another method; our novelty claim rests on the elementary Bregman–Fourier coupling proof, the explicit dimension-free spectral deficits, the exact degree-2 certificate characterization, and the closed-form $q \in (1, 2)$ and Courtade–Kumar regions.

## What Remains Open

1. **Full Lean 4 formalization of `InfoTheory.Problems.LiMedardConjecture.Statement`:** No kernel-verified Lean proof exists for the full frozen statement ($1 < q \le 2$, all $\alpha \in (0, 1/2)$). Note, however, that Claims 1–4 here are completely elementary (requiring only Walsh–Fourier Parseval for `noiseOp` and elementary real calculus), making them ideal candidates for standalone Lean 4 certificates covering $q \in [2, 3]$, symmetrized $q \in [2, 5]$, and the $q \in (1, 2)$ region $\rho \le \rho_*(q)$ without hypercontractivity or interval arithmetic.
2. **Computer-free proof of one-sided Li–Médard for $q \in (1, 2)$ beyond $\rho_*(q)$:** Especially near $\rho \to 1^-$ and $q \to 1^+$, where Claim 1(b) proves that degree-2 spectral certificates necessarily fail and higher-order / asymmetric Hellinger structure is indispensable.
3. **Exact upper critical exponent above $q = 3$ (one-sided) and $q = 5$ (symmetrized):** Exhaustive checks ($n \le 4$) and local search ($n \le 8$) find no balanced violation below the $\mathrm{Maj}_3$ threshold $q \approx 9.8614$ (at $\rho \approx 0.50$). Resolving Mossel–O'Donnell's remaining integer orders $k \in \{6, 7, 8, 9\}$ (and one-sided $q \in (3, 9]$) remains wide open.
4. **Concave orders $q \in [1/2, 7/8)$:** For $q < 1/2$, odd majorities $\mathrm{Maj}_{2k+1}$ beat dictators as $\alpha \to 0^+$ (since the $\alpha^q$ coefficient scales as $\pi^{-1/2} k^{q-1/2} \to 0 < 1/2$), while $q \in [1/2, 7/8)$ (including Hellinger order $1/2$ for one-sided stability) remains open.

## References

- J. Li and M. Médard, "Boolean functions: Noise stability, non-interactive correlation distillation, and mutual information," *IEEE Trans. Inf. Theory*, 67(2):778–789, 2021 (arXiv:1801.04462), Conjecture 4.4.
- E. Mossel and R. O'Donnell, "Coin flipping from a cosmic source: On error correction of truly random bits," *Random Struct. Algorithms*, 26(4):418–436, 2005.
- T. A. Courtade and G. R. Kumar, "Which Boolean functions maximize mutual information on noisy inputs?" *IEEE Trans. Inf. Theory*, 60(8):4515–4525, 2014.
- L. P. Barnes and A. Özgür, "The Courtade–Kumar most informative Boolean function conjecture and a symmetrized Li–Médard conjecture are equivalent," *Proc. IEEE ISIT*, 2020 (arXiv:2004.01277).
- L. Yu, "On the $\Phi$-stability and related conjectures," *Probab. Theory Relat. Fields*, 2023 (arXiv:2104.08740).
- L. Yu, "Local optimality of dictator functions with applications to Courtade–Kumar and Li–Médard conjectures," *Ann. Appl. Probab.*, 36(6):4842–4880, 2026 (arXiv:2410.10147v5).
- L. Yu, "Noise stability on the hypercube: Order $7/8$," arXiv:2611.00868v1, Oct 2026.
- OpenAI, "Hellinger contraction with arbitrary Boolean output bias," manuscript, Sep 2026.
- Prior attempts consulted:
  - `attempts/li-medard-conjecture/2026-11-27-antigravity-resolution-survey.md`
  - `attempts/li-medard-conjecture/2026-11-28-claude-opus-5-5-yu-verification.md`
  - `attempts/li-medard-conjecture/2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md`
  - `attempts/li-medard-conjecture/2026-12-02-codex-open-entropy.md`
  - `attempts/li-medard-conjecture/2026-12-03-codex-attack-li-medard.md`
  - `attempts/li-medard-conjecture/2026-12-03-codex-wave-li-medard.md`
  - `attempts/li-medard-conjecture/2026-12-04-codex-scheduled.md`
  - `attempts/li-medard-conjecture/2026-12-05-sol-lit-audit.md`
  - `attempts/li-medard-conjecture/2026-12-06-claude-opus-5-5-small-n-exhaustive.md`
- Verification script: `attempts/li-medard-conjecture/code/bregman_fourier_verify.py`.
