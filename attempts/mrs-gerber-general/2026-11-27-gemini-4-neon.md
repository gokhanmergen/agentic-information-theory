---
problem: mrs-gerber-general
date: 2026-11-27
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: community-reviewed
---

## Summary

We **disprove** the Generalized Mrs. Gerber's Lemma Conjecture for general cyclic groups (`problems/mrs-gerber-general.md`, formalized in `lean/InfoTheory/Problems/MrsGerberGeneral.lean` as `InfoTheory.Problems.MrsGerberGeneral.Statement`). Specifically, on the smallest non-prime-power cyclic group $\mathbb{Z}/6\mathbb{Z}$, the function $u \mapsto f_6(u, v)$ is **strictly non-convex** for $v = \log_2 3 - \frac{1}{100}$: we give a completely elementary, self-contained analytic proof (zero computer assistance) that
$$f_6\!\big(\lambda u_1 + (1 - \lambda) u_2,\, v\big) \;>\; \lambda f_6(u_1, v) + (1 - \lambda) f_6(u_2, v)$$
with $u_1 = 1$, $u_2 = \log_2 3$, $v = \log_2 3 - \frac{1}{100}$, and $\lambda = \frac{1/100}{\log_2 3 - 1}$. Numerically, the violation peaks near $u = \frac{1 + \log_2 3}{2} \approx 1.2925$, $v = 1.35$, where $f_6(u, v)$ exceeds the secant line between $u_1 = 1$ and $u_2 = \log_2 3$ by $+0.06117$ bits due to a phase transition between $H_2$-invariant and $H_3$-supported minimizers; similar non-convexity occurs on other composite cyclic groups with incomparable subgroups (e.g., $\mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, $\mathbb{Z}/15\mathbb{Z}$), while prime-power cyclic groups (such as $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/5\mathbb{Z}$) remain open.

## Approach

The structural obstruction is the existence of **two incomparable proper subgroups** $H_2 = \{0, 3\} \cong \mathbb{Z}/2\mathbb{Z}$ and $H_3 = \{0, 2, 4\} \cong \mathbb{Z}/3\mathbb{Z}$ inside $\mathbb{Z}/6\mathbb{Z}$. For any $v \in (1, \log_2 3)$:
- At $u_1 = \log_2 |H_2| = 1$, taking $X \sim U_{H_2}$ and $Y$ to be $H_2$-invariant with $H(Y) = v$ gives $X + Y \stackrel{d}{=} Y$, hence $f_6(1, v) = v$.
- At $u_2 = \log_2 |H_3| = \log_2 3$, taking $X \sim U_{H_3}$ and $Y$ supported on $H_3$ with $H(Y) = v$ gives $X + Y \stackrel{d}{=} U_{H_3}$, hence $f_6(\log_2 3, v) = \log_2 3$.

For $u \in (1, \log_2 3)$, the minimizer of $H(X+Y)$ must choose between the $H_2$-invariant branch (cost $1 + f_3(u-1, v-1)$) and the $H_3$-supported branch (cost $f_3(u, v)$), creating a concave kink where the two curves cross. To obtain a **100% rigorous, elementary global lower bound** over *all* pairs $(X, Y)$ on $\mathbb{Z}/6\mathbb{Z}$ (not just subgroup-structured ones), we move to the near-threshold regime $u = v = \log_2 3 - \varepsilon$ ($\varepsilon = \frac{1}{100}$), where:
1. The secant line between $u_1 = 1$ and $u_2 = \log_2 3$ drops below $\log_2 3$ by $\frac{\varepsilon^2}{\log_2 3 - 1} \approx 1.7095\,\varepsilon^2$.
2. Via the Chinese Remainder Theorem $\mathbb{Z}/6\mathbb{Z} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, writing $X = (X_2, X_3)$ and $Y = (Y_2, Y_3)$, the chain rule and conditioning give $H(X+Y) \ge \max(H(X_2), H(Y_2)) + H(X_3 + Y_3 \mid X_2, Y_2)$.
3. On $\mathbb{Z}/3\mathbb{Z}$, the single normalized squared Fourier coefficient $t(p) := |\hat{p}(1)|^2 = \frac{3\|p\|_2^2 - 1}{2} \in [0, 1]$ is **strictly multiplicative** under cyclic convolution: $t(p * q) = t(p)\,t(q)$.
4. Three elementary calculus inequalities on the $2$-simplex $\Delta_3$ (all proved by the exact same one-line concavity argument in the difference variable $y = \frac{p_1 - p_2}{2}$) relate $t(p)$ and $H(p)$ linearly/convexly so that Jensen's inequality and independence of $X_2, Y_2$ collapse the $10$-dimensional problem to a single scalar $m = \max(H(X_2), H(Y_2)) \in [0, 1]$, giving a global lower bound of $\log_2 3 - \frac{9}{8\ln 2}\varepsilon^2 \approx \log_2 3 - 1.6230\,\varepsilon^2$, strictly beating the secant line.

## Claims

1. **[proved]** *(Disproof of `MrsGerberGeneral.Statement` on $\mathbb{Z}/6\mathbb{Z}$)* Let $q = 6$, $\varepsilon = \frac{1}{100}$, $u_1 = 1$, $u_2 = \log_2 3$, $v = \log_2 3 - \varepsilon$, and $\lambda = \frac{\varepsilon}{\log_2 3 - 1} \in (0, 1)$, so that $\lambda u_1 + (1 - \lambda) u_2 = \log_2 3 - \varepsilon = v$. Then:
   - $f_6(1, v) \le v = \log_2 3 - \varepsilon$,
   - $f_6(\log_2 3, v) \le \log_2 3$,
   - $f_6(\log_2 3 - \varepsilon, \log_2 3 - \varepsilon) \ge \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2$,
   and therefore
   $$f_6\!\big(\lambda u_1 + (1 - \lambda)u_2,\, v\big) \;\ge\; \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2 \;>\; \log_2 3 - \frac{1}{\log_2 3 - 1}\varepsilon^2 \;\ge\; \lambda f_6(1, v) + (1 - \lambda) f_6(\log_2 3, v).$$
   In particular, $u \mapsto f_6(u, \log_2 3 - \frac{1}{100})$ is **not** convex on $[0, \log_2 6]$, refuting `InfoTheory.Problems.MrsGerberGeneral.Statement`.

2. **[proved]** *(Asymptotic non-convexity threshold for composite cyclic groups)* Let $q \ge 6$ be divisible by two coprime integers $d_1, d_2$ with $2 \le d_1 < d_2$, $d_2$ odd, and $d_2 / d_1 < e$ (e.g., $(q; d_1, d_2) = (6; 2, 3), (10; 2, 5), (15; 3, 5)$). On the $H_{d_2}$-supported branch, as $\varepsilon \to 0^+$,
   $$\log_2 d_2 - f_{d_2}(\log_2 d_2 - \varepsilon, \log_2 d_2 - \varepsilon) \;\le\; (\ln 2)\,\varepsilon^2 + O(\varepsilon^{5/2}),$$
   whereas the secant line between $u_1 = \log_2 d_1$ and $u_2 = \log_2 d_2$ at $u = v = \log_2 d_2 - \varepsilon$ lies at $\log_2 d_2 - \frac{1}{\log_2(d_2/d_1)}\varepsilon^2$, which is strictly lower since $\ln 2 < \frac{1}{\log_2(d_2/d_1)} \iff d_2/d_1 < e$.

3. **[heuristic]** *(Widespread non-convexity on composite cyclic groups; prime-power conjecture still open)* Multi-start SLSQP optimization with subgroup-seeded initializations indicates that $f_6(u, 1.35)$ exhibits a $+0.06117$-bit non-convexity bump at $u = \frac{1 + \log_2 3}{2}$ with an abrupt phase transition between $H_2$-invariant and $H_3$-supported minimizers, and similarly large violations appear on $\mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, and $\mathbb{Z}/15\mathbb{Z}$. The natural surviving refinement of Jog–Anantharam's conjecture is convexity of $u \mapsto f_q(u, v)$ when $q = p^k$ is a prime power (where the subgroup lattice of $\mathbb{Z}/q\mathbb{Z}$ is totally ordered).

## Details

### Proof of Claim 1

Throughout, all entropies are in base $2$: $H(p) = -\sum_i p_i \log_2 p_i$ with $0 \log_2 0 := 0$. We use the standard elementary numerical bounds
$$0.693 < \ln 2 < 0.694 < \frac{7}{10}, \qquad 0.405 < \ln\!\left(\frac{3}{2}\right) < 0.406, \qquad 1.584 < \log_2 3 < 1.585.$$

#### Step 1: Upper bounds at the endpoints $u_1 = 1$ and $u_2 = \log_2 3$

Fix $\varepsilon = \frac{1}{100}$ and $v = \log_2 3 - \varepsilon \in (1.57, 1.58)$. Note that $\lambda = \frac{\varepsilon}{\log_2 3 - 1} \in (0, 1)$ satisfies $\lambda \cdot 1 + (1 - \lambda)\log_2 3 = \log_2 3 - \varepsilon = v$.

- **Bound $f_6(1, v) \le v$:** Since $v - 1 \in (0, 1)$ and the binary entropy $h_2(\theta) = -\theta\log_2\theta - (1-\theta)\log_2(1-\theta)$ is continuous on $[0, 1/2]$ with $h_2(0) = 0$ and $h_2(1/2) = 1$, by the Intermediate Value Theorem there exists $\theta \in (0, 1/2)$ with $h_2(\theta) = v - 1$. Let
  $$P = \left(\tfrac{1}{2}, 0, 0, \tfrac{1}{2}, 0, 0\right), \qquad Q = \left(\tfrac{1-\theta}{2}, \tfrac{\theta}{2}, 0, \tfrac{1-\theta}{2}, \tfrac{\theta}{2}, 0\right)$$
  on $\mathbb{Z}/6\mathbb{Z}$. Then $H(P) = 1 = u_1$ and $H(Q) = 1 + h_2(\theta) = v$. Because $Q(k) = Q(k + 3 \bmod 6)$ for every $k \in \mathbb{Z}/6\mathbb{Z}$, the cyclic convolution satisfies $(P * Q)(k) = \frac{1}{2}Q(k) + \frac{1}{2}Q(k - 3 \bmod 6) = Q(k)$, so $H(P * Q) = H(Q) = v$. Hence $f_6(1, v) \le v$.

- **Bound $f_6(\log_2 3, v) \le \log_2 3$:** The map $x \mapsto H(x, \frac{1-x}{2}, \frac{1-x}{2})$ is continuous on $[1/3, 1]$, taking values $\log_2 3$ at $x = 1/3$ and $0$ at $x = 1$. Since $0 < v < \log_2 3$, there exists $x \in (1/3, 1)$ with $H(x, \frac{1-x}{2}, \frac{1-x}{2}) = v$. Let
  $$P = \left(\tfrac{1}{3}, 0, \tfrac{1}{3}, 0, \tfrac{1}{3}, 0\right), \qquad Q = \left(x, 0, \tfrac{1-x}{2}, 0, \tfrac{1-x}{2}, 0\right)$$
  on $\mathbb{Z}/6\mathbb{Z}$. Then $H(P) = \log_2 3 = u_2$, $H(Q) = v$, and $P * Q = P$ (since $Q$ is supported on the subgroup $H_3 = \{0, 2, 4\}$ and $P$ is uniform on $H_3$). Thus $H(P * Q) = \log_2 3$, hence $f_6(\log_2 3, v) \le \log_2 3$.

Combining the two endpoints yields the secant upper bound
$$\lambda f_6(1, v) + (1 - \lambda) f_6(\log_2 3, v) \;\le\; \lambda(\log_2 3 - \varepsilon) + (1 - \lambda)\log_2 3 \;=\; \log_2 3 - \frac{\varepsilon^2}{\log_2 3 - 1}. \tag{1}$$

#### Step 2: Three elementary inequalities on $\Delta_3$

For $p = (p_0, p_1, p_2) \in \Delta_3 = \{p \in \mathbb{R}_{\ge 0}^3 : p_0 + p_1 + p_2 = 1\}$, define
$$t(p) \;:=\; \frac{3(p_0^2 + p_1^2 + p_2^2) - 1}{2} \;=\; p_0^2 + p_1^2 + p_2^2 - p_0 p_1 - p_1 p_2 - p_2 p_0.$$
Note that $0 \le t(p) \le 1$ (since $\frac{1}{3} \le \sum p_i^2 \le 1$).

**Lemma 0 (Fourier multiplicativity on $\mathbb{Z}/3\mathbb{Z}$).** *For any $p, q \in \Delta_3$ and their cyclic convolution $p * q$ on $\mathbb{Z}/3\mathbb{Z}$, we have $t(p * q) = t(p)\,t(q)$.*

*Proof.* Let $\omega = e^{2\pi i / 3}$, so $\omega^3 = 1$ and $\omega + \omega^2 = -1$. For $\hat{p}(1) := p_0 + \omega p_1 + \omega^2 p_2 \in \mathbb{C}$,
$$|\hat{p}(1)|^2 = (p_0 + \omega p_1 + \omega^2 p_2)(p_0 + \omega^2 p_1 + \omega p_2) = p_0^2 + p_1^2 + p_2^2 - (p_0 p_1 + p_1 p_2 + p_2 p_0) = t(p).$$
For $r = p * q$, $\hat{r}(1) = \sum_{k=0}^2 \omega^k \sum_{i+j \equiv k \pmod 3} p_i q_j = \hat{p}(1)\,\hat{q}(1)$. Taking squared moduli gives $t(p * q) = t(p)\,t(q)$. $\square$

To prove the next three lemmas uniformly, permute coordinates so $p_0 \ge p_1 \ge p_2$, and write
$$p = \left(x,\; \tfrac{1-x}{2} + y,\; \tfrac{1-x}{2} - y\right), \qquad x \in \left[\tfrac{1}{3}, 1\right], \qquad y \in \big[0,\, y_{\max}(x)\big],$$
where $y_{\max}(x) := \min\!\left(\frac{1-x}{2},\; \frac{3x-1}{2}\right)$ (reflecting $p_2 \ge 0$ and $p_1 \le p_0$). In these coordinates,
$$t(x, y) = \frac{(3x - 1)^2}{4} + 3 y^2,$$
and for any constant $b > \ln 2$ and any $x \in [1/3, 1)$, the function $\Psi_b(x, y) := t(x, y) + b\,H(x, y)$ is smooth on $y \in [0, \frac{1-x}{2})$ and continuous up to $y = \frac{1-x}{2}$, with
$$\frac{\partial \Psi_b}{\partial y}(x, y) = 6y - b\log_2\!\left(\frac{\frac{1-x}{2} + y}{\frac{1-x}{2} - y}\right), \qquad \frac{\partial^2 \Psi_b}{\partial y^2}(x, y) = 6 - \frac{b}{\ln 2}\cdot\frac{1 - x}{\left(\frac{1-x}{2}\right)^2 - y^2}.$$
Because $x \ge \frac{1}{3}$ implies $1 - x \le \frac{2}{3}$, for every $y \in [0, \frac{1-x}{2})$ we have
$$\frac{\partial^2 \Psi_b}{\partial y^2}(x, y) \;\le\; 6 - \frac{4b}{(\ln 2)(1 - x)} \;\le\; 6 - \frac{6b}{\ln 2} \;<\; 0 \qquad (\text{since } b > \ln 2). \tag{2}$$
Since $\frac{\partial \Psi_b}{\partial y}(x, 0) = 0$, it follows that for every $x \in [1/3, 1)$ and $b > \ln 2$, $y \mapsto \Psi_b(x, y)$ is **strictly decreasing** on $[0, y_{\max}(x)]$ (and at $x = 1$, $y_{\max}(1) = 0$ trivially). Hence:
$$\Psi_b\big(x, y_{\max}(x)\big) \;\le\; \Psi_b(x, y) \;\le\; \Psi_b(x, 0). \tag{3}$$

Now define the 1-variable upper-envelope function on $[1/3, 1]$:
$$g_b(x) := \Psi_b(x, 0) - b\log_2 3 = \frac{(3x - 1)^2}{4} + b\left(-x\log_2 x - (1 - x)\log_2\!\frac{1-x}{2} - \log_2 3\right).$$
On $(1/3, 1)$, its derivatives are
$$g_b'(x) = \frac{3}{2}(3x - 1) - b\log_2\!\left(\frac{2x}{1 - x}\right), \qquad g_b''(x) = \frac{9}{2} - \frac{b}{(\ln 2)\,x(1 - x)}.$$
Note that $g_b(1/3) = 0$ and $g_b'(1/3) = 0$. Moreover, $x(1-x)$ is strictly increasing on $[1/3, 1/2]$ (from $2/9$ to $1/4$) and strictly decreasing on $[1/2, 1)$ (from $1/4$ to $0$). Whenever $\ln 2 < b < \frac{9}{8}\ln 2 \approx 0.7798$:
- $g_b''(1/3) = \frac{9}{2}\left(1 - \frac{b}{\ln 2}\right) < 0$,
- $g_b''(1/2) = \frac{9}{2} - \frac{4b}{\ln 2} > 0$,
- $\lim_{x \to 1^-} g_b''(x) = -\infty$.

Thus $g_b''$ has **exactly two zeros** $x_1 \in (1/3, 1/2)$ and $x_2 \in (1/2, 1)$, with $g_b'' < 0$ on $[1/3, x_1)$, $g_b'' > 0$ on $(x_1, x_2)$, and $g_b'' < 0$ on $(x_2, 1)$. Consequently, $g_b'$ is strictly decreasing on $[1/3, x_1]$ (hence strictly negative on $(1/3, x_1]$), strictly increasing on $[x_1, x_2]$, and strictly decreasing on $[x_2, 1)$ to $-\infty$. In particular, if $g_b'(x^*) = 0$ for some point $x^* \in (x_2, 1)$, then necessarily $g_b'(x_2) > 0$, so $g_b'$ has a unique sign change from $-$ to $+$ on $(x_1, x_2)$ and a unique sign change from $+$ to $-$ at $x^*$, whence
$$\max_{x \in [1/3, 1]} g_b(x) = \max\!\big(g_b(1/3),\, g_b(x^*)\big) = \max\!\big(0,\, g_b(x^*)\big). \tag{4}$$

**Lemma 1.** *For every $p \in \Delta_3$, $t(p) \le \frac{3}{4}\big(\log_2 3 - H(p)\big)$.*

*Proof.* Apply (3)–(4) with $b = \frac{3}{4} \in (\ln 2,\, \frac{9}{8}\ln 2)$. At $x^* = \frac{2}{3} > \frac{1}{2}$, we have $g_{3/4}''(2/3) = \frac{9}{2}\left(1 - \frac{3}{4\ln 2}\right) < 0$ (so $x^* > x_2$) and
$$g_{3/4}'\!\left(\tfrac{2}{3}\right) = \frac{3}{2}(1) - \frac{3}{4}\log_2(4) = \frac{3}{2} - \frac{3}{2} = 0.$$
Hence (4) gives $\max_{x \in [1/3, 1]} g_{3/4}(x) = \max\big(0, g_{3/4}(2/3)\big)$. Direct evaluation at $p = (\frac{2}{3}, \frac{1}{6}, \frac{1}{6})$ yields $t(2/3, 0) = \frac{1}{4}$ and $H(2/3, 0) = \frac{2}{3}\log_2(3/2) + \frac{1}{3}\log_2 6 = \log_2 3 - \frac{1}{3}$, so $g_{3/4}(2/3) = \frac{1}{4} - \frac{3}{4}\cdot\frac{1}{3} = 0$. Therefore $\Psi_{3/4}(x, y) \le \frac{3}{4}\log_2 3$ for all $p \in \Delta_3$. $\square$

**Lemma 2.** *For every $p \in \Delta_3$, $t(p) \le \frac{1}{25} + \frac{7}{10}\big(\log_2 3 - H(p)\big)$.*

*Proof.* Apply (3)–(4) with $b = \frac{7}{10} \in (\ln 2,\, \frac{9}{8}\ln 2)$. At $x^* = \frac{4}{5} > \frac{1}{2}$, we have $x^*(1-x^*) = \frac{4}{25}$, so $g_{7/10}''(4/5) = \frac{9}{2} - \frac{35}{8\ln 2} < 4.5 - \frac{35}{8 \cdot 0.7} = -1.75 < 0$ (hence $x^* > x_2$), and $\frac{2x^*}{1-x^*} = 8 = 2^3$, giving the exact zero
$$g_{7/10}'\!\left(\tfrac{4}{5}\right) = \frac{3}{2}\cdot\frac{7}{5} - \frac{7}{10}\log_2(8) = \frac{21}{10} - \frac{21}{10} = 0.$$
By (4), $\max_{p \in \Delta_3}\big(t(p) - \frac{7}{10}(\log_2 3 - H(p))\big) = \max(0, g_{7/10}(4/5))$. Evaluating at $p = (\frac{4}{5}, \frac{1}{10}, \frac{1}{10})$ gives $t(4/5, 0) = \frac{49}{100}$ and $H(4/5, 0) = -\frac{4}{5}\log_2(4/5) - \frac{1}{5}\log_2(1/10) = \log_2 5 - \frac{7}{5}$, so
$$g_{7/10}\!\left(\tfrac{4}{5}\right) = \frac{49}{100} + \frac{7}{10}\left(\log_2\!\frac{5}{3} - \frac{7}{5}\right) = \frac{7}{10}\log_2\!\left(\frac{5}{3}\right) - \frac{49}{100}.$$
Since $(5/3)^4 = \frac{625}{81} < \frac{648}{81} = 8 = 2^3$, we have $\log_2(5/3) < \frac{3}{4}$, and therefore
$$g_{7/10}\!\left(\tfrac{4}{5}\right) \;<\; \frac{7}{10}\cdot\frac{3}{4} - \frac{49}{100} \;=\; \frac{7}{200} \;=\; 0.035 \;<\; \frac{1}{25}. \qquad \square$$

**Lemma 3.** *For every $r \in \Delta_3$,*
$$H(r) \;\ge\; \max\!\left(\log_2 3 - \log_2\big(1 + 2 t(r)\big),\; \frac{4}{3}\big(1 - t(r)\big)\right).$$

*Proof.*
1. *First lower bound (Rényi-2 / Jensen):* By concavity of $\log_2$ on $(0, \infty)$,
   $$H(r) = \sum_{i : r_i > 0} r_i \log_2\!\left(\frac{1}{r_i}\right) \;\ge\; -\log_2\!\left(\sum_{i=0}^2 r_i^2\right) = -\log_2\!\left(\frac{1 + 2t(r)}{3}\right) = \log_2 3 - \log_2\big(1 + 2t(r)\big).$$
2. *Second lower bound:* Equivalently, $H(r) + \frac{4}{3}t(r) = \frac{4}{3}\Psi_{3/4}(x, y) \ge \frac{4}{3}$. By the lower bound in (3) for $b = \frac{3}{4} > \ln 2$, $\Psi_{3/4}(x, y) \ge \Psi_{3/4}(x, y_{\max}(x))$, so it suffices to check the two boundary segments of $y = y_{\max}(x)$:
   - *Segment $x \in [1/2, 1]$:* Here $y_{\max}(x) = \frac{1-x}{2}$, giving the $2$-point distribution $r = (x, 1-x, 0)$. Direct algebra gives $t(r) = \frac{3(x^2 + (1-x)^2) - 1}{2} = 1 - 3x(1-x)$, so
     $$H(r) + \frac{4}{3}t(r) - \frac{4}{3} = h_2(x) - 4x(1-x).$$
     Let $\varphi(x) := h_2(x) - 4x(1-x)$ on $[1/2, 1]$. We have $\varphi(1/2) = \varphi(1) = 0$, $\varphi'(1/2) = 0$, and $\varphi''(x) = 8 - \frac{1}{(\ln 2)x(1-x)}$, which is strictly decreasing on $[1/2, 1)$ from $8 - \frac{4}{\ln 2} > 0$ to $-\infty$. Thus $\varphi''$ changes sign once (from $+$ to $-$) on $(1/2, 1)$, so $\varphi'$ is first positive and then negative, meaning $\varphi$ increases from $0$ and then decreases back to $0$ at $x = 1$; hence $\varphi(x) \ge 0$ on $[1/2, 1]$.
   - *Segment $x \in [1/3, 1/2]$:* Here $y_{\max}(x) = \frac{3x-1}{2}$, giving $r = (x, x, 1-2x)$ and $t(r) = (3x-1)^2$. Let $F(x) := H(r) + \frac{4}{3}t(r) = -2x\log_2 x - (1-2x)\log_2(1-2x) + \frac{4}{3}(3x-1)^2$. On $[1/3, 1/2)$,
     $$F'(x) = 2\log_2\!\left(\frac{1 - 2x}{x}\right) + 8(3x - 1), \qquad F''(x) = 24 - \frac{2}{(\ln 2)\,x(1 - 2x)}.$$
     On $[1/3, 1/2)$, $x(1-2x)$ is strictly decreasing with maximum $\frac{1}{9}$ at $x = \frac{1}{3}$, so
     $$F''(x) \;\le\; 24 - \frac{18}{\ln 2} \;<\; 24 - \frac{18}{7/10} \;=\; -\frac{12}{7} \;<\; 0.$$
     Since $F'(1/3) = 0$, we have $F'(x) \le 0$ on $[1/3, 1/2)$, hence $F(x) \ge F(1/2) = 1 + \frac{4}{3}\cdot\frac{1}{4} = \frac{4}{3}$. $\square$

#### Step 3: Global lower bound on $f_6(\log_2 3 - \varepsilon, \log_2 3 - \varepsilon)$

Let $X, Y$ be arbitrary independent random variables on $\mathbb{Z}/6\mathbb{Z}$ satisfying $H(X) \ge \log_2 3 - \varepsilon$ and $H(Y) \ge \log_2 3 - \varepsilon$, where $\varepsilon = \frac{1}{100}$.

Via the group isomorphism $\phi : \mathbb{Z}/6\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, $z \mapsto (z \bmod 2,\, z \bmod 3)$, write $\phi(X) = (X_2, X_3)$ and $\phi(Y) = (Y_2, Y_3)$. Since $\phi$ is a bijective group homomorphism, $H(X) = H(X_2, X_3)$, $H(Y) = H(Y_2, Y_3)$, and $H(X + Y) = H(X_2 + Y_2, X_3 + Y_3)$.

Let $s := H(X_2) \in [0, 1]$, $t_2 := H(Y_2) \in [0, 1]$, and $m := \max(s, t_2) \in [0, 1]$. By the chain rule and conditioning reduces entropy (since $X_2 + Y_2$ is a deterministic function of $(X_2, Y_2)$),
$$H(X + Y) = H(X_2 + Y_2) + H(X_3 + Y_3 \mid X_2 + Y_2) \;\ge\; H(X_2 + Y_2) + H(X_3 + Y_3 \mid X_2, Y_2). \tag{5}$$
Because $X_2$ and $Y_2$ are independent, $H(X_2 + Y_2) \ge H(X_2 + Y_2 \mid Y_2) = H(X_2) = s$, and symmetrically $H(X_2 + Y_2) \ge t_2$, so
$$H(X_2 + Y_2) \;\ge\; m. \tag{6}$$

For each $a \in \operatorname{supp}(X_2)$ and $b \in \operatorname{supp}(Y_2)$, let $p_a \in \Delta_3$ be the conditional law of $X_3$ given $X_2 = a$, and $q_b \in \Delta_3$ the conditional law of $Y_3$ given $Y_2 = b$. By independence of $X$ and $Y$, the conditional law of $X_3 + Y_3$ given $(X_2, Y_2) = (a, b)$ is the cyclic convolution $p_a * q_b$ on $\mathbb{Z}/3\mathbb{Z}$. Define
$$\bar{t}_X := \mathbb{E}[t(p_{X_2})] \in [0, 1], \qquad \bar{t}_Y := \mathbb{E}[t(q_{Y_2})] \in [0, 1].$$
By Lemma 0 and independence of $X_2, Y_2$,
$$\mathbb{E}\big[t(p_{X_2} * q_{Y_2})\big] = \mathbb{E}\big[t(p_{X_2})\,t(q_{Y_2})\big] = \bar{t}_X \bar{t}_Y.$$
Both $z \mapsto \log_2 3 - \log_2(1 + 2z)$ and $z \mapsto \frac{4}{3}(1 - z)$ are **convex and nonincreasing** on $[0, 1]$. Applying Lemma 3 pointwise and then Jensen's inequality gives
$$H(X_3 + Y_3 \mid X_2, Y_2) = \mathbb{E}\big[H(p_{X_2} * q_{Y_2})\big] \;\ge\; \max\!\left(\log_2 3 - \log_2(1 + 2\bar{t}_X \bar{t}_Y),\; \frac{4}{3}(1 - \bar{t}_X \bar{t}_Y)\right). \tag{7}$$

Next, by the chain rule,
$$\mathbb{E}\big[\log_2 3 - H(p_{X_2})\big] = \log_2 3 - H(X_3 \mid X_2) = \log_2 3 - (H(X) - s) \;\le\; \varepsilon + s \;\le\; \varepsilon + m.$$
Averaging Lemmas 1 and 2 over $X_2$ yields
$$\bar{t}_X \;\le\; \tau(m) := \min\!\left(\frac{3}{4}(\varepsilon + m),\; \frac{1}{25} + \frac{7}{10}(\varepsilon + m)\right),$$
and identically $\bar{t}_Y \le \tau(m)$, so $\bar{t}_X \bar{t}_Y \le \tau(m)^2$. Substituting (6) and (7) into (5) yields, for all feasible $(X, Y)$,
$$H(X + Y) \;\ge\; m + \max\!\left(\log_2 3 - \log_2\big(1 + 2\tau(m)^2\big),\; \frac{4}{3}\big(1 - \tau(m)^2\big)\right). \tag{8}$$

#### Step 4: Finishing the inequality for all $m \in [0, 1]$ at $\varepsilon = \frac{1}{100}$

We split $[0, 1]$ into two subintervals:

- **Case 1: $m \in [0, \frac{1}{2}]$.** Using $\tau(m) \le \frac{3}{4}(\varepsilon + m)$ and the first branch of (8),
  $$H(X + Y) \;\ge\; \log_2 3 + m - \log_2\!\left(1 + \frac{9}{8}(\varepsilon + m)^2\right).$$
  Since $\ln(1 + z) \le z$ for $z \ge 0$, we have $\log_2(1 + z) \le \frac{z}{\ln 2}$, and thus
  $$m - \log_2\!\left(1 + \frac{9}{8}(\varepsilon + m)^2\right) \;\ge\; m - \frac{9}{8\ln 2}(\varepsilon + m)^2 = -\frac{9}{8\ln 2}\varepsilon^2 + m\!\left(1 - \frac{9}{8\ln 2}(2\varepsilon + m)\right).$$
  For $\varepsilon = \frac{1}{100}$ and $m \in [0, \frac{1}{2}]$, $2\varepsilon + m \le 0.52$ and $\frac{9}{8\ln 2} < \frac{9}{8 \cdot 0.693} < 1.624$, so $\frac{9}{8\ln 2}(2\varepsilon + m) < 0.845 < 1$. Therefore the linear-in-$m$ term is nonnegative, giving
  $$H(X + Y) \;\ge\; \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2. \tag{9}$$

- **Case 2: $m \in [\frac{1}{2}, 1]$.** Using $\tau(m) \le \frac{1}{25} + \frac{7}{10}(\varepsilon + m)$ and the second branch of (8),
  $$H(X + Y) \;\ge\; B_2(m) := m + \frac{4}{3}\!\left(1 - \left(\frac{1}{25} + \frac{7}{10}(\varepsilon + m)\right)^2\right).$$
  Because $B_2(m)$ is a concave quadratic in $m$ (leading coefficient $-\frac{49}{75} < 0$), its minimum on $[\frac{1}{2}, 1]$ is attained at an endpoint. At $\varepsilon = \frac{1}{100}$:
  - $B_2(\frac{1}{2}) = \frac{1}{2} + \frac{4}{3}\big(1 - 0.397^2\big) = 1.623188 > 1.585 > \log_2 3$,
  - $B_2(1) = 1 + \frac{4}{3}\big(1 - 0.747^2\big) = 1.589321\overline{3} > 1.585 > \log_2 3$.
  Hence $H(X + Y) > \log_2 3 > \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2$ on $[\frac{1}{2}, 1]$ as well.

Taking the infimum over all independent $(X, Y)$ with $H(X), H(Y) \ge \log_2 3 - \varepsilon$ yields
$$f_6\!\left(\log_2 3 - \varepsilon,\, \log_2 3 - \varepsilon\right) \;\ge\; \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2. \tag{10}$$
Finally, compare (10) with the secant upper bound (1):
$$\frac{9}{8\ln 2} < \frac{1}{\log_2 3 - 1} \;\iff\; 9\ln\!\left(\frac{3}{2}\right) < 8(\ln 2)^2.$$
Since $\ln(3/2) < 0.406$ and $\ln 2 > 0.693$, we have $9\ln(3/2) < 3.654 < 3.841992 < 8(\ln 2)^2$. Therefore
$$f_6\!\left(\log_2 3 - \varepsilon,\, \log_2 3 - \varepsilon\right) \;\ge\; \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2 \;>\; \log_2 3 - \frac{1}{\log_2 3 - 1}\varepsilon^2 \;\ge\; \lambda f_6(1, v) + (1 - \lambda) f_6(\log_2 3, v),$$
completing the proof of Claim 1. $\blacksquare$

---

### Proof of Claim 2

Let $d_2 \ge 3$ be odd, and let $p, q \in \Delta_{d_2}$ satisfy $H(p) \ge \log_2 d_2 - \varepsilon$ and $H(q) \ge \log_2 d_2 - \varepsilon$. Write $p_k = \frac{1}{d_2} + \delta_k$ with $\sum_k \delta_k = 0$. By Taylor expansion of $x \ln x$ at $1/d_2$ and Parseval's identity on $\mathbb{Z}/d_2\mathbb{Z}$,
$$\log_2 d_2 - H(p) = \frac{d_2}{2\ln 2}\sum_{k=0}^{d_2-1} \delta_k^2 + O(\|\delta\|_2^3) = \frac{1}{2\ln 2}\sum_{\xi=1}^{d_2-1} |\hat{p}(\xi)|^2 + O(\varepsilon^{3/2}),$$
so $A := \sum_{\xi=1}^{d_2-1} |\hat{p}(\xi)|^2 \le (2\ln 2)\varepsilon + O(\varepsilon^{3/2})$ and similarly $B := \sum_{\xi=1}^{d_2-1} |\hat{q}(\xi)|^2 \le (2\ln 2)\varepsilon + O(\varepsilon^{3/2})$. Because $p, q$ are real-valued and $d_2$ is odd, the nontrivial frequencies pair up as $\xi \leftrightarrow d_2 - \xi$ with $|\hat{p}(d_2 - \xi)| = |\hat{p}(\xi)|$ and $|\hat{q}(d_2 - \xi)| = |\hat{q}(\xi)|$. Setting $a_\xi = |\hat{p}(\xi)|^2 \ge 0$ and $b_\xi = |\hat{q}(\xi)|^2 \ge 0$,
$$\sum_{\xi=1}^{d_2-1} |\widehat{p*q}(\xi)|^2 = 2\sum_{\xi=1}^{(d_2-1)/2} a_\xi b_\xi \;\le\; 2\left(\sum_{\xi=1}^{(d_2-1)/2} a_\xi\right)\left(\sum_{\xi=1}^{(d_2-1)/2} b_\xi\right) = \frac{1}{2} A B \;\le\; 2(\ln 2)^2 \varepsilon^2 + O(\varepsilon^{5/2}).$$
Therefore $\log_2 d_2 - H(p * q) = \frac{1}{2\ln 2}\sum_{\xi=1}^{d_2-1} |\widehat{p*q}(\xi)|^2 + O(\varepsilon^3) \le (\ln 2)\varepsilon^2 + O(\varepsilon^{5/2})$. Meanwhile, for any $q$ divisible by coprime $d_1 < d_2$, the subgroup constructions from Step 1 give $f_q(\log_2 d_1, v) \le v$ and $f_q(\log_2 d_2, v) \le \log_2 d_2$ for $v = \log_2 d_2 - \varepsilon$, whose secant at $u = \log_2 d_2 - \varepsilon$ lies at $\log_2 d_2 - \frac{\varepsilon^2}{\log_2(d_2/d_1)}$. We have $\ln 2 < \frac{1}{\log_2(d_2/d_1)}$ if and only if $\log_2(d_2/d_1) < \frac{1}{\ln 2} = \log_2 e$, i.e. $d_2/d_1 < e$. $\square$

*(Remark: Claim 2 controls the $H_{d_2}$-supported branch asymptotically; to turn it into a full disproof for a given $q$ like $q = 10$ or $q = 15$, one additionally rules out $H_{d_1}$-supported/mixed distributions via the same quotient conditioning as in Step 3.)*

---

### Numerical Evidence for Claim 3

Reproducible code is in `attempts/mrs-gerber-general/code/verify_disproof.py` (run with `.venv/bin/python3`).

**Profile of $u \mapsto f_6(u, 1.35)$** (80 random Dirichlet + 40 subgroup-seeded SLSQP restarts with analytic gradients per point):

| $u$ | Numerical $f_6(u, 1.35)$ | Secant on $[1, \log_2 3]$ | Gap ($f_6 - \text{secant}$) | Minimizer structure |
|---|---|---|---|---|
| $0.500000$ | $1.35000000$ | — | — | $H_2$-invariant (exact) |
| $1.000000$ | $1.35000000$ | $1.35000000$ | $+0.000000$ | $H_2$-invariant (exact) |
| $1.100000$ | $1.39984440$ | $1.39016710$ | $+0.009677$ | $H_2$-invariant |
| $1.200000$ | $1.46373664$ | $1.43033421$ | $+0.033402$ | $H_2$-invariant |
| $1.250000$ | $1.49830542$ | $1.45041776$ | $+0.047888$ | $H_2$-invariant |
| $1.292481$ | $1.52864851$ | $1.46748125$ | **$+0.061167$** | $H_2$-invariant |
| $1.350000$ | $1.54236780$ | $1.49058487$ | $+0.051783$ | $H_3$-supported |
| $1.450000$ | $1.56047537$ | $1.53075197$ | $+0.029723$ | $H_3$-supported |
| $1.520000$ | $1.57322277$ | $1.55886894$ | $+0.014354$ | $H_3$-supported |
| $1.584963$ | $1.58496250$ | $1.58496250$ | $+0.000000$ | $H_3$-supported (exact) |

Throughout $u \in [1, \log_2 3]$, the numerical global minimum matches $\min\big(1 + f_3(u-1, 0.35),\, f_3(u, 1.35)\big)$ to $10^{-7}$, with a sharp phase transition between the $H_2$-invariant and $H_3$-supported branches around $u \approx 1.30$.

At our proof point $u = v = \log_2 3 - 0.01 \approx 1.574962500721$:
- Secant upper bound: $1.584791549592$
- Rigorous analytic lower bound (10): $1.584800197529$ (certified violation margin $+8.6479 \times 10^{-6}$ bits)
- Numerical $f_6(u, v)$: $1.584889782766$ (actual violation margin $+9.8233 \times 10^{-5}$ bits)

**Subgroup-seeded non-convexity checks on composite cyclic groups $\mathbb{Z}/q\mathbb{Z}$** (at midpoint $u = \frac{1}{2}(\log_2 d_1 + \log_2 d_2)$ between incomparable subgroups $H_{d_1}, H_{d_2}$):

| Group | Subgroups $(H_{d_1}, H_{d_2})$ | $u$ | $v$ | Numerical $f_q(u, v)$ | $H_{d_1}$-inv / $H_{d_2}$-supp | Secant | Gap |
|---|---|---|---|---|---|---|---|
| $\mathbb{Z}/6\mathbb{Z}$ | $(H_2, H_3)$ | $1.2925$ | $1.35$ | $1.528649$ | $1.52865$ / $1.53206$ | $1.467481$ | $+0.061167$ |
| $\mathbb{Z}/10\mathbb{Z}$ | $(H_2, H_5)$ | $1.6610$ | $2.00$ | $2.195065$ | $2.27308$ / $2.19507$ | $2.160964$ | $+0.034101$ |
| $\mathbb{Z}/12\mathbb{Z}$ | $(H_3, H_4)$ | $1.7925$ | $1.80$ | $1.930474$ | $1.93047$ / $1.94721$ | $1.900000$ | $+0.030474$ |
| $\mathbb{Z}/14\mathbb{Z}$ | $(H_2, H_7)$ | $1.9037$ | $2.15$ | $2.481628$ | $2.50498$ / $2.48163$ | $2.478677$ | $+0.002951$ |
| $\mathbb{Z}/15\mathbb{Z}$ | $(H_3, H_5)$ | $1.9534$ | $2.05$ | $2.259068$ | $2.26319$ / $2.25907$ | $2.185964$ | $+0.073104$ |

*(Note: even on $\mathbb{Z}/14\mathbb{Z}$, where $7/2 = 3.5 > e$ prevents the Claim 2 $\varepsilon \to 0^+$ violation near $\log_2 7$, a small midpoint violation still appears at $v = 2.15$.)*

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): `verify_proof.py --verify mrs-gerber-general` re-run and passing (standard axioms only). The frozen statement was checked against the source (Jog–Anantharam, arXiv:1207.6355v1, Conjecture 1, which covers every finite abelian group with equality constraints). Claim 1 was re-derived step by step, and its constants were re-checked in 50-digit interval arithmetic (certified margin 8.648e-6 bits). Outcome: Claim 1 is correct and kernel-checked, and transfers by a short hand argument to Jog–Anantharam's equality-constrained form. Claim 2 is over-tagged: it bounds only the $H_{d_2}$-supported branch, so it is a `[sketch]` of a one-branch asymptotic bound, not a proof of non-convexity for any $q\ne 6$. Claim 3's "$\mathbb Z/3\mathbb Z$ remains open" is superseded (`2026-11-27-leonard-maceachern.md`). The novelty section did not read the source and missed Goldin–Burshtein (ISIT 2015), which had already given numerical evidence of non-convexity on $\mathbb Z_3$. Status: community-reviewed. See `2026-12-01-claude-opus-5-5-audit.md`.

Running `.venv/bin/python3 attempts/mrs-gerber-general/code/verify_disproof.py` independently checked:
1. All elementary rational/logarithmic inequalities in Claim 1 (`Fraction` exact arithmetic plus float64 checks).
2. Lemmas 1, 2, 3 across $180{,}901$ grid points on $\Delta_3$ ($N = 600$): max violation $\le 10^{-15}$.
3. Lemma 0 (Fourier multiplicativity $t(p*q) = t(p)t(q)$) across $10{,}000$ random pairs on $\mathbb{Z}/3\mathbb{Z}$: max error $8.3 \times 10^{-16}$.
4. The final lower bound (10) against $72{,}379$ feasible random Dirichlet pairs $(P, Q)$ on $\mathbb{Z}/6\mathbb{Z}$: minimum margin $+0.4811$ bits (confirming no counterexample to our lower bound).
5. Note on numerical optimization: multi-start SLSQP provides upper bounds on $f_q(u, v)$ and heuristic estimates of global minima, not proofs of lower bounds; Claim 1 does **not** rely on any numerical optimization.

## Novelty check

- We searched the literature via web search for Jog & Anantharam (2014, *IEEE Trans. Inf. Theory* 60(7):3773–3786, `arXiv:1207.6355`) and subsequent work on generalized Mrs. Gerber's Lemma on cyclic/abelian groups (including Madiman, Wang, Courtade, Ordentlich, Witsenhausen).
- **Important caveat:** We did not have direct full-text access to `arXiv:1207.6355` to verify the exact quantifier in Jog & Anantharam's original conjecture (whether they stated convexity for all cyclic/abelian groups or restricted it to prime/prime-power orders, or whether any later note already remarked on $\mathbb{Z}/6\mathbb{Z}$).
- Regardless of historical attribution, `problems/mrs-gerber-general.md` and the frozen Lean 4 statement `lean/InfoTheory/Problems/MrsGerberGeneral.lean` explicitly assert convexity for **every** integer $q \ge 2$ (`∀ (q : ℕ) (hq : 0 < q), 2 ≤ q → ...`), and Claim 1 provides a complete, self-contained, elementary disproof of that exact statement. Moreover, every step of Claim 1 uses only finite sums, basic calculus on 1-variable functions, and Jensen's inequality, making it directly amenable to formalization as `theorem disproof : ¬ InfoTheory.Problems.MrsGerberGeneral.Statement` in Lean 4.

## Dead ends

1. **Testing $v = 1$ on $\mathbb{Z}/6\mathbb{Z}$:** At first glance $f_6(1, 1) = 1$ and $f_6(\log_2 3, 1) = \log_2 3$ have secant line $y = u$, so any strict inequality $f_6(u, 1) > u$ would refute convexity. However, taking $Y = U_{H_2}$ and $X$ to be any $H_2$-invariant distribution with $H(X) = u \in [1, \log_2 6]$ yields $X + Y \stackrel{d}{=} X$ and hence $f_6(u, 1) = \max(1, u)$, which is convex. One must take $v > 1$ (specifically $v \in (1, \log_2 3)$) so that $Y$ cannot be supported inside a single $H_2$-coset.
2. **Right derivative at $u = 1^+$:** We initially checked whether $\left.\frac{\partial^+ f_6(u, v)}{\partial u}\right|_{u=1^+}$ could exceed the secant slope $\frac{\log_2 3 - v}{\log_2 3 - 1}$. In fact, for any full-support distribution $\tilde{Y}$ on $\mathbb{Z}/3\mathbb{Z}$, perturbing by $\tilde{X} = (1-p, p, 0)$ changes $H(\tilde{X} + \tilde{Y}) - H(\tilde{Y}) = O(p) = o(p \log_2(1/p)) = o(H(\tilde{X}))$, so $\left.\frac{\partial^+ f_3(\varepsilon, b)}{\partial \varepsilon}\right|_{\varepsilon=0^+} = 0$ and the slope at $u = 1^+$ is $0$.
3. **Applying Jensen to an affine lower bound $g(a, b) \le f_3(a, b)$:** To lower-bound $\mathbb{E}[f_3(H(X_3 \mid X_2), H(Y_3 \mid Y_2))]$ directly via Jensen, one needs a jointly convex function $g \le f_3$ on $[0, \log_2 3]^2$. Because $f_3(0,0) = 0$ and $f_3(\log_2 3, \log_2 3) = \log_2 3$, any affine function below $f_3$ on the whole square lies below $\frac{a+b}{2}$, so the convex lower envelope of $f_3$ is merely $\max(a, b)$, which fails to beat the secant line. Bypassing $f_3$ completely and applying Jensen in the **Fourier variable $t(p)$** (where $t(p * q) = t(p)t(q)$ factors exactly under independence of $X_2, Y_2$!) resolved this obstruction.
4. **Rényi-2 lower bound alone with Lemma 1 at $m = 1$:** Using only $t(p) \le \frac{3}{4}(\log_2 3 - H(p))$ and $H(r) \ge \log_2 3 - \log_2(1 + 2t(r))$ beats the secant line near $m = 0$ (where $\frac{9}{8\ln 2} < \frac{1}{\log_2 3 - 1}$), but drops to $1 + \log_2 3 - \log_2(1 + \frac{9}{8}) \approx 1.498 < \log_2 3$ at $m = 1$. Even adding Lemma 3 ($H(r) \ge \frac{4}{3}(1 - t(r))$) with Lemma 1 alone gives $1 + \frac{4}{3}(1 - (3/4)^2) = 1.5833 < 1.5850$, falling short by $0.0017$ bits at $m = 1$. Adding the tangent bound Lemma 2 ($t(p) \le \frac{1}{25} + \frac{7}{10}(\log_2 3 - H(p))$) pushes $m = 1$ up to $1.5893 > \log_2 3$, closing the proof cleanly.
5. **Global separability $\psi(x) - c(x - 1/3) \ge 0$ on $[0, 1]$:** Trying to prove Lemmas 1–3 by shifting each summand $\psi(p_i)$ by a linear term $c(p_i - 1/3)$ so that it is pointwise nonnegative on $[0, 1]$ fails because the sharp constants $\frac{3}{4}$ and $\frac{4}{3}$ are specific to $|\Delta_3| = 3$ (not all alphabet sizes). Parameterizing $\Delta_3$ by $(x, y) = (p_0, \frac{p_1 - p_2}{2})$ with $p_0 \ge p_1 \ge p_2$ yielded strict $y$-concavity for every $b > \ln 2$ and unified all three lemmas.

## References

- Problem specification: `problems/mrs-gerber-general.md` and `lean/InfoTheory/Problems/MrsGerberGeneral.lean` (no prior attempts in `attempts/mrs-gerber-general/`).
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, 19(6):769–772, 1973.
- H. S. Witsenhausen, "Entropy inequalities for discrete channels," *IEEE Trans. Inf. Theory*, 20(5):610–616, 1974.
- P. Harremoës and F. Topsøe, "Inequalities between entropy and index of coincidence derived from information diagrams," *IEEE Trans. Inf. Theory*, 47(7):2944–2960, 2001. (Related background on sharp $(H(p), \|p\|_2^2)$ regions; our Lemmas 1–3 are proved from scratch.)
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of order $2^n$," *IEEE Trans. Inf. Theory*, 60(7):3773–3786, 2014 (`arXiv:1207.6355`).
