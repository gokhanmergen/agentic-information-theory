---
problem: amplitude-constrained-awgn-support
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We first attack global monotonicity directly via the local analytic transition coordinates, deriving an exact MMSE-profile envelope identity for the transition slope $s'(A_0)$ and proving strict boundary-atom mass dominance ($m_K > m_{K-1}$) for every stationary finite input with $K \ge 3$ (yielding $w_A < 1/3$ for ternary inputs and $w_a < 1/2 < w_A$ for four-point inputs). When direct sign determination of $s'(A_0)$ stalls on exponentially tight cancellations between direct and re-optimization terms, we develop a **microlocal Gaussian-conjugation method** for arbitrary even polynomial weight profiles $\Phi(y) = A^{2/3} P(y/A)$. Combining a one-parameter conjugation flow $V_s$, an exact finite-order Hermite differential identity for $\partial_s V_s$, and a continuous Gaussian Gabor localization with Cauchy contour shifting, we characterize all admissible weight profiles by the pointwise phase condition $\max_{[-1,1]} |P'|\sqrt{P} < \pi/2$. Optimizing this variational inequality yields the sharp profile $\psi^\star(u) = (3\pi/4)^{2/3}(1-|u|)^{2/3}$, proves $(A-|y|)^{2/3}$-type weighted exponential flatness on every compact interior fraction of $[-A,A]$, and raises the rigorous leading constant in the $A^{4/3}$ lower bound on $K(A)$ to $(3/4)^{4/3}\pi^{-2/3} \approx 0.317674$ — a $37.7\%$ increase over `2026-12-03-codex-attack-awgn-support.md` ($\approx 0.230659$) and nearly double Firdaus–Barletta–Dytso ($\approx 0.163$) — together with local subinterval and closed-form stretched-exponential near-capacity lower bounds. Global support monotonicity remains open.

## Approach

### Part I: Direct attack on support monotonicity
To test whether global monotonicity of $K(A)$ can be proved by signing $s'(A_0)$ at every candidate transition $A_0$, we apply the envelope theorem to the scaling identity $V_A(A,t) = A^{-1}\operatorname{mmse}(X_t \mid X_t+Z)$ using the orthogonality of the MMSE estimator $m_0(y) = \mathbb{E}_{P_0}[X\mid X+Z=y]$. This collapses the heat-equation derivative of `2026-12-03-codex-attack-awgn-support.md` into the linear pairing $\int \mu_0\, d\dot P$ against the pointwise conditional MSE profile $\mu_0(x) = \mathbb{E}_Z[(x - m_0(x+Z))^2]$. Evaluating this decomposition on the high-precision transition data of `2026-11-30-claude-opus-5-5-transition-table.md` reveals why local sign arguments stall: at births ($K \ge 4$), the direct term $\mu_0(0)-\mu_0(A_0) \approx 0.621$ and the indirect re-optimization term $\int \mu_0\, d\dot P_u \approx -0.621$ cancel to the exponentially flat scale of $|i''(0)|$. Separately, reflecting the output density across the midpoint between the two outermost atoms yields a five-line proof of strict boundary-atom mass dominance $m_K > m_{K-1}$ for all $K \ge 3$.

### Part II: Microlocal Gaussian conjugation and optimal flatness profiles
In Firdaus–Barletta–Dytso [1] and `2026-12-03-codex-attack-awgn-support.md`, exponential flatness of $f_A^\star - c_A$ was proved for the quadratic weight $\Phi(y) = \alpha A^{2/3}(1 - y^2/A^2)$ by bounding the global $L^2$ arc length of the dilated Gaussian conjugation path, using a single global frequency cutoff $\Omega = \sqrt{\alpha} A^{1/3}$ paired with the global maximum coordinate $|y| \le A$. That pairing is wasteful in two distinct ways:
1. Near $y = \pm A$, where $|\Phi'(y)|$ is largest, the local weight $\Phi(y)$ vanishes, so high frequencies $\omega \approx \sqrt{\alpha} A^{1/3}$ cannot coexist with $|y| \approx A$.
2. Even after microlocalizing the quadratic weight (which doubles $\alpha^{3/2}$ from $\pi/4$ to $\pi/2$), a parabola does not saturate the local phase-velocity budget $|\Phi'(y)|\sqrt{\Phi(y)} < \pi/2$ uniformly across $(-A, A)$.

To capture both improvements without losing cancellation in the signed measure $\mu = c_A \mathbf{1}_W dx - dP_A^\star$ and without introducing cutoff artifacts, we introduce the interpolation $V_s(y) = \int_W \varphi(y-x) e^{s(\Phi(x)-\Phi(y))} d\nu(x)$ ($s \in [-1/2, 1/2]$) for an arbitrary even polynomial $\Phi(y) = A^{2/3} P(y/A)$. Polynomiality gives an exact finite-order differential identity $\partial_s V_s = \sum_{j=1}^m \frac{\Phi^{(j)}}{j!} Q_j(\mathcal{D}_s) V_s$. Integrating by parts in $\frac{d}{ds}\|V_s\|_{2,[-2A,2A]}^2$ and applying Grönwall's inequality establishes near-isometry along the flow, while a continuous Gaussian Gabor window $g_a(y) = (\pi L_0^2)^{-1/4} e^{-(y-a)^2/(2L_0^2)}$ ($L_0 = A^{1/3}$) paired with a Cauchy rectangle shift in $\mathbb{C}$ yields the sharp local frequency bound $\Omega(a)^2 = \Phi(a)_+ + O(\ln A)$ with zero boundary jumps. Optimizing the resulting condition $|P'|\sqrt{P} < \pi/2$ produces the pointwise maximal profile $\psi^\star(u) = (3\pi/4)^{2/3}(1-|u|)^{2/3}$ and its polynomial approximations, which feed directly into Gaussian deconvolution [1, Lemma 6].

## Claims

Work in unit Gaussian noise ($Z \sim \mathcal{N}(0,1)$, density $\varphi$) and measure information in nats. Write $P_A^\star$ for the unique capacity-achieving input on $W = [-A, A]$, $f_A^\star = \varphi * P_A^\star$ for its output density, $C(A)$ for the unit-noise capacity, $c_A = \exp(-C(A) - h(Z))$, $K(A) = |\operatorname{supp} P_A^\star|$, and $K_\varepsilon(A)$ for the minimum support size of any input on $[-A, A]$ with $C(A) - I(P) \le \varepsilon$. Define
$$
\alpha^\star := \left(\frac{3\pi}{4}\right)^{2/3} \approx 1.770682754,
\qquad
c^\star := \left(\frac{3}{4}\right)^{4/3}\pi^{-2/3} \approx 0.317674072.
$$

1. **[proved]** *(Microlocal polynomial-weight exponential flatness.)* Let $P : \mathbb{R} \to \mathbb{R}$ be any even polynomial of degree $m \ge 2$ such that $P(\pm 1) = 0$, $P(u) > 0$ for all $u \in (-1, 1)$, $P'(1) < 0$, and
   $$
   \theta(P) := \max_{u \in [-1, 1]} |P'(u)|\sqrt{P(u)} < \frac{\pi}{2}.
   $$
   Set $M_P := \max_{u \in [-1, 1]} |P'(u)|$. Then as $A \to \infty$,
   $$
   \int_{-A}^A \exp\!\Big(A^{2/3} P(y/A)\Big)\bigl(f_A^\star(y) - c_A\bigr)^2\,dy
   = O_P\!\left(c_A^2\bigl(1 + A^{1/3 + M_P}\ln A\bigr)\right).
   $$
   In particular, for the quadratic profile $P(u) = \alpha(1-u^2)$, this holds for every fixed $0 < \alpha < (\pi/2)^{2/3} \approx 1.3513$.

2. **[proved]** *(Variational extremal profile and polynomial approximation.)* Among all absolutely continuous functions $\psi : [-1, 1] \to [0, \infty)$ satisfying $\psi(\pm 1) = 0$ and $|\psi'(u)|\sqrt{\psi(u)} \le \pi/2$ a.e., the unique pointwise maximum is
   $$
   \psi^\star(u) := \alpha^\star(1 - |u|)^{2/3} \qquad (u \in [-1, 1]).
   $$
   Moreover, for every fixed $\alpha \in (0, \alpha^\star)$ and $\delta \in (0, 1)$, there exists an even polynomial $P$ admissible in Claim 1 such that $P(u) \ge \alpha(1 - |u|)^{2/3}$ for all $|u| \le 1 - \delta$. Consequently, for every fixed $\alpha \in (0, \alpha^\star)$ and $\delta \in (0, 1)$, there exists $C(\alpha, \delta) < \infty$ such that as $A \to \infty$,
   $$
   \int_{-(1-\delta)A}^{(1-\delta)A} \exp\!\Big(\alpha(A - |y|)^{2/3}\Big)\bigl(f_A^\star(y) - c_A\bigr)^2\,dy
   = O_{\alpha, \delta}\!\left(c_A^2 A^{C(\alpha, \delta)}\right).
   $$

3. **[proved]** *(Improved local and global $A^{4/3}$ support lower bounds.)* Fix $0 < \beta \le \infty$ and any subinterval $J = [a, b] \subseteq [-1, 1]$ with $a < b$. For any family of finite-support inputs $P_A$ on $[-A, A]$ satisfying $C(A) - I(P_A) \le e^{-\beta A^{2/3}}$ (zero gap when $\beta = \infty$),
   $$
   \liminf_{A \to \infty} \frac{|\operatorname{supp}(P_A) \cap A J|}{A^{4/3}}
   \ge \frac{1}{2\pi} \int_a^b \sqrt{\min\!\Big\{\alpha^\star (1 - |u|)^{2/3},\, \beta\Big\}}\,du.
   $$
   In particular:
   - *(Exact capacity, $\beta = \infty$, $J = [-1, 1]$):*
     $$
     \liminf_{A \to \infty} \frac{K(A)}{A^{4/3}} \ge c^\star = \left(\frac{3}{4}\right)^{4/3}\pi^{-2/3} \approx 0.317674.
     $$
   - *(Stretched-exponential gaps, $0 < \beta \le \alpha^\star$, $J = [-1, 1]$):*
     $$
     \liminf_{A \to \infty} \frac{K_{e^{-\beta A^{2/3}}}(A)}{A^{4/3}}
     \ge \frac{\sqrt{\beta}}{\pi}\left(1 - \frac{\beta^{3/2}}{3\pi}\right).
     $$

4. **[proved]** *(MMSE-profile envelope identity for support transitions.)* At any candidate transition amplitude $A_0 > 0$ in the analytic local coordinates $(A, u, t)$ of `2026-12-02-codex-scheduled.md`, let $P_0 = P_{A_0}^\star$, let $m_0(y) = \mathbb{E}_{P_0}[X \mid X + Z = y]$ be its posterior mean, and define the pointwise conditional MSE profile $\mu_0(x) := \mathbb{E}_Z[(x - m_0(x+Z))^2]$. Let $P_t = P(A_0, U(A_0, t), t)$ be the profiled stationary family at fixed amplitude $A_0$, with tangent signed distribution $\dot P = \partial_t P_t|_{t=0}$. Then the derivative of the transition function $s(A) = V_t(A, 0)$ satisfies
   $$
   A_0 s'(A_0) = \frac{d}{dt}\Big|_{t=0}\operatorname{mmse}(X_t \mid X_t + Z)
   = \int \mu_0(x)\,d\dot P(x),
   $$
   where for a split at $0$ the distributional term $\frac{1}{2}w_0\delta_0''$ acts as $\frac{1}{2}w_0\mu_0''(0)$.

5. **[proved]** *(Strict boundary-atom mass dominance.)* Let $P = \sum_{j=1}^K m_j \delta_{x_j}$ ($K \ge 3$, $x_1 < x_2 < \dots < x_K$, $m_j > 0$) be any finite input satisfying $i_P(x_K) = i_P(x_{K-1})$, where $i_P(x) = D(\mathcal{N}(x, 1) \| \varphi * P)$. Then $m_K > m_{K-1}$ strictly (and symmetrically $m_1 > m_2$ if $i_P(x_1) = i_P(x_2)$). In particular:
   - At every amplitude $A > A_1$ (the binary threshold), the unique optimal symmetric ternary input $w_A\delta_0 + \frac{1-w_A}{2}(\delta_{-A} + \delta_A)$ satisfies $w_A < 1/3$.
   - For every $A > 0$ and $a \in (0, A)$, any symmetric stationary four-point input on $\{-A, -a, a, A\}$ satisfies $w_a < 1/2 < w_A$, where $w_a$ and $w_A$ are the total inner and outer pair masses.

## Details

### 1. Proof of Claim 1 (Microlocal polynomial-weight exponential flatness)

Write $c = c_A$, $f = f_A^\star$, $g = \ln(f/c)$, $W = [-A, A]$, $d\mu = c\mathbf{1}_W\,dx - dP_A^\star$, and $Q_A(y) = Q(A - y) + Q(A + y)$, where $Q$ is the standard Gaussian upper tail. Fix an even polynomial $P$ of degree $m \ge 2$ satisfying the hypotheses of Claim 1, and set
$$
\Phi(y) := A^{2/3} P(y/A), \qquad \chi(y) := e^{\Phi(y)}, \qquad d\nu(x) := e^{\frac{1}{2}\Phi(x)} d\mu(x).
$$
Let $M_P := \max_{|u|\le 1}|P'(u)|$ and $M_P^{(2)} := \max_{|u|\le 2}|P'(u)|$. All implicit $O(\cdot)$ constants below may depend on $P$ (and thus $m$), never on $A$ or $s$.

We use the basic properties of $P_A^\star$ from Firdaus–Barletta–Dytso [1, Lemmas 1–4 and Theorem 1] (also summarized in `2026-12-03-codex-attack-awgn-support.md` and `2026-12-03-codex-scheduled.md`): $2Ac \to 1$, $\|\mu\|_{\rm TV} \le 1 + 2Ac = O(1)$, $-b_0 \le g \le 1$ on $W$ for an absolute $b_0$, $|g'| \le \sqrt{2(1-g)}$ on $W$, $f(\pm(A+r)) \le c e^{1-r^2/2}$ and $f(\pm(A+r)) \ge c e^{-2 - \sqrt{6}r - r^2/2}$ for $r \ge 0$, and $g = o(1)$ uniformly on the core $W^{\rm core} := [-A + w, A - w]$ where $w := A^{1/3}\ln A$.

#### Step 1.1: KKT inequality and contradiction setup
Since $P(\pm 1) = 0$, the mean value theorem gives $0 \le \Phi(y) \le M_P A^{-1/3}(A - |y|)$ on $W$. For $A \ge (2 M_P)^3$, we have $\Phi(y) \le \frac{1}{2}(A - |y|)$ on $W$. Smith's KKT condition states that $(\varphi * g)(x) = C(A) - i(x) \ge 0$ on $W$, with equality on $\operatorname{supp} P_A^\star$. Multiplying by $\chi(x) > 0$, integrating against $d\mu = c\mathbf{1}_W dx - dP_A^\star$, and applying Fubini (justified by $|g(y)| = O(1+y^2)$ and finite support of $\chi\mu$) yields
$$
0 \le \int_W \chi(x)(\varphi * g)(x)\,d\mu(x)
= \int_W g(y)(\varphi * (\chi\mu))(y)\,dy
  + \int_{\mathbb{R} \setminus W} g(y)(\varphi * (\chi\mu))(y)\,dy.
$$
Define
$$
V_-(y) := e^{\frac{1}{2}\Phi(y)}(\varphi * \mu)(y),
\qquad
V_+(y) := e^{-\frac{1}{2}\Phi(y)}(\varphi * (\chi\mu))(y),
\qquad
E := \int_W \chi(y)(f(y) - c)g(y)\,dy.
$$
On $W$, $(\varphi * \mu)(y) = c - f(y) - cQ_A(y)$, so $f - c = -(\varphi * \mu) - cQ_A$ and
$$
E = -\langle \chi^{1/2}g, V_- \rangle_W - c\int_W \chi(y)Q_A(y)g(y)\,dy
\le \langle \chi^{1/2}g, V_+ - V_- \rangle_W - c\int_W \chi Q_A g + \int_{\mathbb{R}\setminus W} g(\varphi*(\chi\mu)).
$$
For $y \in [0, A]$ with $r = A - y \ge 0$, $\chi(y)Q_A(y) \le e^{r/2}(e^{-r^2/2} + e^{-(2A-r)^2/2}) \le 2 e^{r/2 - r^2/2}$, so $\|\chi^{1/2}Q_A\|_{2,W} = O(1)$ and $c\int_W \chi Q_A |g| = O(c)$. For $y = A + r$ ($r \ge 0$), completing the square in $\varphi(A+r-x)e^{(A-x)/2}$ gives
$$
|(\varphi*(\chi\mu))(A+r)|
\le \int_{-A}^A \varphi(A+r-x)e^{(A-x)/2}(c\,dx + dP_A^\star(x))
= e^{1/8 - r/2}\bigl(c\,Q(r - \tfrac{1}{2}) + f(A + r - \tfrac{1}{2})\bigr).
\tag{1}
$$
Since $f \le e c$ globally and $f(A + t) \le c e^{1-t^2/2}$ for $t \ge 0$, (1) is $O(c) e^{-r/2 - (r-1/2)_+^2/2}$. Because $|g(A+r)| = O(1+r^2)$ and the left tail is symmetric, $\int_{\mathbb{R}\setminus W} |g(\varphi*(\chi\mu))| = O(c)$. Hence
$$
E \le O(c) + \langle \chi^{1/2} g, V_+ - V_- \rangle_W.
\tag{2}
$$

On $W \setminus W^{\rm core}$ ($A - |y| \le w = A^{1/3}\ln A$), we have $\Phi(y) \le M_P A^{-1/3} w = M_P\ln A$, so
$$
\rho_A := 1 + \int_{W \setminus W^{\rm core}} \chi(y)\,dy \le 1 + 2 A^{1/3 + M_P}\ln A.
$$
Assume for contradiction that along a diverging sequence of amplitudes $A$,
$$
\frac{\|V_-\|_{2,W}}{c\sqrt{\rho_A}} \longrightarrow \infty.
\tag{3}
$$
Since $g = o(1)$ uniformly on $W^{\rm core}$ (so $|g - (e^g - 1)| = o(1)|e^g - 1|$ there) and both $g$ and $e^g$ are $O(1)$ on $W \setminus W^{\rm core}$, the identity $\chi^{1/2}(e^g - 1) = -c^{-1}V_- - \chi^{1/2}Q_A$ together with $\|\chi^{1/2}Q_A\|_{2,W} = O(1) = o(\|V_-\|_{2,W}/c)$ yields
$$
\|\chi^{1/2}g + c^{-1}V_-\|_{2,W} = o(\|V_-\|_{2,W}/c),
\qquad
E = (1 + o(1))\|V_-\|_{2,W}^2 / c.
\tag{4}
$$

#### Step 1.2: One-parameter conjugation flow and exact operator identity
For $s \in [-1/2, 1/2]$ and $y \in \mathbb{R}$, define the interpolating family
$$
V_s(y) := \int_W K_s(y, x)\,d\nu(x),
\qquad
K_s(y, x) := \varphi(y - x)\,e^{s(\Phi(x) - \Phi(y))}.
$$
Then $V_{-1/2} = V_-$ and $V_{+1/2} = V_+$. Notice that
$$
\partial_y K_s(y, x) = \bigl((x - y) - s\Phi'(y)\bigr) K_s(y, x).
$$
Introducing the first-order differential operator $\mathcal{D}_s := \partial_y + s\Phi'(y)$, we have $(x - y)K_s = \mathcal{D}_s K_s$. Moreover, for every $j \ge 0$,
$$
\mathcal{D}_s\bigl((x - y)^j K_s\bigr) = -j(x - y)^{j-1} K_s + (x - y)^{j+1} K_s,
$$
so induction gives $(x - y)^j K_s(y, x) = Q_j(\mathcal{D}_s) K_s(y, x)$, where the polynomials $Q_j$ are defined recursively by $Q_0(D) = 1$, $Q_1(D) = D$, and $Q_{j+1}(D) = D Q_j(D) + j Q_{j-1}(D)$. Because $\Phi$ is a polynomial of degree $m$, Taylor's formula $\Phi(x) - \Phi(y) = \sum_{j=1}^m \frac{\Phi^{(j)}(y)}{j!}(x - y)^j$ is exact. Differentiating under the integral sign (justified since $W$ is compact) gives the exact operator identity
$$
\partial_s V_s(y)
= \sum_{j=1}^m \frac{\Phi^{(j)}(y)}{j!}\,Q_j(\mathcal{D}_s) V_s(y)
= \Phi'(y)\partial_y V_s(y) + s(\Phi'(y))^2 V_s(y) + \sum_{j=2}^m \frac{\Phi^{(j)}(y)}{j!}\,Q_j(\mathcal{D}_s) V_s(y).
\tag{5}
$$

#### Step 1.3: Exterior bounds on $[-2A, 2A] \setminus W$
For $y = A + r$ with $0 \le r \le A$, we have $|\Phi(A+r)| = |\Phi(A+r) - \Phi(A)| \le M_P^{(2)} A^{-1/3} r$. For large $A$ with $M_P^{(2)} A^{-1/3} \le 1/2$, we have $e^{-s\Phi(A+r)} \le e^{r/4}$ uniformly for $s \in [-1/2, 1/2]$. Since $s + \frac{1}{2} \in [0, 1]$ and $\Phi(x) \ge 0$ on $W$, we have $e^{(s+1/2)\Phi(x)} \le \chi(x) \le e^{(A-x)/2}$, and (1) gives
$$
|V_s(A + r)| \le e^{r/4} \cdot O(c) e^{-r/2 - (r-1/2)_+^2/2} = O(c) e^{-r/4 - (r-1/2)_+^2/2}.
$$
Differentiating $k \le m$ times in $y$ multiplies the kernel by polynomials in $(y-x)$ and $\Phi^{(r)}(y)$ (bounded by $O_k(1 + r^k)$), yielding the same Gaussian tail. By symmetry on $[-2A, -A]$, uniformly in $s \in [-1/2, 1/2]$ and $0 \le k \le m$,
$$
\|\partial_y^k V_s\|_{2, [-2A, 2A] \setminus W} = O_k(c).
\tag{6}
$$

#### Step 1.4: Continuous Gabor localization and Cauchy contour shift
Set $L_0 := A^{1/3}$ and define the Gaussian Gabor window
$$
g_a(y) := (\pi L_0^2)^{-1/4} \exp\!\left(-\frac{(y - a)^2}{2 L_0^2}\right) \qquad (a, y \in \mathbb{R}).
$$
Then $\int_{-\infty}^\infty g_a(y)^2\,da = 1$ for every $y \in \mathbb{R}$, and for every $r \ge 0$, $\int_{-\infty}^\infty (g_a^{(r)}(y))^2\,da = c_r L_0^{-2r} = c_r A^{-2r/3}$ with $c_0 = 1$ and $c_1 = 1/2$. Also $\int_{-\infty}^\infty g_a(y)^2 (y-a)^2\,da = L_0^2/2 = A^{2/3}/2$, and for every $y \in W = [-A, A]$,
$$
\int_{|a| > A + A^{1/2}} g_a(y)^2\,da \le \frac{2}{\sqrt{\pi} L_0}\int_{A^{1/2}}^\infty e^{-t^2/L_0^2}\,dt = O(e^{-A^{1/3}}).
\tag{7}
$$

Fix $s \in [-1/2, 1/2]$ and $a \in I_A := [-A - A^{1/2}, A + A^{1/2}]$. Because $P(\pm 1) = 0$ and $P'(1) < 0$ (and $P'(-1) > 0$ by evenness), for all sufficiently large $A$ we have $\Phi(a) \le 0$ whenever $A < |a| \le A + A^{1/2}$; hence $\Phi(a) \le \Phi(a)_+$ for all $a \in I_A$. Define $f_a(y) := \mathbf{1}_{[-2A, 2A]}(y) g_a(y) V_s(y)$ and $F_{a,k}(y) := \mathbf{1}_{[-2A, 2A]}(y) \partial_y^k(g_a V_s)(y)$ for $0 \le k \le m$.

We bound $|\widehat{f_a}(\omega)| = \bigl|\int_{-2A}^{2A} e^{-i\omega y} g_a(y) V_s(y)\,dy\bigr|$ for $|\omega| \le A^{1/2}$ by shifting the $y$-contour in the entire integrand to the horizontal segment $z = t - i\tau_0$ ($t \in [-2A, 2A]$) with $\tau_0 := \tilde\tau \omega$, where $\tilde\tau := L_0^2/(1 + L_0^2) = 1 - (1 + A^{2/3})^{-1}$. On the vertical segments $z = \pm 2A - iu$ ($u$ between $0$ and $\tau_0$), we have $-\omega u \le 0$, $|t - x| \ge A$ for all $x \in W$, $u^2 \le A$, and $|\Phi(\pm 2A - iu)| = O(A^{2/3})$, so the vertical sides contribute $O(e^{-A^2/3})$. On the horizontal segment $z = t - i\tau_0$, Taylor expansion of the polynomial $\Phi$ gives
$$
\operatorname{Re}\Phi(t - i\tau_0) = \Phi(t) + \sum_{r=2}^m \operatorname{Re}\!\left(\frac{\Phi^{(r)}(t)}{r!}(-i\tau_0)^r\right)
= \Phi(t) + O\!\left(A^{2/3}\frac{\tau_0^2}{A^2}\right) = \Phi(t) + O(A^{-1/3}),
$$
because the $r=1$ term $-i\tau_0\Phi'(t)$ is purely imaginary and $|\tau_0| \le A^{1/2}$. The real part of the exponent in $e^{-i\omega z} g_a(z) K_s(z, x) e^{\Phi(x)/2}$ is therefore
$$
-\omega\tau_0 + \frac{\tau_0^2}{2\tilde\tau} - \frac{(t-a)^2}{2 L_0^2} - \frac{(t-x)^2}{2} + \left(\frac{1}{2}+s\right)\Phi(x) - s\Phi(t) + O(A^{-1/3}).
$$
Here $-\omega\tau_0 + \tau_0^2/(2\tilde\tau) = -\frac{1}{2}\tilde\tau\omega^2$. Moreover, writing $(\frac{1}{2}+s)\Phi(x) - s\Phi(t) = \frac{1}{2}\Phi(a) + (\frac{1}{2}+s)(\Phi(x)-\Phi(a)) - s(\Phi(t)-\Phi(a))$ and using $|\Phi'(u)| \le M_P^{(2)} A^{-1/3}$ on $[-2A, 2A]$ gives
$$
\left(\frac{1}{2}+s\right)\Phi(x) - s\Phi(t)
\le \frac{1}{2}\Phi(a)_+ + \frac{3}{2} M_P^{(2)} A^{-1/3} |t - a| + M_P^{(2)} A^{-1/3} |t - x|.
$$
Completing the squares against $-\frac{(t-a)^2}{4L_0^2}$ and $-\frac{(t-x)^2}{2}$ adds at most $\frac{9}{4}(M_P^{(2)})^2 L_0^2 A^{-2/3} + \frac{1}{2}(M_P^{(2)})^2 A^{-2/3} = O(1)$, leaving $-\frac{(t-a)^2}{4L_0^2}$ whose integral over $t \in [-2A, 2A]$ is at most $2\sqrt{\pi}L_0$. Multiplying by $(\pi L_0^2)^{-1/4}\|\mu\|_{\rm TV}$ yields, uniformly for $a \in I_A$, $s \in [-1/2, 1/2]$, and $|\omega| \le A^{1/2}$,
$$
|\widehat{f_a}(\omega)| \le C_1 L_0^{1/2} \exp\!\left(-\frac{1}{2}\tilde\tau\omega^2 + \frac{1}{2}\Phi(a)_+\right) + O(e^{-A^2/3}).
\tag{8}
$$

Now apply Plancherel to $F_{a,k}$ ($1 \le k \le m$):
$$
\|\partial_y^k(g_a V_s)\|_{2, [-2A, 2A]}^2
= \frac{1}{2\pi}\int_{|\omega|\le A^{1/2}} |\widehat{F_{a,k}}(\omega)|^2\,d\omega
+ \frac{1}{2\pi}\int_{|\omega| > A^{1/2}} |\widehat{F_{a,k}}(\omega)|^2\,d\omega.
$$
- *Low/medium frequencies ($|\omega| \le A^{1/2}$):* Integrating by parts $k$ times gives $\widehat{F_{a,k}}(\omega) = (i\omega)^k\widehat{f_a}(\omega) + B_{a,k}(\omega)$, where the boundary terms at $y = \pm 2A$ satisfy $|B_{a,k}(\omega)| = O_k(e^{-A^2/4})$ (since $|y - x| \ge A$ on $W$). Set $\Omega(a)^2 := \Phi(a)_+ + (24 + 2m)\ln A$. On $|\omega| \le \Omega(a)$, $\frac{1}{2\pi}\int_{|\omega|\le \Omega(a)} \omega^{2k}|\widehat{f_a}(\omega)|^2\,d\omega \le \Omega(a)^{2k}\|g_a V_s\|_{2,[-2A,2A]}^2$. On $\Omega(a) < |\omega| \le A^{1/2}$, since $\tilde\tau \ge 3/4$ for large $A$ and $\Phi(a)_+/(1 + A^{2/3}) = O(1)$, we have $\tilde\tau\omega^2 - \Phi(a)_+ \ge \frac{3}{4}(24+2m)\ln A - O(1) = (18 + \frac{3}{2}m)\ln A - O(1)$, so (8) yields $\frac{1}{2\pi}\int_{\Omega(a) < |\omega| \le A^{1/2}} \omega^{2k}|\widehat{f_a}(\omega)|^2\,d\omega = O_k(L_0 A^{k + 1/2} A^{-18 - 3m/2}) = O_k(A^{-16})$.
- *High frequencies ($|\omega| > A^{1/2}$):* Integrating by parts once gives
  $$
  \widehat{F_{a,k}}(\omega) = \left[\frac{e^{-i\omega y}}{-i\omega}\partial_y^k(g_a V_s)(y)\right]_{-2A}^{2A}
  + \frac{1}{i\omega}\int_{-2A}^{2A} e^{-i\omega y}\partial_y^{k+1}(g_a V_s)(y)\,dy.
  $$
  The boundary terms are $O_k(|\omega|^{-1}e^{-A^2/3})$. For the integral, shift the contour to $z = t - i\tau_0$ with $\tau_0 := \operatorname{sgn}(\omega) A^{1/2}$. The vertical sides again contribute $O_k(e^{-A^2/3})$. On the horizontal segment, $-\omega\tau_0 + \tau_0^2/(2\tilde\tau) = -|\omega|A^{1/2} + A/(2\tilde\tau) \le -\frac{1}{3}|\omega|A^{1/2} \le -\frac{1}{3}A$, which dominates the $O(A^{2/3})$ weight and polynomial prefactors from $\partial_y^{k+1}$, giving $|\widehat{F_{a,k}}(\omega)| \le O_k(|\omega|^{-1}e^{-A/4})$. Squaring and integrating over $|\omega| > A^{1/2}$ yields $O_k(e^{-A/2})$.

Combining both frequency ranges gives, uniformly for $a \in I_A$, $s \in [-1/2, 1/2]$, and $1 \le k \le m$,
$$
\|\partial_y^k(g_a V_s)\|_{2, [-2A, 2A]}^2
\le \bigl(\Phi(a)_+ + (24 + 2m)\ln A\bigr)^k \|g_a V_s\|_{2, [-2A, 2A]}^2 + O_k(A^{-15}).
\tag{9}
$$

#### Step 1.5: Global derivative bounds, near-isometry, and arc-length contradiction
By (7) and (6), for every $1 \le k \le m$,
$$
\|\partial_y^k V_s\|_{2,[-2A,2A]}^2
\le \bigl(1 + O(e^{-A^{1/3}})\bigr)\int_{I_A} \|g_a \partial_y^k V_s\|_{2,[-2A,2A]}^2\,da + O_k(c^2).
$$
Writing $g_a \partial_y^k V_s = \partial_y^k(g_a V_s) - \sum_{r=1}^k \binom{k}{r} g_a^{(r)} \partial_y^{k-r} V_s$, using $\int_{\mathbb{R}}(g_a^{(r)}(y))^2\,da = c_r A^{-2r/3}$ and (9), induction on $k = 0, 1, \dots, m$ yields
$$
\|\partial_y^k V_s\|_{2, [-2A, 2A]} \le C_k A^{k/3}\|V_s\|_{2, [-2A, 2A]} + O_k(c) \qquad (0 \le k \le m).
\tag{10}
$$
Now expand each higher-order term $\Phi^{(j)}(y) Q_j(\mathcal{D}_s) V_s(y)$ ($2 \le j \le m$) in (5). It is a fixed linear combination of terms $\Phi^{(j)}(y)\Phi^{(r_1)}(y)\cdots\Phi^{(r_q)}(y)\partial_y^k V_s(y)$ with $r_i \ge 1$ and $k + \sum_{i=1}^q r_i \le j$ (hence $k \le j - q$). Since $|\Phi^{(r)}(y)| = O(A^{2/3 - r})$ on $[-2A, 2A]$, (10) bounds the $L^2([-2A, 2A])$ norm of every such term by
$$
O\!\left(A^{2/3 - j + \sum_{i=1}^q(2/3 - r_i) + k/3}\right)\|V_s\|_{2,[-2A,2A]} + O(A^{-4/3}c)
= O(A^{-2/3})\|V_s\|_{2,[-2A,2A]} + O(A^{-4/3}c),
\tag{11}
$$
because $2/3 - j - q/3 + (j-q)/3 = (2 - 2j - 2q)/3 \le -2/3$ for all $j \ge 2$. The term $s(\Phi')^2 V_s$ in (5) also has norm $O(A^{-2/3})\|V_s\|_{2,[-2A,2A]}$.

To prove near-isometry, differentiate $\|V_s\|_{2,[-2A,2A]}^2$ in $s$ using (5):
$$
\frac{d}{ds}\|V_s\|_{2,[-2A,2A]}^2
= 2\int_{-2A}^{2A} \Phi'(y) V_s(y)\partial_y V_s(y)\,dy + 2\int_{-2A}^{2A} V_s(y)\bigl(\partial_s V_s - \Phi'\partial_y V_s\bigr)\,dy.
$$
Integrating the first integral by parts gives $[\Phi' V_s^2]_{-2A}^{2A} - \int_{-2A}^{2A} \Phi'' V_s^2\,dy = O(e^{-A^2/2}) + O(A^{-4/3})\|V_s\|_{2,[-2A,2A]}^2$. Applying Cauchy–Schwarz and (11) to the second integral yields
$$
\left|\frac{d}{ds}\bigl(\|V_s\|_{2,[-2A,2A]}^2 + c^2\bigr)\right|
\le O(A^{-2/3})\bigl(\|V_s\|_{2,[-2A,2A]}^2 + c^2\bigr).
$$
By Grönwall's inequality on $s \in [-1/2, 1/2]$, together with $\|V_{-1/2}\|_{2,[-2A,2A]} \ge \|V_-\|_{2,W} \gg c$ from (3) and the exterior bound (6), we conclude that uniformly in $s \in [-1/2, 1/2]$,
$$
\|V_s\|_{2, [-2A, 2A]} = (1 + o(1))\|V_-\|_{2, W} = (1 + o(1))\|V_s\|_{2, W}.
\tag{12}
$$

Finally, we bound $\|\Phi'\partial_y V_s\|_{2,[-2A,2A]}$. On $[-2A, 2A] \setminus W$, (6) gives $O(A^{-1/3}c) = o(\|V_s\|_{2,[-2A,2A]})$. On $W$, using (7) and the triangle inequality in $L^2(I_A \times W)$ to replace $\Phi'(y)$ by $\Phi'(a)$ and $g_a\partial_y V_s$ by $\partial_y(g_a V_s) - g_a' V_s$:
- Since $|\Phi'(y) - \Phi'(a)| \le \|\Phi''\|_{\infty,[-2A,2A]}|y - a| = O(A^{-4/3})|y - a|$ and $\int_{\mathbb{R}} g_a(y)^2(y-a)^2\,da = A^{2/3}/2$, (10) gives
  $$
  \bigl\|g_a(y)(\Phi'(y)-\Phi'(a))\partial_y V_s(y)\bigr\|_{L^2(I_A \times W)}^2
  = O(A^{-2})\|\partial_y V_s\|_{2,W}^2 = O(A^{-4/3})\|V_s\|_{2,[-2A,2A]}^2.
  $$
- Since $\int_{\mathbb{R}} (g_a'(y))^2\,da = \frac{1}{2}A^{-2/3}$ and $\|\Phi'\|_{\infty,I_A} = O(A^{-1/3})$,
  $$
  \bigl\|\Phi'(a) g_a'(y) V_s(y)\bigr\|_{L^2(I_A \times W)}^2
  = O(A^{-4/3})\|V_s\|_{2,[-2A,2A]}^2.
  $$
- For the leading term, (9) with $k = 1$ gives
  $$
  \int_{I_A} (\Phi'(a))^2\|\partial_y(g_a V_s)\|_{2,[-2A,2A]}^2\,da
  \le \int_{I_A} (\Phi'(a))^2\bigl(\Phi(a)_+ + (24+2m)\ln A\bigr)\|g_a V_s\|_{2,[-2A,2A]}^2\,da + O(A^{-14}).
  $$
  For $a \in [-A, A]$, $(\Phi'(a))^2\Phi(a)_+ = |P'(a/A)|^2 P(a/A) \le \theta(P)^2$; for $a \in I_A \setminus [-A, A]$, $\Phi(a)_+ = 0$; and in all cases $(\Phi'(a))^2(24+2m)\ln A = O(A^{-2/3}\ln A)$. Since $\int_{I_A}\|g_a V_s\|_{2,[-2A,2A]}^2\,da \le \|V_s\|_{2,[-2A,2A]}^2$ and $\|V_s\|_{2,[-2A,2A]} \gg c \gg A^{-7}$, combining with (5) and (11) yields
  $$
  \|\partial_s V_s\|_{2,[-2A,2A]} \le \bigl(\theta(P) + o(1)\bigr)\|V_s\|_{2,[-2A,2A]}.
  $$

Let $U_s := V_s / \|V_s\|_{2,[-2A,2A]}$ be the unit-sphere path in $L^2([-2A, 2A])$ for $s \in [-1/2, 1/2]$. Then $\|\partial_s U_s\|_{2,[-2A,2A]} \le \|\partial_s V_s\|_{2,[-2A,2A]}/\|V_s\|_{2,[-2A,2A]} \le \theta(P) + o(1)$. Integrating over $s \in [-1/2, 1/2]$ (length $1$), the angle between $U_{-1/2}$ and $U_{+1/2}$ is at most $\theta(P) + o(1)$. Together with (6) and (12), this yields
$$
\langle V_-, V_+ \rangle_W
= \langle V_{-1/2}, V_{+1/2} \rangle_{[-2A, 2A]} + O(c^2)
\ge \bigl(\cos\theta(P) - o(1)\bigr)\|V_-\|_{2,W}^2.
\tag{13}
$$
On the other hand, substituting (4) and (12) into (2) cancels the leading $\|V_-\|_{2,W}^2/c$ term and forces $\langle V_-, V_+ \rangle_W \le o(\|V_-\|_{2,W}^2)$, contradicting (13) because $\theta(P) < \pi/2$ implies $\cos\theta(P) > 0$. Thus (3) is impossible, so $\|V_-\|_{2,W} = O_P(c\sqrt{\rho_A})$. Using $f - c = -\chi^{-1/2}V_- - cQ_A$ and $\|\chi^{1/2}Q_A\|_{2,W} = O(1)$ proves Claim 1. For $P(u) = \alpha(1-u^2)$, $|P'(u)|\sqrt{P(u)} = 2\alpha^{3/2}|u|\sqrt{1-u^2} \le \alpha^{3/2}$ (attained at $|u| = 1/\sqrt{2}$), which is strictly less than $\pi/2$ iff $\alpha < (\pi/2)^{2/3}$.

---

### 2. Proof of Claim 2 (Variational extremal profile and polynomial approximation)

Let $\psi : [-1, 1] \to [0, \infty)$ be any absolutely continuous function with $\psi(\pm 1) = 0$ and $|\psi'(u)|\sqrt{\psi(u)} \le \pi/2$ a.e. Then $h(u) := \psi(u)^{3/2}$ is absolutely continuous with $h(\pm 1) = 0$ and $|h'(u)| = \frac{3}{2}|\psi'(u)|\sqrt{\psi(u)} \le \frac{3\pi}{4}$ a.e. Integrating from $-1$ to $u$ and from $u$ to $1$ gives
$$
\psi(u)^{3/2} \le \frac{3\pi}{4}\min(1 + u, 1 - u) = \frac{3\pi}{4}(1 - |u|)
\implies \psi(u) \le \left(\frac{3\pi}{4}\right)^{2/3}(1 - |u|)^{2/3} = \psi^\star(u)
$$
for all $u \in [-1, 1]$, with equality everywhere for $\psi^\star$.

To construct an admissible even polynomial for fixed $\alpha \in (0, \alpha^\star)$ and $\delta \in (0, 1)$, pick $\alpha_1 \in (\alpha, \alpha^\star)$ and $\sigma \in (0, 1/4)$. Define
$$
d_\sigma(u) := \sqrt{1 + \sigma^2} - \sqrt{u^2 + \sigma^2},
\qquad
\psi_{\alpha_1, \sigma}(u) := \alpha_1\Bigl((d_\sigma(u) + \sigma)^{2/3} - \sigma^{2/3}\Bigr) \qquad (u \in [-1, 1]).
$$
Since $\sqrt{1+\sigma^2} \ge 1$ and $\sqrt{u^2+\sigma^2} \le |u| + \sigma$, we have $d_\sigma(u) + \sigma \ge 1 - |u|$, so $\psi_{\alpha_1,\sigma}(u) \ge \alpha_1(1-|u|)^{2/3} - \alpha_1\sigma^{2/3}$. Moreover $\psi_{\alpha_1,\sigma} \in C^\infty([-1,1])$ is even, vanishes at $\pm 1$, and satisfies
$$
\psi_{\alpha_1,\sigma}'(u) = -\frac{2}{3}\alpha_1(d_\sigma(u)+\sigma)^{-1/3}\frac{u}{\sqrt{u^2+\sigma^2}},
\qquad
|\psi_{\alpha_1,\sigma}'(u)|\sqrt{\psi_{\alpha_1,\sigma}(u)} \le \frac{2}{3}\alpha_1^{3/2} < \frac{\pi}{2}.
$$
The function $q(u) := -\psi_{\alpha_1,\sigma}'(u)/u$ is continuous, even, and strictly positive on $[-1, 1]$ ($q_{\min} := \min_{[-1,1]} q > 0$). By Weierstrass approximation applied to $t \mapsto q(\sqrt{t})$ on $[0, 1]$, for any $\eta \in (0, q_{\min}/2)$ there is a polynomial $R_0(t)$ with $\sup_{t\in[0,1]}|R_0(t) - q(\sqrt{t})| \le \eta$. Define the even polynomial
$$
P(u) := \frac{1}{2}\int_{u^2}^1 R_0(t)\,dt.
$$
Then $P(\pm 1) = 0$, $P'(u) = -u R_0(u^2) < 0$ on $(0, 1]$ (so $P'(1) < 0$ and $P > 0$ on $(-1, 1)$), $\|P' - \psi_{\alpha_1,\sigma}'\|_\infty \le \eta$, and $\|P - \psi_{\alpha_1,\sigma}\|_\infty \le \eta/2$. Choosing $\sigma$ small enough that $\alpha_1\sigma^{2/3} \le \frac{1}{2}(\alpha_1 - \alpha)\delta^{2/3}$ and then $\eta$ sufficiently small gives $\theta(P) < \pi/2$ and $P(u) \ge \alpha(1-|u|)^{2/3}$ for all $|u| \le 1 - \delta$. Applying Claim 1 yields Claim 2.

---

### 3. Proof of Claim 3 (Local and global $A^{4/3}$ support lower bounds)

Fix $0 < \beta \le \infty$, $J = [a, b] \subseteq [-1, 1]$, and finite-support inputs $P_A$ on $[-A, A]$ with output densities $f_A = \varphi * P_A$ and $C(A) - I(P_A) \le e^{-\beta A^{2/3}}$ (zero when $\beta = \infty$). By Smith's KKT condition and the divergence decomposition, $D(f_A \| f_A^\star) \le C(A) - I(P_A)$. Since $f_A, f_A^\star \le \varphi(0)$, $\|f_A - f_A^\star\|_2^2 \le 4\varphi(0) H^2(f_A, f_A^\star) \le 4\varphi(0) D(f_A \| f_A^\star) = O(e^{-\beta A^{2/3}})$ (and $0$ for $\beta = \infty$).

Fix $\alpha \in (0, \alpha^\star)$, $\delta \in (0, 1/4)$, and $\eta \in (0, 1)$. Choose an admissible even polynomial $P$ via Claim 2 with $P(u) \ge \alpha(1 - |u|)^{2/3}$ for all $|u| \le 1 - \delta/2$. For any $t$ with $|t| \le (1-\delta)A$, set $r = A^{1/2}$. For large $A$, $[t-r, t+r] \subseteq [-(1-\delta/2)A, (1-\delta/2)A]$, and on $[t-r, t+r]$ we have
$$
A^{2/3} P(y/A) \ge A^{2/3} P(t/A) - M_P A^{-1/3} r \ge \alpha A^{2/3}(1 - |t|/A)^{2/3} - M_P A^{1/6}.
$$
Setting $m(t) := \min\{\alpha(1 - |t|/A)^{2/3}, \beta\}$, Claim 1 and the $L^2$ distance $\|f_A - f_A^\star\|_2$ give uniformly over $|t| \le (1-\delta)A$:
$$
\|f_A - c_A\|_{2, [t-r, t+r]} \le \exp\!\left(-\frac{1}{2} m(t) A^{2/3} + o(A^{2/3})\right).
$$
Applying the Gaussian deconvolution inequality [1, Lemma 6] with $a_0 = c_A$, $r = A^{1/2}$, $T_t = A^{1/3}\sqrt{(1-\eta)m(t)}$, $M = \varphi(0)/c_A = O(A)$, and a fixed $\sigma > 1$ such that $\frac{\sigma^2}{\sigma^2 - 1}(1-\eta) < 1$, both error terms are $o(c_A / A^{1/3})$ uniformly on $|t| \le (1-\delta)A$. Hence
$$
P_A(\{t\}) \le (1 + o(1))\frac{2\pi c_A}{A^{1/3}\sqrt{(1-\eta)m(t)}} \qquad (|t| \le (1-\delta)A).
$$
Let $J_\delta := J \cap [-1+\delta, 1-\delta]$. Summing $1 \ge (1-o(1))\frac{A^{1/3}\sqrt{(1-\eta)m(t)}}{2\pi c_A}P_A(\{t\})$ over atoms $t \in \operatorname{supp}(P_A) \cap A J_\delta$ gives
$$
\frac{|\operatorname{supp}(P_A) \cap A J|}{A^{4/3}}
\ge (1 - o(1))\frac{\sqrt{1-\eta}}{2\pi A c_A} \int_{A J_\delta} \sqrt{\min\!\Big\{\alpha(1 - |t|/A)^{2/3}, \beta\Big\}}\,dP_A(t).
$$
By [1, Lemma 8], $P_A^\star$ scaled by $1/A$ converges weakly to $\mathrm{Unif}[-1, 1]$; by Pinsker's inequality and $Z/A \to 0$ in probability, the same holds for $P_A$ scaled by $1/A$. Since $2 A c_A \to 1$ and the integrand is bounded and continuous on $[-1, 1]$ with continuity-point endpoints for $\mathrm{Unif}[-1, 1]$ (density $1/2$), taking $A \to \infty$ gives
$$
\liminf_{A\to\infty}\frac{|\operatorname{supp}(P_A) \cap A J|}{A^{4/3}}
\ge \frac{\sqrt{1-\eta}}{2\pi} \int_{J_\delta} \sqrt{\min\!\Big\{\alpha(1-|u|)^{2/3}, \beta\Big\}}\,du.
$$
Letting $\eta \downarrow 0$, $\delta \downarrow 0$, and $\alpha \uparrow \alpha^\star$ yields the general bound in Claim 3.

For $\beta = \infty$ and $J = [-1, 1]$, $\int_{-1}^1 (1-|u|)^{1/3}\,du = 2\cdot\frac{3}{4} = \frac{3}{2}$, giving $\frac{3}{4\pi}(3\pi/4)^{1/3} = (3/4)^{4/3}\pi^{-2/3} = c^\star$. For $0 < \beta \le \alpha^\star$ and $J = [-1, 1]$, set $s_\beta := (\beta/\alpha^\star)^{3/2} = \frac{4}{3\pi}\beta^{3/2} \in (0, 1]$; then $\alpha^\star(1-|u|)^{2/3} \ge \beta$ iff $|u| \le 1 - s_\beta$, so
$$
\frac{1}{2\pi}\int_{-1}^1 \sqrt{\min\!\Big\{\alpha^\star(1-|u|)^{2/3}, \beta\Big\}}\,du
= \frac{1}{2\pi}\left(2\sqrt{\beta}(1 - s_\beta) + 2\sqrt{\alpha^\star}\cdot\frac{3}{4}s_\beta^{4/3}\right)
= \frac{\sqrt{\beta}}{\pi}\left(1 - \frac{s_\beta}{4}\right)
= \frac{\sqrt{\beta}}{\pi}\left(1 - \frac{\beta^{3/2}}{3\pi}\right).
$$

---

### 4. Proof of Claim 4 (MMSE-profile envelope identity)

In the analytic local transition chart $(A, u, t)$ of `2026-12-02-codex-scheduled.md`, let $U(A, t)$ solve $F_u(A, U(A, t), t) = 0$ and let $V(A, t) = F(A, U(A, t), t)$, so $s(A) = V_t(A, 0)$ and $s'(A_0) = V_{tA}(A_0, 0) = \partial_t\big|_{t=0} V_A(A_0, t)$. For any smooth family of inputs $P_{A,t}$ supported on $[-A, A]$ that is stationary in all interior locations ($i'(a_j) = 0$), scaling all atoms proportionally to $A$ changes $I(X; X+Z)$ at rate $\sum_j w_j (x_j/A) i'(x_j) = w_A i'(A) = V_A(A, t)$ by the envelope theorem in $u$. On the other hand, writing $X = A\tilde X$ with $\tilde X \in [-1, 1]$ fixed under linear scaling, the I–MMSE theorem [6] gives
$$
V_A(A, t) = \frac{d}{dA} I(\tilde X; A\tilde X + Z)
= A\,\operatorname{mmse}(\tilde X \mid A\tilde X + Z)
= \frac{1}{A}\operatorname{mmse}(X \mid X + Z).
$$
At fixed $A = A_0$, let $P_t = P(A_0, U(A_0, t), t)$ and let $m_t(y) = \mathbb{E}_{P_t}[X \mid Y = y]$ be its posterior mean (analytically extended to small $t < 0$ via the Gaussian power series $R_t$ of `2026-12-02-codex-scheduled.md`). For $t \ge 0$, write $M(P_t, \hat x) := \int \mathbb{E}_Z[(x - \hat x(x+Z))^2]\,dP_t(x)$, so $\operatorname{mmse}(X_t \mid Y_t) = M(P_t, m_t)$. Because $m_0$ is the conditional expectation under $P_0$, the error $X - m_0(Y)$ is orthogonal to every bounded measurable function of $Y$ (and in particular to $\dot m_0 = \partial_t m_t|_{t=0}$, which has at most linear growth in $|y|$ since the support is bounded and endpoint masses are strictly positive). Differentiating at $t = 0$ therefore eliminates $\dot m_0$:
$$
A_0 s'(A_0)
= \frac{d}{dt}\Big|_{t=0} M(P_t, m_t)
= \frac{d}{dt}\Big|_{t=0} M(P_t, m_0)
= \int \mu_0(x)\,d\dot P(x),
$$
where $\mu_0(x) = \mathbb{E}_Z[(x - m_0(x+Z))^2]$. For a split at $0$, the central pair $w R_t$ satisfies $\partial_t R_t|_{t=0} = \frac{1}{2}\varphi''$, so $\int \mu_0\,d\dot P$ evaluates the $\partial_t R_0$ contribution as $\frac{1}{2}w_0 \mu_0''(0)$. Equivalently, by Tweedie's formula $m_0(y) = y + (\ln f_0)'(y)$ and Gaussian integration by parts,
$$
\mu_0(x) = \mathbb{E}\bigl[(Z + (\ln f_0)'(x+Z))^2\bigr]
= 1 + \int \varphi(y - x)\Bigl(2(\ln f_0)''(y) + ((\ln f_0)'(y))^2\Bigr)\,dy,
$$
which directly recovers the heat-equation integral of `2026-12-03-codex-attack-awgn-support.md` Claim 3 since $\int d\dot P = 0$.

---

### 5. Proof of Claim 5 (Strict boundary-atom mass dominance)

Let $P = \sum_{j=1}^K m_j\delta_{x_j}$ ($K \ge 3$, $x_1 < \dots < x_K$, $m_j > 0$) satisfy $i_P(x_K) = i_P(x_{K-1})$, and write $p = \varphi * P$. Put $c := \frac{x_{K-1} + x_K}{2}$ and $\delta := \frac{x_K - x_{K-1}}{2} > 0$, so $x_{K-1} = c - \delta$ and $x_K = c + \delta$. Suppose for contradiction that $m_K \le m_{K-1}$. Fix any $t > 0$:
1. Because $t, \delta > 0$, $|t - \delta| < t + \delta$, hence $\varphi(t - \delta) > \varphi(t + \delta)$. Therefore $(m_K - m_{K-1})(\varphi(t - \delta) - \varphi(t + \delta)) \le 0$.
2. For every $j \in \{1, \dots, K - 2\}$, we have $x_j < x_{K-1} < c$, so $c - x_j > 0$. Thus $|(c + t) - x_j| = (c - x_j) + t > |(c - x_j) - t| = |(c - t) - x_j|$, giving $\varphi(c + t - x_j) < \varphi(c - t - x_j)$ strictly.

Since $K \ge 3$ and $m_1 > 0$, summing over all atoms gives
$$
p(c + t) - p(c - t)
= (m_K - m_{K-1})\bigl(\varphi(t - \delta) - \varphi(t + \delta)\bigr)
  + \sum_{j=1}^{K-2} m_j\bigl(\varphi(c + t - x_j) - \varphi(c - t - x_j)\bigr) < 0
$$
for every $t > 0$, hence $\ln p(c + t) - \ln p(c - t) < 0$ for all $t > 0$. On the other hand, changing variables $y = c + t$ and folding the integral over $t > 0$ gives
$$
i_P(x_K) - i_P(x_{K-1})
= \int_{-\infty}^\infty \bigl(\varphi(y - x_{K-1}) - \varphi(y - x_K)\bigr)\ln p(y)\,dy
= \int_0^\infty \underbrace{\bigl(\varphi(t + \delta) - \varphi(t - \delta)\bigr)}_{< 0}
               \underbrace{\bigl(\ln p(c + t) - \ln p(c - t)\bigr)}_{< 0}\,dt > 0,
$$
contradicting $i_P(x_K) = i_P(x_{K-1})$. Thus $m_K > m_{K-1}$. The left-endpoint statement $m_1 > m_2$ follows by reflecting $x \mapsto -x$. For a symmetric stationary ternary input $w_A\delta_0 + \frac{1-w_A}{2}(\delta_{-A} + \delta_A)$ ($A > A_1$), $m_3 = (1-w_A)/2 > w_A = m_2 \iff w_A < 1/3$. For a symmetric stationary four-point input on $\{-A, -a, a, A\}$ with pair masses $w_a, w_A$ ($w_a + w_A = 1$), $m_4 = w_A/2 > w_a/2 = m_3 \iff w_a < 1/2 < w_A$.

## Verification

All symbolic identities, polynomial approximations, closed-form integrals, and empirical comparisons were verified by the self-contained reproducible Python script `code/verify_microlocal_flatness.py` (using only Python stdlib, `numpy`, and `scipy`), which exits with status `0`:

- **Exact operator identity (5):** Verified via exact Taylor jets for polynomial degrees $m = 2, 4, 6, 8$ on multi-atom signed measures; maximum relative error $7.18 \times 10^{-14}$.
- **Stretched-exponential closed form (Claim 3):** Verified against adaptive Gauss–Kronrod quadrature across $20$ values of $\beta \in [0.05, \alpha^\star]$; maximum error $2.50 \times 10^{-16}$.
- **Explicit admissible even polynomials (Claims 1–2):** Constructed via odd Chebyshev interpolation of $\psi_{\alpha^\star, \sigma}'$ and integrated with $P(1) = 0$. All satisfy $\theta(P) < \pi/2$, $P'(1) < 0$, and $P > 0$ on $(-1, 1)$, yielding support constants:
  - $\deg(P) = 2$: $0.290606$ ($91.48\%$ of $c^\star$),
  - $\deg(P) = 40$: $0.296955$ ($93.48\%$ of $c^\star$),
  - $\deg(P) = 120$: $0.304489$ ($95.85\%$ of $c^\star$),
  - $\deg(P) = 360$: $0.309391$ ($97.39\%$ of $c^\star$),
  converging monotonically to $c^\star = (3/4)^{4/3}\pi^{-2/3} \approx 0.317674$.
- **MMSE-profile transition slope identity (Claim 4):** Cross-checked against direct implicit differentiation $F_{tA} - F_{tu}F_{uu}^{-1}F_{uA}$ on the first $10$ transitions ($K = 2, \dots, 11$) from `code/transition-table/data/hp_transitions.json`; maximum relative error $2.15 \times 10^{-11}$.
- **Boundary-atom mass dominance (Claim 5):** Verified $m_K > m_{K-1}$ across all $30$ transitions with $K \ge 3$ ($K = 3, \dots, 32$, minimum ratio $m_K/m_{K-1} = 1.308312$), and verified $F'(1/3) < 0$ and $w_A < 1/3$ across $A \in [1.7, 8.0]$.

The proofs of Claims 1–5 are purely analytical and have no Lean 4 formalization; status remains `unverified` pending independent review.

## Dead ends

1. **Direct sign of $s'(A_0)$ via the MMSE-profile identity (Claim 4):** While Claim 4 expresses $A_0 s'(A_0) = \int \mu_0\,d\dot P$ cleanly in terms of the pointwise MSE $\mu_0(x)$, evaluating the direct and indirect terms on `hp_transitions.json` shows severe cancellation at births: at $K = 4, 6, 8, 10, 12$, the direct term $\mu_0(0) - \mu_0(A_0)$ stays near $+0.621$, whereas the indirect re-optimization term $\int \mu_0\,d\dot P_u$ is $-0.508, -0.598, -0.615, -0.6195, -0.6206$, leaving a net positive residual shrinking from $0.138$ down to $5.2 \times 10^{-4}$ (tracking the exponential flatness scale). Similarly, the Hessian inverse $(-F_{uu})^{-1}$ loses entrywise positivity starting at $K = 5$ (minimum entry $-0.7505$ at $K=5$, down to $-20.95$ at $K=9$). Thus neither positivity of $\mu_0(0) - \mu_0(A_0)$ nor M-matrix sign structure of $-F_{uu}$ yields a general proof of $s'(A_0) > 0$.
2. **Pushing the exponential flatness rate past $\alpha^\star = (3\pi/4)^{2/3}$ toward the empirical WKB rate $(3\pi/2)^{2/3}$:** Inspecting the empirical decay of $|i^{(4)}(0)|$ and local atom frequencies $\Omega(y) = 2\pi / d(y)$ in `hp_transitions.json` at $A = 25.15$ reveals $\Omega(y)^2 / (A - |y|)^{2/3} \approx 2.8$–$3.1$, matching $(3\pi/2)^{2/3} \approx 2.8108$ (corresponding to phase shift $\pi$ rather than $\pi/2$, and $K(A)/A^{4/3} \approx 0.400$). In the exact KKT identity $E + R = O(c) + \langle \chi^{1/2}g, V_+ - V_- \rangle_W$, the dropped nonnegative term is $R = c\int_W \chi(x)(C(A) - i(x))\,dx$. For a periodic near-optimal oscillation, $R \approx E$ would allow pushing $\cos\theta > 0$ ($\theta < \pi/2$) toward $\cos\theta > -1$ ($\theta < \pi$). However, under the contradiction hypothesis (3) where $\|V_-\|_{2,W} \gg c\sqrt{\rho_A}$, a hypothetical density perturbation of amplitude $\varepsilon \gg e^{-\Omega^2/2}$ can satisfy $C(A) - i \ge 0$ with $R = o(E)$. Hence dropping $R \ge 0$ hits an exact barrier at $\theta(P) < \pi/2$ and $\alpha^\star = (3\pi/4)^{2/3}$.
3. **Hard window cutoffs in $x$ for non-quadratic weights:** Attempting to approximate $\Phi(y) - \Phi(x) \approx \Phi'(y_k)(y-x)$ on mesoscopic windows by taking absolute values inside $\int d\nu(x)$ fails because $\|\nu\|_{\rm TV} \sim e^{\Phi/2}$ overwhelms $\|V_-\|_{2,W}$ when cancellations in $\mu$ are destroyed. Passing to polynomial weights $\Phi(y) = A^{2/3} P(y/A)$ and using the exact finite-order operator identity (5) preserves all cancellations in $\mu$.
4. **Improving the upper bound $K(A) = O(A^2)$ via strip Jensen estimates:** Combining a strip Jensen zero count for $f_A^\star - c_A$ on height $H$ with the lower bound $\ln(1/\delta) \lesssim (\pi K / A)^2$ from deconvolution gives $K/A \lesssim \frac{1}{H}(H^2/2 + \frac{1}{2}(\pi K/A)^2)$, whose minimum at $H = \pi K / A$ reproduces the tautology $K \le K$ (saturated by a uniform grid). Breaking $O(A^2)$ requires an independent anti-flatness lower bound not implied by deconvolution alone.

## Novelty Check

We read all ten prior attempts in `attempts/amplitude-constrained-awgn-support/` and searched recent primary literature (`arXiv:2609.10039`, `arXiv:2611.41093`, `arXiv:2612.01667`, and web searches for `"amplitude-constrained" "AWGN" "0.317" OR "3*pi/4" OR "(1-|u|)^(2/3)" OR "Gabor" support` and `"capacity-achieving" "Gaussian" "boundary" "mass" "strictly larger"`).

- Firdaus–Barletta–Dytso [1] (`arXiv:2612.01667`) proved the first $A^{4/3}$ lower bound via the quadratic weight $\exp(\alpha A^{2/3}(1-y^2/A^2))$ with leading constant $\approx 0.163$.
- `2026-12-03-codex-attack-awgn-support.md` improved the quadratic-weight constant to $\alpha < (\pi/4)^{2/3}$ and $\liminf K(A)/A^{4/3} \ge \frac{1}{4}(\pi/4)^{1/3} \approx 0.230659$ via a global unit-sphere angle bound on the dilated Gaussian conjugation path, without microlocalization or non-quadratic weights.
- `2026-12-03-codex-scheduled.md` and `2026-12-04-codex-scheduled.md` established sharp asymptotics for $K_{e^{-L}}(A)$ in the regime $L = o(A^{2/3})$.
- Neither the exact polynomial differential operator identity (5), the Gabor + Cauchy-rectangle microlocalization, the variational optimality of $\psi^\star(u) = (3\pi/4)^{2/3}(1-|u|)^{2/3}$, the resulting leading constant $(3/4)^{4/3}\pi^{-2/3} \approx 0.317674$ and closed-form stretched-exponential bound, the MMSE-profile envelope identity (Claim 4), nor the general boundary-atom mass dominance $m_K > m_{K-1}$ (Claim 5) appeared in the prior attempts or sources consulted.

## What Remains Open

1. **Global support monotonicity (the frozen Lean statement):** Showing $K(A)$ is nondecreasing for all $A > 0$ — equivalently, proving $s'(A_0) > 0$ (or odd-order upward crossing) at every transition $A_0$, or closing $k = 4$ on $(A_3, 5.87]$ and all $k \ge 5$ globally.
2. **Sharp constant and true growth order of $K(A)$:** Bridging the gap between the new lower bound $0.317674\,A^{4/3}$ and the $O(A^2)$ upper bound of Dytso–Yagli–Poor–Shamai [2] — and even within the $A^{4/3}$ regime, determining whether the KKT deficit term $R = c\int_W \chi(C(A)-i)\,dx$ can be lower-bounded to reach the WKB rate $(3\pi/2)^{2/3}$ (constant $\approx 0.40024$) and whether $K(A) = \Theta(A^{4/3})$.
3. **Uniform $O(1)$-boundary-distance flatness:** Extending Claim 2 from compact interior subintervals $|y| \le (1-\delta)A$ down to $A - |y| = O((\ln A)^3)$ (independent of $A$) without polynomial prefactors depending on $\delta$.

## References

- [1] I. M. T. H. Firdaus, L. Barletta, and A. Dytso, "An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel," arXiv:2612.01667, Dec. 2026.
- [2] A. Dytso, S. Yagli, H. V. Poor, and S. Shamai (Shitz), "The capacity achieving distribution for the amplitude constrained additive Gaussian channel: an upper bound on the number of mass points," *IEEE Trans. Inf. Theory*, vol. 66, no. 4, pp. 2006–2022, 2020.
- [3] J. G. Smith, "The information capacity of amplitude- and variance-constrained scalar Gaussian channels," *Inf. Control*, vol. 18, no. 3, pp. 203–219, 1971.
- [4] L. Barletta and A. Dytso, "On the evolution of the capacity-achieving input support for the amplitude-constrained AWGN channel," arXiv:2609.10039, Sept. 2026.
- [5] G. Liu, G. Xu, and G. Xu, "Support transitions of the amplitude-constrained Gaussian channel: location, splitting law, and second-order capacity behavior," arXiv:2611.41093, Nov. 2026.
- [6] D. Guo, S. Shamai (Shitz), and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, 2005.
- Prior attempts consulted:
  - `2026-11-30-claude-opus-5-5-transition-table.md`
  - `2026-12-02-codex-cat.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-awgn-support.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-check-four-level-curvature.md`
  - `2026-12-07-codex-scheduled.md`
- Reproducible verification code: `code/verify_microlocal_flatness.py`.
