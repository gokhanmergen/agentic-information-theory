---
problem: poisson-channel-discrete-capacity
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

For every fixed dark current $\lambda_0 \ge 0$, we prove that the capacity-achieving output of the peak-constrained discrete-time Poisson channel (DTPC) is exponentially close to the modified digamma reference on every compact fractional interior of the intensity interval $[0, A + \lambda_0]$ at rate $\exp(-c A^{1/3})$, and deduce an explicit $\Omega(A^{2/3})$ lower bound on the support cardinality $N(\lambda_0, A)$ of the exact capacity-achieving input. This improves the previous best lower bound $\Omega(\sqrt{A \ln A})$ by a polynomial factor $A^{1/6}/\sqrt{\ln A}$, refutes the $\Theta(\sqrt{A\ln A})$ conjecture in `2026-12-05-claude-opus-5-5-support-numerics.md`, narrows the open exponent range for the frozen sublinear-support statement $N(\lambda_0, A) \le K A^{1-\delta}$ from $\delta \in (0, 1/2)$ to $\delta \in (0, 1/3]$, and extends to inputs with capacity gap at most $\exp(-\beta A^{1/3})$, where it matches the $O(A^{2/3})$ upper bound of `2026-12-03-codex-scheduled.md` to determine the sharp order $\Theta(A^{2/3})$.

## Approach

Direct resolution of the frozen Lean `Statement` (proving or disproving $N(\lambda_0, A) \le K A^{1-\delta}$ for some $\delta > 0$) stalls because every existing complex-analytic zero-counting upper bound on $G_A(z) = 1 - ze^{-z}\sum_{y \ge 0} a_y z^y / y!$ faces the linear-scale obstructions documented in `2026-12-03-codex-attack-poisson.md` (Claim 3) and `2026-12-04-codex-scheduled.md` (Claim 5), while numerical evidence (`2026-12-06-claude-opus-5-5-awgn-correspondence.md`) indicates $N(\lambda_0, A) \asymp A^{2/3}$ rather than $\Omega(A)$, ruling out an easy disproof.

To make the strongest tractable advance on the open growth-rate problem, we overcome the two obstructions recorded in the Dead Ends of `2026-12-03-codex-attack-poisson.md` and `2026-12-04-codex-scheduled.md` (lack of translation invariance and intensity-dependent conditional entropy) that previously prevented transferring the exponential interior flatness and $A_{\mathrm{AWGN}}^{4/3}$ support lower bound of Firdaus–Barletta–Dytso [1] from AWGN to the DTPC:

1. **Exact weighted-Poisson / Gaussian unitary equivalence (Claim 1):** With the central binomial weight $w_y = 4^y (y!)^2 / (2y)!$, the Poisson Gram kernel sums in closed form to $\sum_{y \ge 0} w_y p_{\alpha u}(y) p_{\beta v}(y) = \frac{1}{2}(e^{-(\sqrt{\alpha u} - \sqrt{\beta v})^2} + e^{-(\sqrt{\alpha u} + \sqrt{\beta v})^2})$, identifying the discrete weighted Poisson mixture operator $T_\alpha \sigma(y) = w_y^{1/2}\int p_{\alpha u}(y)\,d\sigma(u)$ isometrically (up to $(4\pi)^{1/4}$) with unit-variance Gaussian convolution in square-root coordinates $r = 2\sqrt{u}$ with zero approximation error. Crucially, against the Cheraghchi–Ribeiro modified digamma reference $q(y)$, the product $w_y q(y)$ converges monotonically to the constant $c_0 = (2e)^{-1/2}$.
2. **Smooth root-coordinate density of the digamma mixing measure (Claim 2):** Using Binet's integral formula and Mellin inversion on the positive mixing measure $\rho$ constructed in `2026-12-04-codex-scheduled.md` (Claim 1), we show that $\rho$ has a continuous density on $(0,\infty)$ satisfying $\sqrt{u}\,\rho'(u) \to c_* = (2\pi e)^{-1/2}$ (bounded uniformly for $u \ge 1$).
3. **Gamma-weight KKT conjugation (Claim 3):** Testing the exact KKT inequality $\mathbb E_u[g_A(Y)] \ge d(u)$ (with equality on $\operatorname{supp} v_A$) against the Gamma weight $\chi_\theta(u) = C_\theta e^{-\gamma_\theta u} u^{2k}$ ($k = \lfloor \alpha B^{1/3} \rfloor$, $\gamma_\theta = 2k/(\theta B)$, peaked at $u_0 = \theta B$ and normalized to $1$ at $b_+ B < B$) with matched factorial output weights $\tilde\chi(y)$ expresses both conjugated profiles $W_\pm$ in terms of $T_{\alpha_\pm}\nu(y \pm k)$ (giving $\|W_\pm\|_{\ell^2} = (1 + O(B^{-1/3}))(4\pi)^{1/4}\|\varphi_1 * \tilde\nu_\theta\|_{L^2(\mathbb R)} + O_{\lambda_0}(1)$ via exact Plancherel), while $\tilde\chi$ cancels identically from $\langle W_-, W_+ \rangle_{\ell^2} = \sqrt{4\pi}\langle F_-, F_+ \rangle_{L^2(\mathbb R)}$. Cauchy estimates on the local weight ratio and a uniform $O(B^{-1/12})$ bulk bound on $g_A$ (upgraded from the polynomial flatness of `2026-12-04-codex-scheduled.md` via a discrete Lipschitz bound) yield $\|W_-\|_{\ell^2} = O_{\lambda_0}(B^{5/2})$ and exponential interior flatness at rate $\exp(-c B^{1/3})$.
4. **Exact Gaussian-localized deconvolution (Claim 4):** Because $\|W_-\|_{\ell^2}$ directly bounds the *exact* Gaussian convolution $\varphi_1 * (\tilde\rho_B - \tilde v_A)$ in $L^2$ with zero Poisson-to-Gaussian CLT error, pairing with a closed-form Gaussian-localized Fejér deconvolution kernel $K_{\tau, \sigma}$ at $s = 2\sqrt{\theta B}$ bounds every interior atom mass by $v_A'(\{s^2/4\}) \le O(B^{-1/6})$, yielding $\Omega(A^{2/3})$ atoms in $[A/4, 3A/4]$ for both the exact optimizer and any input within capacity gap $\exp(-\beta A^{1/3})$.

## Claims

Fix dark current $\lambda_0 \ge 0$ and peak amplitude $A \ge 1$. Write $B = A + \lambda_0$, $L = 2\sqrt{B}$, $r(u) = 2\sqrt{u}$, and $p_u(y) = e^{-u} u^y / y!$ ($u \ge 0$, $y \in \mathbb Z_{\ge 0}$, with $0^0 = 1$). Let $C_A = C_{\mathrm{DTPC}}(\lambda_0, A, A)\ln 2$ be the peak-only capacity in nats, $P_A$ the unique optimal distribution of $u = X + \lambda_0$ on $[\lambda_0, B]$, $v_A = e^{C_A} P_A$, and $q_A(y) = \int p_u(y)\,dv_A(u)$. Let $q(0) = e^{-1}$, $q(y) = \exp(y\psi(y) - y)/y!$ ($y \ge 1$) be the modified digamma weights (`2026-12-04-codex-scheduled.md`, Claim 1), $\rho$ their positive locally finite mixing measure on $[0,\infty)$, $\rho_B = \mathbf 1_{[\lambda_0, B]}\rho$, $c_0 = (2e)^{-1/2}$, $c_* = (2\pi e)^{-1/2}$, and
$$w_y := \frac{4^y (y!)^2}{(2y)!} = \frac{\sqrt{\pi}\, y!}{\Gamma(y + 1/2)} \qquad (y \in \mathbb Z_{\ge 0}).$$
For any finite signed Borel measure $\sigma$ on $[0,\infty)$ and $\alpha > 0$, define $(T_\alpha \sigma)(y) := w_y^{1/2} \int_0^\infty p_{\alpha u}(y)\,d\sigma(u)$ and let $\tilde\sigma_\alpha$ be the even signed measure on $\mathbb R$ given by $\int_{\mathbb R} f(r)\,d\tilde\sigma_\alpha(r) = \frac{1}{2}\int_0^\infty (f(2\sqrt{\alpha u}) + f(-2\sqrt{\alpha u}))\,d\sigma(u)$ (writing $\tilde\sigma = \tilde\sigma_1$). Let $\varphi_1(x) = (2\pi)^{-1/2} e^{-x^2/2}$.

1. **[proved]** *(Exact weighted-Poisson / Gaussian unitary equivalence.)* For all finite signed Borel measures $\sigma_1, \sigma_2$ on $[0,\infty)$ and all $\alpha, \beta > 0$, we have $T_\alpha \sigma_1, T_\beta \sigma_2 \in \ell^2(\mathbb Z_{\ge 0})$ and
   $$\langle T_\alpha \sigma_1, T_\beta \sigma_2 \rangle_{\ell^2(\mathbb Z_{\ge 0})} = \sqrt{4\pi}\,\langle \varphi_1 * \tilde\sigma_{1,\alpha},\; \varphi_1 * \tilde\sigma_{2,\beta} \rangle_{L^2(\mathbb R)}.$$
   In particular, with Fourier transform $\widehat{\tilde\sigma}(\omega) = \int_{\mathbb R} e^{-i\omega r}\,d\tilde\sigma(r)$,
   $$\|T_\alpha \sigma\|_{\ell^2(\mathbb Z_{\ge 0})}^2 = \frac{1}{\sqrt{\pi \alpha}} \int_{\mathbb R} |\widehat{\tilde\sigma}(\omega)|^2 e^{-\omega^2/\alpha}\,d\omega.$$
   Moreover, $w_y q(y) = c_0(1 + O((y+1)^{-1}))$ as $y \to \infty$, and $w_y q(y) \le c_0$ for all $y \ge 0$.

2. **[proved]** *(Smooth root-coordinate density of the digamma mixing measure.)* The mixing measure $\rho$ of $q(y)$ has no atom at $0$ and is absolutely continuous on $(0,\infty)$ with a continuous density $\rho'(u)$ given for $u \ge 1$ by
   $$\rho'(u) = \frac{1}{2\pi u}\int_{-\infty}^\infty \exp\!\big(u + (u+it)\psi(u+it) - (u+it) - (u+it)\log u\big)\,dt,$$
   which satisfies $\sup_{u \ge 1} \sqrt{u}\,\rho'(u) < \infty$ and $\lim_{u \to \infty} \sqrt{u}\,\rho'(u) = c_* = (2\pi e)^{-1/2}$. Equivalently, in root coordinates $r = 2\sqrt{u}$, $d\rho(u) = \rho_r(r)\,dr$ with $\rho_r(r) = \frac{r}{2}\rho'(r^2/4)$ uniformly bounded on $[2,\infty)$ and $\rho_r(r) \to c_*$ as $r \to \infty$.

3. **[proved]** *(Exponential interior flatness of the exact DTPC output.)* Fix $\lambda_0 \ge 0$, set $b_+ = 7/8$, $\alpha = 10^{-3}$, $k = \lfloor \alpha B^{1/3} \rfloor$, and for any $\theta \in [1/4, 3/4]$ define
   $$H_\theta(x) := \log\!\left(\frac{x}{b_+}\right) + \frac{b_+ - x}{\theta}, \qquad \chi_\theta(u) := \exp\!\big(2k H_\theta(u/B)\big), \qquad \psi_\theta(r) := \chi_\theta(r^2/4),$$
   and $\sigma := \rho_B - v_A$, $d\nu_\theta := \chi_\theta^{1/2}\,d\sigma$. Then uniformly over $\theta \in [1/4, 3/4]$ as $A \to \infty$,
   $$\|\varphi_1 * \tilde\nu_\theta\|_{L^2(\mathbb R)} = O_{\lambda_0}(B^{5/2}), \qquad \left\|\psi_\theta^{1/2}\,(\varphi_1 * \tilde\sigma)\right\|_{L^2(I)} = O_{\lambda_0}(B^{5/2}),$$
   where $I = \{x \in \mathbb R : 0.1 L \le |x| \le 1.2 L\}$. Consequently, uniformly over $s = 2\sqrt{\theta B} \in [\sqrt{B}, \sqrt{3B}]$,
   $$\int_{|x - s| \le B^{1/4}} \big((\varphi_1 * \tilde\sigma)(x)\big)^2\,dx = O_{\lambda_0}\!\big(B^5 \exp(-2k H_\theta(\theta))\big),$$
   and in count coordinates, with $c = 2.5 \times 10^{-5}$,
   $$\sum_{B/4 \le y \le 3B/4} (q_A(y) - q(y))^2 = O_{\lambda_0}\!\big(B^{9/2} e^{-c B^{1/3}}\big).$$
   The same exponential flatness holds on any fixed compact fractional interior $[aB, bB] \subset (0, B)$ for an appropriately small $\alpha(a,b) > 0$.

4. **[proved]** *($\Omega(A^{2/3})$ lower bound for exact and stretched-exponentially near-optimal inputs.)* Fix $\lambda_0 \ge 0$ and $\beta \in (0, \infty]$. For any family of finitely supported feasible inputs $P_A'$ on $[\lambda_0, A + \lambda_0]$ with capacity gap $C_A - I(P_A'; W) \le e^{-\beta A^{1/3}}$ (meaning an exact capacity-achieving input $P_A' = P_A$ when $\beta = \infty$),
   $$\liminf_{A \to \infty} \frac{\#\big(\operatorname{supp} P_A' \cap [B/4, 3B/4]\big)}{A^{2/3}} \ge c(\beta) := \frac{1}{\pi}\int_{1/2}^{\sqrt{3}/2} \sqrt{\min\!\big(2\alpha H_{\xi^2}(\xi^2),\, \beta\big)}\,d\xi > 0,$$
   where $\alpha = 10^{-3}$ and $b_+ = 7/8$ (in particular, $c(\infty) > 2.78 \times 10^{-3}$, independent of $\lambda_0$). Consequently:
   - For every fixed $\lambda_0 \ge 0$, the exact capacity-achieving input satisfies $N(\lambda_0, A) = \Omega(A^{2/3})$ with leading constant $\ge 2.78 \times 10^{-3}$ independent of $\lambda_0$.
   - Combining with `2026-12-03-codex-scheduled.md` (Claim 2), the minimum support cardinality of a feasible input within capacity gap $e^{-\beta A^{1/3}}$ is sharply $\Theta(A^{2/3})$.
   - In the frozen Lean `Statement` (`InfoTheory.Problems.PoissonChannelDiscreteCapacity.Statement`), any valid exponent $\delta > 0$ in $N(\lambda_0, A) \le K A^{1-\delta}$ must satisfy $\delta \le 1/3$. This refutes the $\Theta(\sqrt{A\ln A})$ conjecture in `2026-12-05-claude-opus-5-5-support-numerics.md` (Claim 5).

## Details

All logarithms are natural unless stated otherwise. Throughout, $B = A + \lambda_0 \to \infty$ at fixed $\lambda_0 \ge 0$.

### 1. Proof of Claim 1 (Exact Gram identity and Plancherel)

For any $a, b \ge 0$ and $y \in \mathbb Z_{\ge 0}$,
$$w_y p_a(y) p_b(y) = \frac{4^y (y!)^2}{(2y)!} \cdot e^{-a}\frac{a^y}{y!} \cdot e^{-b}\frac{b^y}{y!} = e^{-(a+b)}\frac{(2\sqrt{ab})^{2y}}{(2y)!},$$
including the boundary cases $a = 0$ or $b = 0$ (where only $y = 0$ is nonzero and equals $e^{-(a+b)}$). Summing over $y \ge 0$ gives the exact identity
$$\sum_{y=0}^\infty w_y p_a(y) p_b(y) = e^{-(a+b)}\cosh(2\sqrt{ab}) = \frac{1}{2}\Big(e^{-(\sqrt{a} - \sqrt{b})^2} + e^{-(\sqrt{a} + \sqrt{b})^2}\Big). \tag{1}$$
Setting $a = \alpha u$, $b = \beta v$, and writing $r_a = 2\sqrt{\alpha u}$, $r_b = 2\sqrt{\beta v}$, the right-hand side is $\frac{1}{2}(e^{-(r_a - r_b)^2/4} + e^{-(r_a + r_b)^2/4}) \le 1$. Therefore, for any finite signed Borel measures $\sigma_1, \sigma_2$ on $[0,\infty)$, Tonelli's theorem gives
$$\sum_{y=0}^\infty \iint w_y p_{\alpha u}(y) p_{\beta v}(y)\,d|\sigma_1|(u)\,d|\sigma_2|(v) \le |\sigma_1|([0,\infty))\,|\sigma_2|([0,\infty)) < \infty.$$
Hence $T_\alpha \sigma_1, T_\beta \sigma_2 \in \ell^2(\mathbb Z_{\ge 0})$, and Fubini's theorem yields
$$\langle T_\alpha \sigma_1, T_\beta \sigma_2 \rangle_{\ell^2} = \frac{1}{2}\iint_{[0,\infty)^2} \Big(e^{-(r_a - r_b)^2/4} + e^{-(r_a + r_b)^2/4}\Big)\,d\sigma_1(u)\,d\sigma_2(v).$$
Since $\tilde\sigma_{1,\alpha}$ and $\tilde\sigma_{2,\beta}$ are the even pushforwards onto $\mathbb R$ with weight $1/2$ on each sign,
$$\iint_{\mathbb R^2} e^{-(r-s)^2/4}\,d\tilde\sigma_{1,\alpha}(r)\,d\tilde\sigma_{2,\beta}(s) = \frac{1}{2}\iint_{[0,\infty)^2} \Big(e^{-(r_a-r_b)^2/4} + e^{-(r_a+r_b)^2/4}\Big)\,d\sigma_1(u)\,d\sigma_2(v).$$
Using $(\varphi_1 * \varphi_1)(r - s) = (4\pi)^{-1/2} e^{-(r-s)^2/4}$, we obtain
$$\langle T_\alpha \sigma_1, T_\beta \sigma_2 \rangle_{\ell^2} = \sqrt{4\pi}\int_{\mathbb R} (\varphi_1 * \tilde\sigma_{1,\alpha})(x)\,(\varphi_1 * \tilde\sigma_{2,\beta})(x)\,dx.$$
For the Plancherel corollary, $\widehat{\varphi_1 * \tilde\sigma_\alpha}(\xi) = e^{-\xi^2/2}\widehat{\tilde\sigma_\alpha}(\xi) = e^{-\xi^2/2}\widehat{\tilde\sigma}(\sqrt{\alpha}\,\xi)$. Applying Plancherel and substituting $\omega = \sqrt{\alpha}\,\xi$ gives
$$\|T_\alpha \sigma\|_{\ell^2}^2 = \frac{\sqrt{4\pi}}{2\pi}\int_{\mathbb R} |\widehat{\tilde\sigma}(\sqrt{\alpha}\,\xi)|^2 e^{-\xi^2}\,d\xi = \frac{1}{\sqrt{\pi\alpha}}\int_{\mathbb R} |\widehat{\tilde\sigma}(\omega)|^2 e^{-\omega^2/\alpha}\,d\omega. \tag{2}$$

Finally, to check $w_y q(y)$, note $w_0 q(0) = e^{-1} < (2e)^{-1/2} = c_0$. For $y \ge 1$, Wallis's product / Stirling's expansion gives $w_y = \sqrt{\pi y}(1 + \frac{1}{8y} + O(y^{-2}))$ and $q(y) = (2\pi e y)^{-1/2}(1 - \frac{1}{6y} + O(y^{-2}))$, whence $w_y q(y) = c_0(1 - \frac{1}{24y} + O(y^{-2}))$. To check $w_y q(y) \le c_0$ for every integer $y \ge 1$, observe that $\psi(y) \le \log y - \frac{1}{2y} - \frac{1}{12y^2} + \frac{1}{120y^4}$ (from the alternating asymptotic series via Binet's integral below) and $w_y = \sqrt{\pi}\,y!/\Gamma(y+1/2)$, so
$$\log\!\left(\frac{w_y q(y)}{c_0}\right) = y\psi(y) - y - \log\Gamma(y + 1/2) + \frac{1}{2}\log(2\pi e).$$
By Stirling's bound $\log\Gamma(y+1/2) \ge y\log y - y + \frac{1}{2}\log(2\pi) - \frac{1}{24y}$ (from the same Binet integral applied to $\log\Gamma(y+1/2)$) and $y\psi(y) \le y\log y - \frac{1}{2} - \frac{1}{12y} + \frac{1}{120y^3}$, the sum is at most $-\frac{1}{24y} + \frac{1}{120y^3} < 0$ for all $y \ge 1$.

### 2. Proof of Claim 2 (Mellin inversion for $\rho'$)

We briefly recall the construction of $\rho$ in `2026-12-04-codex-scheduled.md` (Claim 1, which we verified line by line): there is a real random variable $Z$ with $\mathbb E[e^{sZ}] = \exp(s\psi(s) - s + 1)$ for all real $s \ge 0$, and setting $U = e^Z > 0$ and $d\rho(u) = e^{u-1}\,dP_U(u)$ gives $\int_0^\infty p_u(y)\,d\rho(u) = q(y)$ for all $y \ge 0$ (in particular $\rho(\{0\}) = 0$).

Because $\mathbb E[e^{x Z}] < \infty$ for every real $x \ge 0$, the Laplace transform $s \mapsto \mathbb E[e^{sZ}]$ is holomorphic on $\{\Re s > 0\}$ by Morera's and Fubini's theorems, and agrees with the holomorphic function $s \mapsto \exp(s\psi(s) - s + 1)$ on $(0,\infty)$, hence on all of $\{\Re s > 0\}$ by the identity theorem.

Recall Binet's integral formula for the digamma function, valid for all $\Re s > 0$:
$$\psi(s) = \log s - \frac{1}{2s} - \int_0^\infty h(v) e^{-sv}\,dv, \qquad h(v) := \frac{1}{2} - \frac{1}{v} + \frac{1}{e^v - 1}. \tag{3}$$
We claim $0 \le h(v) \le v/12$ for all $v > 0$. Indeed, multiplying by $2v(e^v - 1) > 0$,
$$2v(e^v - 1)h(v) = v(e^v + 1) - 2(e^v - 1) = \sum_{n=3}^\infty \frac{n - 2}{n!} v^n \ge 0,$$
and
$$2v(e^v - 1)\left(\frac{v}{12} - h(v)\right) = \sum_{n=3}^\infty \left(\frac{1}{6(n-2)!} - \frac{n-2}{n!}\right) v^n = \sum_{n=3}^\infty \frac{(n-3)(n-4)}{6\,n!} v^n \ge 0.$$
Plugging $0 \le h(v) \le v/12$ into (3) for $s = x + it$ ($x > 0$) gives
$$\left|s\psi(s) - s\log s + \frac{1}{2}\right| \le |s|\int_0^\infty \frac{v}{12} e^{-xv}\,dv = \frac{\sqrt{x^2 + t^2}}{12 x^2} \le \frac{1}{12 x} + \frac{|t|}{12 x^2}. \tag{4}$$

Fix any $x \ge 1$ and consider the finite positive measure $d\mu_x(z) := e^{xz}\,dP_Z(z)$ on $\mathbb R$, whose Fourier transform is $\widehat{\mu_x}(t) = \mathbb E[e^{(x+it)Z}] = \exp((x+it)\psi(x+it) - (x+it) + 1)$. Writing $w = t/x$ and $s = x(1 + iw)$, we have
$$\Re\big(s\log(s/x) - it\big) = x\,g(w), \qquad g(w) := \frac{1}{2}\log(1 + w^2) - w\arctan w.$$
Note that $g(0) = 0$, $g'(w) = -\arctan w$, and $g''(w) = -(1 + w^2)^{-1}$. Thus:
- For $|w| \le 1$, $g''(w) \le -1/2$, so $g(w) \le -w^2/4$.
- For $|w| \ge 1$, $g(w) \le g(1) - \frac{\pi}{4}(|w| - 1) = \frac{\ln 2}{2} - \frac{\pi}{4}|w|$, and hence for all $x \ge 1$,
  $$x g(w) + \frac{|w|}{12 x} \le x\left(\frac{\ln 2}{2} - \frac{\pi}{4}|w| + \frac{|w|}{12}\right) \le -0.3\,x|w|,$$
  since $\frac{\ln 2}{2} - \left(\frac{\pi}{4} - \frac{1}{12} - 0.3\right) = \frac{\ln 2}{2} - 0.40206\dots < -0.05 < 0$.

Combined with (4), this yields for all $x \ge 1$ and $t = x w \in \mathbb R$:
$$|\widehat{\mu_x}(t)| \le \exp\!\big(x\log x - x + \tfrac{1}{2} + \tfrac{1}{12 x}\big) \cdot \begin{cases} e^{-xw^2/4 + 1/12}, & |w| \le 1, \\ e^{-0.3 x|w|}, & |w| > 1. \end{cases} \tag{5}$$
In particular $\widehat{\mu_x} \in L^1(\mathbb R)$ for every $x \ge 1$. By Fourier inversion, $d\mu_x(z) = f_x(z)\,dz$ with continuous density $f_x(z) = \frac{1}{2\pi}\int_{-\infty}^\infty e^{-itz}\widehat{\mu_x}(t)\,dt$, so $dP_Z(z) = f_Z(z)\,dz$ with continuous density $f_Z(z) = e^{-xz} f_x(z)$ independent of $x \ge 1$. Changing variables $u = e^z$ gives $d\rho(u) = \rho'(u)\,du$ on $(0,\infty)$ with $\rho'(u) = \frac{e^{u-1}}{u} f_Z(\log u)$. Evaluating at $x = u \ge 1$ yields the stated integral representation:
$$\rho'(u) = \frac{1}{2\pi u}\int_{-\infty}^\infty \exp\!\big(\Phi(u + it)\big)\,dt, \qquad \Phi(s) := u + s\psi(s) - s - s\log u.$$
Substituting $t = v\sqrt{u}$ (so $w = v/\sqrt{u}$) gives
$$\sqrt{u}\,\rho'(u) = \frac{1}{2\pi}\int_{-\infty}^\infty \exp\!\big(\Phi(u + iv\sqrt{u})\big)\,dv.$$
By (4)–(5), the integrand has modulus dominated uniformly for $u \ge 1$ by the $L^1(\mathbb R)$ envelope $e^{-1/2 + 1/6}(e^{-v^2/4} + e^{-0.3|v|})$. For each fixed $v \in \mathbb R$ as $u \to \infty$, we have $u g(v/\sqrt{u}) = -v^2/2 + O(v^4/u)$, $\Im(s\log(s/u) - iv\sqrt{u}) = u(\frac{w}{2}\log(1+w^2) + \arctan w - w) = O(v^3/\sqrt{u}) \to 0$, and the Binet remainder is $O(1/u) \to 0$, so $\exp(\Phi(u + iv\sqrt{u})) \to e^{-1/2 - v^2/2}$. By Lebesgue's dominated convergence theorem, $\sup_{u \ge 1}\sqrt{u}\,\rho'(u) < \infty$ and $\sqrt{u}\,\rho'(u) \to (2\pi e)^{-1/2} = c_*$.

### 3. Proof of Claim 3 (Exponential interior flatness)

#### Step 3.1: Preliminary facts and uniform bulk convergence $g_A(y) = O_{\lambda_0}(B^{-1/12})$

We recall the verified a priori estimates from `2026-12-04-codex-scheduled.md` (Sections 1–3 and Claim 3):
- For $g_A(y) := \log(q_A(y)/q(y))$, the exact KKT conditions read
  $$\mathbb E_u[g_A(Y)] \ge d(u) \quad (\lambda_0 \le u \le B), \qquad \mathbb E_u[g_A(Y)] = d(u) \quad (u \in \operatorname{supp} v_A), \tag{6}$$
  where $d(u) = e^{-u} - u E_1(u) \in [0, e^{-u}]$ ($d(0) = 1$).
- Every unit root cell $J_j = \{u \ge 0 : j \le r(u) < j+1\}$ satisfies $v_A(J_j) \le e$ and $\rho(J_j) \le K_0$ for an absolute constant $K_0$.
- The Poisson likelihood obeys $p_u(y) \le p_y(y)\exp(-(r(u) - r(y))^2/4)$, giving $q_A(y) \le M q(y)$ ($y \ge 0$) for an absolute constant $M > 1$, and $|g_A(y)| \le K_{\lambda_0}(1+y)^2$ for all $y \ge 0$.
- Writing $J(h, k) = (h - k)\log(h/k) \ge 0$, Eqs. (9) and Claim 3 of `2026-12-04-codex-scheduled.md` give
  $$\sum_{y \le 0.01 B} J(q_A(y), q(y)) = O_{\lambda_0}(1), \qquad \sum_{0.005 B \le y \le 0.97 B} J(q_A(y), q(y)) = O_{\lambda_0}(B^{-1/4}). \tag{7}$$

We now upgrade the second estimate in (7) to a **uniform** pointwise bound on $[0.01 B, 0.94 B]$. For any $y \ge 1$,
$$|q_A(y+1) - q_A(y)| = \left|\int_0^\infty \left(\frac{u}{y+1} - 1\right) p_u(y)\,dv_A(u)\right| \le \int_0^\infty \frac{|u - y| + 1}{y+1} p_u(y)\,dv_A(u).$$
Since $|u - y| = \frac{1}{4}|r(u)-r(y)|(r(u)+r(y)) \le \frac{1}{2}|r(u)-r(y)|r(y) + \frac{1}{4}(r(u)-r(y))^2$ and $r(y)/(2(y+1)) \le y^{-1/2}$, summing the Gaussian envelope $p_y(y)e^{-(r(u)-r(y))^2/4}$ over unit root cells (using $v_A(J_j) \le e$ and $p_y(y) \asymp q(y)$) gives $|q_A(y+1) - q_A(y)| \le C_2 q(y)/\sqrt{y}$. The identical bound holds for $q(y) = \int p_u(y)\,d\rho(u)$ using $\rho(J_j) \le K_0$. Setting $h(y) := q_A(y)/q(y) - 1 \in (-1, M-1]$ and using $q(y)/q(y+1) \le 2$ ($y \ge 1$), we obtain for all $y \in [0.005 B, 0.97 B]$:
$$|h(y+1) - h(y)| \le \frac{C_4}{\sqrt{B}}.$$
Suppose $|h(y_0)| = \delta$ at some $y_0 \in [0.01 B, 0.94 B]$. If $\delta \ge 2 C_4 B^{-1/2}$, set $N = \lfloor \delta \sqrt{B}/(2 C_4) \rfloor \ge 1$. For large $B$, since $\delta \le M$, we have $y_0 + N \le 0.97 B$, and every integer $y \in [y_0, y_0 + N]$ satisfies $|h(y)| \ge \delta/2$. By the mean value theorem on $\log(1+t)$ for $t \in (-1, M-1]$, $|\log(1+h)| \ge |h|/M$, so $J(q_A(y), q(y)) = q(y) h(y)\log(1+h(y)) \ge \frac{q(y)}{4 M}\delta^2 \ge c_5 B^{-1/2}\delta^2$. Summing over the $N+1 \ge \delta\sqrt{B}/(2 C_4)$ integers and applying (7) gives $\delta^3 = O_{\lambda_0}(B^{-1/4})$, hence $\delta = O_{\lambda_0}(B^{-1/12})$. Thus for large $B$,
$$\sup_{0.01 B \le y \le 0.94 B} |g_A(y)| = O_{\lambda_0}(B^{-1/12}). \tag{8}$$

#### Step 3.2: Properties of the Gamma weight $\chi_\theta$ and matched output weight $\tilde\chi$

Fix $b_+ = 7/8$, $\alpha = 10^{-3}$, $k = \lfloor \alpha B^{1/3} \rfloor$, and any $\theta \in [1/4, 3/4]$. Write $\gamma_\theta = 2k/(\theta B)$, $\alpha_\pm = 1 \pm \gamma_\theta/2$, and $C_\theta = e^{\gamma_\theta b_+ B} (b_+ B)^{-2k}$, so $\chi_\theta(u) = C_\theta e^{-\gamma_\theta u} u^{2k} = \exp(2k H_\theta(u/B))$, where $H_\theta(x) = \log(x/b_+) + (b_+ - x)/\theta$. Elementary calculus on $H_\theta$ yields the following bounds, all uniform over $\theta \in [1/4, 3/4]$:
- $H_\theta$ attains its unique global maximum on $(0,\infty)$ at $x = \theta$, with
  $$0.0125 < \frac{1}{6} - \log\frac{7}{6} \le H_\theta(\theta) \le \frac{5}{2} - \log\frac{7}{2} < 1.25; \tag{9}$$
  in particular $\Lambda_\theta := 2k H_\theta(\theta) \in [0.025 k, 2.5 k]$ (write $\Lambda_{\max} := 2.5 k$).
- For $x \ge 15/16$ (and in particular on $[0.94, \infty)$), $H_\theta(x) \le \log(15/14) - 1/12 < -0.0143$.
- For $x \le 0.02$, $H_\theta(x) \le \log(0.02/0.875) + 3.5 < -0.25$.
- On $[0.01, 4]$, $H_\theta(x) > -11.0$.

For $y \in \mathbb Z_{\ge 0}$ (with $B$ large enough that $0.01 B > 2k$), define the positive output weight
$$\tilde\chi(y) := \begin{cases} 1, & y < 0.01 B, \\ \tilde\chi_{\mathrm{ex}}(y) := C_\theta \left(\frac{w_{y-k}}{w_{y+k}}\right)^{1/2} \frac{(y+k)!}{(y-k)!} \frac{\alpha_-^{y-k}}{\alpha_+^{y+k}}, & 0.01 B \le y \le 4 B, \\ e^{-y/4}, & y > 4 B. \end{cases} \tag{10}$$
On $0.01 B \le y \le 4 B$, set
$$A(y) := \left(\frac{w_y^2}{w_{y-k} w_{y+k}}\right)^{1/4} \frac{\sqrt{(y+k)!(y-k)!}}{y!} \frac{1}{(\alpha_+ \alpha_-)^{y/2}} \left(\frac{\alpha_-}{\alpha_+}\right)^{k/2}.$$
Recall $\sigma = \rho_B - v_A$, $d\nu_\theta = \chi_\theta^{1/2}\,d\sigma$, and define the conjugated output sequences in $\ell^2(\mathbb Z_{\ge 0})$:
$$W_-(y) := \tilde\chi(y)^{1/2} w_y^{1/2} \int_{\lambda_0}^B p_u(y)\,d\sigma(u), \qquad W_+(y) := \tilde\chi(y)^{-1/2} w_y^{1/2} \int_{\lambda_0}^B \chi_\theta(u) p_u(y)\,d\sigma(u).$$
A direct algebraic check (replacing $e^{-u} u^y / y!$ by $e^{-\alpha_\pm u} u^{y \pm k}/y! = \frac{(y\pm k)!}{y!\,\alpha_\pm^{y\pm k}} p_{\alpha_\pm u}(y \pm k)$) gives the **exact** identities for all $0.01 B \le y \le 4 B$:
$$W_-(y) = A(y)\,(T_{\alpha_-}\nu_\theta)(y - k), \qquad W_+(y) = A(y)\,(T_{\alpha_+}\nu_\theta)(y + k). \tag{11}$$
We verify $A(y) = 1 + O(B^{-1/3})$ and $\tilde\chi_{\mathrm{ex}}(y) = (1 + O(B^{-2/3}))\chi_\theta(y)$ uniformly over $y \in [0.01 B, 4 B]$ and $\theta \in [1/4, 3/4]$:
- Since $w_{m+1}/w_m = 1 + (2m+1)^{-1}$, we have $1 \le \frac{w_y^2}{w_{y-k} w_{y+k}} \le (1 + 2k/(2(y-k))^2)^k = 1 + O(k^2/y^2) = 1 + O(B^{-4/3})$ and $|\log(w_{y-k}/w_{y+k})| = O(k/y) = O(B^{-2/3})$.
- Since $\frac{(y+k)!(y-k)!}{(y!)^2} = \prod_{j=1}^k (1 + \frac{k}{y-k+j})$, its log lies in $[0, \frac{k^2}{y-k}] = O(B^{-1/3})$; similarly $\frac{(y+k)!}{(y-k)! y^{2k}} = (1 + k/y)\prod_{j=1}^{k-1}(1 - j^2/y^2)$ has log $O(k/y + k^3/y^2) = O(B^{-2/3})$.
- Since $\gamma_\theta = O(B^{-2/3})$, $-\frac{y}{2}\log(1 - \gamma_\theta^2/4) = O(\gamma_\theta^2 y) = O(B^{-1/3})$, $\frac{k}{2}\log(\alpha_-/\alpha_+) = O(\gamma_\theta k) = O(B^{-1/3})$, and $(y-k)\log\alpha_- - (y+k)\log\alpha_+ + \gamma_\theta y = O(y\gamma_\theta^3 + k\gamma_\theta^2) = O(B^{-1})$.

#### Step 3.3: KKT energy inequality

Define $E := \sum_{y=0}^\infty \tilde\chi(y)(q_A(y) - q(y))g_A(y) = \sum_{y=0}^\infty \tilde\chi(y) J(q_A(y), q(y)) \ge 0$. Writing $q_{\rho_B}(y) = \int_{\lambda_0}^B p_u(y)\,d\rho(u) = q(y) - q_{\mathrm{out}}(y)$ with $q_{\mathrm{out}}(y) = \int_{[0,\lambda_0)\cup(B,\infty)} p_u(y)\,d\rho(u)$, we have $q_A(y) - q(y) = -\int p_u(y)\,d\sigma(u) - q_{\mathrm{out}}(y)$. Because $|g_A(y)| \le K_{\lambda_0}(1+y)^2$, $\tilde\chi(y) = e^{-y/4}$ for $y > 4B$, and $\sigma$ is supported on $[\lambda_0, B]$, all sums converge absolutely and Fubini gives
$$E = -\int_{\lambda_0}^B \chi_\theta(u)\mathbb E_u[g_A(Y)]\,d\sigma(u) + \sum_{y=0}^\infty \big(w_y^{-1/2}\tilde\chi(y)^{1/2} g_A(y)\big)\big(W_+(y) - W_-(y)\big) - \sum_{y=0}^\infty \tilde\chi(y) q_{\mathrm{out}}(y) g_A(y). \tag{12}$$
We bound the two boundary terms in (12):
- By (6) and $\chi_\theta \ge 0$, $-\int_{\lambda_0}^B \chi_\theta(u)\mathbb E_u[g_A(Y)]\,d\sigma(u) \le \int_{\lambda_0}^B \chi_\theta(u) e^{-u}\,dv_A(u)$. Splitting at $u = 0.02 B$, on $u \le 0.02 B$ we have $\chi_\theta(u) \le e^{-0.5 k}$ and $\int e^{-u}\,dv_A(u) = O(1)$; on $u > 0.02 B$ we have $e^{-u} \le e^{-0.02 B}$, which dominates $\chi_\theta(u) \le e^{2.5 k}$. Thus this term is $O(e^{-0.5 k}) = O(1)$.
- For $\sum_y \tilde\chi(y) q_{\mathrm{out}}(y) |g_A(y)|$:
  - On $y < 0.01 B$ ($\tilde\chi = 1$): the $(B,\infty)$ part of $q_{\mathrm{out}}$ is $O(e^{-c' B})$ by $p_u(y) \le p_y(y)e^{-(r(u)-r(y))^2/4}$, while the $[0,\lambda_0)$ part is at most $\rho([0,\lambda_0])\lambda_0^y/y!$, summing against $|g_A(y)| \le K_{\lambda_0}(1+y)^2$ to $O_{\lambda_0}(1)$.
  - On $0.01 B \le y \le 0.94 B$: every $u \in [0,\lambda_0)\cup(B,\infty)$ has $|r(u) - r(y)| \ge 0.06\sqrt{B}$ for large $B$, so $q_{\mathrm{out}}(y) = O(e^{-0.0008 B})$, which dominates $\tilde\chi(y) \le O(e^{2.5 k})$.
  - On $0.94 B < y \le 4 B$: $\tilde\chi(y) \le 2 e^{-0.0286 k}$ and $q_{\mathrm{out}}(y)|g_A(y)| \le O_{\lambda_0}(B^2)$, summing to $O_{\lambda_0}(e^{-0.02 k})$.
  - On $y > 4 B$: $\tilde\chi(y) = e^{-y/4}$ gives $O_{\lambda_0}(e^{-B/2})$.
  Hence $|\sum_y \tilde\chi(y) q_{\mathrm{out}}(y) g_A(y)| = O_{\lambda_0}(1)$.

Next, set $R(y) := w_y^{-1/2}\tilde\chi(y)^{1/2} g_A(y) + c_0^{-1} W_-(y)$. Checking each of the four regions:
1. On $y < 0.01 B$ ($\tilde\chi = 1$): using $(q_A - q)^2 \le M q\, J(q_A, q)$, $w_y q(y) \le c_0$ (Claim 1), and (7), we have $\sum_{y < 0.01 B} W_-(y)^2 \le 2 M c_0 \sum_{y < 0.01 B} J(q_A, q) + 2\sum_{y < 0.01 B} w_y q_{\mathrm{out}}(y)^2 = O_{\lambda_0}(1)$. Since $w_y \ge 1$ for all $y \ge 0$ and $|g_A(y)| \le K_{\lambda_0}(1+y)^2$, $\sum_{y < 0.01 B} w_y^{-1} g_A(y)^2 = O_{\lambda_0}(B^5)$.
2. On $0.01 B \le y \le 0.94 B$: by (8), $g_A(y) = O_{\lambda_0}(B^{-1/12})$; by Claim 1, $w_y q(y) = c_0(1 + O(B^{-1}))$; and $q_{\mathrm{out}}(y) = O(e^{-0.0008 B})$ beats $\tilde\chi(y)^{1/2} \le O(e^{1.25 k})$. Hence $q_{\rho_B}(y) - q_A(y) = -(1 + O_{\lambda_0}(B^{-1/12})) q(y) g_A(y) + O(e^{-0.0008 B})$, giving
   $$|R(y)| \le O_{\lambda_0}(B^{-1/12}) |W_-(y)| + O(e^{-0.0007 B}), \qquad \tilde\chi(y) J(q_A(y), q(y)) \ge \frac{1 - O_{\lambda_0}(B^{-1/12})}{c_0} W_-(y)^2 - O(e^{-0.0007 B}).$$
3. On $0.94 B < y \le 4 B$: $\tilde\chi(y) \le 2 e^{-0.0286 k}$, so both $W_-(y)^2$ and $w_y^{-1}\tilde\chi(y) g_A(y)^2$ sum to $O_{\lambda_0}(e^{-0.02 k})$.
4. On $y > 4 B$: $\tilde\chi(y) = e^{-y/4}$, so both sum to $O_{\lambda_0}(e^{-B/2})$.

Combining the four regions gives $\|R\|_{\ell^2} \le O_{\lambda_0}(B^{-1/12})\|W_-\|_{\ell^2} + O_{\lambda_0}(B^{5/2})$ and $E \ge c_0^{-1}(1 - O_{\lambda_0}(B^{-1/12}))\|W_-\|_{\ell^2}^2 - O_{\lambda_0}(1)$. Substituting $w_y^{-1/2}\tilde\chi(y)^{1/2} g_A(y) = -c_0^{-1} W_-(y) + R(y)$ into (12), cancelling $c_0^{-1}\|W_-\|_{\ell^2}^2$, and multiplying by $c_0$ yields
$$\langle W_-, W_+ \rangle_{\ell^2} \le O_{\lambda_0}(B^{-1/12})\|W_-\|_{\ell^2}^2 + c_0\|R\|_{\ell^2}\big(\|W_+\|_{\ell^2} + \|W_-\|_{\ell^2}\big) + O_{\lambda_0}(1). \tag{13}$$

#### Step 3.4: Comparing $\|W_\pm\|_{\ell^2}$ and $\langle W_-, W_+ \rangle_{\ell^2}$ to $F_0 := \varphi_1 * \tilde\nu_\theta$

**Norms $\|W_-\|_{\ell^2}$ and $\|W_+\|_{\ell^2}$.** We first bound the tails outside $[0.01 B, 4 B]$:
- We already showed $\sum_{y < 0.01 B} W_-(y)^2 = O_{\lambda_0}(1)$ and $\sum_{y > 4B} W_-(y)^2 = O_{\lambda_0}(e^{-B/2})$.
- For $W_+(y)$ on $y < 0.01 B$ ($\tilde\chi = 1$): split $u$ at $0.02 B$. For $u \le 0.02 B$, $\chi_\theta(u) \le e^{-0.5 k}$ and $\int w_y^{1/2} p_u(y)\,d|\sigma|(u) = O(1)$; for $u > 0.02 B$, $p_u(y) \le p_y(y)e^{-(r(u)-r(y))^2/4} \le e^{-0.001 B}$ crushes $\chi_\theta(u) \le e^{2.5 k}$. Thus $\sum_{y < 0.01 B} W_+(y)^2 = O(e^{-0.4 k})$.
- For $W_+(y)$ on $y > 4 B$ ($\tilde\chi(y) = e^{-y/4}$): for $u \le B$, $p_u(y) \le (eB/y)^y \le (e/4)^y$, so $\tilde\chi(y)^{-1} p_u(y)^2 \le (e^{9/4}/16)^y < (0.6)^y$, crushing $\chi_\theta(u)^2 \le e^{5k}$ and summing to $O(e^{-B})$.
- By the exact same split at $u = 0.02 B$ and the Poisson tail $(e \cdot 1.01 B/m)^m$ for $m \ge 3.99 B$, the omitted indices of $\|T_{\alpha_-}\nu_\theta\|_{\ell^2}^2$ (namely $m < 0.01 B - k$ and $m > 4B - k$) and of $\|T_{\alpha_+}\nu_\theta\|_{\ell^2}^2$ ($m < 0.01 B + k$ and $m > 4B + k$) contribute $O(e^{-0.4 k})$.

Now apply (2) of Claim 1 with frequency cutoff $\Omega := \sqrt{\Lambda_{\max} + 20\log B}$ (so $\Omega \le \sqrt{2.6 \alpha}\,B^{1/6}$ for large $B$). On $|\omega| \le \Omega$, $|1/\alpha_\pm - 1|\omega^2 \le \gamma_\theta \Omega^2 = O(B^{-1/3})$, so $e^{-\omega^2/\alpha_\pm} = (1 + O(B^{-1/3}))e^{-\omega^2}$. On $|\omega| > \Omega$, we have $|\widehat{\tilde\nu_\theta}(\omega)| \le \|\tilde\nu_\theta\|_{\mathrm{TV}} \le e^{\Lambda_{\max}/2}\|\sigma\|_{\mathrm{TV}} = O(e^{\Lambda_{\max}/2}\sqrt{B})$ and $\Omega^2/\alpha_+ = \Lambda_{\max} + 20\log B - O(B^{-1/3})$, so $\int_{|\omega|>\Omega} |\widehat{\tilde\nu_\theta}(\omega)|^2 e^{-\omega^2/\alpha_\pm}\,d\omega = O(B^{-19})$. Combining with (11) and $A(y) = 1 + O(B^{-1/3})$ yields
$$\|W_-\|_{\ell^2}^2 = (1 + O(B^{-1/3}))\sqrt{4\pi}\,\|F_0\|_{L^2(\mathbb R)}^2 + O_{\lambda_0}(1), \qquad \|W_+\|_{\ell^2}^2 = (1 + O(B^{-1/3}))\sqrt{4\pi}\,\|F_0\|_{L^2(\mathbb R)}^2 + O(e^{-0.4 k}). \tag{14}$$

**Inner product $\langle W_-, W_+ \rangle_{\ell^2}$.** Because $\tilde\chi(y) > 0$ for every $y \ge 0$, $\tilde\chi(y)^{1/2}\tilde\chi(y)^{-1/2} = 1$ cancels identically in the product $W_-(y) W_+(y)$. Applying Claim 1 directly to $\sigma_1 = \sigma$ and $\sigma_2 = \chi_\theta\sigma$ gives the exact identity
$$\langle W_-, W_+ \rangle_{\ell^2} = \sqrt{4\pi}\int_{\mathbb R} (\varphi_1 * \tilde\sigma)(x)\,(\varphi_1 * (\psi_\theta\tilde\sigma))(x)\,dx.$$
Let $I = \{x \in \mathbb R : 0.1 L \le |x| \le 1.2 L\}$. Outside $I$:
- We have $|(\varphi_1 * \tilde\sigma)(x)| = O(1)$ globally by the uniform root-cell bound on $|\sigma|$.
- For $|x| < 0.1 L$: splitting $|r|$ at $0.14 L$ (where $r^2/4 = 0.0196 B < 0.02 B$, so $\psi_\theta(r) \le e^{-0.5 k}$), while $|r| > 0.14 L$ has $|x - r| > 0.04 L$, so $\varphi_1(x - r) \le e^{-0.0032 B}$ crushes $\psi_\theta(r) \le e^{2.5 k}$.
- For $|x| > 1.2 L$: since $\operatorname{supp}(\tilde\sigma) \subseteq [-L, L]$, $|x - r| \ge |x| - L \ge 0.2 L$, so $\varphi_1(x - r) \le e^{-(|x|-L)^2/2}$ is integrable and crushes $\psi_\theta(r) \le e^{2.5 k}$.

Hence both $\left|\int_{\mathbb R\setminus I} (\varphi_1 * \tilde\sigma)(\varphi_1 * (\psi_\theta\tilde\sigma))\right|$ and $\|F_0\|_{L^2(\mathbb R\setminus I)}^2$ are $O(e^{-0.4 k})$.

On $I$, write $F_-(x) := \psi_\theta(x)^{1/2}(\varphi_1 * \tilde\sigma)(x)$ and $F_+(x) := \psi_\theta(x)^{-1/2}(\varphi_1 * (\psi_\theta\tilde\sigma))(x)$, so $\int_I (\varphi_1 * \tilde\sigma)(\varphi_1 * (\psi_\theta\tilde\sigma)) = \langle F_-, F_+ \rangle_{L^2(I)}$. By even symmetry, consider $x \in [0.1 L, 1.2 L]$. Split the convolution integrals into $|r - x| > B^{1/3}$ and $|r - x| \le B^{1/3}$.
- On $|r - x| > B^{1/3}$: since $x^2/(4B) \in [0.01, 1.44] \subset [0.01, 4]$, we have $\psi_\theta(x)^{-1/2} \le e^{11 k}$ and $\psi_\theta(r) \le e^{2.5 k}$, while $\varphi_1(x - r) \le e^{-B^{2/3}/2}$, so the far region contributes $O(e^{-B^{2/3}/4})$ to $F_-$, $F_+$, and $F_0$ in $L^2(I)$.
- On $|r - x| \le B^{1/3}$: writing $t = (r - x)/x$, we have $|t| \le B^{1/3}/(0.2 B^{1/2}) = 5 B^{-1/6} \le 1/4$ for large $B$ (so $r > 0$), and
  $$\left(\frac{\psi_\theta(r)}{\psi_\theta(x)}\right)^{\pm 1/2} = \Phi_\pm(t; x) := \exp\!\left(\mp\frac{\gamma_\theta x^2}{8}(2t + t^2)\right)(1 + t)^{\pm 2k}.$$
  For complex $|z| \le \rho \le 1/2$, since $x^2 \le 1.44 L^2 = 5.76 B < 6B$, $\gamma_\theta \le 8k/B$, and $|\log(1+z)| \le 2\rho$, we have
  $$|\Phi_\pm(z; x)| \le \exp\!\left(\frac{8k}{B}\cdot\frac{6B}{8}\cdot\frac{5}{2}\rho + 4k\rho\right) = \exp(19 k\rho).$$
  Let $C_1 = 19$ and $M = \lfloor C_1 k/2 \rfloor$, and expand $\Phi_\pm(t; x) = 1 + \sum_{m=1}^\infty c_m^\pm(x) t^m$.
  - For $1 \le m \le M$, Cauchy's estimate on $|z| = m/(C_1 k) \le 1/2$ gives $|c_m^\pm(x)| \le (e C_1 k / m)^m$, and since $m! \le e m (m/e)^m$ ($m \ge 1$), we have $|c_m^\pm(x)|\,m! \le e m (C_1 k)^m$.
  - For $m > M$, Cauchy's estimate on $|z| = 1/2$ gives $|c_m^\pm(x)| \le 2^m e^{C_1 k/2}$; summing over $m > M$ for $|t| \le 5 B^{-1/6}$ gives $|\Phi_\pm(t;x) - 1 - \sum_{m=1}^M c_m^\pm(x) t^m| \le 2 e^{C_1 k/2}(10 B^{-1/6})^{M+1} = O(e^{-\frac{C_1}{12} k \log B + O(k)})$, which crushes $\|\tilde\nu_\theta\|_{\mathrm{TV}} = O(e^{1.25 k}\sqrt{B})$.
  - Extending each polynomial term $1 \le m \le M$ from $|r - x| \le B^{1/3}$ to all $r \in \mathbb R$ adds error at most $O(e^{-B^{2/3}/4})$, since on $|r-x| > B^{1/3}$ and $r \in [-L, L]$ we have $|t| \le 22$, $|c_m^\pm(x)||t|^m \le e^{O(k)}$, and $\varphi_1(x-r) \le e^{-B^{2/3}/2}$.

For each $1 \le m \le M$, let $G_m(x) := \int_{\mathbb R} (r - x)^m \varphi_1(x - r)\,d\tilde\nu_\theta(r)$. Its Fourier transform is $\widehat{G_m}(\xi) = i^m H_m(\xi) e^{-\xi^2/2}\widehat{\tilde\nu_\theta}(\xi)$, where $H_m(\xi)$ is the $m$-th probabilist's Hermite polynomial. From the generating function $\sum_{m \ge 0} H_m(\xi) z^m / m! = e^{\xi z - z^2/2}$, Cauchy's estimate on $|z| = R := \Omega^{-1}$ yields $|H_m(\xi)| \le (m!/R^m) e^{|\xi|R + R^2/2}$. Splitting the Plancherel integral for $\|G_m\|_{L^2(\mathbb R)}^2$ at $|\xi| = \Omega$:
- On $|\xi| \le \Omega$: $|\xi|R + R^2/2 \le 1 + o(1)$, so $e^{|\xi|R + R^2/2} \le 3$ for large $B$, contributing at most $9(m!/R^m)^2 \|F_0\|_{L^2(\mathbb R)}^2$.
- On $|\xi| > \Omega$: $e^{2|\xi|R + R^2 - \xi^2} = e^{2R^2 - (|\xi|-R)^2}$ integrates to $O(e^{-\Omega^2 + 2}) = O(e^{-\Lambda_{\max}} B^{-20})$, which against $|\widehat{\tilde\nu_\theta}(\xi)|^2 = O(B e^{\Lambda_{\max}})$ contributes at most $(m!/R^m)^2 O(B^{-19})$.

Thus $\|G_m\|_{L^2(\mathbb R)} \le (m!/R^m)(3\|F_0\|_{L^2(\mathbb R)} + O(B^{-9}))$. Summing over $1 \le m \le M$ with $|x|^{-m} \le (0.1 L)^{-m} = (0.2 B^{1/2})^{-m}$ and setting $q_{\mathrm{rat}} := C_1 k \Omega / (0.2 B^{1/2}) \le 19\alpha\sqrt{2.6\alpha}/0.2 < 0.005$ (at $\alpha = 10^{-3}$) yields
$$\|F_\pm - F_0\|_{L^2(I)} \le \left(\sum_{m=1}^M 3 e m\, q_{\mathrm{rat}}^m\right)\|F_0\|_{L^2(\mathbb R)} + O(B^{-9}) \le 0.05\,\|F_0\|_{L^2(\mathbb R)} + O(B^{-9}). \tag{15}$$
Expanding $\langle F_-, F_+ \rangle_{L^2(I)} = \langle F_0 + (F_- - F_0), F_0 + (F_+ - F_0) \rangle_{L^2(I)}$ and using $\|F_0\|_{L^2(I)}^2 = \|F_0\|_{L^2(\mathbb R)}^2 - O(e^{-0.4 k})$ gives
$$\langle W_-, W_+ \rangle_{\ell^2} \ge 0.89\,\sqrt{4\pi}\,\|F_0\|_{L^2(\mathbb R)}^2 - O(1). \tag{16}$$

#### Step 3.5: Closing the loop

Inserting (14) and (16) into (13) yields
$$(0.89 - O_{\lambda_0}(B^{-1/12}))\|W_-\|_{\ell^2}^2 \le O_{\lambda_0}(B^{5/2})\|W_-\|_{\ell^2} + O_{\lambda_0}(B^{5/2}),$$
whence $\|W_-\|_{\ell^2} = O_{\lambda_0}(B^{5/2})$ and $\|F_0\|_{L^2(\mathbb R)} = O_{\lambda_0}(B^{5/2})$, uniformly over $\theta \in [1/4, 3/4]$. By (15), $\|F_-\|_{L^2(I)} = \|\psi_\theta^{1/2}(\varphi_1 * \tilde\sigma)\|_{L^2(I)} = O_{\lambda_0}(B^{5/2})$ as well.

For $s = 2\sqrt{\theta B} \in [\sqrt{B}, \sqrt{3B}]$ and $|x - s| \le B^{1/4}$, we have $x \in I$ for large $B$ and $x^2/(4B) = \theta + O(B^{-1/4})$, so $H_\theta(x^2/(4B)) = H_\theta(\theta) - O(B^{-1/2})$ (as $H_\theta'(\theta) = 0$) and $2k(H_\theta(x^2/(4B)) - H_\theta(\theta)) = O(B^{-1/6}) = o(1)$. Hence $\psi_\theta(x) = (1 + o(1))\exp(2k H_\theta(\theta))$, giving
$$\int_{|x - s| \le B^{1/4}} \big((\varphi_1 * \tilde\sigma)(x)\big)^2\,dx = O_{\lambda_0}\!\big(B^5 \exp(-2k H_\theta(\theta))\big). \tag{17}$$
Finally, to obtain the count-coordinate sum over $[B/4, 3B/4]$, apply $\|W_-\|_{\ell^2}^2 = O_{\lambda_0}(B^5)$ at $\theta = 3/8$ (on $[1/4, 1/2]$, where $\min_{x \in [1/4, 1/2]} H_{3/8}(x) = H_{3/8}(1/4) > 0.413$) and at $\theta = 5/8$ (on $[1/2, 3/4]$, where $\min_{x \in [1/2, 3/4]} H_{5/8}(x) = H_{5/8}(1/2) > 0.040$). On both subintervals $2k H_\theta(y/B) \ge 0.08 k$, so $\tilde\chi(y) \ge (1 - o(1)) e^{0.08 k} \ge e^{0.025 k}$ for large $B$. Using $w_y \ge c'\sqrt{B}$ and $q_{\mathrm{out}}(y) = O(e^{-0.0008 B})$, summing the two bounds yields
$$\sum_{B/4 \le y \le 3B/4} (q_A(y) - q(y))^2 = O_{\lambda_0}\!\big(B^{9/2} e^{-0.025 k}\big) = O_{\lambda_0}\!\big(B^{9/2} e^{-2.5\times 10^{-5} B^{1/3}}\big).$$
Replacing $[1/4, 3/4]$ by any $[a, b] \subset (0, 1)$ (with $b_+ = (1+b)/2$, adjusted core cutoffs, and a correspondingly small $\alpha(a,b) > 0$) gives the general fractional-interior statement.

### 4. Proof of Claim 4 (Gaussian-localized deconvolution and $\Omega(A^{2/3})$ bound)

Let $P_A'$ be a finitely supported feasible input on $[\lambda_0, B]$ with capacity gap $\delta_A = C_A - I(P_A'; W) \le e^{-\beta A^{1/3}}$ (setting $\delta_A = 0$ when $\beta = \infty$). Write $v_A' = e^{C_A} P_A'$ and $q_A'(y) = \int p_u(y)\,dv_A'(u)$. By the divergence chain rule and the KKT inequality for the exact optimizer $P_A$, the output laws $P_{Y'}$ and $P_Y^*$ satisfy $H^2(P_{Y'}, P_Y^*) \le D(P_{Y'} \| P_Y^*) \le \delta_A$. Since $(P_{Y'}(y) - P_Y^*(y))^2 \le 4(\sqrt{P_{Y'}(y)} - \sqrt{P_Y^*(y)})^2$ for all $y \ge 0$, splitting at $y = 4B$ gives
$$\sum_{y=0}^\infty w_y (q_A'(y) - q_A(y))^2 = e^{2 C_A}\sum_{y=0}^\infty w_y (P_{Y'}(y) - P_Y^*(y))^2 \le O(B^{3/2}\delta_A + e^{-B}),$$
where we used $e^{2 C_A} = O(B)$, $w_y = O(\sqrt{B})$ on $y \le 4B$, and $P_{Y'}(y), P_Y^*(y) \le (eB/y)^y \le e^{-0.37 y}$ for $y > 4B$. By Claim 1,
$$\|\varphi_1 * (\tilde v_A' - \tilde v_A)\|_{L^2(\mathbb R)}^2 = O(B^{3/2}\delta_A + e^{-B}).$$
Combining this with (17) via $(u + v)^2 \le 2u^2 + 2v^2$, the function $G(x) := (\varphi_1 * (\tilde\rho_B - \tilde v_A'))(x)$ satisfies, uniformly over $s = 2\sqrt{\theta B} \in [\sqrt{B}, \sqrt{3B}]$,
$$\|G\|_{L^2([s - B^{1/4}, s + B^{1/4}])} = O_{\lambda_0}\!\big(B^{5/2} \exp(-k H_\theta(\theta)) + B^{3/4} e^{-\beta B^{1/3}/2}\big), \tag{18}$$
using $A^{1/3} = B^{1/3} - O_{\lambda_0}(B^{-2/3})$. Globally, $|G(x)| \le \varphi_1(0)(\rho_B([\lambda_0, B]) + e^{C_A}) = O(\sqrt{B})$ for all $x \in \mathbb R$.

Now fix $\sigma > 1$ and $\tau > 0$. Define the nonnegative bump $H_{\tau,\sigma}(t) := h_\tau(t) e^{-t^2/(2\sigma^2)}$, where $h_\tau(t) = (\sin(\tau t)/(\tau t))^2$ has $\widehat{h_\tau}(\xi) = \frac{\pi}{\tau}(1 - |\xi|/(2\tau))_+$ and $\int_{-2\tau}^{2\tau}\widehat{h_\tau}(\xi)\,d\xi = 2\pi$. Its Fourier transform is $\widehat{H_{\tau,\sigma}}(\xi) = \frac{\sigma}{\sqrt{2\pi}}\int_{-2\tau}^{2\tau}\widehat{h_\tau}(\eta)e^{-\sigma^2(\xi-\eta)^2/2}\,d\eta$. Completing the square in $\frac{1}{2}\xi^2 - \frac{\sigma^2}{2}(\xi - \eta)^2 = -\frac{\sigma^2 - 1}{2}(\xi - \kappa\eta)^2 + \frac{\kappa}{2}\eta^2$ (with $\kappa := \frac{\sigma^2}{\sigma^2 - 1}$) and taking the inverse Fourier transform of $\widehat{H_{\tau,\sigma}}(\xi)e^{\xi^2/2}$ yields the closed-form kernel
$$K_{\tau,\sigma}(x) := \frac{\sigma}{2\pi\sqrt{\sigma^2 - 1}}\,e^{-\frac{x^2}{2(\sigma^2 - 1)}} \int_{-2\tau}^{2\tau} \widehat{h_\tau}(\eta)\,e^{\frac{\kappa}{2}\eta^2 + i\kappa\eta x}\,d\eta, \tag{19}$$
which satisfies $(K_{\tau,\sigma} * \varphi_1)(t) = H_{\tau,\sigma}(t)$ everywhere and the pointwise Gaussian decay bound
$$|K_{\tau,\sigma}(x)| \le \frac{\sigma}{\sqrt{\sigma^2 - 1}}\exp\!\left(2\kappa\tau^2 - \frac{x^2}{2(\sigma^2 - 1)}\right). \tag{20}$$

For any $s = 2\sqrt{\theta B} \in [\sqrt{B}, \sqrt{3B}]$, choose $\tau = \tau(\theta) > 0$ such that
$$2\kappa\tau(\theta)^2 = \frac{1}{2}\min\!\big(2k H_\theta(\theta),\, \beta B^{1/3}\big) - 10\log B,$$
so $\tau(\theta) = (1 - o(1))\frac{1}{2\sqrt{\kappa}}\sqrt{\min(2\alpha H_\theta(\theta), \beta)}\,B^{1/6}$. Pairing $K_{\tau,\sigma}(\cdot - s)$ with $G = \varphi_1 * (\tilde\rho_B - \tilde v_A')$ via Fubini gives
$$\int_{\mathbb R} H_{\tau,\sigma}(r - s)\,d\tilde v_A'(r) = \int_{\mathbb R} H_{\tau,\sigma}(r - s)\,d\tilde\rho_B(r) - \int_{\mathbb R} K_{\tau,\sigma}(x - s) G(x)\,dx.$$
By (18) and (20):
- On $|x - s| \le B^{1/4}$, Cauchy–Schwarz gives $\|K_{\tau,\sigma}\|_{L^2}\|G\|_{L^2([s-B^{1/4}, s+B^{1/4}])} = O_{\lambda_0,\sigma}(B^{-10}\cdot B^{5/2}) = o(B^{-1/6})$.
- On $|x - s| > B^{1/4}$, $|G(x)| = O(\sqrt{B})$ and $\int_{|y|>B^{1/4}} |K_{\tau,\sigma}(y)|\,dy \le O_\sigma(\exp(O(B^{1/3}) - \frac{B^{1/2}}{2(\sigma^2 - 1)}))$, so the tail is $o(B^{-1/6})$.

On the left-hand side, $H_{\tau,\sigma} \ge 0$ and $H_{\tau,\sigma}(0) = 1$, so $\frac{1}{2} v_A'(\{s^2/4\}) = \tilde v_A'(\{s\}) \le \int_{\mathbb R} H_{\tau,\sigma}(r - s)\,d\tilde v_A'(r)$. On the right-hand side, since $H_{\tau,\sigma}(t) \le h_\tau(t)$, Claim 2 bounds $\int_{\mathbb R} h_\tau(r - s)\,d\tilde\rho_B(r) = \frac{1}{2}\int_0^\infty (h_\tau(2\sqrt{u}-s) + h_\tau(-2\sqrt{u}-s))\,d\rho_B(u)$:
- For $u \in [0, 1]$ (where $\rho([0,1]) = O(1)$), $|2\sqrt{u} \pm s| \ge s - 2 \ge \frac{1}{2}\sqrt{B}$, so $h_\tau \le (\tau^2 B/4)^{-1} = O(B^{-4/3})$.
- For $u \ge 1$ ($r = 2\sqrt{u} \ge 2$), $d\rho(u) = \rho_r(r)\,dr$ with $\rho_r(r) \le C_0$ globally and $\rho_r(r) = c_* + o(1)$ uniformly on $|r - s| \le \sqrt{B}/2$. Outside $|r - s| \le \sqrt{B}/2$ (and for all $-r - s$), $h_\tau(t) \le (\tau t)^{-2}$ integrates against $C_0$ to $O(\tau^{-2} B^{-1/2}) = O(B^{-5/6})$. Inside $|r - s| \le \sqrt{B}/2$, $\int_{\mathbb R} h_\tau(t)\,dt = \pi/\tau$.

Multiplying by $2$ yields, uniformly over $u = s^2/4 \in [B/4, 3B/4]$,
$$v_A'(\{u\}) \le (1 + o(1))\frac{\pi c_*}{\tau(u/B)} = (1 + o(1))\frac{2\pi c_*\sqrt{\kappa}}{B^{1/6}\sqrt{\min(2\alpha H_{u/B}(u/B), \beta)}}.$$
Summing $1 \ge (1 - o(1))\frac{B^{1/6}}{2\pi c_*\sqrt{\kappa}}\sqrt{\min(2\alpha H_{u/B}(u/B), \beta)}\,v_A'(\{u\})$ over all atoms $u \in \operatorname{supp} P_A' \cap [B/4, 3B/4]$ gives
$$\frac{\#(\operatorname{supp} P_A' \cap [B/4, 3B/4])}{B^{2/3}} \ge \frac{1 - o(1)}{2\pi c_*\sqrt{\kappa}} \cdot \frac{1}{\sqrt{B}}\int_{B/4}^{3B/4} \sqrt{\min(2\alpha H_{u/B}(u/B), \beta)}\,dv_A'(u).$$
Finally, as in `2026-12-02-codex-quantitative-support.md` (Claim 1 and Eq. (9)), $e^{C_A}/\sqrt{B} \to 2 c_*$ and the jittered output $T' = 2\sqrt{Y' + U}$ satisfies $D(P_{T'} \| Q_L) = O_{\lambda_0}(\delta_A + L^{-1}) \to 0$, so $T'/L \Rightarrow \mathrm{Unif}[0,1]$. Since $\mathbb E[(T' - r(X' + \lambda_0))^2] = O(1)$, Slutsky's theorem gives $r(X' + \lambda_0)/L \Rightarrow \mathrm{Unif}[0,1]$. Because $\xi \mapsto \sqrt{\min(2\alpha H_{\xi^2}(\xi^2), \beta)}$ is continuous on $[1/2, \sqrt{3}/2]$ and the endpoints are continuity points of $\mathrm{Unif}[0,1]$,
$$\frac{1}{\sqrt{B}}\int_{B/4}^{3B/4} \sqrt{\min(2\alpha H_{u/B}(u/B), \beta)}\,dv_A'(u) \longrightarrow 2 c_* \int_{1/2}^{\sqrt{3}/2} \sqrt{\min(2\alpha H_{\xi^2}(\xi^2), \beta)}\,d\xi.$$
Using $B/A \to 1$, canceling $2 c_*$, and letting $\sigma \to \infty$ (so $\kappa \to 1$) proves Claim 4.

## Verification

All analytical identities, inequality constants, and numerical bounds were checked with a standalone, reproducible Python script (`code/verify_poisson_a23_proof.py`), which exits with status `0`:

```bash
python3 attempts/poisson-channel-discrete-capacity/code/verify_poisson_a23_proof.py
```

Key verified quantities from the script:
- **Claim 1 (Gram & Plancherel):** Eq. (1) checked across five $(\alpha, u, \beta, v)$ cases including $u = 0$ and $v = 0$ (max relative error $3.68 \times 10^{-14}$); Eq. (2) checked for a 5-atom signed measure at $\alpha \in \{0.85, 1.0, 1.15\}$ (max relative error $4.26 \times 10^{-15}$); $w_y q(y) \le c_0$ and strict monotonicity on $y \ge 1$ verified for $0 \le y \le 4999$.
- **Claim 2 (Binet & Mellin inversion):** The exact power-series inequality $0 \le h(v) \le v/12$ verified analytically and on 1,000 points; saddle-point decay bounds verified on $|w| \le 1$ and $|w| \ge 1$; Mellin inversion for $\rho'(u)$ agrees with $\sqrt{u}\rho'(u) \to c_* = 0.2419707\dots$ and reproduces $\int_0^\infty p_u(y)\rho'(u)\,du = q(y)$ at $y \in \{1, 2, 4, 8\}$ to relative error $\le 6.32 \times 10^{-10}$ (down to $1.37 \times 10^{-14}$ at $y = 8$).
- **Claims 3–4 (Uniform Gamma-weight & Cauchy bounds):** Verified $H_\theta(\theta) \in [0.012516, 1.247237]$, $\max H_\theta(15/16) = -0.014340 < -0.0143$, $\max H_\theta(0.02) = -0.358492 < -0.25$, $\min_{[0.01,4]} H_\theta = -10.980174 > -11.0$, empirical Cauchy rate $12.78 < 19.0$, contraction ratio $q_{\mathrm{rat}} = 0.004844 < 0.005$ ($\sum 3em q_{\mathrm{rat}}^m \le 0.0399 < 0.05$) at $\alpha = 10^{-3}$, and $c(\infty) = 2.7866 \times 10^{-3}$.
- **Claim 4 (Deconvolution kernel):** Verified $(K_{\tau,\sigma} * \varphi_1)(t) = H_{\tau,\sigma}(t)$ to absolute error $2.22 \times 10^{-16}$ and pointwise decay bound (20).

No Lean 4 formalization has been written for these bounds yet; the proofs await independent human/peer review.

## Novelty Check

I reviewed all 11 prior attempts in `attempts/poisson-channel-discrete-capacity/`, the AWGN exponential-flatness literature [1] and `attempts/amplitude-constrained-awgn-support/2026-12-03-codex-attack-awgn-support.md`, and the primary DTPC support papers [2, 3, 4], as well as web searches for `"Poisson channel" "support" cardinality capacity-achieving 2025 OR 2026`, `"Poisson channel" "A^{2/3}" OR "2/3" "support" capacity-achieving`, and `"Poisson channel" "exponential flatness" OR "exponentially close" capacity-achieving output`.

- In published literature, the best lower bound on $N(\lambda_0, A)$ is $\Omega(\sqrt{A})$ [2, 3]; in prior attempts here, it was improved to $\Omega(\sqrt{A\ln A})$ (`2026-12-02-codex-quantitative-support.md`) with polynomial interior flatness $O(R^{-1/2})$ (`2026-12-04-codex-scheduled.md`).
- The $A_{\mathrm{AWGN}}^{4/3}$ lower bound of Firdaus–Barletta–Dytso [1] applies only to the translation-invariant AWGN channel and uses its constant conditional entropy and Gaussian completion of squares.
- Neither the exact weighted-Poisson / Gaussian unitary equivalence (Claim 1), the Mellin root-density asymptotics of the modified digamma measure (Claim 2), the Gamma-weight conjugation proving $\exp(-c A^{1/3})$ interior flatness for the DTPC (Claim 3), nor the $\Omega(A^{2/3})$ exact and stretched-exponential support lower bound (Claim 4) appears in the consulted literature or prior attempts.

## Dead Ends

1. **Direct attempt at a sublinear upper bound ($N(\lambda_0, A) \le K A^{1-\delta}$):** Localizing complex-analytic zero counts of $G_A(z) = 1 - ze^{-z}\sum a_y z^y/y!$ to interior disks of radius $O(\sqrt{B})$ runs directly into Claim 5 of `2026-12-04-codex-scheduled.md`: even feasible finite Poisson mixtures can make $|G_B(z)| = O(e^{-cB})$ on every such interior disk, so zero-counting without a new lower bound specific to exact optimality cannot beat $O(A)$.
2. **Purely linear-exponential weight $\chi(u) = e^{\Lambda(1 - u/B)}$:** Because $u = r^2/4$ is quadratic in root coordinates, $\chi(u) = e^{\Lambda(1 - u/B)}$ conjugates $p_u(y)$ cleanly, but it assigns weight $e^\Lambda$ at $u = 0$. Since $q_A(0) - q(0) \to q_\lambda(0) - q(0) \ne 0$ (and $d(u) = e^{-u} - u E_1(u) = \Theta(1)$ at $u = O(1)$), the lower-boundary term $\int \chi(u) e^{-u}\,dv_A(u)$ blows up as $e^\Lambda$, destroying the energy inequality. Introducing the Gamma factor $u^{2k}$ vanishes at $u = 0$ and suppresses both boundaries simultaneously while preserving exact Poisson conjugation.
3. **Poisson-to-Gaussian CLT comparison in the deconvolution step:** Attempting to deduce atom bounds from $\sum_{aB \le y \le bB}(q_A(y) - q(y))^2 \le e^{-c B^{1/3}}$ via the jittered-count comparison $D(W_r \| N(r,1)) = O(r^{-2})$ loses the exponential precision and falls back to $O(B^{-1})$ (recovering only $\Omega(\sqrt{A\ln A})$). Using the exact unitary equivalence of Claim 1 avoids any CLT error altogether.
4. **Purely global Fejér kernel $K_\tau$ without Gaussian localization:** Pairing $K_\tau$ with $\varphi_1 * \tilde\nu_\theta$ works at the peak $s = 2\sqrt{\theta B}$ for the exact optimizer (where $\psi_\theta(r)/\psi_\theta(s) \le 1$ globally), but does not transfer cleanly to near-optimal inputs $P_A'$ whose $L^2$ error relative to $P_A$ is unweighted. Using the closed-form Gaussian-localized kernel $K_{\tau,\sigma}$ (19) handles both exact and stretched-exponentially near-optimal inputs uniformly.

## What Remains Open

1. **Polynomially sublinear upper bound (the frozen Lean `Statement`):** Determining whether $N(\lambda_0, A) = O_{\lambda_0}(A^{1-\delta})$ for some $\delta \in (0, 1/3]$ remains completely open; the known bounds on $N(\lambda_0, A)$ now stand at $\Omega(A^{2/3}) \le N(\lambda_0, A) \le (1.072 + o(1))A$.
2. **Optimizing the leading constant in $\Omega(A^{2/3})$:** Our explicit constant $c(\infty) > 2.78 \times 10^{-3}$ uses a conservative Cauchy-estimate contraction ($\alpha = 10^{-3}$) on $[1/4, 3/4]$; applying a Hilbert-space spherical path-angle bound (analogous to `attempts/amplitude-constrained-awgn-support/2026-12-03-codex-attack-awgn-support.md`) and integrating across $(0, 1)$ should substantially sharpen the leading constant.
3. **Uniform-in-$\lambda_0$ scaling:** Extending Claim 4 uniformly over diverging dark current $\lambda_0$ in terms of the square-root width $S = 2(\sqrt{A+\lambda_0} - \sqrt{\lambda_0})$ to give $\Omega(S^{4/3})$ as $S \to \infty$.
4. **Lean 4 formalization:** Formalizing Claims 1–4 as a `PaperProofs` module (and independently verifying `2026-12-04-codex-scheduled.md` Claims 1 and 3 on which Step 3.1 relies).

## References

- Prior attempts consulted: `2026-11-27-leonard-maceachern.md`, `2026-12-02-codex-cat.md`, `2026-12-02-codex-near-capacity-grid.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-quantitative-support.md`, `2026-12-03-codex-attack-poisson.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-claude-opus-5-5-support-numerics.md`, `2026-12-06-claude-opus-5-5-awgn-correspondence.md`, `2026-12-07-codex-scheduled.md`, and `../amplitude-constrained-awgn-support/2026-12-03-codex-attack-awgn-support.md`.
- [1] I. M. T. H. Firdaus, L. Barletta, and A. Dytso, "An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel," arXiv:2612.01667, 2026.
- [2] A. Dytso, L. Barletta, and S. Shamai (Shitz), "Properties of the support of the capacity-achieving distribution of the amplitude-constrained Poisson noise channel," *IEEE Trans. Inf. Theory*, vol. 67, no. 11, pp. 7050–7066, 2021.
- [3] L. Barletta, A. Dytso, and S. Shamai (Shitz), "Improved bounds on the number of support points of the capacity-achieving input for amplitude constrained Poisson channels," *Proc. IEEE ISIT*, pp. 3630–3635, 2024 (arXiv:2401.05045).
- [4] M. Cheraghchi and J. Ribeiro, "Improved upper bounds and structural results on the capacity of the discrete-time Poisson channel," *IEEE Trans. Inf. Theory*, vol. 65, no. 7, pp. 4052–4068, 2019.
- [5] S. Shamai (Shitz), "Capacity of a pulse amplitude modulated direct detection photon channel," *IEE Proc. I — Commun., Speech and Vision*, vol. 137, no. 6, pp. 424–430, 1990.
