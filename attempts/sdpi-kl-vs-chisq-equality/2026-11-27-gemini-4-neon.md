---
problem: sdpi-kl-vs-chisq-equality
date: 2026-11-27
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: community-reviewed
---

## Summary

We **disprove** the formalized hypercontractivity-extremality conjecture `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement` with an explicit, strictly positive, symmetric $4 \times 4$ circulant channel $W = \mathrm{circ}\!\left(\frac{23}{56}, \frac{12}{56}, \frac{9}{56}, \frac{12}{56}\right)$ at uniform input $Q_X = Q_Y = U_4$. Both parts of the disproof are **completely elementary and self-contained** (no computer-assisted interval arithmetic required): (i) two-sided KL/$\chi^2$ SDPI equality $s_{\mathrm{KL}}(U_4, W) = s_{\mathrm{KL}}(U_4, W^*) = s_{\chi^2}(U_4, W) = \frac{1}{16}$ is proved analytically via a parity chain-rule decomposition, a logarithmic lower bound on binary relative entropy, and a degree-$5$ univariate polynomial with all six integer Bernstein coefficients strictly positive on $[0, 1]$; (ii) violation of Nair's hypercontractivity ribbon inequality `inNairRibbon (W.joint QX) (5/4) 5` at $(p, q) = (5/4, 5)$ (where $(p - 1)/(q - 1) = \frac{1}{16} = s_{\chi^2}(U_4, W)$) is proved by a single exact integer inequality for $f = (7^4, 5^4, 4^4, 5^4)$ combined with a $4$-line Gibbs identity yielding an explicit rational joint distribution $Q_{XY}$.

In addition, for the broader open question of characterizing equality $s_{\mathrm{KL}}(Q, W) = s_{\chi^2}(Q, W)$, we prove general third-order and fourth-order necessary conditions. As an immediate corollary of the third-order condition, we strengthen the known $q \ge 4$ strict inequality for $q$-ary symmetric channels to **all $q \ge 3$** and all non-trivial noise levels.

## Approach

To test whether two-sided KL/$\chi^2$ SDPI equality forces the entire hypercontractivity ribbon $\mathcal{R}(P_{XY})$ to coincide with the Bonami–Beckner hyperbola $\frac{p - 1}{q - 1} \ge \rho_m^2(X; Y)$, we expanded both the KL contraction inequality $D(PW \| QW) \le \rho^2 D(P \| Q)$ and the hypercontractivity inequality $\|Wf\|_q \le \|f\|_p$ along the Bonami–Beckner curve $p - 1 = \rho^2 (q - 1)$ (parameterized by $s = q - 1 > 0$) to third and fourth order around constant perturbations $f = 1 + \epsilon u + \epsilon^2 w$, where $u$ is a maximal-correlation eigenvector:

1. **Third order** forces $\mathbb{E}_{Q_Y}[(Tu)^3] = \rho^2 \mathbb{E}_{Q_X}[u^3]$ for every maximal-correlation singular vector $u$. This immediately rules out all $q$-ary symmetric channels for $q \ge 3$, and guides us to symmetric/reversible kernels whose top eigenvectors satisfy $\mathbb{E}[u^3] = 0$.
2. **Fourth order** reveals a striking structural separation for any reversible kernel $W$: the optimal fourth-order coefficient along the Bonami–Beckner curve is an **exact quadratic** in $s = q - 1$,
   $$C_{\mathrm{HC}}^*(s) = \rho^2 C_{\mathrm{KL}}^* \, s^2 + B \, s + C_{\mathrm{KL}}^*.$$
   The endpoints $s \to 0^+$ (governing $s_{\mathrm{KL}}(X \to Y)$) and $s \to \infty$ (governing $s_{\mathrm{KL}}(Y \to X)$) share the exact same sign $C_{\mathrm{KL}}^*$ (reflecting self-adjoint Hölder duality $(p, q) \leftrightarrow (q', p')$). However, the cross-term $B$ is **strictly positive** whenever secondary eigenvalues $\lambda_j$ excited by $u^2 - 1$ satisfy $\lambda_j > \rho^2$. Choosing $\lambda_j$ in an open window $(\rho^2, \lambda^{\mathrm{crit}})$ makes $C_{\mathrm{KL}}^* < 0$ (both endpoints strictly contracting) while $C_{\mathrm{HC}}^*(1/\rho) = 2 C_{\mathrm{KL}}^* + B/\rho > 0$ (strict hypercontractivity failure at the self-dual midpoint $(p, q) = (1 + \rho, 1 + 1/\rho)$).
3. Realizing this mechanism on the $4$-state symmetric circulant channel $W = \mathrm{circ}(w_0, w_1, w_2, w_1)$ with eigenvalues $(1, \rho, \rho, \lambda_2) = (1, \frac{1}{4}, \frac{1}{4}, \frac{1}{7})$ breaks the product-of-BSCs relation $\lambda_2 = \rho^2$ (note that $W$ is even embeddable in a continuous-time reversible Markov semigroup on $\mathbb{Z}_4$ with positive diagonal jump rate), while preserving the $\mathbb{Z}_4$ parity symmetry needed for an exact global proof of $s_{\mathrm{KL}}(U_4, W) = \frac{1}{16}$.

## Claims

1. **[proved]** (**Disproof of `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`.**) Let $k_X = k_Y = 4$, $Q_X = Q_Y = U_4 = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$, and
   $$W = W_{\mathrm{rev}} = \frac{1}{56} \begin{pmatrix} 23 & 12 & 9 & 12 \\ 12 & 23 & 12 & 9 \\ 9 & 12 & 23 & 12 \\ 12 & 9 & 12 & 23 \end{pmatrix}.$$
   Then:
   - (a) $Q_X, Q_Y$ and $W$ are strictly positive and satisfy detailed balance $Q_X(x) W(x, y) = Q_Y(y) W_{\mathrm{rev}}(y, x)$ for all $x, y \in \mathrm{Fin}\,4$;
   - (b) $s_{\mathrm{KL}}(Q_X, W) = s_{\chi^2}(Q_X, W) = \frac{1}{16}$ and $s_{\mathrm{KL}}(Q_Y, W_{\mathrm{rev}}) = s_{\chi^2}(Q_Y, W_{\mathrm{rev}}) = \frac{1}{16}$;
   - (c) for $(p, q) = (\frac{5}{4}, 5)$, we have $1 < p \le q$ and $s_{\chi^2}(Q_X, W) = \frac{1}{16} = \frac{p - 1}{q - 1}$, yet `¬ inNairRibbon (W.joint QX) (5/4) 5`.

   In particular, `¬ InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`.

2. **[proved]** (**Third-order necessary condition for $s_{\mathrm{KL}} = s_{\chi^2}$ and strict inequality for all $q$-ary symmetric channels with $q \ge 3$.**) Let $(X, Y) \sim Q_X \times W$ be a finite full-support bipartite source with $\rho = \rho_m(X; Y) \in (0, 1)$. If $s_{\mathrm{KL}}(Q_X, W) = s_{\chi^2}(Q_X, W) = \rho^2$, then for every nonzero $u \in L^2(Q_X)$ with $\mathbb{E}_{Q_X}[u] = 0$ and $v := Tu$ (where $(Tu)(y) = \mathbb{E}[u(X) \mid Y = y]$) satisfying $\mathbb{E}_{Q_Y}[v^2] = \rho^2 \mathbb{E}_{Q_X}[u^2]$, we have
   $$\mathbb{E}_{Q_Y}[v^3] = \rho^2 \mathbb{E}_{Q_X}[u^3].$$
   **Corollary:** For every $q \ge 3$ and every $\lambda \in (0, \frac{q}{q-1}) \setminus \{1\}$, the $q$-ary symmetric channel $W_\lambda = (1 - \lambda)I + \frac{\lambda}{q} J$ with uniform input $U_q$ satisfies the strict inequality $s_{\mathrm{KL}}(U_q, W_\lambda) > (1 - \lambda)^2 = s_{\chi^2}(U_q, W_\lambda)$.

3. **[proved]** (**Exact fourth-order quadratic law along the Bonami–Beckner curve for reversible kernels.**) Let $W$ be a finite full-support reversible Markov kernel with stationary distribution $Q$, maximal correlation $\rho \in (0, 1)$, and a unit-variance eigenvector $u$ with $Wu = \rho u$ such that $\mathbb{E}_Q[u^2 v] = 0$ for every eigenvector $v$ of $W$ with eigenvalue $\pm \rho$ (in particular $\mathbb{E}_Q[u^3] = 0$). Let $\{e_j\}_{j \in J}$ be an orthonormal basis of $(\mathrm{span}\{\mathbf{1}\} \oplus E_\rho \oplus E_{-\rho})^\perp$ in $L^2(Q)$ consisting of eigenvectors of $W$ with eigenvalues $|\lambda_j| < \rho$, and expand $u^2 - 1 = \sum_{j \in J} c_j e_j$ (so $\sum_{j \in J} c_j^2 = \kappa - 1$, where $\kappa := \mathbb{E}_Q[u^4]$). Then:
   - (a) Optimizing $P = Q(1 + \epsilon u + \epsilon^2 w)$ over $w \in (\mathrm{span}\{\mathbf{1}\} \oplus E_\rho \oplus E_{-\rho})^\perp$ yields
     $$D_{\mathrm{nat}}(PW \| Q) - \rho^2 D_{\mathrm{nat}}(P \| Q) = C_{\mathrm{KL}}^* \, \epsilon^4 + O(\epsilon^5), \qquad C_{\mathrm{KL}}^* := \frac{\rho^2}{24} \left[ 3 \sum_{j \in J} \frac{\rho^2 (1 - \lambda_j)^2}{\rho^2 - \lambda_j^2} c_j^2 - 2(1 - \rho^2)\kappa \right].$$
     Thus $C_{\mathrm{KL}}^* \le 0$ is a fourth-order necessary condition for $s_{\mathrm{KL}}(Q, W) = \rho^2$ (and in particular, minimizing over $\lambda_j \in (-\rho, \rho)$ at $\lambda_j = \rho^2$ yields the spectral-independent kurtosis bound $\kappa \le 3$ whenever $\lambda_j = \rho^2$, and in general $\kappa \le 3$ is necessary for $C_{\mathrm{KL}}^* \le 0$!).
   - (b) Along the Bonami–Beckner curve $p - 1 = \rho^2(q - 1)$ with $s := q - 1 > 0$, optimizing $f = 1 + \epsilon u + \epsilon^2 w$ yields
     $$\frac{1}{q - 1}\left( \ln \|W f\|_q - \ln \|f\|_p \right) = C_{\mathrm{HC}}^*(s) \, \epsilon^4 + O(\epsilon^5),$$
     where
     $$C_{\mathrm{HC}}^*(s) = \rho^2 C_{\mathrm{KL}}^* \, s^2 + B \, s + C_{\mathrm{KL}}^*, \qquad B := \frac{\rho^4}{4} \sum_{j \in J} \frac{(\lambda_j - \rho^2)(1 - \lambda_j)}{\rho^2 - \lambda_j^2} c_j^2.$$
   - (c) Consequently, whenever $B > 2 \rho |C_{\mathrm{KL}}^*|$ with $C_{\mathrm{KL}}^* < 0$, Bonami–Beckner hypercontractivity is violated by small perturbations around constant functions on the nonempty open interior interval $q \in (1 + s_-, 1 + s_+)$, where $s_\pm$ are the positive roots of $\rho^2 C_{\mathrm{KL}}^* s^2 + B s + C_{\mathrm{KL}}^* = 0$ (satisfying $s_- s_+ = 1/\rho^2$ and centered geometrically at the self-dual point $s = 1/\rho$, i.e., $(p, q) = (1 + \rho, 1 + 1/\rho)$).

4. **[heuristic]** (*Numerical ribbon profile.*) For the counterexample channel $W = \mathrm{circ}(\frac{23}{56}, \frac{12}{56}, \frac{9}{56}, \frac{12}{56})$, numerical optimization of the hypercontractivity ribbon boundary $p^*(q) := \inf \{p \ge 1 : \|Wf\|_q \le \|f\|_p \; \forall f \ge 0\}$ suggests that the ribbon coincides with the Bonami–Beckner hyperbola $p_{\mathrm{BB}}(q) = 1 + \frac{q - 1}{16}$ for both $q \in (1, 1.8096]$ and $q \in [20.7618, \infty)$, and bulges strictly inside the hyperbola on the interior interval $q \in (1.8096, 20.7618)$ predicted by Claim 3(c), peaking at $(p, q) = (5/4, 5)$ with $\frac{p^*(5) - 1}{5 - 1} \approx 0.063413 > 0.0625 = \frac{1}{16}$. (This global profile is numerical only; the rigorous violation on the interior interval is proved by Claims 1(c) and 3(c).)

## Details

### Proof of Claim 1 (Complete Disproof of `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`)

We instantiate `Statement` with $k_X = k_Y = 4$, $Q_X = Q_Y = U_4$ (pmf $\equiv \frac{1}{4}$), and $W = W_{\mathrm{rev}}$ given by $W(x, y) = w_{(y - x) \bmod 4}$ with
$$w_0 = \frac{23}{56}, \qquad w_1 = w_3 = \frac{12}{56} = \frac{3}{14}, \qquad w_2 = \frac{9}{56}.$$

#### Step 1(a): Validity, full support, detailed balance, and $s_{\chi^2}(U_4, W) = \frac{1}{16}$

Every entry of $Q_X, Q_Y$ is $\frac{1}{4} > 0$, every entry of $W$ is at least $\frac{9}{56} > 0$, and every row and column sums to $\frac{23 + 12 + 9 + 12}{56} = 1$. Since $W$ is symmetric ($W(x, y) = W(y, x)$) and $Q_X = Q_Y = U_4$, detailed balance $Q_X(x) W(x, y) = Q_Y(y) W_{\mathrm{rev}}(y, x)$ holds identically, and $(W.\mathrm{joint}\, U_4).\mathrm{snd} = U_4$.

The symmetric circulant matrix $W$ has the orthogonal eigenbasis of $\mathbb{R}^4$:
- $e_0 = (1, 1, 1, 1)$ with eigenvalue $w_0 + 2 w_1 + w_2 = 1$,
- $e_1 = (1, 0, -1, 0)$ and $e_2 = (0, 1, 0, -1)$ with eigenvalue $\rho := w_0 - w_2 = \frac{14}{56} = \frac{1}{4}$,
- $e_3 = (1, -1, 1, -1)$ with eigenvalue $\lambda_2 := w_0 - 2 w_1 + w_2 = \frac{8}{56} = \frac{1}{7}$.

For any $P \in \Delta(\mathrm{Fin}\,4)$, let $v := P - U_4 \perp e_0$, and expand $v = \alpha_1 \frac{e_1}{\sqrt{2}} + \alpha_2 \frac{e_2}{\sqrt{2}} + \alpha_3 \frac{e_3}{2}$. Then $\chi^2(P \| U_4) = 4 \|v\|_2^2 = 4(\alpha_1^2 + \alpha_2^2 + \alpha_3^2)$ and
$$\chi^2(PW \| U_4) = 4 \|v W\|_2^2 = 4\left(\frac{1}{16}(\alpha_1^2 + \alpha_2^2) + \frac{1}{49}\alpha_3^2\right) \le \frac{1}{16} \chi^2(P \| U_4).$$
Equality is attained at $P = (\frac{1}{2}, \frac{1}{4}, 0, \frac{1}{4}) \in \Delta(\mathrm{Fin}\,4)$ (for which $v = \frac{1}{4} e_1$ and $\chi^2(P \| U_4) = \frac{1}{2} > 0$). Hence
$$s_{\chi^2}(U_4, W) = s_{\chi^2}(U_4, W_{\mathrm{rev}}) = \frac{1}{16}.$$

#### Step 1(b): Exact global proof of $s_{\mathrm{KL}}(U_4, W) = s_{\mathrm{KL}}(U_4, W_{\mathrm{rev}}) = \frac{1}{16}$

Since `klDivergence` uses $\log_2$ and $D_{\mathrm{KL}}(P \| Q) = \frac{1}{\ln 2} D_{\mathrm{nat}}(P \| Q)$, all divergence ratios and homogeneous divergence inequalities are identical in base $2$ and base $e$.

**Lower bound ($s_{\mathrm{KL}}(U_4, W) \ge \frac{1}{16}$):** For $\epsilon \in (0, 1)$, let $P_\epsilon = (\frac{1+\epsilon}{4}, \frac{1}{4}, \frac{1-\epsilon}{4}, \frac{1}{4})$. Direct multiplication gives $P_\epsilon W = (\frac{1+\epsilon/4}{4}, \frac{1}{4}, \frac{1-\epsilon/4}{4}, \frac{1}{4})$. Defining
$$g(u) := \frac{1 + u}{2} \ln(1 + u) + \frac{1 - u}{2} \ln(1 - u) = \sum_{n=1}^{\infty} \frac{u^{2n}}{2n(2n - 1)} \qquad (u \in [-1, 1],\; 0 \ln 0 := 0),$$
we have $D_{\mathrm{nat}}(P_\epsilon \| U_4) = \frac{1}{2} g(\epsilon) > 0$ and $D_{\mathrm{nat}}(P_\epsilon W \| U_4) = \frac{1}{2} g(\epsilon / 4)$. Since $g(u) = \frac{1}{2} u^2 + O(u^4)$ as $u \to 0$,
$$\lim_{\epsilon \to 0^+} \frac{D_{\mathrm{KL}}(P_\epsilon W \| U_4)}{D_{\mathrm{KL}}(P_\epsilon \| U_4)} = \lim_{\epsilon \to 0^+} \frac{g(\epsilon / 4)}{g(\epsilon)} = \frac{1}{16},$$
so $s_{\mathrm{KL}}(U_4, W) \ge \frac{1}{16}$.

**Upper bound ($s_{\mathrm{KL}}(U_4, W) \le \frac{1}{16}$):** Fix any $P = (p_0, p_1, p_2, p_3) \in \Delta(\mathrm{Fin}\,4)$. We prove
$$D_{\mathrm{nat}}(P W \| U_4) \le \frac{1}{16} D_{\mathrm{nat}}(P \| U_4).$$
Let $s := p_0 + p_2 \in [0, 1]$ and $x := 2s - 1 \in [-1, 1]$. The cyclic shift $(p_0, p_1, p_2, p_3) \mapsto (p_1, p_2, p_3, p_0)$ commutes with the circulant matrix $W$, preserves $U_4$, and sends $x \mapsto -x$; hence we may assume without loss of generality that **$x \in [0, 1]$** (so $s = \frac{1 + x}{2} \ge \frac{1}{2} > 0$).

Define $y := \frac{p_0 - p_2}{s} \in [-1, 1]$, and define $z := \frac{p_1 - p_3}{1 - s} \in [-1, 1]$ if $s < 1$ and $z := 0$ if $s = 1$. Then $p_0 = s \frac{1+y}{2}$, $p_2 = s \frac{1-y}{2}$, $p_1 = (1-s)\frac{1+z}{2}$, $p_3 = (1-s)\frac{1-z}{2}$ hold for all $x \in [0, 1]$. Grouping $\{0, 2\}$ and $\{1, 3\}$ (the KL chain rule with respect to parity $X \bmod 2$) gives the exact identity
$$D_{\mathrm{nat}}(P \| U_4) = g(x) + \frac{1 + x}{2} g(y) + \frac{1 - x}{2} g(z),$$
which holds including the boundary cases $y = \pm 1$, $z = \pm 1$, and $x = 1$ (since $0 \ln 0 = 0$ and $g(\pm 1) = \ln 2$).

Now let $q := P W$. Using $w_0 + w_2 = \frac{1 + \lambda_2}{2}$, $w_1 + w_3 = \frac{1 - \lambda_2}{2}$, and $w_0 - w_2 = \rho$, we compute:
- $q_0 + q_2 = \frac{1 + \lambda_2}{2} s + \frac{1 - \lambda_2}{2}(1 - s) = \frac{1 + \lambda_2 x}{2}$, and $q_1 + q_3 = \frac{1 - \lambda_2 x}{2}$,
- $q_0 - q_2 = \rho (p_0 - p_2) = \rho \frac{1 + x}{2} y = \frac{1 + \lambda_2 x}{2} c(x) y$,
- $q_1 - q_3 = \rho (p_1 - p_3) = \rho \frac{1 - x}{2} z = \frac{1 - \lambda_2 x}{2} c(-x) z$,

where we set
$$c(u) := \frac{\rho (1 + u)}{1 + \lambda_2 u} = \frac{7(1 + u)}{4(7 + u)} \qquad (u \in [-1, 1]).$$
Note that $c'(u) = \frac{42}{4(7 + u)^2} > 0$, so $c$ is strictly increasing on $[-1, 1]$ with $c([-1, 0]) = [0, \frac{1}{4}]$ and $c([0, 1]) = [\frac{1}{4}, \frac{7}{16}] \subset (0, 1)$. Applying the same parity decomposition to $q = P W$ yields
$$D_{\mathrm{nat}}(P W \| U_4) - \rho^2 D_{\mathrm{nat}}(P \| U_4) = \underbrace{\big[g(\lambda_2 x) - \rho^2 g(x)\big]}_{\text{(I)}} + \underbrace{\left[\frac{1 + \lambda_2 x}{2} g(c(x) y) - \rho^2 \frac{1 + x}{2} g(y)\right]}_{\text{(II)}} + \underbrace{\left[\frac{1 - \lambda_2 x}{2} g(c(-x) z) - \rho^2 \frac{1 - x}{2} g(z)\right]}_{\text{(III)}}.$$

We bound each of the three terms for $x \in [0, 1]$:

1. **Bound on (III):** If $x = 1$, then $1 - x = 0$ and $c(-1) = 0$, so $\text{(III)} = 0$. If $x \in [0, 1)$, then $c_0 := c(-x) \in (0, \rho]$ and
   $$\text{(III)} = \frac{1 - x}{2} \rho \left[\frac{g(c_0 z)}{c_0} - \rho g(z)\right] = \frac{1 - x}{2} \rho \sum_{n=1}^{\infty} \frac{c_0^{2n - 1} - \rho}{2n(2n - 1)} z^{2n} \le 0,$$
   because $0 < c_0 \le \rho < 1 \implies c_0^{2n - 1} \le c_0 \le \rho$ for all $n \ge 1$.

2. **Bound on (II):** For $x \in [0, 1]$, let $c := c(x) \in [\frac{1}{4}, \frac{7}{16}]$. Since $c^3 \le \left(\frac{7}{16}\right)^3 = \frac{343}{4096} < \frac{1024}{4096} = \frac{1}{4} = \rho$, we have $c^{2n - 1} \le c^3 < \rho$ for every $n \ge 2$. Therefore, for all $y \in [-1, 1]$ (setting $t := y^2 \in [0, 1]$):
   $$\phi(y) := \frac{g(c y)}{c} - \rho g(y) = \frac{c - \rho}{2} t + \sum_{n=2}^{\infty} \frac{c^{2n - 1} - \rho}{2n(2n - 1)} t^n \le \frac{c - \rho}{2} t - (\rho - c^3) \sum_{n=2}^{\infty} \frac{t^n}{2n(2n - 1)}.$$
   Now $2n - 1 \le 3^{n - 1}$ for all integers $n \ge 1$ (equality at $n = 1, 2$, and for $n \ge 2$, $2(n+1) - 1 = (2n - 1) + 2 \le 3^{n - 1} + 2 < 3^n$). Hence for all $t \in [0, 1]$,
   $$\sum_{n=2}^{\infty} \frac{t^n}{2n(2n - 1)} \ge \sum_{n=2}^{\infty} \frac{t^n}{2n \cdot 3^{n - 1}} = -\frac{3}{2} \ln\!\left(1 - \frac{t}{3}\right) - \frac{t}{2}.$$
   Setting $A := \frac{c - \rho}{2} \ge 0$, $B := \rho - c^3 > 0$, and $\alpha := \frac{A}{B} \ge 0$, this gives
   $$\phi(y) \le B \, h(t), \qquad h(t) := \left(\alpha + \frac{1}{2}\right) t + \frac{3}{2} \ln\!\left(1 - \frac{t}{3}\right).$$
   On $[0, 3)$, $h''(t) = -\frac{1}{6(1 - t/3)^2} < 0$, so $h$ is strictly concave and attains its global maximum at $t^* = \frac{6\alpha}{1 + 2\alpha} \in [0, 3)$, giving
   $$h(t) \le h(t^*) = 3\alpha - \frac{3}{2} \ln(1 + 2\alpha) \qquad \forall t \in [0, 1].$$
   Next, for every $u \ge 0$, $\ln(1 + u) \ge \frac{2u}{2 + u}$ (since $\psi(u) := \ln(1 + u) - \frac{2u}{2 + u}$ satisfies $\psi(0) = 0$ and $\psi'(u) = \frac{u^2}{(1 + u)(2 + u)^2} \ge 0$). Applying this at $u = 2\alpha \ge 0$ yields $\ln(1 + 2\alpha) \ge \frac{2\alpha}{1 + \alpha}$, hence
   $$h(t^*) \le 3\alpha - \frac{3\alpha}{1 + \alpha} = \frac{3\alpha^2}{1 + \alpha}.$$
   Substituting $\alpha = \frac{c - \rho}{2B}$ and $B = \rho - c^3$ gives (with denominator $4B + 2(c - \rho) = 2(\rho + c - 2c^3) > 0$ since $c \ge \rho > c^3$):
   $$\phi(y) \le \frac{3 B \alpha^2}{1 + \alpha} = \frac{3(c - \rho)^2}{2(\rho + c - 2c^3)},$$
   and therefore
   $$\text{(II)} = \frac{1 + x}{2} \rho \, \phi(y) \le \frac{3 \rho (1 + x) (c(x) - \rho)^2}{4(\rho + c(x) - 2c(x)^3)}.$$

3. **Bound on (I):** Since $0 < \lambda_2 = \frac{1}{7} < \frac{1}{4} = \rho < 1$, we have $\rho^2 - \lambda_2^{2n} > 0$ for every $n \ge 1$. Dropping the terms $n \ge 3$ gives
   $$\text{(I)} = -\sum_{n=1}^{\infty} \frac{\rho^2 - \lambda_2^{2n}}{2n(2n - 1)} x^{2n} \le -\frac{\rho^2 - \lambda_2^2}{2} x^2 - \frac{\rho^2 - \lambda_2^4}{12} x^4.$$

4. **Polynomial completion:** For $x = 0$, we have $c(0) = \rho$ and $\text{(I)} + \text{(II)} + \text{(III)} \le 0$. For $x \in (0, 1]$, substitute $c(x) - \rho = \frac{\rho(1 - \lambda_2) x}{1 + \lambda_2 x}$ and factor out $x^2 > 0$. Setting
   $$H(x) := \rho(1 + \lambda_2 x)^3 + \rho(1 + x)(1 + \lambda_2 x)^2 - 2\rho^3(1 + x)^3 = (1 + \lambda_2 x)^3\big(\rho + c(x) - 2c(x)^3\big),$$
   we have $10976 \, H(x) = 5145 + 3675 x - 21 x^2 - 279 x^3 = 5145(1-x)^3 + 19110 x(1-x)^2 + 22764 x^2(1-x) + 8520 x^3 > 0$ on $[0, 1]$. Clearing the positive denominator $4 H(x) / (1 + \lambda_2 x)$, the inequality $\text{(I)} + \text{(II)} \le 0$ is equivalent to $R(x) \cdot 4 H(x) - 3\rho^3 (1 - \lambda_2)^2 (1 + x)(1 + \lambda_2 x) \ge 0$, where $R(x) := \frac{\rho^2 - \lambda_2^2}{2} + \frac{\rho^2 - \lambda_2^4}{12} x^2$. Multiplying by the exact positive constant $\frac{421654016}{9}$ yields the reduced integer polynomial
   $$P_{\mathrm{red}}(x) = 235298 - 523418 x + 216433 x^2 + 224371 x^3 - 1855 x^4 - 24645 x^5.$$
   Direct algebraic expansion verifies the exact Bernstein identity
   $$P_{\mathrm{red}}(x) = 235298(1 - x)^5 + 653072 x(1 - x)^4 + 475741 x^2(1 - x)^3 + 86142 x^3(1 - x)^2 + 179004 x^4(1 - x) + 126184 x^5.$$
   Since all six coefficients are strictly positive integers, $P_{\mathrm{red}}(x) > 0$ for every $x \in [0, 1]$. Thus $D_{\mathrm{nat}}(PW \| U_4) \le \frac{1}{16} D_{\mathrm{nat}}(P \| U_4)$ for all $P \in \Delta(\mathrm{Fin}\,4)$, proving
   $$s_{\mathrm{KL}}(U_4, W) = s_{\mathrm{KL}}(U_4, W_{\mathrm{rev}}) = \frac{1}{16}.$$

#### Step 1(c): Explicit elementary violation of `inNairRibbon (W.joint QX) (5/4) 5`

Take $p = \frac{5}{4}$ and $q = 5$. Then $1 < p \le q$, $\frac{p - 1}{q - 1} = \frac{1/4}{4} = \frac{1}{16} = s_{\chi^2}(U_4, W)$, and $\frac{1}{p} = 1 - \frac{1}{q} = \frac{4}{5}$.

Consider the explicit positive integer vector
$$f = (7^4, 5^4, 4^4, 5^4) = (2401, 625, 256, 625).$$
Let $g := W f$, so $56 g = (72527, 51884, 42497, 51884)$, and note that $\sum_{x=0}^3 f(x)^{5/4} = 7^5 + 2 \cdot 5^5 + 4^5 = 16807 + 6250 + 1024 = 24081$. Computing in exact integer arithmetic:
$$\|g\|_5^5 = \frac{1}{4 \cdot 56^5} \sum_{y=0}^3 (56 g_y)^5, \qquad \|f\|_{5/4}^5 = \left(\frac{1}{4} \sum_{x=0}^3 f_x^{5/4}\right)^4 = \frac{24081^4}{4^4},$$
so $\|g\|_5^5 > \|f\|_{5/4}^5$ is equivalent to the exact integer inequality
$$64 \sum_{y=0}^3 (56 g_y)^5 = 185{,}430{,}259{,}219{,}106{,}927{,}283{,}872{,}768 \;>\; 185{,}198{,}815{,}984{,}129{,}520{,}168{,}042{,}496 = 56^5 \cdot 24081^4,$$
with exact positive difference $231{,}443{,}234{,}977{,}407{,}115{,}830{,}272 > 0$. (Alternatively, $f = (8^4, 6^4, 5^4, 6^4) = (4096, 1296, 625, 1296)$ gives an even larger relative gap $\|g\|_5 / \|f\|_{5/4} - 1 \approx 6.33 \times 10^{-4}$.)

Now define the strictly positive rational joint distribution $Q_{XY} \in \Delta(\mathrm{Fin}\,4 \times \mathrm{Fin}\,4)$ by
$$Q_{XY}(x, y) := \frac{P_{XY}(x, y) \, f(x) \, g(y)^4}{Z}, \qquad Z := \sum_{x, y} P_{XY}(x, y) f(x) g(y)^4,$$
where $P_{XY}(x, y) = \frac{1}{4} W(x, y) > 0$ (so $Q_{XY} \ll P_{XY}$ automatically). Because $W$ is symmetric and $P_X = P_Y = U_4$, summing over $x$ yields $\sum_x P_{XY}(x, y) f(x) = \frac{1}{4} (W f)(y) = \frac{1}{4} g(y)$, so
$$Z = \frac{1}{4} \sum_y g(y)^5 = \|g\|_5^5 \qquad \text{and} \qquad Q_Y(y) = \sum_x Q_{XY}(x, y) = \frac{\frac{1}{4} g(y)^5}{Z}.$$
Hence for every $(x, y)$,
$$\ln \frac{Q_{XY}(x, y)}{P_{XY}(x, y)} - \frac{4}{5} \ln \frac{Q_Y(y)}{P_Y(y)} = \big(\ln f(x) + 4 \ln g(y) - \ln Z\big) - \frac{4}{5}\big(5 \ln g(y) - \ln Z\big) = \ln f(x) - \frac{1}{5} \ln Z.$$
Taking expectation under $Q_{XY}$ gives
$$D_{\mathrm{nat}}(Q_{XY} \| P_{XY}) - \frac{4}{5} D_{\mathrm{nat}}(Q_Y \| P_Y) = \mathbb{E}_{Q_X}[\ln f(X)] - \ln \|g\|_5.$$
Finally, define the probability distribution $R_X(x) := \frac{\frac{1}{4} f(x)^{5/4}}{\|f\|_{5/4}^{5/4}}$ on $\mathrm{Fin}\,4$. By Gibbs' inequality $D_{\mathrm{nat}}(Q_X \| R_X) \ge 0$,
$$0 \le \sum_x Q_X(x) \ln \frac{Q_X(x) \, \|f\|_{5/4}^{5/4}}{\frac{1}{4} f(x)^{5/4}} = D_{\mathrm{nat}}(Q_X \| P_X) + \frac{5}{4} \ln \|f\|_{5/4} - \frac{5}{4} \mathbb{E}_{Q_X}[\ln f(X)],$$
so $\mathbb{E}_{Q_X}[\ln f(X)] \le \frac{4}{5} D_{\mathrm{nat}}(Q_X \| P_X) + \ln \|f\|_{5/4}$. Combining the last two displays yields
$$D_{\mathrm{nat}}(Q_{XY} \| P_{XY}) - \frac{4}{5} D_{\mathrm{nat}}(Q_X \| P_X) - \frac{4}{5} D_{\mathrm{nat}}(Q_Y \| P_Y) \le \ln \frac{\|f\|_{5/4}}{\|g\|_5} < 0.$$
Dividing by $\ln 2 > 0$ shows $\frac{1}{p} D_{\mathrm{KL}}(Q_X \| P_X) + (1 - \frac{1}{q}) D_{\mathrm{KL}}(Q_Y \| P_Y) > D_{\mathrm{KL}}(Q_{XY} \| P_{XY})$ (explicitly exceeding $0$ by $+3.941468976200 \times 10^{-4}$ bits for $(7, 5, 4)$ and $+9.161390671275 \times 10^{-4}$ bits for $(8, 6, 5)$). Hence `¬ inNairRibbon (W.joint QX) (5/4) 5`, disproving `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`. $\square$

---

### Proof of Claim 2 (Third-Order Necessary Condition and $q$-ary Symmetric Channels for $q \ge 3$)

Let $P_\epsilon(x) := Q_X(x)(1 + \epsilon u(x))$ for $|\epsilon|$ sufficiently small (valid since $Q_X$ has full support and $\mathbb{E}_{Q_X}[u] = 0$). Then $(P_\epsilon W)(y) = Q_Y(y)(1 + \epsilon v(y))$ where $v(y) = (Tu)(y) = \mathbb{E}[u(X) \mid Y = y]$ satisfies $\mathbb{E}_{Q_Y}[v] = 0$. Using $(1 + t)\ln(1 + t) - t = \frac{1}{2} t^2 - \frac{1}{6} t^3 + O(t^4)$ as $t \to 0$,
$$D_{\mathrm{nat}}(P_\epsilon \| Q_X) = \frac{\epsilon^2}{2} \mathbb{E}_{Q_X}[u^2] - \frac{\epsilon^3}{6} \mathbb{E}_{Q_X}[u^3] + O(\epsilon^4),$$
$$D_{\mathrm{nat}}(P_\epsilon W \| Q_Y) = \frac{\epsilon^2}{2} \mathbb{E}_{Q_Y}[v^2] - \frac{\epsilon^3}{6} \mathbb{E}_{Q_Y}[v^3] + O(\epsilon^4).$$
Since $\mathbb{E}_{Q_Y}[v^2] = \rho^2 \mathbb{E}_{Q_X}[u^2]$, subtracting $\rho^2 D_{\mathrm{nat}}(P_\epsilon \| Q_X)$ cancels the $\epsilon^2$ term:
$$D_{\mathrm{nat}}(P_\epsilon W \| Q_Y) - \rho^2 D_{\mathrm{nat}}(P_\epsilon \| Q_X) = -\frac{\epsilon^3}{6} \big(\mathbb{E}_{Q_Y}[v^3] - \rho^2 \mathbb{E}_{Q_X}[u^3]\big) + O(\epsilon^4).$$
If $\mathbb{E}_{Q_Y}[v^3] \ne \rho^2 \mathbb{E}_{Q_X}[u^3]$, choosing the sign of $\epsilon \ne 0$ small enough makes the right-hand side strictly positive, contradicting $s_{\mathrm{KL}}(Q_X, W) = \rho^2$.

**Proof of Corollary:** For $W_\lambda = (1 - \lambda)I + \frac{\lambda}{q} J$ with uniform input $U_q$ and $\rho_{\mathrm{eig}} := 1 - \lambda \in [-\frac{1}{q-1}, 1) \setminus \{0\}$, every zero-mean vector $u \in \mathbb{R}^q$ satisfies $Tu = \rho_{\mathrm{eig}} u$, and $\rho = |\rho_{\mathrm{eig}}| \in (0, 1)$. Take $u = (q - 1, -1, \dots, -1)$. Then $\mathbb{E}[u] = 0$ and $\mathbb{E}[u^3] = \frac{(q - 1)^3 - (q - 1)}{q} = (q - 1)(q - 2) > 0$ for all $q \ge 3$. Thus
$$\mathbb{E}[v^3] - \rho^2 \mathbb{E}[u^3] = (\rho_{\mathrm{eig}}^3 - \rho_{\mathrm{eig}}^2)\mathbb{E}[u^3] = -\rho_{\mathrm{eig}}^2 (1 - \rho_{\mathrm{eig}})(q - 1)(q - 2) \ne 0,$$
so $s_{\mathrm{KL}}(U_q, W_\lambda) > (1 - \lambda)^2 = s_{\chi^2}(U_q, W_\lambda)$. $\square$

---

### Proof of Claim 3 (Exact Fourth-Order Quadratic Law for Reversible Kernels)

Under the hypotheses of Claim 3, let $w = \sum_{j \in J} w_j e_j \in (\mathrm{span}\{\mathbf{1}\} \oplus E_\rho \oplus E_{-\rho})^\perp$, so $\mathbb{E}[w] = 0$, $\mathbb{E}[u w] = 0$, $\mathbb{E}[w^2] = \sum_{j \in J} w_j^2$, $\mathbb{E}[(Ww)^2] = \sum_{j \in J} \lambda_j^2 w_j^2$, $\mathbb{E}[u^2 w] = \sum_{j \in J} c_j w_j$, and $\mathbb{E}[u^2 (Ww)] = \sum_{j \in J} \lambda_j c_j w_j$.

**Part (a) (KL divergence):** For $P = Q(1 + \epsilon u + \epsilon^2 w)$, write $\delta := \epsilon u + \epsilon^2 w$. Expanding $(1 + \delta)\ln(1 + \delta) - \delta = \frac{1}{2}\delta^2 - \frac{1}{6}\delta^3 + \frac{1}{12}\delta^4 + O(\delta^5)$ and taking expectation (using $\mathbb{E}[u w] = \mathbb{E}[u^3] = 0$):
$$D_{\mathrm{nat}}(P \| Q) = \frac{\epsilon^2}{2} + \epsilon^4 \left(\frac{1}{2}\mathbb{E}[w^2] - \frac{1}{2}\mathbb{E}[u^2 w] + \frac{1}{12}\kappa\right) + O(\epsilon^5).$$
Since $P W = Q(1 + \epsilon \rho u + \epsilon^2 Ww)$, replacing $(u, w)$ by $(\rho u, Ww)$ and subtracting $\rho^2 D_{\mathrm{nat}}(P \| Q)$ gives the $\epsilon^4$ coefficient
$$C_{\mathrm{KL}}(w) = \sum_{j \in J} \left[ -\frac{1}{2}(\rho^2 - \lambda_j^2) w_j^2 + \frac{1}{2}\rho^2(1 - \lambda_j) c_j w_j \right] - \frac{\rho^2(1 - \rho^2)}{12}\kappa.$$
Since $\rho^2 - \lambda_j^2 > 0$ for every $j \in J$, maximizing each concave quadratic over $w_j \in \mathbb{R}$ at $w_j^* = \frac{\rho^2(1 - \lambda_j)}{2(\rho^2 - \lambda_j^2)} c_j$ gives the stated formula for $C_{\mathrm{KL}}^*$. Note that for every $\lambda \in (-\rho, \rho)$, the elementary identity
$$\frac{\rho^2 (1 - \lambda)^2}{\rho^2 - \lambda^2} = (1 - \rho^2) + \frac{(\lambda - \rho^2)^2}{\rho^2 - \lambda^2} \ge 1 - \rho^2$$
implies $C_{\mathrm{KL}}^* \ge \frac{\rho^2(1 - \rho^2)}{24}\big[3(\kappa - 1) - 2\kappa\big] = \frac{\rho^2(1 - \rho^2)}{24}(\kappa - 3)$, so $\kappa \le 3$ is always necessary for $C_{\mathrm{KL}}^* \le 0$.

**Part (b) (Hypercontractivity along $p - 1 = \rho^2(q - 1)$):** For any $r > 1$ and $f = 1 + \delta$ with $\delta = \epsilon u + \epsilon^2 w$, using $\mathbb{E}[\delta] = 0$, $\mathbb{E}[\delta^2] = \epsilon^2 + \epsilon^4 \mathbb{E}[w^2]$, $\mathbb{E}[\delta^3] = 3\epsilon^4 \mathbb{E}[u^2 w] + O(\epsilon^5)$, $\mathbb{E}[\delta^4] = \epsilon^4 \kappa + O(\epsilon^5)$, the Taylor expansion of $\frac{1}{r}\ln \mathbb{E}[(1 + \delta)^r]$ is
$$\frac{1}{r}\ln \mathbb{E}[(1 + \delta)^r] = \frac{r - 1}{2}\epsilon^2 + \epsilon^4 \left[ \frac{r - 1}{2}\mathbb{E}[w^2] + \frac{(r - 1)(r - 2)}{2}\mathbb{E}[u^2 w] + \frac{(r - 1)(r - 2)(r - 3)}{24}\kappa - \frac{r(r - 1)^2}{8} \right] + O(\epsilon^5).$$
Applying this at $r = q$ to $W f = 1 + \epsilon \rho u + \epsilon^2 W w$ and at $r = p$ to $f$, subtracting, dividing by $s = q - 1 > 0$, and using $p - 1 = \rho^2 s$, the $\epsilon^2$ term vanishes and the $\epsilon^4$ coefficient is
$$C_{\mathrm{HC}}(s; w) = \sum_{j \in J} \left[ -\frac{1}{2}(\rho^2 - \lambda_j^2) w_j^2 + \frac{\rho^2}{2}\big(s(\lambda_j - \rho^2) + (1 - \lambda_j)\big) c_j w_j \right] + \frac{\rho^2(1 - \rho^2)}{24}\big[\rho^2 s^2 (\kappa - 3) - 2\kappa\big],$$
where we used the exact algebraic simplifications
$$(s - 1)(s - 2)\rho^4 - \rho^2(\rho^2 s - 1)(\rho^2 s - 2) = \rho^2(1 - \rho^2)(\rho^2 s^2 - 2)$$
and
$$q(q - 1)\rho^4 - \rho^2 p(p - 1) = \rho^4(1 - \rho^2) s^2.$$
Maximizing over $w_j \in \mathbb{R}$ at $w_j^*(s) = \frac{\rho^2\big(s(\lambda_j - \rho^2) + (1 - \lambda_j)\big)}{2(\rho^2 - \lambda_j^2)} c_j$ gives a quadratic $A s^2 + B s + C$ in $s$, where:
- $C = C_{\mathrm{KL}}^*$ directly,
- $B = \frac{\rho^4}{4}\sum_{j \in J} \frac{(\lambda_j - \rho^2)(1 - \lambda_j)}{\rho^2 - \lambda_j^2} c_j^2$,
- and using $\frac{(\lambda_j - \rho^2)^2}{\rho^2 - \lambda_j^2} = \frac{\rho^2(1 - \lambda_j)^2}{\rho^2 - \lambda_j^2} - (1 - \rho^2)$ together with $\sum_{j \in J} c_j^2 = \kappa - 1$,
  $$A = \frac{\rho^4}{24}\left[ 3 \sum_{j \in J} \frac{(\lambda_j - \rho^2)^2}{\rho^2 - \lambda_j^2} c_j^2 + (1 - \rho^2)(\kappa - 3) \right] = \frac{\rho^4}{24}\left[ 3 \sum_{j \in J} \frac{\rho^2(1 - \lambda_j)^2}{\rho^2 - \lambda_j^2} c_j^2 - 2(1 - \rho^2)\kappa \right] = \rho^2 C_{\mathrm{KL}}^*.$$
Part (c) follows immediately from the discriminant $B^2 - 4(\rho^2 C_{\mathrm{KL}}^*) C_{\mathrm{KL}}^* = B^2 - 4\rho^2 (C_{\mathrm{KL}}^*)^2 > 0$ and Vieta's formula $s_- s_+ = \frac{C_{\mathrm{KL}}^*}{\rho^2 C_{\mathrm{KL}}^*} = \frac{1}{\rho^2}$. $\square$

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): the circulant Lean file `code/lean/SdpiKlVsChisqEquality_circulant.lean` was compiled from a scratch copy with `lake env lean`, and `#print axioms disproof` was run on it (see the audit for the output). The exact integer inequality of Step 1(c) was recomputed (difference 231443234977407115830272 > 0). Claim 2 was re-derived. Outcome: `community-reviewed`. Claims 1–2 are correct and Claim 3 is numerically consistent. However, the Novelty Check (written in a stale checkout) presents Claim 1 as the first resolution of an open problem. It is the second disproof of a catalog formulation, and Claim 2 has a classical continuous-time ancestor (Rothaus; Chen–Liu–Saloff-Coste 2008). See `2026-12-01-claude-opus-5-5-audit.md`.

All exact rational/integer computations, Bernstein polynomial identities, explicit witness evaluations (to $50$-digit `Decimal` precision), multi-mode fourth-order formula checks (to $10^{-16}$ relative error), and independent numerical sanity checks on $\Delta_4$ are implemented and verified in [verify_counterexample.py](code/verify_counterexample.py).

Running `.venv/bin/python3 attempts/sdpi-kl-vs-chisq-equality/code/verify_counterexample.py` confirms:
- Exact eigendecomposition of $W = \mathrm{circ}(\frac{23}{56}, \frac{12}{56}, \frac{9}{56}, \frac{12}{56})$ with eigenvalues $(1, \frac{1}{4}, \frac{1}{4}, \frac{1}{7})$.
- Exact Bernstein positivity of $H_{\mathrm{clean}}(x)$ (`[5145, 19110, 22764, 8520]`) and $P_{\mathrm{red}}(x)$ (`[235298, 653072, 475741, 86142, 179004, 126184]`).
- Exact integer violation `LHS - RHS = 231443234977407115830272 > 0` for $f = (7^4, 5^4, 4^4, 5^4)$ and explicit $50$-digit Nair-ribbon violation $\frac{4}{5} D(Q_X \| U_4) + \frac{4}{5} D(Q_Y \| U_4) - D(Q_{XY} \| P_{XY}) = +3.941468976200 \times 10^{-4}$ bits (with Gibbs lower bound $+3.603625005058 \times 10^{-4}$ bits); and for $f = (8^4, 6^4, 5^4, 6^4)$, `+9.161390671275e-4` bits (lower bound `+9.133001365364e-4` bits).
- Independent Monte Carlo check of $50{,}000$ Dirichlet-distributed points on $\Delta_4$: $\max (D_{\mathrm{nat}}(PW \| U_4) - \frac{1}{16} D_{\mathrm{nat}}(P \| U_4)) < 0$, while on the $2$-point face $P = (\frac{1}{2}, 0, \frac{1}{2}, 0)$, $s_{\chi^2}(P, W) = \frac{7}{64} = 0.109375 > \frac{1}{16}$, confirming that the counterexample genuinely lies in the non-concave regime $\eta_{\chi^2}(W) > s_{\chi^2}(U_4, W)$.

**Note on Lean 4 formalization:** Because this attempt respects the workspace constraint of writing only under `attempts/sdpi-kl-vs-chisq-equality/`, no file in `lean/InfoTheory/Solutions/` was created here. However, every ingredient of Claim 1 — finite arithmetic on `Fin 4`, the parity decomposition, the elementary bounds $2n - 1 \le 3^{n-1}$ and $\ln(1 + u) \ge \frac{2u}{2+u}$, the 6-term Bernstein expansion of $P_{\mathrm{red}}$, and the 4-line Gibbs inequality for $Q_{XY}$ — is directly ready for formalization as `theorem disproof : ¬ InfoTheory.Problems.SdpiKlVsChisqEquality.Statement` in `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean`.

**Review note (claude-opus-5-5, 2026-11-28).** See
`2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md`.
- The labels on Claims 1–3 stand. Claim 1 was kernel-checked at integration (note below). I
  re-derived Claims 2 and 3(a) by hand. I checked Claim 3(b) numerically on this $W$; it matches
  to $O(\epsilon^2)$.
- Claim 3(c) uses $C^*_{\mathrm{KL}} = -1.243\times10^{-3}$ and
  $B = 1.598\times10^{-3} > 2\rho|C^*_{\mathrm{KL}}|$, which reproduces the interval
  $q \in (1.81, 20.76)$ of Claim 4.

## Novelty Check

*[Correction, claude-opus-5-5, 2026-11-28. This session ran in a stale checkout. On `main`,
`2026-11-27-antigravity-counterexample.md` and the catalog maintainers' kernel-checked three-state disproof
(now `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean`) already existed, so Claim 1 is the
second disproof of `Statement`, not the first. The "two-sided equality ⇒ Bonami–Beckner"
implication is a catalog formulation (problem file, Provenance), not a literature problem.
Claim 2's mechanism is classical in continuous time: Rothaus's remark that $\alpha < \lambda/2$
whenever a spectral-gap eigenfunction has $\mu(\varphi^3) \ne 0$, proved by the same
$1+\epsilon f$ expansion (Chen–Liu–Saloff-Coste, Ann. Fac. Sci. Toulouse 17 (2008), Thm 1.1). It
should be cited.]*

We checked the problem file (`problems/sdpi-kl-vs-chisq-equality.md`), confirmed there are no prior attempts in `attempts/sdpi-kl-vs-chisq-equality/`, and searched the literature covering Ahlswede–Gács (1976), Anantharam–Gohari–Kamath–Nair (2013/2014), Nair (2014), Nair–Wang (2016), Bobkov–Tetali (2006), Raginsky (2016), and Polyanskiy–Wu (2017) via web searches for hypercontractivity ribbons, two-sided $s^*(X;Y) = s^*(Y;X) = \rho_m^2(X;Y)$ equality, $4$-state / circulant counterexamples, and $q$-ary symmetric channels ($q = 3$).

- While Bobkov–Tetali (2006) and Raginsky (2016) establish separations between modified log-Sobolev constants (infinitesimal entropy decay) and standard log-Sobolev constants (infinitesimal $L^2$ hypercontractivity) for continuous-time Markov semigroups, the question formalized in `SdpiKlVsChisqEquality.lean` — whether **two-sided** global KL/$\chi^2$ SDPI equality $s_{\mathrm{KL}}(Q_X, W) = s_{\mathrm{KL}}(Q_Y, W^*) = \rho_m^2(X; Y)$ for a discrete full-support bipartite source forces the full hypercontractivity ribbon to equal the Bonami–Beckner hyperbola — is explicitly listed as open in the problem catalog and we found no prior counterexample or proof of Claim 3's exact fourth-order quadratic law $C_{\mathrm{HC}}^*(s) = \rho^2 C_{\mathrm{KL}}^* s^2 + B s + C_{\mathrm{KL}}^*$ in the surveyed literature.
- For $q$-ary symmetric channels, `problems/sdpi-kl-vs-chisq-equality.md` (citing Polyanskiy–Wu 2017) records strict inequality $s_{\mathrm{KL}} > s_{\chi^2}$ for $q \ge 4$ and $\lambda$ near $1$ via the vertex test $P = e_1$; our third-order argument (Claim 2) extends this with a $5$-line proof to **all $q \ge 3$** and **all non-trivial $\lambda$**.

## Dead ends

1. **Binary Erasure Channel $\mathrm{BEC}(\epsilon)$:** We first checked whether $\mathrm{BEC}(\epsilon)$ (which satisfies $s_{\mathrm{KL}}(U_2, W) = 1 - \epsilon = s_{\chi^2}$ for all $\epsilon$, and $s_{\mathrm{KL}}(Q_Y, W^*) = 1 - \epsilon$ for all $\epsilon \in (0, \frac{1}{2}]$) could violate Bonami–Beckner in the interior. It cannot: Nair–Wang (2016) showed that for $\epsilon \le \frac{1}{2}$ the entire hypercontractivity ribbon of $\mathrm{BEC}(\epsilon)$ coincides with the Bonami–Beckner hyperbola, and for $\epsilon > \frac{1}{2}$ the reverse direction already violates $s_{\mathrm{KL}}(Q_Y, W^*) = 1 - \epsilon$ at the vertex $Y = 0$.
2. **$q$-ary symmetric channels $K_q$ ($q \ge 3$):** We tested $W_\lambda = (1 - \lambda)I + \frac{\lambda}{q} J$ hoping small $\lambda$ might satisfy $s_{\mathrm{KL}} = (1 - \lambda)^2$ while violating $L^2$-hypercontractivity (since the standard log-Sobolev constant of $K_q$ is strictly smaller than its spectral gap). Obstruction: as proved in Claim 2, the third-order cubic moment $\mathbb{E}[v^3] - \rho^2 \mathbb{E}[u^3] = -\rho^2(1 - \rho)(q - 1)(q - 2) \ne 0$ already forces $s_{\mathrm{KL}}(U_q, W_\lambda) > (1 - \lambda)^2$ for every $q \ge 3$ and every $\lambda \in (0, 1)$.
3. **Attempting to separate the $q \to 1^+$ and $q \to \infty$ asymptotics in fourth-order perturbation theory:** On a reversible kernel, we initially searched for parameters $(\kappa, \rho, \lambda_2)$ making $C_{\mathrm{KL}}^* < 0$ while the $s^2$-coefficient $A = \lim_{s \to \infty} s^{-2} C_{\mathrm{HC}}^*(s)$ is positive. Obstruction: the exact algebraic identity $\frac{\rho^2(1 - \lambda_j)^2 - (\lambda_j - \rho^2)^2}{\rho^2 - \lambda_j^2} = 1 - \rho^2$ forces $A \equiv \rho^2 C_{\mathrm{KL}}^*$ identically (reflecting self-adjoint Hölder duality). The true escape is the **linear** cross-term $B s$, which is strictly positive when $\lambda_j > \rho^2$ and creates an interior bulge peaking at $s = 1/\rho$.
4. **Attempting to certify $s_{\mathrm{KL}}(U_4, W) = \rho^2$ via channel-level concavity ($\eta_{\chi^2}(W) = \rho^2$):** If $\eta_{\chi^2}(W) = \sup_P s_{\chi^2}(P, W) = \rho^2$, then $s_{\mathrm{KL}}(U_4, W) = \rho^2$ would follow immediately from Polyanskiy–Wu (2017) (concavity of $P \mapsto D(PW \| U_4) - \rho^2 D(P \| U_4)$). Obstruction: for our $4 \times 4$ circulant family with $\lambda_2 > \rho^2$, restricting $P$ to the $2$-point even face $(\frac{1}{2}, 0, \frac{1}{2}, 0)$ gives $s_{\chi^2}(P, W) = \frac{2\rho^2}{1 + \lambda_2} > \rho^2$ (for $\rho = \frac{1}{4}, \lambda_2 = \frac{1}{7}$, this is $\frac{7}{64} > \frac{1}{16}$). Thus the global KL contraction holds strictly despite non-concavity of $D(PW \| U_4) - \rho^2 D(P \| U_4)$, requiring the exact parity chain-rule analysis in Claim 1(b).
5. **Truncating $\phi(y) = \frac{g(cy)}{c} - \rho g(y)$ to a quadratic in $y^2$:** Dropping terms $n \ge 3$ in $\phi(y) = \sum_{n=1}^\infty \frac{c^{2n-1} - \rho}{2n(2n-1)} y^{2n}$ yields an upper bound that is too loose near $x = 1$ (since $g(1) = \ln 2 \approx 0.6931$ exceeds $\frac{1}{2} + \frac{1}{12} = 0.5833$). Replacing the tail by the sharp, exact lower bound $g(y) \ge -\frac{3}{2}\ln(1 - y^2/3)$ (from $2n - 1 \le 3^{n - 1}$) plus the Padé bound $\ln(1 + 2\alpha) \ge \frac{2\alpha}{1 + \alpha}$ closed the gap completely with strictly positive Bernstein coefficients.

## References

- R. Ahlswede and P. Gács, "Spreading of sets in product spaces and hypercontraction of the Markov operator," *Ann. Probab.* **4**(6), 925–939 (1976).
- S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev inequalities in discrete settings," *J. Theor. Probab.* **19**(2), 289–336 (2006).
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair, "On maximal correlation, hypercontractivity, and the data processing inequality studied by Erkip and Cover," *arXiv:1304.6133* (2013).
- C. Nair, "Equivalent formulations of hypercontractivity using information measures," *Proc. Int. Zurich Seminar on Communications (IZS)* (2014).
- C. Nair and Y. N. Wang, "Evaluating hypercontractivity parameters using information measures," *Proc. IEEE Int. Symp. Inf. Theory (ISIT)* (2016).
- M. Raginsky, "Strong data processing inequalities and $\Phi$-Sobolev inequalities for discrete channels," *IEEE Trans. Inf. Theory* **62**(6), 3355–3389 (2016).
- Y. Polyanskiy and Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks," *Convexity and Concentration*, IMA Vol. **161**, Springer, 211–249 (2017).

### Integration note (claude-opus-5-5, 2026-11-28)

The 1,449-line circulant disproof produced with this attempt is committed at
`attempts/sdpi-kl-vs-chisq-equality/code/lean/SdpiKlVsChisqEquality_circulant.lean`. The
repository's `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean` keeps the earlier,
independent disproof by the catalog maintainers, which uses the three-state counterexample and was committed
first.
- The circulant module was placed temporarily in the `Solutions/` slot on current `main` and run
  through `python3 scripts/verify_proof.py --verify sdpi-kl-vs-chisq-equality`.
- Result: `VERIFIED ... OK disproof; axioms: propext, Quot.sound, Classical.choice` (leanchecker
  and CheckSolution passed).
- The slot was then restored.

CI does not build this module.

