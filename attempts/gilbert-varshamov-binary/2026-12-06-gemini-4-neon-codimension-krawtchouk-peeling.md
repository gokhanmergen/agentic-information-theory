---
problem: gilbert-varshamov-binary
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We break the codimension-1 first-moment barrier $\mu = \frac{1}{2}B$ for random binary linear Gilbert–Varshamov expurgation by introducing **codimension-$r$ iterated girth–Krawtchouk hyperplane peeling**. Starting from a uniform random binary $(k+r) \times n$ generator matrix $G$, we show that the low-weight message set $S(G)$ concentrates in size near $\lambda = (2^{k+r}-1)a$ while maintaining high matroid girth $d^\perp \ge \rho_0 \lambda$, and then peel $r-1$ hyperplanes adaptively via a self-contained Krawtchouk–Jacobi covering lemma before killing the remaining linearly independent set with a final hyperplane. Optimizing over $r \ge 1$ uniquely selects $r = 4$ and achieves
$$2^k \le c \, B \, \frac{2^n}{V_2(n, d-1)}$$
for every fixed $c < \beta_4^*/16 \approx 0.5311958$ (compared with $0.5000000$ in [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) and [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), and $\le 0.125$ in Yuan–Zhu), uniformly across fixed interior distances, diverging sublinear distances, the Plotkin moderate-deviation regime, and balanced binary linear codes. We also prove the exact $1/(C_T r \ln 2) \to 0$ asymptotic decay of the girth–Krawtchouk hierarchy as $r \to \infty$, and contrast it with a sharp second-moment theorem showing that a *uniform* random subset of $\mathbb{F}_2^{k+r}$ of size $2^r \mu$ can be avoided by a codimension-$r$ subspace up to $\mu \sim r B$. The asymptotic rate conjecture $R_2(\delta) = 1 - h(\delta)$ remains open.

## Approach

Direct resolution of the binary Gilbert–Varshamov rate conjecture $R_2(\delta) = 1 - h(\delta)$ currently stalls on both sides: on the upper-bound side, Salmon (2026) evaluated the exact asymptotic Delsarte LP rate and showed it stays strictly above $1 - h(\delta)$ (e.g., $R_D(\frac{1}{2} - \frac{1}{\pi}) = \frac{1}{2}$), while on the lower-bound side, prior attempts ruled out product-space average-neighborhood and weighted Caro–Wei gains ([2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md)) and showed that codimension-1 odd-circuit expurgation hits an exact first-moment wall at $\lambda = B + \ln B$, corresponding to $\mu = 2^k a \approx 0.5 B$ ([2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)).

To break past the codimension-1 first-moment barrier $\mu = 0.5 B$, we generalize random-parent expurgation to **higher codimension $r \ge 2$**: pick a uniform random $(k+r) \times n$ binary generator matrix $G$, let $S_0 = S(G) = \{x \in \mathbb{F}_2^{k+r} \setminus \{0\} : \operatorname{wt}(xG) \le d-1\}$, and seek a $k$-dimensional subspace $W \subset \mathbb{F}_2^{k+r}$ disjoint from $S_0$. Two observations drive the gain:

1. **Higher-codimension loading trades independence for girth.** At $\lambda = \beta B$ with $\beta > 1$, $S_0$ is no longer independent or free of odd circuits, but first-moment circuit counting still guarantees with probability $1 - o(1)$ that $|S_0| \le (1 + \varepsilon)\lambda$ and every nonempty zero-sum subset of $S_0$ has size at least $d^\perp \approx \rho(\beta)\lambda$, where $\rho(\beta)\ln(e/\rho(\beta)) = 1/\beta$.
2. **Adaptive hyperplane peeling compounds relative girth.** Viewing $S_0$ as the columns of the parity-check matrix of its dependency code $C^\perp(S_0)$, a girth bound $d^\perp \ge 2p+2$ makes the coordinate indicators $\{\mathbf{1}_{a \cdot x = 0}\}_{x \in S_0}$ for a uniform functional $a$ exactly $(2p+1)$-wise independent. By a short orthogonal-polynomial / Jacobi-matrix argument (a self-contained form of Tietäväinen's covering-radius bound), there exists a hyperplane $H_1$ shrinking $S_0$ to $S_1 = S_0 \cap H_1$ of size at most $(\frac{1}{2} - \sqrt{\frac{\rho_0}{2}(1 - \frac{\rho_0}{2})} + o(1))|S_0| < \frac{1}{2}|S_0|$. Crucially, $S_1 \subseteq S_0$ **retains the exact same absolute girth $d^\perp$**, so its *relative* girth $\rho_1 = d^\perp / |S_1|$ more than doubles. Iterating $r - 1$ times drives $|S_{r-1}| < d^\perp$, rendering $S_{r-1}$ linearly independent so a final hyperplane $H_r$ eliminates it completely.

## Claims

Throughout, $\ln$ denotes the natural logarithm, $h_2(\delta) = -\delta \log_2 \delta - (1-\delta)\log_2(1-\delta)$ is binary entropy in bits, $t = d - 1 \ge 0$, $\theta = t/n$, $K = \{y \in \mathbb{F}_2^n : \operatorname{wt}(y) \le t\}$, $V = |K| = V_2(n, t)$, $a = V 2^{-n}$, and $B = \ln(1/a)$. For $G \in \mathbb{F}_2^{m \times n}$, let $S(G) = \{x \in \mathbb{F}_2^m \setminus \{0\} : xG \in K\}$.

Define the peeling map $T : (0, 1] \to (0, \infty)$ and its inverse $T^{-1} : (0, \infty) \to (0, 1]$ by
$$T(\rho) = \frac{\rho}{\frac{1}{2} - \sqrt{\frac{\rho}{2}\left(1 - \frac{\rho}{2}\right)}}, \qquad T^{-1}(y) = \frac{y\bigl(2 + y - 2\sqrt{y}\bigr)}{4 + y^2}.$$
Define recursively $y_0 = 1$ and $y_j = T^{-1}(y_{j-1})$ for $j \ge 1$, and for each integer $r \ge 1$ set
$$\beta_r^* = \frac{1}{y_{r-1}\bigl(1 - \ln y_{r-1}\bigr)}, \qquad \alpha_r^* = \frac{\beta_r^*}{2^r}.$$

1. **[proved]** **(Self-contained Krawtchouk–Jacobi hyperplane peeling lemma.)** Let $m \ge 1$, let $S \subseteq \mathbb{F}_2^m \setminus \{0\}$ have size $s = |S| \ge 1$, and suppose $S$ contains no nonempty zero-sum subset of cardinality at most $2p + 1$, where $0 \le p \le \lfloor (s-1)/2 \rfloor$. Let $x_1(s, p+1)$ be the smallest root of the binary Krawtchouk polynomial $K_{p+1}^{(s)}(w)$. Then there exists a hyperplane $H = \ker(a) \subset \mathbb{F}_2^m$ ($a \ne 0$) with
   $$|S \cap H| \le \lfloor x_1(s, p+1) \rfloor.$$
   Moreover, for every integer $1 \le p \le s/2$ and every integer $1 \le L \le p$,
   $$x_1(s, p+1) \le \frac{s}{2} - \frac{L}{L+1}\sqrt{(p - L + 1)(s - p + L)} \le \frac{s}{2} - \left(1 - \frac{2}{\sqrt{p}}\right)\sqrt{p(s - p)}.$$

2. **[proved]** **(Unique global optimality of $r = 4$ and asymptotic decay of the peeling hierarchy.)** The sequence $(\alpha_r^*)_{r \ge 1}$ satisfies:
   - $\alpha_1^* = 0.5$, $\alpha_2^* = \frac{5}{4(1 + \ln 5)} \approx 0.479030$, $\alpha_3^* \approx 0.517250$, $\alpha_4^* \approx 0.531196$, $\alpha_5^* \approx 0.526413$;
   - $\alpha_{r+1}^* < \alpha_r^*$ for every integer $r \ge 4$, so $r = 4$ is the unique global maximizer of $\alpha_r^*$ over all $r \ge 1$;
   - $\lim_{r \to \infty} 2^r y_{r-1} = C_T \in (0.2417, 0.2469)$, whence $\alpha_r^* = \bigl(1 + o(1)\bigr)\frac{1}{C_T r \ln 2} \to 0$ as $r \to \infty$.

3. **[proved]** **(Improved binary linear Gilbert–Varshamov bound via codimension-4 peeling.)** Let $r \ge 1$ be any fixed integer (in particular $r = 4$, where $\alpha_4^* = \beta_4^*/16 = 0.53119581\ldots$) and fix any constant $0 < c < \alpha_r^*$. Suppose a sequence $(n, t)$ with $1 \le t < n/2$ satisfies either:
   - **(Fixed interior or Plotkin moderate-deviation regime):** $\theta_0 \le t/n < 1/2$ for some fixed $\theta_0 \in (0, 1/2)$ and $n(1/2 - t/n)^2 \to \infty$; or
   - **(Diverging sublinear regime):** $t \to \infty$ and $t/n \to 0$.

   Then for all sufficiently large $n$ and every integer $1 \le k \le n - r$ with
   $$2^k \le c \, B \, \frac{2^n}{V_2(n, t)},$$
   a uniform random binary $(k+r) \times n$ generator matrix $G$ admits a $k$-dimensional message subspace $W \subset \mathbb{F}_2^{k+r}$ whose image $G(W)$ is an $[n, k, t+1]_2$ binary linear code with probability $1 - o(1)$. In particular, taking $r = 4$:
   - For fixed $\delta \in (0, 1/2)$ and $d = \lceil \delta n \rceil$, every $0 < c' < \alpha_4^* \ln 2 \approx 0.368197$ yields an $[n, k, d]_2$ linear code whenever $2^k \le c' (1 - h_2(\delta)) n \cdot 2^n / V_2(n, d-1)$ for all sufficiently large $n$ (strictly improving the codimension-1 first-moment limit $\frac{\ln 2}{2} \approx 0.346574$).
   - For diverging sublinear $t \to \infty$, $t/n \to 0$, every $0 < c' < \alpha_4^* \ln 2 \approx 0.368197$ yields an $[n, k, t+1]_2$ linear code whenever $2^k \le c' n \cdot 2^n / V_2(n, t)$ (and rounding $k$ down yields size at least $(\frac{1}{2}\alpha_4^* \ln 2 - o(1)) n \cdot 2^n / V_2(n, t) \approx 0.184098\, n \cdot 2^n / V_2(n, t)$, improving $\frac{\ln 2}{4} \approx 0.173287$ in [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)).
   - For the Plotkin regime $\theta \uparrow 1/2$ with $n(1/2 - \theta)^2 \to \infty$, $B = (2 + o(1))n(1/2 - \theta)^2$ and every $c < \alpha_4^* \approx 0.531196$ is achieved (improving $0.5$ in [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md)).

4. **[proved]** **(Balanced binary linear codes.)** Under either regime of Claim 3, replacing $K$ by the balanced forbidden set $K_\pm = K \cup (\mathbf{1} + K)$ ($a_\pm = 2a$, $B_\pm = B - \ln 2$) yields the same probability-$1-o(1)$ existence of an $[n, k, t+1]_2$ linear code with all nonzero codewords of weight in $[t+1, n-t-1]$ whenever $2^k \le c(B - \ln 2) \cdot 2^n / (2 V_2(n, t))$ and $c < \alpha_4^*$.

5. **[proved]** **(Sharp codimension-$r$ avoidance threshold for uniform random sets.)** Fix an integer $r \ge 1$, let $m \to \infty$, and let $S = \{v_1, \dots, v_s\}$ be a uniform random $s$-subset of $\mathbb{F}_2^m \setminus \{0\}$ (or $s$ i.i.d. uniform vectors in $\mathbb{F}_2^m$). Define
   $$s_{\mathrm{rand}}(r, m) = \frac{r m \ln 2}{-\ln(1 - 2^{-r})}.$$
   Then the event $E_r(S) = \{\exists \text{ codimension-}r \text{ subspace } W \subset \mathbb{F}_2^m : W \cap S = \emptyset\}$ exhibits a sharp threshold:
   - If $s \le s_{\mathrm{rand}}(r, m) - \omega(1)$, then $\Pr(E_r(S)) \to 1$;
   - If $s \ge s_{\mathrm{rand}}(r, m) + \omega(1)$, then $\Pr(E_r(S)) \to 0$.
   Under the coding dictionary $m = k + r \sim B / \ln 2$ and $s = 2^r \mu$, this corresponds to
   $$\frac{\mu_{\mathrm{rand}}(r)}{B} = \frac{r}{2^r \ln\bigl((1 - 2^{-r})^{-1}\bigr)} = r - \frac{r}{2^{r+1}} + O(r 4^{-r}) \longrightarrow \infty \quad (r \to \infty),$$
   in stark contrast to the $O(1/(r\ln 2))$ decay of girth-only peeling in Claim 2.

## Details

### 1. Proof of Claim 1 (Self-contained Krawtchouk–Jacobi hyperplane peeling)

Let $K_j^{(s)}(w) = \sum_{i=0}^j (-1)^i \binom{w}{i} \binom{s-w}{j-i}$ ($0 \le j \le s$) be the binary Krawtchouk polynomials. They are orthogonal with respect to $W \sim \mathrm{Bin}(s, 1/2)$:
$$\mathbb{E}\bigl[K_j^{(s)}(W) K_\ell^{(s)}(W)\bigr] = \binom{s}{j}\delta_{j\ell},$$
and satisfy the three-term recurrence
$$(s - 2w) K_j^{(s)}(w) = (j+1) K_{j+1}^{(s)}(w) + (s - j + 1) K_{j-1}^{(s)}(w) \qquad (0 \le j < s, \ K_{-1}^{(s)} \equiv 0).$$
Define orthonormal polynomials $p_j(w) = \binom{s}{j}^{-1/2} K_j^{(s)}(w)$. Dividing the recurrence by $\binom{s}{j}^{1/2}$ and rearranging yields
$$w\, p_j(w) = \frac{s}{2}\, p_j(w) - \frac{1}{2}\sqrt{(j+1)(s-j)}\, p_{j+1}(w) - \frac{1}{2}\sqrt{j(s-j+1)}\, p_{j-1}(w).$$
For $0 \le p \le \lfloor (s-1)/2 \rfloor$, form the $(p+1) \times (p+1)$ symmetric tridiagonal Jacobi matrix $J_{p+1}^{(s)}$ indexed by $0 \le j \le p$ with diagonal entries $(J_{p+1}^{(s)})_{j,j} = s/2$ and off-diagonal entries
$$(J_{p+1}^{(s)})_{j, j+1} = (J_{p+1}^{(s)})_{j+1, j} = -\frac{1}{2}\sqrt{(j+1)(s-j)} \qquad (0 \le j \le p-1).$$
With $v(w) = (p_0(w), \dots, p_p(w))^\mathsf{T}$, we have $(J_{p+1}^{(s)} v(w))_j = w p_j(w)$ for $0 \le j < p$ and $(J_{p+1}^{(s)} v(w))_p = w p_p(w) + \frac{1}{2}\sqrt{(p+1)(s-p)}\, p_{p+1}(w)$. Since all off-diagonal entries are strictly negative, $J_{p+1}^{(s)}$ is irreducible symmetric tridiagonal; hence its $p+1$ eigenvalues $x_1 < x_2 < \dots < x_{p+1}$ are real and simple, and coincide with the roots of $K_{p+1}^{(s)}(w)$. Because $K_{p+1}^{(s)}(s - w) = (-1)^{p+1} K_{p+1}^{(s)}(w)$, the roots are symmetric about $s/2$, so $x_1 \le s/2 < s$.

Set $Q(w) = K_{p+1}^{(s)}(w) / (w - x_1)$, a real polynomial of degree $p$. Because $p < s$, $Q$ cannot vanish at all $s+1$ points $\{0, 1, \dots, s\}$, so $\mathbb{E}[Q(W)^2] > 0$. For any $\varepsilon > 0$, define the degree-$(2p+1)$ polynomial
$$f_\varepsilon(w) = (x_1 + \varepsilon - w)\, Q(w)^2 = \varepsilon\, Q(w)^2 - K_{p+1}^{(s)}(w)\, Q(w).$$
Since $\deg Q = p < p + 1$, orthogonality of $K_{p+1}^{(s)}$ gives $\mathbb{E}[K_{p+1}^{(s)}(W) Q(W)] = 0$, and therefore
$$\mathbb{E}\bigl[f_\varepsilon(W)\bigr] = \varepsilon\, \mathbb{E}\bigl[Q(W)^2\bigr] > 0.$$
Meanwhile, $f_\varepsilon(w) \le 0$ for every real $w \ge x_1 + \varepsilon$.

Now let $a$ be uniform on $(\mathbb{F}_2^m)^*$, and write $W(a) = |S \cap \ker(a)| = \sum_{x \in S} I_x(a)$ where $I_x(a) = \frac{1 + (-1)^{a \cdot x}}{2}$. For every nonempty subset $T \subseteq S$ of size at most $2p+1$, the girth hypothesis ensures $\sum_{x \in T} x \ne 0$ in $\mathbb{F}_2^m$, so $\mathbb{E}_a\bigl[\prod_{x \in T} (-1)^{a \cdot x}\bigr] = \mathbb{E}_a\bigl[(-1)^{a \cdot \sum_{x \in T} x}\bigr] = 0$. Consequently, the indicator variables $\{I_x(a)\}_{x \in S}$ are $(2p+1)$-wise independent $\mathrm{Bern}(1/2)$ random variables. Expanding $f_\varepsilon(W(a))$ as a degree-$(2p+1)$ polynomial in $\{I_x(a)\}$ (and using $I_x^2 = I_x$ so each monomial involves at most $2p+1$ distinct elements of $S$), we obtain
$$\mathbb{E}_a\bigl[f_\varepsilon(W(a))\bigr] = \mathbb{E}_{W \sim \mathrm{Bin}(s, 1/2)}\bigl[f_\varepsilon(W)\bigr] = \varepsilon\, \mathbb{E}\bigl[Q(W)^2\bigr] > 0.$$
Hence there exists $a \in (\mathbb{F}_2^m)^*$ with $f_\varepsilon(W(a)) > 0$, forcing $W(a) < x_1 + \varepsilon$. Choosing $\varepsilon \in (0, 1 - (x_1 - \lfloor x_1 \rfloor))$ gives $W(a) \le \lfloor x_1 \rfloor$. Since $W(0) = s > \lfloor x_1 \rfloor$, we automatically have $a \ne 0$, so $H = \ker(a)$ is a hyperplane of $\mathbb{F}_2^m$.

For the explicit Rayleigh-quotient upper bound on $x_1 = \lambda_{\min}(J_{p+1}^{(s)})$, let $1 \le L \le p \le s/2$ and let $u \in \mathbb{R}^{p+1}$ be the unit vector with $u_j = (L+1)^{-1/2}$ for $p - L \le j \le p$ and $u_j = 0$ otherwise. Then
$$x_1 \le u^\mathsf{T} J_{p+1}^{(s)} u = \frac{s}{2} - \frac{1}{L+1} \sum_{j = p - L}^{p - 1} \sqrt{(j+1)(s-j)}.$$
Because $j \mapsto (j+1)(s-j)$ is strictly increasing on $[0, (s-1)/2]$ and $p - 1 \le (s-2)/2$, every term in the sum is at least its value at $j = p - L$, namely $\sqrt{(p - L + 1)(s - p + L)}$. Summing the $L$ terms gives the first inequality. Finally, since $s - p + L > s - p$ and $\sqrt{p - L + 1} \ge \sqrt{p}\sqrt{1 - L/p} \ge \sqrt{p}(1 - L/p)$, we obtain
$$\frac{L}{L+1}\sqrt{(p - L + 1)(s - p + L)} \ge \left(1 - \frac{1}{L+1}\right)\left(1 - \frac{L}{p}\right)\sqrt{p(s-p)} \ge \left(1 - \frac{1}{L+1} - \frac{L}{p}\right)\sqrt{p(s-p)}.$$
Setting $L = \lfloor \sqrt{p} \rfloor \in \{1, \dots, p\}$ gives $\frac{1}{L+1} + \frac{L}{p} \le \frac{1}{\sqrt{p}} + \frac{1}{\sqrt{p}} = \frac{2}{\sqrt{p}}$, completing the proof of Claim 1. $\square$

### 2. Proof of Claim 2 (Peeling recurrence, unique optimality of $r = 4$, and decay)

For $\rho \in (0, 1]$, put $\phi(\rho) = \frac{1}{2} - \sqrt{\frac{\rho}{2}(1 - \frac{\rho}{2})} \in [0, \frac{1}{2})$ and $T(\rho) = \rho / \phi(\rho)$. Note that $T$ is strictly increasing on $(0, 1]$ with $T(0^+) = 0$, $T(1/5) = 1$, and $T(1) = \infty$. Solving $T(\rho) = y$ for $y > 0$ gives $\frac{1}{2} - \frac{\rho}{y} = \sqrt{\frac{\rho}{2} - \frac{\rho^2}{4}}$ (with $\rho < y/2$); squaring both sides yields
$$(4 + y^2)\rho^2 - 2y(2 + y)\rho + y^2 = 0.$$
The discriminant is $4y^2(2+y)^2 - 4y^2(4+y^2) = 16y^3$, and the smaller root (the unique root with $\rho < y/2$) is
$$T^{-1}(y) = \frac{y(2 + y - 2\sqrt{y})}{4 + y^2}.$$
Direct substitution yields $y_0 = 1$, $y_1 = T^{-1}(1) = \frac{1}{5}$, and $y_2 = T^{-1}(\frac{1}{5}) = \frac{11 - 2\sqrt{5}}{101} \approx 0.06463232$, and hence
$$\alpha_1^* = 0.5, \quad \alpha_2^* = \frac{5}{4(1+\ln 5)} \approx 0.479030, \quad \alpha_3^* \approx 0.517250, \quad \alpha_4^* \approx 0.531196, \quad \alpha_5^* \approx 0.526413.$$

For every $y \in (0, 1]$, consider the ratio $R(y) = \frac{2 T^{-1}(y)}{y} = \frac{4 + 2y - 4\sqrt{y}}{4 + y^2}$. We have two elementary inequalities:
1. $R(y) < 1$ because $4 + 2y - 4\sqrt{y} < 4 + y^2 \iff 2y < 4\sqrt{y} + y^2$, which holds for all $y > 0$ (since $2\sqrt{y} < 4 + y\sqrt{y}$ as $y \le 1$, indeed $4\sqrt{y} - 2y = 2\sqrt{y}(2 - \sqrt{y}) > 0$). Thus $y_k < y_{k-1}/2$ for all $k \ge 1$, and $p_r := 2^r y_{r-1}$ is strictly decreasing in $r$.
2. $R(y) \ge 1 - \sqrt{y}$ because $(4 + y^2)(1 - \sqrt{y}) = 4 - 4\sqrt{y} + y^2 - y^{5/2} \le 4 - 4\sqrt{y} + 2y$ on $(0, 1]$ (as $y^2 - y^{5/2} \le y^2 \le 2y$).

From (1) and (2), for every $r \ge 1$:
$$\frac{\alpha_r^*}{\alpha_{r+1}^*} = \frac{2^{r+1} y_r (1 - \ln y_r)}{2^r y_{r-1} (1 - \ln y_{r-1})} = R(y_{r-1}) \frac{1 - \ln y_r}{1 - \ln y_{r-1}} > (1 - \sqrt{y_{r-1}})\left(1 + \frac{\ln 2}{1 - \ln y_{r-1}}\right).$$
The right-hand side exceeds $1$ whenever $g(y_{r-1}) < \ln 2$, where $g(y) := \frac{\sqrt{y}}{1 - \sqrt{y}}(1 - \ln y)$. On $(0, e^{-1})$, $\frac{d}{dy}\bigl[\sqrt{y}(1 - \ln y)\bigr] = \frac{-1 - \ln y}{2\sqrt{y}} > 0$ and $(1 - \sqrt{y})^{-1}$ is also strictly increasing, so $g(y)$ is strictly increasing on $(0, e^{-1})$. At $y_4 = 0.0107248\ldots < e^{-1}$, direct evaluation gives $g(y_4) \approx 0.63951 < 0.69314 < \ln 2$. Since $(y_k)$ is strictly decreasing, $g(y_{r-1}) \le g(y_4) < \ln 2$ for every $r \ge 5$, proving $\alpha_{r+1}^* < \alpha_r^*$ for all $r \ge 5$. Together with $\alpha_4^* > \max(\alpha_1^*, \alpha_2^*, \alpha_3^*, \alpha_5^*)$, this proves $r = 4$ is the unique global maximum.

Finally, because $p_r = 2^r y_{r-1}$ is strictly decreasing and $p_{r+1}/p_r = R(y_{r-1}) \ge 1 - \sqrt{y_{r-1}}$ with $\sum_{k=0}^\infty \sqrt{y_k} < \infty$ (as $y_k \le y_0 2^{-k}$), the limit $C_T = \lim_{r \to \infty} p_r$ exists and is strictly positive. Using $1 - u \ge \exp(-u - u^2)$ for $u \in [0, 1/2]$ starting from $r = 6$ ($y_5 \approx 0.0048357$, $p_6 \approx 0.309484$) gives
$$C_T \ge p_6 \exp\!\left(-\frac{\sqrt{y_5}}{1 - 2^{-1/2}} - 2 y_5\right) > 0.2417,$$
while $C_T < p_{25} \approx 0.246854$. Since $\ln(1/y_{r-1}) = r \ln 2 - \ln C_T + o(1)$, we get $\alpha_r^* = \bigl(p_r(1 - \ln y_{r-1})\bigr)^{-1} = (1 + o(1))(C_T r \ln 2)^{-1} \to 0$. $\square$

### 3. Proof of Claim 3 (Codimension-$r$ girth concentration and iterated peeling)

Fix $r \ge 1$ and $0 < c < \alpha_r^*$. Put $\beta = 2^r c < \beta_r^*$. Since $\beta \mapsto \rho(\beta)$ (defined on $(1, \infty)$ as the unique root in $(0, 1)$ of $\rho(1 - \ln \rho) = 1/\beta$, and $\rho(\beta) = 1$ for $\beta \le 1$) is continuous and strictly decreasing on $[1, \infty)$ with $\rho(\beta_r^*) = y_{r-1}$, we can choose small $\varepsilon \in (0, 1/4)$ and $\rho_0 \in (y_{r-1}, 1)$ (if $\beta > 1$) such that:
1. $\beta_0 := (1 + \varepsilon)\beta$ satisfies $\beta_0 \rho_0 (1 - \ln \rho_0) < 1 - \eta_0$ for a fixed $\eta_0 > 0$ (when $\beta > 1$; if $\beta \le 1$ simply increase $\beta$ to $\max(\beta, 1 - \eta_1)$ or handle directly as noted below);
2. Starting from $\bar{s}_0 = 1$ and $d_0 = \rho_0$, the perturbed recurrence $\bar{s}_{i+1} = \bar{s}_i \cdot \bigl(\phi(d_0 / \bar{s}_i) + \varepsilon\bigr)$ ($i = 0, \dots, r-2$) terminates with $\bar{s}_{r-1} < d_0$.

Such $(\varepsilon, \rho_0)$ exist by continuity of the $(r-1)$-fold composition of $s \mapsto s\,\phi(d_0 / s)$ on $\{s > d_0\}$, since at $\varepsilon = 0$ and $\rho_0 > y_{r-1}$ we have $T^{(r-1)}(\rho_0) > T^{(r-1)}(y_{r-1}) = 1$, i.e., $\bar{s}_{r-1} < d_0$ strictly.

**Step 1: Handling small $k$.** Let $m = k + r$ and $\lambda = (2^m - 1)a < 2^r 2^k a \le \beta B$. If $\lambda \le \frac{1}{2} B$, then already the codimension-1 circuit expectation bound from [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) and [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) shows that $S(G)$ has no circuits (is linearly independent) with probability $1 - o(1)$, so a single hyperplane — and hence a $k$-dimensional subspace inside it — avoids $S(G)$. Thus we may assume $\frac{1}{2} B < \lambda \le \beta B$. In particular $\lambda = \Theta(B) \to \infty$ in both regimes (in Regime 1, $B = \Theta_{\theta_0}(n(1/2-\theta)^2) \to \infty$; in Regime 2, $B = (\ln 2 - o(1))n \to \infty$).

**Step 2: Size concentration of $S(G)$.** For any two distinct nonzero vectors $x, y \in \mathbb{F}_2^m \setminus \{0\}$, $x$ and $y$ are linearly independent over $\mathbb{F}_2$, so $xG$ and $yG$ are independent uniform elements of $\mathbb{F}_2^n$. Hence $|S(G)| = \sum_{x \ne 0} \mathbf{1}_{xG \in K}$ has mean $\lambda$ and variance $\lambda(1 - a) \le \lambda$. By Chebyshev's inequality,
$$\Pr\bigl(|S(G)| > (1 + \varepsilon)\lambda\bigr) \le \frac{\lambda}{\varepsilon^2 \lambda^2} = \frac{1}{\varepsilon^2 \lambda} = o(1).$$

**Step 3: Girth bound on $S(G)$.** Set $d^\perp = \lfloor \rho_0 (1 + \varepsilon)\lambda \rfloor$ (when $\lambda \le \beta B$ and $\beta > 1$; if $\beta \le 1$, take $d^\perp = \lfloor (1 + \varepsilon)\lambda \rfloor + 1$ with $\beta_0 < 1$, in which case no peeling steps are needed). Notice that $d^\perp \le \rho_0 (1 + \varepsilon) \beta B = \rho_0 \beta_0 B$, and since $\lambda \le \beta B$, for every $j \le d^\perp - 1$ we have $j < \rho_0 (1+\varepsilon)\lambda < \lambda$ (as $\rho_0(1+\varepsilon) < 1$ after taking $\varepsilon$ small enough), and
$$\frac{\lambda^j}{(j+1)!} \le \left(\frac{e \lambda}{j}\right)^j \le \exp\!\left(d^\perp \ln\frac{e\lambda}{d^\perp}\right) \le \exp\!\left(\bigl(\beta_0 \rho_0(1 - \ln\rho_0) + o(1)\bigr) B\right) \le \exp\!\left((1 - \eta_0/2) B\right)$$
for all sufficiently large $n$ (using that $u \mapsto u \ln(e\lambda/u)$ is increasing on $(0, \lambda)$ and $\lambda \le \beta B$).

Let $Y_{d^\perp}$ be the number of circuits of cardinality at most $d^\perp$ in $S(G)$. A circuit of size $j+1$ ($2 \le j \le m$) is an independent $j$-tuple together with its sum, so as in [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) and [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
$$\mathbb{E}[Y_{d^\perp}] \le \sum_{j=2}^{d^\perp - 1} \frac{\lambda^j}{(j+1)!} P_j,$$
where $P_j = \Pr(U_1 + \dots + U_j \in K)$ for i.i.d. $U_i \sim \mathrm{Unif}(K)$. We verify $\mathbb{E}[Y_{d^\perp}] \to 0$ in both regimes:

- **Fixed interior or Plotkin moderate-deviation regime ($\theta_0 \le t/n < 1/2$, $n(1/2-\theta)^2 \to \infty$):** By Claim 1 of [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) (proved via pointwise domination $U \le C_{\theta_0}(1 + (1/2-\theta)\sqrt{n}) Q_\theta$ by the product Bernoulli-$\theta$ law and odd-moment Fourier monotonicity $P_j \le P_{j_0}$ for $j \ge j_0$), there exist constants $c_0, C_0 > 0$ depending only on $\theta_0$ and an odd integer $j_0 = O_{\theta_0}(\ln B)$ such that $P_j \le \exp(-c_0 B + C_0(\ln B)^2)$ for $2 \le j < j_0$ and $P_j \le \exp(-B + C_0(\ln B)^2)$ for $j \ge j_0$. Hence
  $$\sum_{j=2}^{j_0 - 1} \frac{\lambda^j}{(j+1)!} P_j \le j_0 (1 + \beta B)^{j_0} \exp(-c_0 B + C_0(\ln B)^2) = \exp\!\left(-c_0 B + O_{\theta_0, \beta}((\ln B)^2)\right) \to 0,$$
  and
  $$\sum_{j = j_0}^{d^\perp - 1} \frac{\lambda^j}{(j+1)!} P_j \le d^\perp \exp\!\left((1 - \eta_0/2)B - B + C_0(\ln B)^2\right) = \exp\!\left(-\frac{\eta_0}{2}B + O((\ln B)^2)\right) \to 0.$$
- **Diverging sublinear regime ($t \to \infty$, $t/n \to 0$):** Here $B = (\ln 2 - o(1))n$ and $\lambda \le \beta B \le \beta n$. Following Section 1 of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), pick a small absolute $\eta > 0$ with $16e\sqrt{\eta} \le 1$.
  - For $2 \le j$ with $jt \le \eta n$, the support-exposure bound (eq. (4) of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)) gives $P_j \le 2\exp(-\frac{jt}{16}\ln\frac{n}{jt})$, while $\frac{\lambda^j}{(j+1)!} \le (\frac{e\beta n}{j})^j = \exp(j(1 + \ln\beta + \ln t + \ln\frac{n}{jt}))$. Since $\ln\frac{n}{jt} \ge \ln(1/\eta) > 0$ and $t \to \infty$, each term is at most $2\exp(-\frac{jt}{32}\ln(1/\eta))$ for large $n$, summing to $o(1)$.
  - By the Harrow–Kolla–Schulman Krawtchouk bound (eq. (3) of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)), there is an absolute constant $b \in (0, 1]$ such that $|P_j/a - 1| \le (1 + e^{-bt(j+1)/n})^{n+1} - 1$. For $jt > \eta n$ and $j \le \gamma n$, this gives $P_j \le a (1 + e^{-b\eta})^{n+1} \le e^{-c_1 n}$ for an absolute $c_1 > 0$ (since $a = 2^{-n + o(n)}$ and $1 + e^{-b\eta} < 2$). Choosing $\gamma > 0$ small enough (depending only on $\beta, c_1$) that $\gamma \ln(e\beta / \gamma) < c_1 / 2$, the sum over $\eta n / t < j \le \gamma n$ is at most $\gamma n \cdot e^{-c_1 n / 2} = o(1)$.
  - For $\gamma n < j \le d^\perp - 1$, $P_j \le a \exp((n+1)e^{-b\gamma t}) = \exp(-B + o(B))$ since $t \to \infty$ and $B = \Theta(n)$. Thus the tail sum is at most $d^\perp \exp(-\frac{\eta_0}{2}B + o(B)) \to 0$.

By Markov's inequality, $\Pr(Y_{d^\perp} \ge 1) \le \mathbb{E}[Y_{d^\perp}] \to 0$. Combining Steps 2 and 3, with probability $1 - o(1)$ the event
$$\mathcal{G} = \bigl\{|S(G)| \le (1 + \varepsilon)\lambda \text{ and } \operatorname{girth}(S(G)) \ge d^\perp + 1\bigr\}$$
holds (every nonempty zero-sum subset partitions into circuits, so no circuit of size $\le d^\perp$ means no nonempty zero-sum subset of size $\le d^\perp$).

**Step 4: Deterministic iterated hyperplane peeling on $\mathcal{G}$.** Condition on any realization of $G \in \mathcal{G}$, and set $W_0 = \mathbb{F}_2^{k+r}$, $S_0 = S(G)$, $s_0 = |S_0| \le s_{\max} := (1 + \varepsilon)\lambda$. Set $p = \lfloor (d^\perp - 1)/2 \rfloor$, so $2p + 1 \le d^\perp$ and $p = \frac{1}{2} d^\perp - O(1) \to \infty$ (since $d^\perp = \Theta(B) \to \infty$).

Define $W_0 \supset W_1 \supset \dots \supset W_{r-1}$ inductively with $\dim(W_i) = k + r - i$ and $S_i = S_0 \cap W_i$ as follows:
- If $|S_i| < d^\perp$, pick any hyperplane $W_{i+1} \subset W_i$ arbitrarily (then $|S_{i+1}| \le |S_i| < d^\perp$).
- If $|S_i| \ge d^\perp$, note that $S_i \subseteq S_0$ still has no nonempty zero-sum subset of size $\le 2p + 1$, and $p \le \lfloor (|S_i| - 1)/2 \rfloor$. Applying Claim 1 inside the vector space $W_i$ yields a hyperplane $W_{i+1} \subset W_i$ such that $S_{i+1} = S_i \cap W_{i+1}$ satisfies
  $$|S_{i+1}| \le \frac{|S_i|}{2} - \left(1 - \frac{2}{\sqrt{p}}\right)\sqrt{p(|S_i| - p)}.$$

Let us track $|S_i| / s_{\max}$ against $\bar{s}_i$. Since $s \mapsto \frac{s}{2} - \sqrt{\frac{d^\perp s}{2} - \frac{(d^\perp)^2}{4}}$ has derivative $\frac{1}{2}(1 - (2s/d^\perp - 1)^{-1/2}) > 0$ for all $s > d^\perp$, it is strictly increasing on $[d^\perp, \infty)$. Moreover, $p = \frac{1}{2} d^\perp (1 - o(1))$ and $2/\sqrt{p} = o(1)$, so for all sufficiently large $n$ and every $s \in [d^\perp, s_{\max}]$,
$$\frac{s}{2} - \left(1 - \frac{2}{\sqrt{p}}\right)\sqrt{p(s - p)} \le s \cdot \bigl(\phi(d^\perp / s) + \varepsilon\bigr).$$
Because $d^\perp / s_{\max} = \rho_0 - O(1/B)$ and $\bar{s}_0 = 1 \ge |S_0|/s_{\max}$, induction on $i = 0, \dots, r-2$ shows that either $|S_i| < d^\perp$ already occurs at some earlier step, or $|S_i| / s_{\max} \le \bar{s}_i$ for all $i \le r-1$. In either case, since $\bar{s}_{r-1} < \rho_0 = d_0$, for all sufficiently large $n$ we reach $|S_{r-1}| < d^\perp$ inside the $(k+1)$-dimensional subspace $W_{r-1}$.

Finally, because $|S_{r-1}| < d^\perp$ and $S_{r-1} \subseteq S_0$ has no circuit of size $\le d^\perp$, the set $S_{r-1}$ is linearly independent in $W_{r-1}$. If $S_{r-1} = \emptyset$, choose any $k$-dimensional subspace $W \subset W_{r-1}$; if $S_{r-1} \ne \emptyset$, choose a linear functional $\psi \in W_{r-1}^* \setminus \{0\}$ with $\psi(x) = 1$ for all $x \in S_{r-1}$ and set $W = \ker(\psi)$. Then $\dim(W) = k$ and $W \cap S(G) = W \cap S_{r-1} = \emptyset$. In particular, no nonzero $x \in W$ satisfies $xG = 0$ (since $0 \in K$), so $G|_W$ is injective and $G(W)$ is an $[n, k, t+1]_2$ linear code. The three regime corollaries follow immediately from $B = ((\ln 2)(1 - h_2(\delta)) + o(1))n$ (fixed $\delta$), $B = (\ln 2 - o(1))n$ (sublinear $t$), and $B = (2 + o(1))n(1/2-\theta)^2$ (Plotkin regime). $\square$

### 4. Proof of Claim 4 (Balanced binary linear codes)

For $2t < n$, $K_\pm = K \cup (\mathbf{1} + K)$ is a disjoint union of size $2V$ and density $a_\pm = 2a$, with $B_\pm = \ln(1/a_\pm) = B - \ln 2$. A uniform draw from $K_\pm$ is $U_\pm = U + J\mathbf{1}$ with $U \sim \mathrm{Unif}(K)$ and independent $J \sim \mathrm{Bern}(1/2)$. Its Fourier transform is
$$\widehat{U}_\pm(w) = \mathbb{E}(-1)^{w \cdot (U + J\mathbf{1})} = \widehat{U}(w)\,\mathbf{1}_{\operatorname{wt}(w) \text{ even}},$$
so the $j$-fold return probability satisfies $P_j^\pm = 2a \sum_{\operatorname{wt}(w) \text{ even}} \widehat{U}(w)^{j+1}$.
- In the fixed-interior and Plotkin regimes, Section 4 of [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) establishes the exact same short- and long-range bounds for $P_j^\pm$ with $B_\pm = B - \ln 2$.
- In the diverging sublinear regime ($t \to \infty$, $t/n \to 0$), for $jt \le \eta n$ (with $\eta < 1/2$) we have $\operatorname{wt}(U_1 + \dots + U_j) \le jt < n - t$ for large $n$, so $U_1 + \dots + U_j$ cannot enter $\mathbf{1} + K$ and hence $P_j^\pm = P_j$. For all $j \ge 1$, the Fourier formula above gives $|P_j^\pm / (2a) - 1| \le \sum_{w \ne 0} |\widehat{U}(w)|^{j+1} \le (1 + e^{-bt(j+1)/n})^{n+1} - 1$.

Thus every step of Claim 3 applies verbatim to $K_\pm$, yielding a $k$-dimensional subspace $W$ with $G(W) \cap K_\pm = \{0\}$, i.e., every nonzero codeword has weight in $[t+1, n-t-1]$. $\square$

### 5. Proof of Claim 5 (Sharp codimension-$r$ avoidance threshold for uniform random sets)

Since $s = O_r(m)$, the total variation distance between $s$ i.i.d. uniform vectors $v_1, \dots, v_s \in \mathbb{F}_2^m$ and a uniform random $s$-subset of $\mathbb{F}_2^m \setminus \{0\}$ is $O(s^2 2^{-m}) = o(1)$, so it suffices to prove the threshold for i.i.d. uniform $v_1, \dots, v_s \in \mathbb{F}_2^m$.

Let $\mathcal{M}_{r,m}$ be the set of full-rank matrices $A \in \mathbb{F}_2^{r \times m}$, of cardinality $M(r,m) = \prod_{i=0}^{r-1}(2^m - 2^i) = (1 - o(1)) 2^{rm}$, and let $Z = \sum_{A \in \mathcal{M}_{r,m}} \mathbf{1}_{\forall i \in [s],\, A v_i \ne 0}$. Then $E_r(S)$ occurs if and only if $Z \ge 1$. Put $p = 2^{-r}$. For each fixed $A \in \mathcal{M}_{r,m}$, $A v_i$ is uniform on $\mathbb{F}_2^r$, so $\Pr(A v_i \ne 0) = 1 - p$ and
$$\mathbb{E}[Z] = M(r, m)(1 - p)^s = (1 - o(1)) \exp\!\bigl(r m \ln 2 + s \ln(1 - p)\bigr).$$
If $s \ge s_{\mathrm{rand}}(r, m) + \omega(1)$, then $\Pr(Z \ge 1) \le \mathbb{E}[Z] \to 0$.

Now assume $s \le s_{\mathrm{rand}}(r, m) - \omega(1)$, so $\mathbb{E}[Z] \to \infty$. For a pair $(A_1, A_2) \in \mathcal{M}_{r,m}^2$ with row spaces $U_1, U_2$ and $t = \dim(U_1 \cap U_2) \in \{0, 1, \dots, r\}$, $\operatorname{rank}\binom{A_1}{A_2} = 2r - t$, so by inclusion-exclusion
$$\Pr(A_1 v \ne 0 \text{ and } A_2 v \ne 0) = 1 - 2p + 2^t p^2.$$
Decompose $\mathbb{E}[Z^2] / \mathbb{E}[Z]^2 = \sum_{t=0}^r \Sigma_t$ by $t = \dim(U_1 \cap U_2)$:
- For $t = 0$, $1 - 2p + p^2 = (1 - p)^2$, so $\Sigma_0 \le 1$.
- For $t = r$, $U_2 = U_1$, so $A_2 = P A_1$ for $P \in \mathrm{GL}_r(\mathbb{F}_2)$, giving $\Sigma_r = |\mathrm{GL}_r(\mathbb{F}_2)| / \mathbb{E}[Z] < 2^{r^2}/\mathbb{E}[Z] \to 0$.
- For $1 \le t \le r - 1$ (present when $r \ge 2$), fixing $A_1$, there are $\begin{bmatrix} r \\ t \end{bmatrix}_2$ choices for $L = U_1 \cap U_2 \subseteq U_1$, at most $2^{(r-t)m}$ choices for an ordered basis of a complement of $L$ in $U_2$, and at most $|\mathrm{GL}_r(\mathbb{F}_2)| \le 2^{r^2}$ bases of $U_2$, so at most $2^{2r^2} 2^{(r-t)m}$ choices for $A_2$. Thus
  $$\Sigma_t \le \frac{2^{2r^2} 2^{(r-t)m}}{M(r,m)} \left(1 + \frac{(2^t - 1)p^2}{(1-p)^2}\right)^s \le O_r(1) \exp\!\left(r m \ln 2 \left[\frac{\ln\bigl(1 + \frac{(2^t - 1)p^2}{(1-p)^2}\bigr)}{-\ln(1 - p)} - \frac{t}{r}\right]\right).$$
  We claim the bracket is strictly negative for every $r \ge 2$ and every $1 \le t \le r - 1$. Indeed, $\ln(1 + u) \le u$ and $-\ln(1 - p) > p$, so it suffices to check $h(t) := \frac{(2^t - 1)p}{(1-p)^2} - \frac{t}{r} < 0$ for $1 \le t \le r - 1$. The function $h$ is strictly convex on $\mathbb{R}$, $h(0) = 0$, and at $t = r - 1$ (using $2^{r-1} p = 1/2$),
  $$h(r - 1) = \frac{\frac{1}{2} - p}{(1 - p)^2} - \frac{r - 1}{r} = \frac{1}{2}\cdot\frac{1 - 2p}{1 - 2p + p^2} - \frac{r - 1}{r} < \frac{1}{2} - \frac{1}{2} = 0$$
  for every $r \ge 2$ (as $0 < p \le 1/4$ and $(r-1)/r \ge 1/2$). Hence $h(t) < 0$ for all $1 \le t \le r - 1$, so $\Sigma_t = O_r(e^{-\Omega_r(m)}) \to 0$.

Therefore $\mathbb{E}[Z^2] / \mathbb{E}[Z]^2 \le 1 + o(1)$, and the Paley–Zygmund inequality gives $\Pr(Z \ge 1) \ge \mathbb{E}[Z]^2 / \mathbb{E}[Z^2] = 1 - o(1)$. $\square$

## Verification

All algebraic, spectral, finite-set, and asymptotic inequalities were independently checked by the reproducible Python script [verify_codimension_peeling.py](code/verify_codimension_peeling.py) (requiring only Python 3, `numpy`, and stdlib; exit status `0`):

- **Krawtchouk orthogonality, Jacobi spectrum, and quadrature identity (Claim 1):** Verified across all $2 \le s \le 20$ and all $0 \le p \le \lfloor(s-1)/2\rfloor$ (1,876 checks), confirming exact orthogonality, coincidence of $K_{p+1}^{(s)}$ roots with $\mathrm{spec}(J_{p+1}^{(s)})$, symmetry around $s/2$, and $\mathbb{E}[(x_1 - W)Q(W)^2] = 0$.
- **Jacobi Rayleigh-quotient upper bound (Claim 1):** Verified for all $4 \le s \le 200$ and all $1 \le p \le \lfloor s/2 \rfloor$ (9,998 checks).
- **Finite hyperplane peeling (Claim 1):** Verified directly with exact girth computation on 64 finite subsets $S \subseteq \mathbb{F}_2^m \setminus \{0\}$, including parity-check columns of extended Hamming codes ($[8,4,4]$, $[16,11,4]$), $[15,5,7]$ and extended $[16,5,8]$ BCH codes, and random subsets in $\mathbb{F}_2^m$ ($5 \le m \le 8$).
- **Peeling recurrence, unique optimality of $r=4$, and $Q$-ary comparison (Claim 2):** Verified $T(T^{-1}(y)) = y$ and $1 - \sqrt{y} \le 2T^{-1}(y)/y < 1$ on a 1,000-point grid; verified exact closed forms $y_0 = 1$, $y_1 = 1/5$, $y_2 = (11 - 2\sqrt{5})/101$; verified $\alpha_3^* = 0.51724951\ldots$, $\alpha_4^* = 0.53119581\ldots$, $\alpha_5^* = 0.52641345\ldots$, $g(y_4) < \ln 2$, and that adaptive iterated binary peeling strictly outperforms non-adaptive one-shot $Q = 2^r$ Krawtchouk peeling for all $2 \le r \le 10$.
- **Second-moment convexity inequality (Claim 5):** Verified both the exact log-ratio and linearized $h(t) < 0$ inequalities for all $2 \le r \le 20$ and $1 \le t \le r - 1$ (190 checks).
- **Balanced Fourier return identity (Claim 4):** Verified $P_j^\pm = 2a \sum_{\operatorname{wt}(w)\text{ even}} \widehat{U}(w)^{j+1}$ for all $2 \le n \le 8$, $2t < n$, and $1 \le j \le 6$ (114 checks).

No Lean 4 formalization of `InfoTheory.Problems.GilbertVarshamovBinary.Statement` is claimed, because the result improves the finite-length linear multiplicative prefactor $\Theta(n)$ rather than the asymptotic rate $R_2(\delta)$.

## Novelty Check

We consulted all five prior in-repo attempts ([2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md), [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), and [2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md](2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md)), together with primary literature on linear GV improvements (Gaborit–Zémor 2008, Yuan–Zhu 2026, Sağlam 2025/2026), nonlinear GV improvements (Jiang–Vardy 2004, Vu–Wu 2005), covering radius vs. dual distance (Tietäväinen 1990/1991, Ashikhmin–Honkala–Laihonen–Litsyn 1999, Laihonen–Litsyn 1999, Navon–Samorodnitsky 2009), and 2026 binary upper-bound developments (Alrabiah–Guruswami, Gay–Jeronimo–Liu, Salmon). Web searches for `"Tietäväinen" "Gilbert-Varshamov" "expurgation" OR "hyperplane" OR "codimension"`, `"Yuan" "Zhu" "codimension" OR "covering radius" OR "Krawtchouk"`, and `"0.531" OR "0.368" "Gilbert-Varshamov" linear codes` did not turn up any prior work combining codimension-$r$ random linear expurgation with iterated Krawtchouk–Tietäväinen hyperplane peeling. All prior general-rate linear GV expurgation arguments (Yuan–Zhu, Sağlam, and the two prior in-repo attempts) use codimension $1$ and hit the first-moment odd-circuit barrier $\mu = 0.5 B$ proved in Claim 2 of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md); our Claims 1–4 strictly surpass that barrier across every distance regime.

## Dead Ends

- **Non-adaptive one-shot $Q$-ary ($Q = 2^r$) Krawtchouk peeling:** Treating $A : \mathbb{F}_2^{k+r} \to \mathbb{F}_2^r$ in one step as a $Q$-ary linear code $\mathcal{C}_r(S) \subseteq (\mathbb{F}_2^r)^s$ of dual distance $d^\perp$ guarantees a codimension-$r$ subspace containing at most $s(\sqrt{2^{-r}(1-\rho/2)} - \sqrt{(1-2^{-r})\rho/2})^2$ points of $S$. Although this reaches zero at $\rho = 2^{1-r}$, the factor $1/\ln(e/\rho) \approx 1/(r\ln 2)$ forces $\mu/B$ strictly below $0.48$ for all $r \ge 2$ (peaking at $r = 1$: $0.4790$ with one extra hyperplane, $0.4020$ at $r = 2$). Adaptive step-by-step binary peeling strictly dominates non-adaptive $Q$-ary peeling because each hyperplane shrinks $|S_i|$ by more than a factor of $2$ while preserving the absolute girth $d^\perp$.
- **Direct Fourier $L^1$ bound on $\Pr_A(0 \notin A(S))$ and product-Bernoulli kernels:** Expanding $\Pr_A(\forall x \in S, A(x) \ne 0) = (1 - 2^{-r})^s\bigl(1 + \sum_{u \in (C^\perp(S))^r \setminus \{0\}} (-(2^r-1)^{-1})^{|\operatorname{supp}(u)|}\bigr)$ and taking absolute values destroys alternating-sign cancellation and yields $\mu/B \le r 2^{-r} \le 0.5$, never beating $r = 1$. Replacing the indicator by a $Q$-ary product kernel $p^{w_0}(\frac{1-p}{Q-1})^{s-w_0}$ gives $\mu/B \le 0.3687$ (at $r=1$ plus a final hyperplane), strictly weaker than Krawtchouk–Tietäväinen peeling.
- **Edmonds' matroid partition theorem:** Partitioning $S(G)$ into $r$ linearly independent sets (each killed by one hyperplane) requires $|S(G)| \le r \operatorname{rank}(S(G)) \le r m$, forcing $2^r \mu \le r m \implies \mu \le r 2^{-r} m$, which never improves on $r = 1$.
- **Conditioned / truncated Bonferroni lower-tail bound at $r = 1$:** Because the unconditional odd-circuit expectation $\mathbb{E}[X] \approx e^{\lambda - B}/(2\lambda)$ is inflated by the Poisson upper tail $|S(G)| \approx 2\lambda$, conditioning on $|S(G)| \le (1+\varepsilon)\lambda$ should in principle push codimension-1 avoidance all the way to the random-set threshold $\lambda = m = B/\ln 2$ ($\mu \approx 0.7213 B$). Attempting to bound $\Pr(|S(G) \setminus \operatorname{span}(C)| \le \lambda - j \mid C \subseteq S(G))$ via truncated alternating factorial moments $\sum_{u=0}^{2d} (-\theta)^u \binom{Y}{u}$ stalls on controlling arbitrary overlapping rank-$(u-t)$ linear dependencies inside $Y$ at degree $2d = \Theta(B)$, where the number of rank-$(u-t)$ $u$-subsets grows by $2^{t(u-t)}$ and multi-circuit Hamming-ball return probabilities are not controlled by pairwise or single-circuit Fourier bounds.
- **One-sided Krawtchouk LP for $\max_{c \in C(S)} \operatorname{wt}(c)$:** In Claim 1, requiring only $\hat{f}_j \ge 0$ for $j \ge d^\perp$ (instead of $\hat{f}_j = 0$) is valid because $A_j^\perp(C(S)) \ge 0$ without alternating signs when written in terms of $\operatorname{wt}(c) = s - |S \cap \ker(a)|$. Exact finite-$s$ LPs ($s \le 50$) show a strict improvement over Tietäväinen's bound for large $\rho$ (e.g., at $\rho \ge 0.3$, approaching $0$ at $\rho = 0.5$ by Plotkin duality). However, in our $r = 4$ peeling trajectory the relative girths stay at $\rho_0 \approx 0.025$, $\rho_1 \approx 0.065$, $\rho_2 = 0.200$, and we do not have an analytic proof that the one-sided LP strictly beats $\frac{1}{2} - \sqrt{\frac{\rho}{2}(1-\frac{\rho}{2})}$ asymptotically for $\rho \le 0.20$.

## What Remains Open

1. **Closing the gap to the random-set threshold $\mu_{\mathrm{rand}}(r) \sim r B$:** Claim 5 shows that a uniform random subset of $\mathbb{F}_2^{k+r}$ of size $2^r \mu$ is avoided by a codimension-$r$ subspace w.h.p. up to $\mu \sim r B$, which grows linearly in $r$ (and would yield a superlinear $\omega(n)$ multiplicative improvement over GV for binary linear codes if transferred to $S(G)$ for $r = r(n) \to \infty$). Whether $S(G)$ shares this codimension-$r$ avoidance threshold — or even reaches $\mu = \frac{B}{2\ln 2} \approx 0.7213 B$ at $r = 1$ — remains open.
2. **Tight asymptotic curve of the one-sided dual-distance max-weight LP:** Determining the exact asymptotic value of $\min\{w_0/s : \exists f \text{ with } \hat{f}_0 > 0,\, \hat{f}_j \ge 0 \text{ for } j \ge \rho s,\, f(x) \le 0 \text{ for } x < s - w_0\}$ for $\rho \in (0, 0.2]$ would immediately sharpen Claim 3 if it strictly beats $\frac{1}{2} - \sqrt{\frac{\rho}{2}(1-\frac{\rho}{2})}$ below $\rho = 0.2$.
3. **Asymptotic binary Gilbert–Varshamov conjecture:** All random-parent subspace expurgation bounds at $r = O(1)$ (or even $r = \mathrm{poly}(n)$) improve $A_2(n, d)$ by polynomial factors and leave the asymptotic rate question $R_2(\delta) = 1 - h(\delta)$ untouched.

## References

- Prior attempts consulted: [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md), [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), [2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md](2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md).
- A. Tietäväinen, "An upper bound on the covering radius as a function of the dual distance," *IEEE Trans. Inf. Theory*, vol. 36, no. 6, pp. 1472–1474, Nov. 1990.
- A. Tietäväinen, "Covering radius and dual distance," *Designs, Codes and Cryptography*, vol. 1, no. 1, pp. 31–46, 1991.
- A. W. Harrow, A. Kolla, and L. J. Schulman, "Dimension-free $L_2$ maximal inequality for spherical means in the hypercube," *Theory of Computing*, vol. 10, no. 3, pp. 55–75, 2014.
- T. Jiang and A. Vardy, "Asymptotic improvement of the Gilbert–Varshamov bound on the size of binary codes," *IEEE Trans. Inf. Theory*, vol. 50, no. 8, pp. 1655–1664, 2004.
- P. Gaborit and G. Zémor, "Asymptotic improvement of the Gilbert–Varshamov bound for linear codes," *IEEE Trans. Inf. Theory*, vol. 54, no. 9, pp. 3865–3872, 2008.
- C. Yuan and R. Zhu, "A $\Theta(n)$-multiplicative improvement of the Gilbert–Varshamov bound for linear and quantum codes," arXiv:2611.16447, Nov. 2026.
- M. Sağlam, "Linear codes exceeding the Gilbert–Varshamov bound," manuscript (`mnsaglam.com`), 2025/2026.
- A. Salmon, "The rate of the Delsarte bound for binary codes and spheres," arXiv:2610.21263, Oct. 2026.
