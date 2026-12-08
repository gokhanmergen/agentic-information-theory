---
problem: entropic-doubling-constant
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We break through the $2m(X) = 1$ integer-band barrier of the Jog–Anantharam approach to the sharp entropic Polynomial Freiman–Ruzsa (PFR) conjecture over $\mathbb{F}_2^n$ by introducing two new dimension-free tools: (1) a **Flag Mrs. Gerber Inequality** along arbitrary complete flags of subspaces (yielding a sharp Flag-Separation criterion with constant $C_{\mathrm{Bern}} \approx 1.17076$ for arbitrary $n$ and $H(X)$), and (2) an elementary **Soft-Truncation Fourier KL Contraction Lemma** with a closed-form AM–GM bound that is globally convex in $1/\delta$. Combining these tools proves the conjectured factor-2 inequality $m(X) \le 2\, D(X)$ across the full L-shaped region $\max(s, \delta) \le 1$, $\min(s, \delta) \le \frac{1}{2}$ at any minimizing subspace — in particular for every $n \ge 1$ whenever $m(X) \le \frac{1}{2}$, whenever $H(X) \le 1$ (using only 1-bit Mrs. Gerber's Lemma), whenever $n - H(X) \le 1$, and unconditionally whenever $D(X) \le \frac{1}{11}$ (published GGMT), $\le \frac{1}{10}$ (Liao), or $\le \frac{1}{6+\sqrt{15}} \approx 0.10129$. As an additional application of the flag framework, we prove the universal near-sharp bound $m(X) \le \frac{6}{5}\, D(X)$ for every distribution on $\mathbb{F}_2^2$ (and every distribution on $\mathbb{F}_2^n$ supported on at most $3$ points), with the exact constant $C_{\mathrm{Bern}}$ outside a single corner. Every scalar comparison in the proofs is certified by exact rational interval arithmetic (`fractions.Fraction`) in `code/verify_flag_soft_truncation.py`.

## Approach

Let $G = \mathbb{F}_2^n$, with all entropies and divergences in bits. For an $\mathbb{F}_2^n$-valued random variable $X$ and an independent copy $X'$, write
$$D(X) := d[X; X] = H(X + X') - H(X), \qquad m(X) := \min_{W \le G} d[X; U_W].$$
Let $h_2$ be binary entropy, $p_z := h_2^{-1}(z) \in [0, 1/2]$, $F(u, v) := h_2(p_u + p_v - 2 p_u p_v)$ be the 1-bit XOR sum-entropy function, $g(z) := F(z, z) - z$ for $z \in [0, 1]$, and $C_{\mathrm{Bern}} := \frac{1}{4 g(1/2)} \approx 1.17075878$ (with $p_* := p_{1/2} \approx 0.11002786$).

At a minimizing subspace $V \le G$, setting $s := H(X \bmod V)$ and $\delta := \dim V - H(X \mid X \bmod V)$ gives $2m(X) = s + \delta$. In `2026-12-03-codex-wave-entropic-doubling.md`, the Jog–Anantharam fixed-subspace inequality $D(X) \ge g(\{s\}) + g(\{\dim V - \delta\})$ established $m(X) \le C_{\mathrm{Bern}} D(X)$ for $2m \le \frac{1}{2}$ and $m(X) \le 2 D(X)$ for $2m \le \frac{11}{16}$, but explicitly stalled at the integer-band barrier $2m = 1$ because $g(\{s\}) + g(\{\dim V - \delta\})$ vanishes when $(s, \delta) = (1, 0)$ or $(0, 1)$.

To break past $2m = 1$, we separate the two dual obstructions at $(s, \delta) \in [0, 1]^2$ with $\min(s, \delta) \le \frac{1}{2}$:

1. **Quotient obstruction ($s \in (\frac{1}{2}, 1], \; \delta \le \frac{1}{2}$):** Applying the chain rule and 1-bit separate convexity of $F$ along any complete flag $\ell_1, \dots, \ell_n$ gives $D(X) \ge \sum_{j=1}^n g(h_j)$ where $h_j = H(\ell_j(X) \mid \ell_{<j}(X))$. For a quotient $Q$ with $H(Q) = s \in (\frac{1}{2}, 1]$, minimality of $V$ enforces $H(Q \mid Q \bmod L) \le \frac{1}{2}$ for every 1-dimensional subspace $L \le G/V$. If every parity of $Q$ has entropy $\le \frac{1}{2}$, the Flag Mrs. Gerber inequality immediately gives $D(Q) \ge \frac{s}{2 C_{\mathrm{Bern}}}$. If some parity $\ell_1$ has entropy $a = h_2(q) > \frac{1}{2}$, then $b = s - a < \frac{1}{2}$, and joining the modes of the two fibers of $\ell_1$ into a line $L$ yields an exact monotone lower bound on $b$ that prevents $a$ from approaching $1$, forcing $D(Q) \ge g(a) + 2 g(\frac{1}{2}) b > \frac{1}{4} s$.
2. **Fiber obstruction ($s \le \frac{1}{2}, \; \delta \in (\frac{1}{2}, 1]$):** Minimality of $V$ enforces $H(\ell(Z) \mid Q) \ge \frac{1}{2}$ for every nonzero parity $\ell \in V^*$. Flag Mrs. Gerber alone fails here on high-dimensional bent-function graphs $(U, \beta(U))$ (where $\delta = 1$, every parity has entropy $1 - O(4^{-k})$, and the last conditional bit is deterministic). Instead, we split on the minimum parity entropy $a := \min_{\ell \neq 0} H(\ell(Z) \mid Q)$ at $a_* = \frac{33}{40}$:
   - For $a \le \frac{33}{40}$, a single hyperplane Jog–Anantharam split gives $g(a) + g(2 - \delta - a) > \frac{1}{4}\delta$ by joint concavity on the four corners of $[\frac{1}{2}, \frac{33}{40}] \times [\frac{1}{2}, 1]$.
   - For $a \ge \frac{33}{40}$, the dominant coset conditional law $P_0$ has bounded Fourier bias $\rho_0 \le 0.51$. Soft-truncating its density $f = \min(f, M) + (f - M)_+$ (a strict improvement over hard truncation $f \mathbf{1}_{f \le M}$ in `2026-12-04-codex-scheduled.md`) yields a closed-form AM–GM KL contraction bound whose ratio to $\delta_0$ is globally convex in $1/\delta_0$, certifying $D(X) > \frac{1}{4}(s + \delta)$ using only endpoint evaluations on six intervals of $p$.

## Claims

1. **[proved]** *(Flag Mrs. Gerber Inequality and Flag-Separation Criterion)* For every $n \ge 1$, every $\mathbb{F}_2^n$-valued random variable $X$, and every basis $\ell_1, \dots, \ell_n$ of $(\mathbb{F}_2^n)^*$ with chain-rule entropies $h_j := H(\ell_j(X) \mid \ell_1(X), \dots, \ell_{j-1}(X)) \in [0, 1]$ and flag subspaces $W_k := \ker(\ell_1, \dots, \ell_k)$ ($0 \le k \le n$),
   $$D(X) \;\ge\; \sum_{j=1}^n g(h_j), \qquad 2\, d[X; U_{W_k}] \;=\; \sum_{j=1}^k h_j + \sum_{j=k+1}^n (1 - h_j).$$
   In particular, if there exist a basis $\ell_1, \dots, \ell_n$ and an index $k \in \{0, \dots, n\}$ such that $h_1, \dots, h_k \le \frac{1}{2} \le h_{k+1}, \dots, h_n$, then
   $$m(X) \;\le\; d[X; U_{W_k}] \;\le\; C_{\mathrm{Bern}} \, D(X).$$
   As a special case ($k = n$), if $H(\ell_j(X) \mid \ell_{<j}(X)) \le \frac{1}{2}$ along some basis (in particular, if $H(\ell(X)) \le \frac{1}{2}$ for all $\ell \in (\mathbb{F}_2^n)^*$), then $m(X) \le d[X; U_0] = \frac{1}{2} H(X) \le C_{\mathrm{Bern}} D(X)$, for arbitrary $n$ and arbitrary $H(X)$.

2. **[proved]** *(Soft-Truncation Fourier KL Contraction Lemma and Closed-Form AM–GM Bound)* Let $d \ge 1$ and let $P$ be a probability distribution on $\mathbb{F}_2^d$ with relative entropy deficit $\delta := D_2(P \| U_d) = d - H(P) > 0$ and maximum nontrivial Fourier bias $\rho := \max_{\ell \in (\mathbb{F}_2^d)^* \setminus \{0\}} |\widehat{P}(\ell)|$. For every cutoff $M > 1$, set $\psi(z) := z \log_2 z - \frac{z-1}{\ln 2}$ and $K_M := \frac{(M - 1)^2}{\psi(M)}$. Then
   $$D_2(P * P \| U_d) \;\le\; \Phi_M(\delta, \rho) \;:=\; \max_{0 \le \tau \le \min(1, \, \delta / \log_2 M)} \left[ (1 - \tau) \log_2\!\left(1 + \rho^2 \frac{\big(K_M(\delta - \tau \log_2 M) - \tau^2\big)_+}{(1 - \tau)^2}\right) + \tau \delta \right].$$
   Moreover, for any $M > 1$ with $\delta < L := \log_2 M$ and any tangent point $u_0 \ge 0$ with $\alpha := \log_2(1+u_0) - \frac{u_0}{(1+u_0)\ln 2} < L$, setting $\beta := \frac{1}{(1+u_0)\ln 2}$, $c := \rho^2 K_M$, and $B := \beta c (L - \delta) > 0$, we have the closed-form bound
   $$\Phi_M(\delta, \rho) \;\le\; \Psi_{M, u_0}(\delta, \rho) \;:=\; \begin{cases} \delta + \beta c L - 2\sqrt{(\delta - \alpha) B} & \text{if } \delta > \frac{\alpha + \beta c L}{1 + \beta c}, \\ \alpha + \beta c \delta & \text{otherwise.} \end{cases}$$
   For every fixed $(M, u_0, \rho)$ with $\alpha < L$, the normalized bound $y \mapsto y\, \Psi_{M, u_0}(1/y, \rho)$ is $C^1$ and globally convex on $(1/L, \infty)$; consequently, $\max_{\delta \in [\delta_1, \delta_2]} \Psi_{M, u_0}(\delta, \rho) / \delta$ is attained at an endpoint $\delta_1$ or $\delta_2$.

3. **[proved]** *(Conjectured Constant $2$ Past the $2m = 1$ Integer-Band Barrier)* For every $n \ge 1$ and every $\mathbb{F}_2^n$-valued random variable $X$ admitting a minimizing subspace $V \le \mathbb{F}_2^n$ with quotient entropy $s := H(X \bmod V)$ and conditional deficit $\delta := \dim V - H(X \mid X \bmod V)$ satisfying
   $$\max(s, \delta) \;\le\; 1 \qquad \text{and} \qquad \min(s, \delta) \;\le\; \frac{1}{2},$$
   the conjectured entropic PFR inequality holds:
   $$m(X) \;\le\; 2\, D(X).$$
   Consequently, $m(X) \le 2\, D(X)$ holds unconditionally in every dimension $n \ge 1$ whenever any of the following holds:
   - **(a)** $m(X) \le \frac{1}{2}$ (i.e. $2m(X) \le 1$, extending `2026-12-03-codex-wave-entropic-doubling.md`'s $m(X) \le \frac{11}{32}$ through the $2m = 1$ barrier);
   - **(b)** $D(X) \le \frac{1}{11}$ (via published GGMT 2025 Theorem 1.8), $D(X) \le \frac{1}{10}$ (via Liao 2024 Theorem 4), or $D(X) \le \frac{1}{6 + \sqrt{15}} \approx 0.10129$ (via `2026-11-27-gemini-4-neon.md`, extending `2026-12-03-codex-wave-entropic-doubling.md`'s $D(X) \le \frac{7}{88} \approx 0.07955$);
   - **(c)** $H(X) \le 1$ (proved using only 1-bit Mrs. Gerber's Lemma, without Jog–Anantharam) or $n - H(X) \le 1$.

4. **[proved]** *(Universal Near-Sharp Bound on $\mathbb{F}_2^2$ and Support Size $\le 3$)* For every distribution $X$ on $\mathbb{F}_2^2$ (and hence every distribution on $\mathbb{F}_2^n$ with $|\operatorname{supp}(X)| \le 3$ for any $n \ge 1$), after sorting the four probabilities $p_0 \ge p_1 \ge p_2 \ge p_3 \ge 0$ by affine symmetry and setting $s := p_0 + p_1 \in [\frac{1}{2}, 1]$, $a := h_2(s)$, and $b := H(X) - a$:
   - If $a \le \frac{1}{2}$ or $b \ge \frac{1}{2}$ (which holds automatically whenever $s \le \frac{21}{25} = 0.84$ or $s \ge 1 - p_* \approx 0.88997$), then $m(X) \le C_{\mathrm{Bern}}\, D(X)$.
   - Universally over all $X$ on $\mathbb{F}_2^2$,
     $$m(X) \;\le\; \frac{6}{5}\, D(X).$$

5. **[conjectural]** *(Pre-Jensen Sharp Constant $C_{\mathrm{Bern}}$ on $\mathbb{F}_2^2$)* On $\mathbb{F}_2^2$ with $p_0 \ge p_1 \ge p_2 \ge p_3$, $b_0 := h_2(p_1/s)$, and $b_1 := h_2(p_3/(1-s))$, numerical global optimization suggests that the pre-Jensen bound $D_{\mathrm{lb}}(X) := g(a) + s^2 F(b_0, b_0) + 2s(1-s) F(b_0, b_1) + (1-s)^2 F(b_1, b_1) - b$ already satisfies $m(X) \le C_{\mathrm{Bern}} D_{\mathrm{lb}}(X)$ everywhere on $\mathbb{F}_2^2$, which would establish the exact $n = 2$ supremum $C_{\mathrm{Bern}}$.

## Details

### 1. Proof of Claim 1 (`[proved]`)

Let $\ell_1, \dots, \ell_n$ be any basis of $(\mathbb{F}_2^n)^*$, and write $Y_j := \ell_j(X)$, $Y_j' := \ell_j(X')$, and $Y_{<j} := (Y_1, \dots, Y_{j-1})$. Since $x \mapsto (\ell_1(x), \dots, \ell_n(x))$ is a linear isomorphism $\mathbb{F}_2^n \xrightarrow{\sim} \mathbb{F}_2^n$, the chain rule for Shannon entropy gives
$$H(X) = \sum_{j=1}^n h_j, \qquad H(X + X') = \sum_{j=1}^n H(Y_j + Y_j' \mid Y_{<j} + Y_{<j}').$$
Because $Y_{<j} + Y_{<j}'$ is a function of $(Y_{<j}, Y_{<j}')$, conditioning reduces entropy:
$$H(Y_j + Y_j' \mid Y_{<j} + Y_{<j}') \;\ge\; H(Y_j + Y_j' \mid Y_{<j}, Y_{<j}').$$
By independence of $X$ and $X'$, the pairs $(Y_{<j}, Y_j)$ and $(Y_{<j}', Y_j')$ are independent. For any positive-probability realizations $y, y'$ of $Y_{<j}, Y_{<j}'$, the conditional bits $Y_j \mid (Y_{<j}=y)$ and $Y_j' \mid (Y_{<j}'=y')$ are independent binary random variables with entropies $a_j(y) := H(Y_j \mid Y_{<j}=y)$ and $a_j(y')$, so their XOR has entropy exactly $F(a_j(y), a_j(y'))$ (replacing a Bernoulli parameter $p$ by $1-p$ complements the XOR bit and preserves binary entropy). By Mrs. Gerber's Lemma (Wyner–Ziv 1973; Jog–Anantharam 2014, Lemma 2.1), $F : [0, 1]^2 \to [0, 1]$ is separately convex in each argument. Applying Jensen's inequality first over $Y_{<j}'$ and then over $Y_{<j}$, using $\mathbb{E}[a_j(Y_{<j})] = h_j$, yields
$$H(Y_j + Y_j' \mid Y_{<j}, Y_{<j}') = \mathbb{E}_{y, y'}\big[F(a_j(y), a_j(y'))\big] \;\ge\; F(h_j, h_j) = h_j + g(h_j).$$
Summing over $j = 1, \dots, n$ and subtracting $H(X) = \sum_{j=1}^n h_j$ proves $D(X) \ge \sum_{j=1}^n g(h_j)$.

For $W_k := \ker(\ell_1, \dots, \ell_k)$, we have $\dim W_k = n - k$ and $X \bmod W_k$ is in bijection with $(Y_1, \dots, Y_k)$, so $H(X \bmod W_k) = \sum_{j=1}^k h_j$. Using the standard projection identity $2 d[X; U_W] = \dim W + 2 H(X \bmod W) - H(X)$ gives
$$2 d[X; U_{W_k}] = (n - k) + 2 \sum_{j=1}^k h_j - \sum_{j=1}^n h_j = \sum_{j=1}^k h_j + \sum_{j=k+1}^n (1 - h_j).$$
Since $g$ is concave on $[0, 1]$ with $g(0) = g(1) = 0$ (proved in Jog–Anantharam 2014 Lemma 2.2 and `2026-12-03-codex-wave-entropic-doubling.md`), the chords from $0$ and $1$ to $\frac{1}{2}$ give $g(u) \ge 2 g(\frac{1}{2}) u$ for $u \in [0, \frac{1}{2}]$ and $g(u) \ge 2 g(\frac{1}{2})(1 - u)$ for $u \in [\frac{1}{2}, 1]$. Thus if $h_1, \dots, h_k \le \frac{1}{2} \le h_{k+1}, \dots, h_n$, then
$$D(X) \;\ge\; \sum_{j=1}^n g(h_j) \;\ge\; 2 g\!\left(\tfrac{1}{2}\right)\!\left(\sum_{j=1}^k h_j + \sum_{j=k+1}^n (1 - h_j)\right) = 4 g\!\left(\tfrac{1}{2}\right) d[X; U_{W_k}] = \frac{d[X; U_{W_k}]}{C_{\mathrm{Bern}}},$$
whence $m(X) \le d[X; U_{W_k}] \le C_{\mathrm{Bern}} D(X)$. Taking $k = n$ (so $W_n = \{0\}$) and noting $h_j \le H(\ell_j(X))$ gives the low-parity-entropy corollary. $\square$

---

### 2. Proof of Claim 2 (`[proved]`)

Recall $\psi(z) := z \log_2 z - \frac{z - 1}{\ln 2}$ for $z \ge 0$ (with $0 \log_2 0 = 0$, $\psi(0) = \frac{1}{\ln 2}$). Then $\psi(1) = 0$, $\psi'(z) = \log_2 z$, and $\psi''(z) = \frac{1}{z \ln 2} > 0$ on $(0, \infty)$.

**Step 1 (Pointwise soft-truncation inequality).** We claim that for every $M > 1$ and every $z \ge 0$,
$$\frac{(\min(z, M) - 1)^2}{K_M} + (\log_2 M) (z - M)_+ \;\le\; \psi(z), \qquad K_M := \frac{(M - 1)^2}{\psi(M)}. \tag{1}$$
- For $z \ge M$, (1) reads $\psi(M) + \psi'(M)(z - M) \le \psi(z)$, which holds by strict convexity of $\psi$.
- For $z \in [0, M]$, (1) reads $r(z) := \frac{(z - 1)^2}{\psi(z)} \le r(M) = K_M$ (with $r(1) := 2\ln 2$ and $r(0) = \ln 2$). We show $r$ is strictly increasing on $[0, \infty)$: for $z > 0$, $z \neq 1$,
  $$r'(z) = \frac{(z - 1) N(z)}{\psi(z)^2}, \qquad N(z) := 2\psi(z) - (z - 1)\log_2 z = (z + 1)\log_2 z - \frac{2(z - 1)}{\ln 2}.$$
  Differentiating gives $N'(z) = \log_2 z - \frac{z - 1}{z \ln 2}$ and $N''(z) = \frac{z - 1}{z^2 \ln 2}$. Thus $N'(1) = 0$ and $N''(z)$ has the sign of $z - 1$, so $N'(z) > 0$ for all $z \neq 1$. Since $N(1) = 0$, $N(z)$ has the sign of $z - 1$, hence $r'(z) > 0$ for all $z > 0$, $z \neq 1$. By continuity at $0$ and $1$, $r(z) \le r(M) = K_M$ for all $z \in [0, M]$.

**Step 2 (Soft-truncation decomposition and $\chi^2$ contraction).** Let $f(x) := 2^d P(x) \ge 0$ be the density of $P$ with respect to $U_d$, so $\mathbb{E}_{U_d}[f] = 1$ and $\mathbb{E}_{U_d}[\psi(f)] = \mathbb{E}_{U_d}[f \log_2 f] = \delta$. Decompose $f = f_1 + f_2$ where $f_1 := \min(f, M) \ge 0$ and $f_2 := (f - M)_+ \ge 0$, and set $\tau := \mathbb{E}_{U_d}[f_2] \in [0, 1)$. (Note $\tau < 1$, for $\tau = 1$ would force $\mathbb{E}_{U_d}[f_1] = 0$, hence $f_1 \equiv 0$ and $f \equiv 0$, contradicting $\mathbb{E}_{U_d}[f] = 1$.) Taking expectation of (1) under $U_d$ gives
$$\frac{1}{K_M} \mathbb{E}_{U_d}\big[(f_1 - 1)^2\big] + (\log_2 M) \tau \;\le\; \delta.$$
In particular $\tau \le \delta / \log_2 M$, and since $\mathbb{E}_{U_d}[f_1] = 1 - \tau$,
$$\mathbb{E}_{U_d}\big[(f_1 - (1 - \tau))^2\big] = \mathbb{E}_{U_d}\big[(f_1 - 1)^2\big] - \tau^2 \;\le\; K_M(\delta - \tau \log_2 M) - \tau^2.$$
Define probability distributions $P_1(x) := \frac{f_1(x)}{(1-\tau)2^d}$ and (when $\tau > 0$) $P_2(x) := \frac{f_2(x)}{\tau 2^d}$, so $P = (1 - \tau) P_1 + \tau P_2$. Then
$$\chi^2(P_1 \| U_d) = \frac{\mathbb{E}_{U_d}[(f_1 - (1-\tau))^2]}{(1 - \tau)^2} \;\le\; \frac{\big(K_M(\delta - \tau \log_2 M) - \tau^2\big)_+}{(1 - \tau)^2}.$$
By Parseval's identity on $\mathbb{F}_2^d$ and the Fourier bias bound $|\widehat{P}(\ell)| \le \rho$ for $\ell \neq 0$,
$$\chi^2(P_1 * P \| U_d) = \sum_{\ell \neq 0} \widehat{P_1}(\ell)^2 \widehat{P}(\ell)^2 \;\le\; \rho^2 \sum_{\ell \neq 0} \widehat{P_1}(\ell)^2 = \rho^2 \chi^2(P_1 \| U_d).$$
By Jensen's inequality on $\log_2$, $D_2(Q \| U_d) = \mathbb{E}_Q[\log_2(Q/U_d)] \le \log_2 \mathbb{E}_Q[Q/U_d] = \log_2(1 + \chi^2(Q \| U_d))$. By convexity of $Q \mapsto D_2(Q \| U_d)$ and translation invariance of $U_d$ (giving $D_2(P_2 * P \| U_d) \le D_2(P \| U_d) = \delta$),
$$D_2(P * P \| U_d) \;\le\; (1 - \tau) D_2(P_1 * P \| U_d) + \tau D_2(P_2 * P \| U_d) \;\le\; (1 - \tau) \log_2\!\big(1 + \rho^2 \chi^2(P_1 \| U_d)\big) + \tau \delta,$$
which yields $D_2(P * P \| U_d) \le \Phi_M(\delta, \rho)$ (including $\tau = 0$).

**Step 3 (Closed-form AM–GM bound and global convexity in $1/\delta$).** Fix $M > 1$ with $\delta < L := \log_2 M$ and $u_0 \ge 0$ with $\alpha < L$. Concavity of $u \mapsto \log_2(1 + u)$ gives $\log_2(1 + u) \le \alpha + \beta u$ for all $u \ge 0$, where $\beta = \frac{1}{(1+u_0)\ln 2}$ and $\alpha = \log_2(1+u_0) - u_0 \beta \ge 0$. Dropping $-\tau^2 \le 0$ inside $\Phi_M$ and substituting $t := 1 - \tau \in [1 - \delta/L, 1]$ yields
$$(1 - \tau) \log_2\!\left(1 + \frac{c(\delta - L\tau)}{(1-\tau)^2}\right) + \tau \delta \;\le\; \alpha t + \delta(1 - t) + \frac{\beta c(\delta - L(1 - t))}{t} = \delta + \beta c L + (\alpha - \delta) t - \frac{B}{t},$$
where $c = \rho^2 K_M$ and $B = \beta c(L - \delta) > 0$. As a function of $t \in (0, 1]$, $h(t) := (\alpha - \delta) t - B/t$ satisfies $h''(t) = -2B/t^3 < 0$ (strictly concave) and $h'(1) = \alpha - \delta + B$.
- If $\delta > \delta_{\mathrm{tr}} := \frac{\alpha + \beta c L}{1 + \beta c}$, then since $\alpha < L$ we have $\delta > \delta_{\mathrm{tr}} > \alpha$ and $h'(1) = \alpha - \delta + \beta c(L - \delta) < 0$, so the unique maximizer $t_* = \sqrt{B / (\delta - \alpha)}$ lies in $(0, 1)$, giving $\max_{t \in (0, 1]} h(t) = -2\sqrt{(\delta - \alpha) B}$.
- If $\delta \le \delta_{\mathrm{tr}}$, then $h'(1) \ge 0$, so $h$ is increasing on $(0, 1]$ and attains its maximum at $t = 1$ ($\tau = 0$), giving $\alpha + \beta c \delta$.

This proves $\Phi_M(\delta, \rho) \le \Psi_{M, u_0}(\delta, \rho)$. Finally, set $y := 1/\delta \in (1/L, \infty)$ and $G(y) := y\, \Psi_{M, u_0}(1/y, \rho)$, with transition point $y_{\mathrm{tr}} := 1/\delta_{\mathrm{tr}} = \frac{1 + \beta c}{\alpha + \beta c L} > 1/L$. Then:
- For $y \ge y_{\mathrm{tr}}$: $G(y) = \alpha y + \beta c$ (linear, with $G'(y) = \alpha$).
- For $1/L < y < y_{\mathrm{tr}}$: $G(y) = 1 + \beta c L y - 2\sqrt{\beta c\, q(y)}$, where $q(y) := (1 - \alpha y)(L y - 1) > 0$. Since $q''(y) = -2\alpha L \le 0$, $\sqrt{q}$ is concave ($(\sqrt{q})'' = \frac{2q q'' - (q')^2}{4 q^{3/2}} \le 0$), so $G''(y) = -2\sqrt{\beta c}(\sqrt{q})'' \ge 0$.
- At $y = y_{\mathrm{tr}}$, direct substitution gives $q(y_{\mathrm{tr}}) = \frac{\beta c (L - \alpha)^2}{(\alpha + \beta c L)^2}$, confirming $G(y_{\mathrm{tr}}^-) = \alpha y_{\mathrm{tr}} + \beta c = G(y_{\mathrm{tr}}^+)$ and $G'(y_{\mathrm{tr}}^-) = \alpha = G'(y_{\mathrm{tr}}^+)$.

Hence $G \in C^1(1/L, \infty)$ is globally convex, so its maximum on any closed interval $[1/\delta_2, 1/\delta_1] \subset (1/L, \infty)$ is attained at an endpoint $\delta_1$ or $\delta_2$ (and on $(0, \delta_1]$ when $u_0 = 0$, $\alpha = 0$ gives $\lim_{\delta \to 0^+} \Psi_{M, 0}(\delta, \rho)/\delta = \beta c$, so the supremum is $\max(\beta c, G(1/\delta_1))$). $\square$

---

### 3. Proof of Claim 3 (`[proved]`)

Let $V \le G = \mathbb{F}_2^n$ be a minimizing subspace for $m(X)$, pick a linear complement to $V$, and write $X = (Q, Z)$ with $Q = X \bmod V$, $s = H(Q)$, and $\delta = \dim V - H(Z \mid Q)$, so $2m(X) = s + \delta$. Since $H(X + X') = H(Q + Q') + H(Z + Z' \mid Q + Q') \ge H(Q + Q') + H(Z + Z' \mid Q, Q')$, we have the additive decomposition
$$D(X) \;\ge\; D(Q) + D_{\mathrm{fib}}, \qquad D_{\mathrm{fib}} := H(Z + Z' \mid Q, Q') - H(Z \mid Q). \tag{2}$$
We verify $D(X) \ge \frac{1}{4}(s + \delta) = \frac{1}{2} m(X)$ in all three cases covering $\max(s, \delta) \le 1$, $\min(s, \delta) \le \frac{1}{2}$. All numerical comparisons below are certified in exact rational interval arithmetic by `code/verify_flag_soft_truncation.py`.

#### Case 1: $s \le \frac{1}{2}$ and $\delta \le \frac{1}{2}$.
Applying Claim 1 to any flag through $V$ (or Jog–Anantharam as in `2026-12-03-codex-wave-entropic-doubling.md`, Claim 1) gives $D(X) \ge g(s) + g(1 - \delta) \ge 2 g(\frac{1}{2})(s + \delta) > \frac{1}{4}(s + \delta)$ since $g(\frac{1}{2}) > \frac{1}{8}$. (In fact $m(X) \le C_{\mathrm{Bern}} D(X)$.)

#### Case 2: $s \in (\frac{1}{2}, 1]$ and $\delta \in [0, \frac{1}{2}]$.
First, on the fiber, $\delta \le \frac{1}{2}$ gives $D_{\mathrm{fib}} \ge g(1 - \delta) \ge 2 g(\frac{1}{2}) \delta > \frac{1}{4}\delta$ (by Flag Mrs. Gerber on $Z \mid Q$ in any basis of $V^*$: every conditional step entropy $h_j$ satisfies $1 - h_j \le \delta \le \frac{1}{2}$, so $h_j \ge \frac{1}{2}$ and $\sum g(h_j) \ge 2 g(\frac{1}{2}) \delta$). Thus it suffices to prove the standalone quotient bound $D(Q) \ge \frac{1}{4} s$.

Because $V$ minimizes $d[X; U_W]$, for every 1-dimensional subspace $L \le G/V$ (lifting to $V' = \pi_V^{-1}(L)$ of dimension $\dim V + 1$), $d[X; U_{V'}] \ge d[X; U_V]$ simplifies to
$$H(Q \mid Q \bmod L) = H(Q) - H(Q \bmod L) \;\le\; \frac{1}{2} \qquad \forall \text{ lines } L \le G/V. \tag{3}$$
- **Subcase 2a ($\max_{\ell \neq 0} H(\ell(Q)) \le \frac{1}{2}$):** By Claim 1 (with $k = \dim(G/V)$), $D(Q) \ge 2 g(\frac{1}{2}) s > \frac{1}{4} s$.
- **Subcase 2b ($\exists \ell_1 \in (G/V)^*$ with $a := H(\ell_1(Q)) \in (\frac{1}{2}, 1]$):** Extend $\ell_1$ to any basis $\ell_1, \dots, \ell_r$ of $(G/V)^*$, and put $b := H(Q \mid \ell_1(Q)) = s - a \le 1 - a < \frac{1}{2}$. Since $\sum_{j=2}^r h_j = b < \frac{1}{2}$, each $h_j \le b < \frac{1}{2}$, so Claim 1 gives
  $$D(Q) \;\ge\; g(a) + \sum_{j=2}^r g(h_j) \;\ge\; g(a) + 2 g\!\left(\tfrac{1}{2}\right) b. \tag{4}$$
  (Notice this uses only 1-bit Mrs. Gerber's Lemma, not Jog–Anantharam.)
  - If $a \le \frac{11}{16}$, concavity of $g$ on $[0, \frac{11}{16}]$ with $g(0) = 0$ and the certified bound $g(\frac{11}{16}) > \frac{11}{64}$ give $g(a) > \frac{1}{4} a$, so (4) yields $D(Q) > \frac{1}{4}(a + b) = \frac{1}{4} s$.
  - Assume $a > \frac{11}{16}$. Write $q := h_2^{-1}(a) \in (\frac{9}{50}, \frac{1}{2}]$ (since $h_2(\frac{9}{50}) < \frac{11}{16}$). By flipping $\ell_1$ if needed, let $B := \ell_1(Q) \sim \mathrm{Bern}(q)$, and set $b_0 := H(Q \mid B = 0)$, $b_1 := H(Q \mid B = 1)$, so $(1 - q) b_0 + q b_1 = b \le 1 - h_2(q)$. Let $x_0, x_1$ be maximum-probability atoms of $Q \mid (B = 0)$ and $Q \mid (B = 1)$, with unconditional masses $p_0 \ge (1 - q) 2^{-b_0}$ and $p_1 \ge q 2^{-b_1}$ (using $H(Y) \ge -\log_2 \max_y \mathbb{P}(Y = y)$). Since $\ell_1(x_0) = 0 \neq 1 = \ell_1(x_1)$, the line $L := \{0, x_0 + x_1\}$ pairs $x_0$ and $x_1$ in a single coset, so (3) implies
    $$f(p_0, p_1) \;:=\; (p_0 + p_1) h_2\!\left(\frac{p_1}{p_0 + p_1}\right) \;\le\; H(Q \mid Q \bmod L) \;\le\; \frac{1}{2}.$$
    Because $\partial_x f(x, y) = \log_2(1 + y/x) > 0$ and $\partial_y f(x, y) = \log_2(1 + x/y) > 0$, $f$ is strictly increasing in both arguments, giving $f\big((1-q) 2^{-b_0}, \, q 2^{-b_1}\big) \le \frac{1}{2}$.

    We now minimize $t \mapsto f\big((1-q) 2^{-(b - q t)/(1-q)}, \, q 2^{-t}\big)$ over $t = b_1 \in [0, b/q]$. Setting $x(t) := (1-q) 2^{-b_0(t)}$, $y(t) := q 2^{-t}$, and $u(t) := y(t)/x(t)$, we first note $u(t) \le u(0) \le 1$: indeed $b_0(0) = \frac{b}{1-q} \le \frac{1 - h_2(q)}{1 - q}$, and
    $$\log_2 \frac{x(0)}{y(0)} \;\ge\; \log_2(1 - q) - \frac{1 - h_2(q)}{1 - q} - \log_2 q = \frac{-1 - \log_2 q}{1 - q} \;\ge\; 0 \qquad \text{for } q \le \tfrac{1}{2}$$
    (the $(1 - q)\log_2(1 - q)$ terms cancel identically!). Differentiating along $t$ gives
    $$\frac{1}{x(t)\ln 2} \frac{d}{dt} f(x(t), y(t)) = \frac{q}{1 - q}\log_2(1 + u) - u \log_2\!\left(1 + \frac{1}{u}\right) \;\le\; \log_2(1 + u) - u \log_2\!\left(1 + \frac{1}{u}\right) \;\le\; 0,$$
    where the last inequality holds for all $u \in (0, 1]$ because $\phi(u) := u \ln(1 + 1/u) - \ln(1 + u)$ satisfies $\phi''(u) = \frac{u - 1}{u(1+u)^2} \le 0$ and $\phi(0^+) = \phi(1) = 0$. Therefore the minimum is attained at $t = b/q$ ($b_0 = 0$), proving
    $$f\big(1 - q, \; q \cdot 2^{-b/q}\big) \;\le\; \frac{1}{2}. \tag{5}$$
    Since $b \le 1 - h_2(q)$, (5) implies $f(1 - q, y(q)) \le \frac{1}{2}$ where $y(q) := q \cdot 2^{-(1 - h_2(q))/q}$. Because $\frac{d}{dq}\log_2 y(q) = \frac{1 + \log_2(1 - q) + q/\ln 2}{q^2} > 0$ on $(0, \frac{1}{2}]$ (its numerator decreases from $1$ at $q = 0$ to $\frac{1}{2\ln 2} > 0$ at $q = \frac{1}{2}$), $y(q)$ is strictly increasing while $1 - q$ is strictly decreasing. On each of the 8 subintervals $[q_{\mathrm{lo}}, q_{\mathrm{hi}}]$ partitioning $[\frac{23}{100}, \frac{1}{2}]$, `verify_flag_soft_truncation.py` certifies $f(1 - q_{\mathrm{hi}}, y(q_{\mathrm{lo}})) > \frac{1}{2}$, which rigorously excludes $q \ge \frac{23}{100}$.

    Thus $q \in (\frac{9}{50}, \frac{23}{100}]$. On any subinterval $[q_{\mathrm{lo}}, q_{\mathrm{hi}}]$ of $[\frac{9}{50}, \frac{23}{100}]$, $q \mapsto q \cdot 2^{-b/q}$ is increasing in $q$ for $b \ge 0$, so any rational $b_i$ satisfying $f(1 - q_{\mathrm{hi}}, q_{\mathrm{lo}} 2^{-b_i/q_{\mathrm{lo}}}) > \frac{1}{2}$ forces $b > b_i$ by (5). Moreover, certifying $g(\frac{1}{2}) > g(\frac{2}{3})$ implies by concavity of $g$ that $g$ (and hence $z \mapsto g(z) - \frac{1}{4} z$) is strictly decreasing on $[\frac{2}{3}, 1] \supset [h_2(\frac{9}{50}), 1]$. On all 4 subintervals partitioning $[\frac{9}{50}, \frac{23}{100}]$, `verify_flag_soft_truncation.py` certifies both $f(1 - q_{\mathrm{hi}}, q_{\mathrm{lo}} 2^{-b_i/q_{\mathrm{lo}}}) > \frac{1}{2}$ and $g(h_2(q_{\mathrm{hi}})) - \frac{1}{4} h_2(q_{\mathrm{hi}}) + (2 g(\frac{1}{2}) - \frac{1}{4}) b_i > 0$. By (4), $D(Q) > \frac{1}{4}(a + b) = \frac{1}{4} s$.

#### Case 3: $s \in [0, \frac{1}{2}]$ and $\delta \in (\frac{1}{2}, 1]$.
Let $d := \dim V$. Minimality of $V$ tested against every hyperplane $\ker \ell \subset V$ ($\ell \in V^* \setminus \{0\}$) yields
$$H(\ell(Z) \mid Q) \;\ge\; \frac{1}{2} \qquad \forall \ell \in V^* \setminus \{0\}. \tag{6}$$
In particular $d \ge 2$ (if $d = 1$, the unique nonzero $\ell$ has $H(\ell(Z) \mid Q) = 1 - \delta < \frac{1}{2}$, impossible). Let $a := \min_{\ell \in V^* \setminus \{0\}} H(\ell(Z) \mid Q) \in [\frac{1}{2}, 1]$, and split at $a_* := \frac{33}{40}$.

- **Branch 3a ($a \le \frac{33}{40}$):** Choose $\ell_1 \in V^* \setminus \{0\}$ attaining $H(\ell_1(Z) \mid Q) = a$. Conditioned on $(Q, Q') = (u, v)$, Jog–Anantharam's fixed-fiber inequality (Jog–Anantharam 2014, Lemma 5.1 and Theorem 5.1) along $\ker \ell_1 \subset V$ gives
  $$H(Z_u + Z_v') \;\ge\; F_1\big(H(\ell_1(Z_u)), H(\ell_1(Z_v'))\big) + F_{d-1}\big(H(Z_u \mid \ell_1(Z_u)), H(Z_v' \mid \ell_1(Z_v'))\big).$$
  Taking expectation over independent $(Q, Q')$ and applying separate Jensen twice to both $F_1$ and $F_{d-1}$ yields
  $$D_{\mathrm{fib}} \;\ge\; g(a) + g(\{d - \delta - a\}) = g(a) + g(2 - \delta - a),$$
  since $\delta \in (\frac{1}{2}, 1]$ and $a \in [\frac{1}{2}, 1]$ place $d - \delta - a = (d - 2) + (2 - \delta - a) \in [d - 2, d - 1]$ (with $g(0) = 0$ at the integer endpoint $a = \delta = 1$). Because $(a, \delta) \mapsto g(a) + g(2 - \delta - a) - \frac{1}{4}\delta$ is jointly concave on the rectangle $[\frac{1}{2}, \frac{33}{40}] \times [\frac{1}{2}, 1]$, its minimum is attained at one of the four corners; `verify_flag_soft_truncation.py` certifies strict positivity at all four corners (worst corner $(\frac{33}{40}, 1)$: $g(\frac{33}{40}) + g(\frac{7}{40}) > 0.2514 > \frac{1}{4}$). Adding $D(Q) \ge g(s) \ge 2 g(\frac{1}{2}) s > \frac{1}{4} s$ yields $D(X) > \frac{1}{4}(s + \delta)$.

- **Branch 3b ($a \ge \frac{33}{40}$):** Since $s = H(Q) \le \frac{1}{2}$, a most probable atom of $Q$ (translated to $0 \in G/V$) has mass $1 - p$ with $h_2(p) \le s \le \frac{1}{2}$, so $p \in [0, p_*] \subset [0, \frac{1101}{10000}]$. By concavity of $h_2$ on $[0, p_*]$, $s \ge h_2(p) \ge \frac{1}{2 p_*} p$, so the quotient doubling provides a surplus
  $$D(Q) - \frac{1}{4} s \;\ge\; \left(2 g\!\left(\tfrac{1}{2}\right) - \frac{1}{4}\right) s \;\ge\; \gamma\, p \;>\; \frac{4}{5}\, p, \qquad \gamma := \frac{2 g(1/2) - 1/4}{2 p_*} > 0.8046 > \frac{4}{5}. \tag{7}$$
  Write $p_u := \mathbb{P}(Q = u)$, $P_u$ for the conditional law of $Z \mid (Q = u)$ on $V$, $\delta_u := D_2(P_u \| U_V)$, $x := (1 - p)\delta_0$, and $y := \sum_{u \neq 0} p_u \delta_u$, so $x + y = \delta \le 1$ and $\delta_0 \le \frac{1}{1 - p}$. For every $\ell \in V^* \setminus \{0\}$, $a \le H(\ell(Z) \mid Q) \le (1 - p) H(\ell(Z_0)) + p$ gives $H(\ell(Z_0)) \ge \frac{a - p}{1 - p} \ge \frac{33/40 - p}{1 - p} =: a_0(p)$, hence
  $$\rho_0 := \max_{\ell \neq 0} |\widehat{P_0}(\ell)| \;\le\; \rho_{\mathrm{hi}}(p) := 1 - 2 h_2^{-1}(a_0(p)).$$
  For the post-convolution fiber deficit $\mathbb{E}_{Q, Q'}[D_2(P_Q * P_{Q'} \| U_V)]$:
  - On $(0, 0)$ (weight $(1 - p)^2$): Claim 2 gives $D_2(P_0 * P_0 \| U_V) \le \theta(p)\, \delta_0$, where $\theta(p) := \sup_{\delta_0 \in (0, 1/(1-p)]} \min_{(M, u_0)} \Psi_{M, u_0}(\delta_0, \rho_{\mathrm{hi}}(p)) / \delta_0$.
  - On $(0, u)$ and $(u, 0)$ ($u \neq 0$): data processing gives $D_2(P_0 * P_u \| U_V) \le \min(\delta_0, \delta_u)$, so summing over $u \neq 0$ contributes at most $2(1 - p)\min(p \delta_0, y) = 2(1 - p)\min(\frac{p}{1 - p} x, y)$.
  - On $(u, v)$ ($u, v \neq 0$): $D_2(P_u * P_v \| U_V) \le \frac{1}{2}(\delta_u + \delta_v)$ sums to at most $p y$.

  Now apply the linear bound $\min(A, B) \le \lambda A + (1 - \lambda) B$ with $1 - \lambda := \frac{3/4 - p}{2(1 - p)} \in (0, 1)$ and $\lambda = \frac{5/4 - p}{2(1 - p)} \in (0, 1)$ (valid for $p < \frac{3}{4}$):
  $$2(1 - p) \min\!\left(\frac{p}{1 - p} x, \, y\right) \;\le\; \left(\frac{5}{4} - p\right)\frac{p}{1 - p}\, x \;+\; \left(\frac{3}{4} - p\right) y.$$
  Substituting into $D_{\mathrm{fib}} - \frac{1}{4}\delta = \frac{3}{4}(x + y) - \mathbb{E}[D_2]$ cancels the $y$-term identically! Adding the surplus (7) and using $\frac{4}{5} p \ge \frac{4}{5} p x$ (since $x \le \delta \le 1$) gives
  $$D(X) - \frac{1}{4}(s + \delta) \;\ge\; \left[\frac{3}{4} - (1 - p)\theta(p) - \left(\frac{(5/4 - p)p}{1 - p} - \frac{4}{5} p\right)\right] x.$$
  (If $x = 0$, the bound is trivially $\ge 0$, and strictly positive since $y = \delta > 0$ gives $(\frac{3}{4} - p)y > 0$ before cancelling.)
  Let $f_p(p) := \frac{(5/4 - p)p}{1 - p} - \frac{4}{5} p = \frac{1}{5} p + \frac{p}{4(1 - p)}$, which is strictly increasing on $[0, 1)$. Likewise $\rho_{\mathrm{hi}}(p)$ and $1/(1 - p)$ are increasing in $p$, so $\theta(p)$ is increasing in $p$. Partitioning $[0, \frac{1101}{10000}]$ into 6 intervals $[p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ and covering $(0, \frac{1}{1 - p_{\mathrm{hi}}}]$ by the four intervals $(0, 0.35]$ with $(M, u_0) = (2, 0)$, $[0.35, 0.55]$ with $(2, \frac{1}{4})$, $[0.55, 0.78]$ with $(3, \frac{2}{5})$, and $[0.78, \frac{1}{1 - p_{\mathrm{hi}}}]$ with $(4, \frac{3}{5})$, global convexity in $1/\delta_0$ (Claim 2) implies $\theta(p_{\mathrm{hi}})$ is bounded above by the maximum of the endpoint values alone. `verify_flag_soft_truncation.py` certifies $\frac{3}{4} - (1 - p_{\mathrm{lo}})\theta_{\mathrm{hi}} - f_p(p_{\mathrm{hi}}) > 0$ on all 6 intervals. Thus $D(X) > \frac{1}{4}(s + \delta)$ in Case 3 as well.

#### Corollaries (a)–(c).
- **(a)** If $m(X) \le \frac{1}{2}$, then $s + \delta = 2m(X) \le 1$, which implies $\max(s, \delta) \le 1$ and $\min(s, \delta) \le \frac{1}{2}$.
- **(b)** By GGMT 2025 Theorem 1.8 ($2m(X) \le 11 D(X)$), Liao 2024 Theorem 4 ($2m(X) \le 10 D(X)$), or `2026-11-27-gemini-4-neon.md` Claim 2 ($2m(X) \le (6+\sqrt{15}) D(X)$), the respective hypotheses imply $2m(X) \le 1$, whence (a) gives $m(X) \le 2 D(X)$.
- **(c)** If $H(X) \le 1$, then $2m(X) \le 2 d[X; U_0] = H(X) \le 1$; moreover, at a minimizing $V$, either $V = \{0\}$ (so $\delta = 0$, $s = H(X) \le 1$, handled by Case 1 or Case 2 using only 1-bit Mrs. Gerber's Lemma!) or $\dim V \ge 1$ (if $\dim V = 1$, $s + 1 - \delta = H(X) \le 1$ and $s + \delta \le H(X) \le 1$ give $s \le \delta \le \frac{1}{2}$, Case 1; if $\dim V \ge 2$, $2m(X) \le H(X) \le 1$ and $\dim V - \delta \le H(X) \le 1$ force $\delta \ge \dim V - 1 \ge 1$, impossible unless $\dim V = 2$, $s = 0$, $\delta = 1$, $H(X) = 1$, where $V$ cannot be minimal since $2 d[X; U_V] = 1 = 2 d[X; U_0]$, so choosing $V = \{0\}$ suffices and avoids Case 3 entirely!). Thus $H(X) \le 1$ requires only 1-bit Mrs. Gerber's Lemma. For $n - H(X) \le 1$, $2m(X) \le 2 d[X; U_G] = n - H(X) \le 1$, so (a) applies. $\square$

---

### 4. Proof of Claim 4 (`[proved]`)

Any distribution supported on at most $3$ points in $\mathbb{F}_2^n$ lies in a 2-dimensional affine subspace, so it reduces to $\mathbb{F}_2^2$ (note: for $X$ supported in an affine subspace $W$, any minimizing subspace $H$ can be intersected with $W$ without increasing $d[X; U_H]$).

On $\mathbb{F}_2^2$, after translating the mode to $0$ and applying $\mathrm{GL}(2, \mathbb{F}_2) \cong S_3$ to permute the three nonzero elements, we may assume $p_0 \ge p_1 \ge p_2 \ge p_3 \ge 0$. Set $s := p_0 + p_1 \in [\frac{1}{2}, 1]$. For the three 1-dimensional lines $L_i = \{0, i\}$, $(p_0 + p_1) - \frac{1}{2} \ge |(p_0 + p_2) - \frac{1}{2}| \ge |(p_0 + p_3) - \frac{1}{2}|$, so $h_2(p_0 + p_1) \le h_2(p_0 + p_2) \le h_2(p_0 + p_3)$ and $L_1$ is always an optimal line. Setting $a := h_2(s) \in [0, 1]$ and $b := H(X \mid X \bmod L_1) = s h_2(p_1/s) + (1 - s) h_2(p_3/(1 - s)) \in [0, 1]$, we have $H(X) = a + b$ and
$$2 m(X) = \min\big(a + b, \; 1 + a - b, \; 2 - a - b\big).$$
By Claim 1 along the flag $\mathbb{F}_2^2 \supset L_1 \supset \{0\}$, $D(X) \ge g(a) + g(b)$.

- **If $a \le \frac{1}{2}$ or $b \ge \frac{1}{2}$:** Direct case check shows $2 m(X) = \min(a, 1-a) + \min(b, 1-b)$. By concavity of $g$, $D(X) \ge g(a) + g(b) \ge 2 g(\frac{1}{2})\big(\min(a, 1-a) + \min(b, 1-b)\big) = \frac{m(X)}{C_{\mathrm{Bern}}}$, giving $m(X) \le C_{\mathrm{Bern}} D(X)$.
- **If $a > \frac{1}{2}$ and $b < \frac{1}{2}$:** Then $s \in [\frac{1}{2}, 1 - p_*)$ and $2 m(X) = \min(a + b, 2 - a - b) \le \min(a + b, 1)$. Fix $s$. Since $p_1 \ge p_2 = 1 - s - p_3$ and $p_1 \le s/2$ (as $p_0 \ge p_1$), minimizing $b$ at fixed $(s, p_3)$ sets $p_1 = \max(p_2, \text{feasible}) = 1 - s - p_3$ when $1 - s - p_3 \le s/2$ (i.e. $p_3 \ge 1 - \frac{3}{2} s$), and $p_1 = s/2$ otherwise (which already gives $b \ge s h_2(\frac{1}{2}) = s \ge \frac{1}{2}$!). Thus $b < \frac{1}{2}$ forces $p_3 \in [\max(0, 1 - \frac{3}{2}s), \frac{1-s}{2}]$ with $b \ge \tilde{b}(s, p_3) := s h_2\!\left(\frac{1-s-p_3}{s}\right) + (1-s) h_2\!\left(\frac{p_3}{1-s}\right)$. Since $\tilde{b}(s, p_3)$ is concave in $p_3$, its minimum is attained at an endpoint:
  - If $s \in [\frac{1}{2}, \frac{2}{3}]$: at $p_3 = 1 - \frac{3}{2} s$, $\tilde{b} \ge s \ge \frac{1}{2}$; at $p_3 = \frac{1-s}{2}$, $\tilde{b} = \beta_2(s) := s h_2(\frac{1-s}{2s}) + (1-s) \ge \frac{2}{3} h_2(\frac{1}{4}) + \frac{1}{3} > \frac{1}{2}$ (since $\beta_2$ is strictly decreasing on $[\frac{1}{2}, 1]$, see below). Hence $s > \frac{2}{3}$.
  - For $s \in (\frac{2}{3}, 1 - p_*)$: $b \ge \min(\beta_1(s), \beta_2(s))$ where $\beta_1(s) := s h_2(\frac{1-s}{s})$ and $\beta_2(s) := s h_2(\frac{1-s}{2s}) + (1-s)$. Direct differentiation gives $\beta_1'(s) = \log_2 \frac{s(1-s)}{(2s-1)^2}$, which has unique root $s_1 = \frac{5+\sqrt{5}}{10} \approx 0.7236$ on $(\frac{2}{3}, 1)$, so $\beta_1$ is unimodal on $[\frac{2}{3}, \frac{21}{25}]$ with $\beta_1(\frac{2}{3}) = \frac{2}{3} > \frac{1}{2}$ and strictly decreasing on $[\frac{21}{25}, 1)$. Likewise $\beta_2'(s) = \frac{1}{2}\log_2 \frac{4 s^2(1-s)}{(3s-1)^3} < 0$ for all $s \ge \frac{2}{3}$, since with $t := 3s - 1 \ge 1$,
    $$(3s - 1)^3 - 4 s^2(1 - s) = \frac{31 t^3 - 4 t^2 - 12 t - 8}{27} = \frac{7 t^3 + 4 t^2(t-1) + 12 t(t^2-1) + 8(t^3-1)}{27} \ge \frac{7}{27} > 0.$$
  `verify_flag_soft_truncation.py` certifies $\beta_1(\frac{21}{25}) > \frac{1}{2}$ and $\beta_2(\frac{21}{25}) > \frac{1}{2}$, so $b < \frac{1}{2}$ forces $s \in (\frac{21}{25}, 1 - p_*) \subset (\frac{21}{25}, \frac{89}{100})$, where $a(s) = h_2(s)$, $\beta_1(s)$, and $\beta_2(s)$ are all strictly decreasing. Partitioning $[\frac{21}{25}, \frac{89}{100}]$ into 3 subintervals and using only concavity of $g$ on $[0, 1]$ (checking the boundary endpoints for $a + b \le 1$ and $a + b \ge 1$), `verify_flag_soft_truncation.py` certifies $g(a) + g(b) > \frac{5}{12} \min(a + b, 1) \ge \frac{5}{12} \cdot 2 m(X)$, proving $m(X) \le \frac{6}{5} D(X)$. $\square$

## Verification

All analytical inequalities and numerical sanity checks are verified by `attempts/entropic-doubling-constant/code/verify_flag_soft_truncation.py` (run with `python3`, exit code `0`):

1. **Part A — Exact rational interval arithmetic (`fractions.Fraction` only, zero `float`):**
   - Certified $p_* \in (0.1100, 0.1101)$, $g(\frac{1}{2}) > \frac{1}{8}$, $2 g(\frac{1}{2}) > 0.427$, $\gamma > \frac{4}{5}$, $g(\frac{11}{16}) > \frac{11}{64}$, $g(\frac{1}{2}) > g(\frac{2}{3})$, and $\frac{2}{3} < h_2(\frac{9}{50}) < \frac{11}{16}$.
   - Certified all 8 exclusion intervals on $[\frac{23}{100}, \frac{1}{2}]$ and all 4 positivity intervals on $[\frac{9}{50}, \frac{23}{100}]$ for Case 2.
   - Certified all 4 corners for Case 3 Branch 1 ($a \le \frac{33}{40}$) and all 6 intervals of $p \in [0, \frac{1101}{10000}]$ (via exact convex endpoint evaluation of $\Psi_{M, u_0}$) for Case 3 Branch 2 ($a \ge \frac{33}{40}$), with strictly positive margins $+0.00183$ to $+0.03357$.
   - Certified $\beta_1(\frac{21}{25}), \beta_2(\frac{21}{25}) > \frac{1}{2}$ and all 3 corner intervals on $[\frac{21}{25}, \frac{89}{100}]$ for Claim 4 ($m(X) \le \frac{6}{5} D(X)$ on $\mathbb{F}_2^2$).
2. **Part B — Independent finite-distribution sanity checks (`numpy`, seed `20261206`):**
   - Claim 1 (Flag Mrs. Gerber): 360 random distributions and random bases across $n \in \{2, 3, 4\}$; maximum violation $-4.77 \times 10^{-12} < 0$.
   - Claim 2 (Soft-Truncation AM–GM bound): 1,664 checks across $d \in \{2, 3, 4, 5\}$ (Dirichlet, spikes, sparse sets, and bent-function graphs); maximum violation $-9.72 \times 10^{-6} < 0$.
   - Claim 3 ($n = 3$, $m \le \frac{1}{2}$ or $H \le 1$): 728 random laws; max $m/D = 1.1405 \le 2$.
   - Claim 4 ($\mathbb{F}_2^2$): 5,000 random laws; max $m/D = 1.1679 \le \frac{6}{5}$.

Note: These partial results establish the conjectured factor $2$ on explicit dimension-free regimes, not for unrestricted $X$, so the frozen Lean statement `InfoTheory.Problems.EntropicDoublingConstant.Statement` remains open.

## Dead Ends

1. **Flag Mrs. Gerber alone in Case 3 ($\delta \in (\frac{1}{2}, 1]$):** We first tried using Flag Mrs. Gerber to prove $D(Z) \ge \frac{1}{4}\delta$ whenever $\delta = d - H(Z) \in (\frac{1}{2}, 1]$ and $\min_{\ell \neq 0} H(\ell(Z)) \ge \frac{1}{2}$. **Obstruction:** The uniform distribution on the graph of a bent function $Z = (U, \beta(U))$ in $\mathbb{F}_2^{2k+1}$ has $\delta = 1$, $m(Z) = \frac{1}{2}$, and $H(\ell(Z)) = 1 - \Theta(4^{-k}) > \frac{1}{2}$ for all $\ell \neq 0$, yet for any basis of $(\mathbb{F}_2^{2k+1})^*$, $2k$ conditional entropies are $1 - O(4^{-k})$ and the last is $0$, so $\sum_j g(h_j) = O(k 4^{-k}) \to 0$ even though $D(Z) = 1 - 2^{-2k} \to 1$. This forced us to introduce the Soft-Truncation Fourier KL Contraction Lemma (Claim 2).
2. **Conjectural linear Fourier KL contraction $D_2(P * P \| U_d) \le \rho(P)\, D_2(P \| U_d)$:** Random sampling on $d \le 6$ initially never violated $D_2(P * P \| U_d) \le \rho(P) D_2(P \| U_d)$. **Counterexample:** Take $P = \epsilon \delta_0 + (1 - \epsilon) U_{\mathrm{bent}}$ on $\mathbb{F}_2^{2k+1}$ with $2^{-k} \ll \epsilon \ll \frac{1}{k}$. Then $\rho(P) = \epsilon + O(2^{-k})$, $D_2(P \| U_d) = 1 + O(\epsilon k)$, while $P * P$ puts weight $2\epsilon(1 - \epsilon)$ on $U_{\mathrm{bent}}$, giving $D_2(P * P \| U_d) \ge 2\epsilon(1 - \epsilon) \approx 2\rho(P) D_2(P \| U_d)$. Hence a linear bound with constant $1$ fails by at least a factor of $2$, motivating our $\psi$-based soft truncation instead.
3. **Hard truncation $f \mathbf{1}_{f \le M}$ in Case 3:** Hard truncation (as in `2026-12-04-codex-scheduled.md`, eq. (3)) left a gap on $\rho \in [0.45, 0.48]$ where neither single-hyperplane Jog–Anantharam nor hard truncation reached $D(P)/\delta \ge \frac{1}{4}$. Replacing hard truncation with soft truncation $f = \min(f, M) + (f - M)_+$ eliminated the jump penalty at $f = M^+$ and closed the gap with a wide overlap ($\rho \in [0.50, 0.65]$).
4. **Extending Case 3 to Quadrant IV ($s \in (\frac{1}{2}, 1], \delta \in (\frac{1}{2}, 1]$) with only the elementary $D(Q) \ge \frac{1}{4} s$ bound:** In Quadrant IV, $p = 1 - \max_a \mathbb{P}(Q = a)$ can reach $\approx 0.227$ (still bounded away from $\frac{1}{2}$ by the line minimality condition), and plugging only $D(Q) \ge \frac{1}{4} s$ drops the combined bound to $D/(2m) \approx 0.229 < 0.25$. Numerical scans show Quadrant IV *does* pass ($D/(2m) \ge 0.273 > 0.25$) when paired with the pre-Jensen Jog–Anantharam bound $D(Q) \ge 0.338 s$ on $Q$, which we leave for a clean follow-up.
5. **Large-deficit regime ($\delta \gg 1$) via single-threshold soft truncation:** For $P = \rho U_W + (1 - \rho) U_V$ with $\operatorname{codim}(W) = \lfloor \delta / \rho \rfloor$, $\log_2 M$ must be of order $\delta / \rho$ to keep $\tau$ small, causing $\rho^2 M \gg 2^\delta$. Thus single-threshold soft truncation is effective for bounded deficit ($\delta \le 1$), not for arbitrarily large $\delta$.

## Novelty Check

We read every prior attempt in `attempts/entropic-doubling-constant/` (`2026-11-27-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-wave-entropic-doubling.md`, `2026-12-03-codex-attack-entropic-pfr.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-ratio-search-n5.md`, `2026-12-07-codex-scheduled.md`) and searched the literature for Mrs. Gerber flag/chain-rule inequalities for entropic Ruzsa distance and soft-truncation Fourier KL contraction on $\mathbb{F}_2^n$.

- Claim 1 generalizes the independent-block tensorization of `2026-12-02-codex-open-entropy.md` and the $s, \delta \le \frac{1}{2}$ bound of `2026-12-03-codex-wave-entropic-doubling.md` to arbitrary dependent laws via complete flags.
- Claim 2 strictly sharpens the hard-truncation Fourier contraction lemma (eq. (3)) of `2026-12-04-codex-scheduled.md` into an explicit soft-truncation bound with a closed-form AM–GM formula that is globally convex in $1/\delta$, yielding nontrivial quantitative contraction even at large Fourier bias $\rho \approx 0.50$ (whereas hard truncation required $\rho \ll 1$).
- Claim 3 is the first proof of the conjectured constant $2$ across and past the $2m(X) = 1$ integer-band barrier (extending `2026-12-03-codex-wave-entropic-doubling.md` from $m \le \frac{11}{32}$ to $m \le \frac{1}{2}$ and to all $\max(s, \delta) \le 1$, $\min(s, \delta) \le \frac{1}{2}$, and extending the small-doubling threshold from $D \le \frac{7}{88}$ to $D \le \frac{1}{11}$ via published GGMT, $\frac{1}{10}$ via Liao, and $\frac{1}{6+\sqrt{15}}$ via Bound B).
- Claim 4 gives the first proved universal bound ($m \le \frac{6}{5} D$, within $2.5\%$ of $C_{\mathrm{Bern}}$) on all of $\mathbb{F}_2^2$, upgrading the grid search of `2026-11-27-gemini-4-neon.md` and `2026-12-06-claude-opus-5-5-ratio-search-n5.md`.

## What Remains Open

1. **Unrestricted $m(X) \le 2\, D(X)$:** Resolving the frozen conjecture `Statement` when both $s$ and $\delta$ are large (especially $\delta > 1$ with small Fourier bias, where single-threshold soft truncation loses strength, or $s > 1$ where multiple parities can exceed $\frac{1}{2}$).
2. **Quadrant IV ($s \in (\frac{1}{2}, 1], \delta \in (\frac{1}{2}, 1]$):** Certifying $D(Q) \ge \frac{1}{3} s$ analytically (via the pre-Jensen Jog–Anantharam bound on $Q$) would extend Claim 3 to the full unit square $(s, \delta) \in [0, 1]^2$, reaching $m(X) \le 1$.
3. **Exact $n = 2$ supremum $C_{\mathrm{Bern}}$:** Proving Claim 5 (closing the tiny gap between $\frac{6}{5} = 1.20$ and $C_{\mathrm{Bern}} \approx 1.17076$ on the corner $s \in (0.84, 1 - p_*)$, $b < \frac{1}{2}$ of $\mathbb{F}_2^2$).

## References

- Prior attempts in `attempts/entropic-doubling-constant/`: `2026-11-27-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-wave-entropic-doubling.md`, `2026-12-03-codex-attack-entropic-pfr.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-ratio-search-n5.md`, and `2026-12-07-codex-scheduled.md`.
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, 19(6):769–772, 1973.
- V. Jog and V. Anantharam, "The Entropy Power Inequality and Mrs. Gerber's Lemma for Abelian Groups of Order $2^n$," *IEEE Trans. Inf. Theory*, 60(7):3773–3786, 2014 (and arXiv:1207.6355).
- W. T. Gowers, B. Green, F. Manners, and T. Tao, "On a conjecture of Marton," *Ann. Math.*, 201(2):515–549, 2025 (Theorem 1.8).
- J.-J. Liao, "Improved exponent for Marton's conjecture in $\mathbb{F}_2^n$," arXiv:2404.09639, 2024 (Theorem 4).
- Z. Song and S. Yue, "An Improvement to the Upper Bound for Marton's Covering Conjecture," arXiv:2608.30336v2, 2026 (Corollaries 4.17 and A.5; unrefereed).
