---
problem: deletion-channel
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We strictly sharpen the run-entropy fragmentation upper bound of [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md) by proving an exact finite-block minimum for the expected number of consecutive equal triples $A_3(Y)$ in a binary deletion trace: remarkably, the triple-equality indicator $\mathbf{1}\{s_i = s_j = s_k\}$ is purely quadratic in the $\pm 1$ input signs, and its exact finite-$n$ kernel (including boundary terms) admits an explicit positive-weight interval-square decomposition minimized by the alternating words for all $n \ge 3$ and uniquely by them for all $n \ge 7$. Adding the second-order concavity deduction $\Delta_3(r) \mathbb{E}[A_3(Y)]$ strictly improves the fragmentation inequality at every interior mixture with at least two active branches. Independently, we establish two exact differential (I-MMSE / de Bruijn-type) identities for the binary deletion channel and its two-stage cascade; both the exact capacity $C(d)$ and the frozen convexity conjecture remain open.

## Approach

In the channel-fragmentation bound of Rahmati–Duman (2015) as refined by [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md), the interleaving charge is bounded by $\mathbb{E}[\sum_{j=1}^{b(Y)} f(\ell_j)]$, where $\ell_1,\dots,\ell_{b(Y)}$ are the output run lengths and $f(k) = H(\operatorname{Multinomial}(k, r))$ is concave. Prior work retained only the first linear deficit $\Delta_2 = 2f(1)-f(2)$ multiplying equal adjacent pairs $A_2(Y) = \sum_j (\ell_j - 1)$. Expanding $f(k)$ by discrete summation by parts introduces higher run statistics $A_m(Y) = \sum_j (\ell_j - m + 1)_+$ weighted by the nonnegative second differences $\Delta_m = 2f(m-1) - f(m) - f(m-2)$. For $m = 3$, the absence of a cubic term in $\mathbf{1}\{s_i = s_j = s_k\} = \frac{1}{4}(1 + s_i s_j + s_j s_k + s_i s_k)$ turns $\mathbb{E}[A_3(Y)\mid X=x]$ into a quadratic form whose exact 2D discrete second difference over intervals $[u,v]$ is everywhere nonnegative.

Separately, to probe convexity and the multiplicative composition inequality $F(p_1 p_2) \le p_1 F(p_2)$ directly, we used the single-deletion Markov generator on the nested thinning process $Y(p)$ to obtain exact KL-divergence formulas for $\frac{d}{dp} I_P(X^n; Y(p))$ and $\frac{\partial}{\partial u} H(Y(p)\mid Y(u))$.

## Claims

Write $p = 1 - d \in (0, 1)$ for survival probability, $F(p) = C(1-p)$ for capacity in bits, and $A_m(y) = |\{1 \le t \le |y| - m + 1 : y_t = y_{t+1} = \cdots = y_{t+m-1}\}|$ for the number of contiguous constant length-$m$ substrings of $y$. All entropies and divergences are in bits.

1. **[proved]** Fix $n \ge 3$ and $d \in (0, 1)$, $p = 1 - d$. For every binary input $x \in \{0, 1\}^n$ with sign vector $s_i = 2 x_i - 1 \in \{-1, +1\}$, the expected number of consecutive equal triples in $Y \sim \operatorname{Del}(d)(x)$ satisfies the exact finite-block identity
   $$
   \mathbb{E}[A_3(Y) \mid X = x]
   = \frac{1}{4}\mathbb{E}\big[(|Y|-2)_+\big]
   + \frac{1}{8}\sum_{\substack{1 \le u < v \le n \\ v - u \ge 2}}
     \alpha_{u,v}\!\left[\left(\sum_{i=u}^v s_i\right)^2 - (v - u + 1)\right],
   \tag{1}
   $$
   where
   $$
   \alpha_{u,v} = (v - u - 1)\, p^{3 + \mathbf{1}\{u > 1\} + \mathbf{1}\{v < n\}}\, d^{v - u - 2} > 0.
   \tag{2}
   $$
   Consequently, for every $n \ge 3$ and $d \in (0, 1)$,
   $$
   \min_{x \in \{0,1\}^n} \mathbb{E}[A_3(Y) \mid X = x]
   = p^3 \sum_{\substack{4 \le g < n \\ g\text{ even}}} (n - g)\left(\frac{g}{2} - 1\right) d^{g - 2},
   \tag{3}
   $$
   which is attained by the two alternating words for every $n \ge 3$, and uniquely by them for every $n \ge 7$. Dividing by $n$ and letting $n \to \infty$ gives the exact asymptotic minimum
   $$
   \lim_{n \to \infty} \frac{1}{n} \min_{x \in \{0,1\}^n} \mathbb{E}[A_3(Y) \mid X = x]
   = \frac{p d^2}{(1 + d)^2} = \frac{p(1 - p)^2}{(2 - p)^2}.
   \tag{4}
   $$

2. **[proved]** Let $p_1,\dots,p_m \in [0, 1]$ and nonnegative weights $\lambda_1,\dots,\lambda_m$ with $\sum_i \lambda_i = 1$ satisfy $p = \sum_i \lambda_i p_i \in (0, 1)$. Put $r_i = \lambda_i p_i / p$ and $S_k = \sum_i r_i^k$. Define
   $$
   \Delta_2(r) = 1 - S_2, \qquad
   \Delta_3(r) = (1 - S_3)\log_2 3 - 1 - S_2 + 2 S_3.
   $$
   Then $\Delta_3(r) \ge 0$, with strict inequality whenever at least two $r_i$ are positive (for two branches, $\Delta_3(r) = r_1(1-r_1)(3\log_2 3 - 4)$), and
   $$
   F(p) \le \sum_{i=1}^m \lambda_i F(p_i) + p H(r)
   - \Delta_2(r)\frac{p(1 - p)}{2 - p}
   - \Delta_3(r)\frac{p(1 - p)^2}{(2 - p)^2}.
   \tag{5}
   $$
   Whenever at least two branches have positive weight and survival probability, (5) strictly improves Claim 2 of [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md) by $\Delta_3(r) p(1-p)^2/(2-p)^2 > 0$.

3. **[proved]** Fix $n \ge 1$ and an input distribution $P$ on $\{0, 1\}^n$. For every string $y \in \{0, 1\}^*$, let $R(y)$ be its number of runs, $\ell_1(y),\dots,\ell_{R(y)}(y)$ its run lengths, and $y_{-r}$ the string obtained by deleting one symbol from run $r$. Let $\pi_P(x \mid y) = P(x)\binom{x}{y} / \sum_{x'} P(x')\binom{x'}{y}$ be the $p$-independent posterior given $Y(p) = y$ (where $\binom{x}{y}$ counts occurrences of $y$ as a subsequence of $x$). Then for all $p \in (0, 1)$:
   - **(Deletion I-MMSE identity)**
     $$
     \frac{d}{dp} I_P(X^n; Y(p))
     = \frac{1}{p}\,\mathbb{E}_{Y = Y(p)}\!\left[
       \sum_{r=1}^{R(Y)} \ell_r(Y)\,
       D_{\mathrm{KL}}\!\Big(\pi_P(\cdot \mid Y) \,\Big\|\, \pi_P(\cdot \mid Y_{-r})\Big)
     \right].
     \tag{6}
     $$
     Moreover, at the unique block-capacity maximizer $P_n^*(p)$, $J_n'(p)$ equals the right-hand side of (6) evaluated at $P = P_n^*(p)$.
   - **(Cascade de Bruijn identity)** For every fixed $x \in \{0, 1\}^n$ and $0 < p < u \le 1$, let $Q_z(s) = \operatorname{Del}(1 - s)(z)$ and couple $(Y(u), Y(p))$ by nested thinning ($Y(u) \sim Q_x(u)$, $Y(p)\mid Y(u) \sim Q_{Y(u)}(p/u)$). Then
     $$
     \frac{\partial}{\partial u} H\big(Y(p) \mid Y(u)\big)
     = \frac{1}{u}\,\mathbb{E}_{z = Y(u)}\!\left[
       \sum_{r=1}^{R(z)} \ell_r(z)\,
       D_{\mathrm{KL}}\!\Big(Q_{z_{-r}}(p/u) \,\Big\|\, Q_z(p/u)\Big)
     \right].
     \tag{7}
     $$
     Integrating (7) over $u \in [p_1, 1]$ gives an exact nonnegative representation of the cascade deficit $I(Y_1; Y_2 \mid X^n = x)$ in $I(X^n; Y_2) = I(Y_1; Y_2) - I(Y_1; Y_2 \mid X^n)$.

## Details

### 1. Exact finite-block minimum of $\mathbb{E}[A_3(Y) \mid X = x]$

For signs $s_i, s_j, s_k \in \{-1, +1\}$, direct check of all eight triples verifies the exact quadratic identity
$$
\mathbf{1}\{s_i = s_j = s_k\} = \frac{1 + s_i s_j + s_j s_k + s_i s_k}{4}.
$$
Input positions $1 \le i < j < k \le n$ appear as three consecutive survivors in $Y$ precisely when $i, j, k$ survive and every position in $(i, k) \setminus \{j\}$ is deleted, an event of probability $p^3 d^{k - i - 2}$. Summing over all $1 \le i < j < k \le n$ gives
$$
\mathbb{E}[A_3(Y) \mid X = x]
= \frac{1}{4}\mathbb{E}\big[(|Y| - 2)_+\big]
+ \frac{1}{4}\sum_{1 \le a < b \le n} c_{a,b}\, s_a s_b,
$$
where for each pair $1 \le a < b \le n$ with gap $g = b - a \ge 1$, the three roles $(a,b) = (i,j)$, $(a,b) = (j,k)$, and $(a,b) = (i,k)$ contribute
$$
\begin{aligned}
c_{a,b}
&= \sum_{k=b+1}^n p^3 d^{k - a - 2}
 + \sum_{i=1}^{a-1} p^3 d^{b - i - 2}
 + (g - 1) p^3 d^{g - 2} \\
&= p^2 d^{g-1}(1 - d^{n-b}) + p^2 d^{g-1}(1 - d^{a-1}) + (g - 1) p^3 d^{g-2} \\
&= K_3(g) - p^2 d^{n - a - 1} - p^2 d^{b - 2},
\end{aligned}
$$
with Toeplitz kernel $K_3(g) = 2 p^2 d^{g-1} + (g - 1) p^3 d^{g-2} = p^2 d^{g-2}(2 d + (g - 1) p)$.

We now invert the upper-left/lower-right sum $c_{a,b} = \sum_{u=1}^a \sum_{v=b}^n \alpha_{u,v}$ via the 2D discrete second difference $\alpha_{u,v} = c_{u,v} - c_{u-1,v} - c_{u,v+1} + c_{u-1,v+1}$ (with $c_{0,\cdot} = c_{\cdot,n+1} = 0$ and $c_{a,a}$ irrelevant since $u < v$):

- First compute the differences of $K_3(g)$ for $g \ge 1$:
  $$
  K_3(g) - K_3(g+1)
  = p^2 d^{g-2}\big[(2d + (g-1)p) - d(2d + gp)\big]
  = p^3 d^{g-2}\big(d + (g - 1)p\big),
  $$
  and therefore
  $$
  K_3(g) - 2 K_3(g+1) + K_3(g+2)
  = p^3 d^{g-2}\big[(d + (g-1)p) - d(d + gp)\big]
  = p^5 (g - 1) d^{g-2}.
  $$
- **Interior ($1 < u < v < n$):** Because $-p^2 d^{n-u-1}$ is independent of $v$ and $-p^2 d^{v-2}$ is independent of $u$, both boundary terms vanish under the mixed difference, leaving
  $$
  \alpha_{u,v} = K_3(v - u) - 2 K_3(v - u + 1) + K_3(v - u + 2)
  = p^5 (v - u - 1) d^{v - u - 2}.
  $$
- **Left boundary ($u = 1 < v < n$):** Since $c_{0,\cdot} = 0$, the term $-p^2 d^{n-2}$ cancels in $c_{1,v} - c_{1,v+1}$, leaving
  $$
  \alpha_{1,v} = \big(K_3(v - 1) - K_3(v)\big) - p^2(d^{v-2} - d^{v-1})
  = p^3 d^{v-3}\big(d + (v - 2)p\big) - p^3 d^{v-2}
  = p^4 (v - 2) d^{v - 3}.
  $$
- **Right boundary ($1 < u < v = n$):** By reversal symmetry, $\alpha_{u,n} = p^4 (n - u - 1) d^{n - u - 2}$.
- **Full interval ($u = 1, v = n$):**
  $$
  \alpha_{1,n} = c_{1,n} = K_3(n - 1) - 2 p^2 d^{n-2} = p^3 (n - 2) d^{n - 3}.
  $$

In all four cases $\alpha_{u,v} = 0$ when $v - u = 1$ and $\alpha_{u,v} = (v - u - 1) p^{3 + \mathbf{1}\{u>1\} + \mathbf{1}\{v<n\}} d^{v - u - 2} > 0$ when $v - u \ge 2$. Since $\sum_{1 \le a < b \le n} s_a s_b \sum_{u \le a, v \ge b} \alpha_{u,v} = \frac{1}{2}\sum_{u < v} \alpha_{u,v}[(\sum_{i=u}^v s_i)^2 - (v - u + 1)]$, this establishes (1)–(2).

Because every weight $\alpha_{u,v}$ for $v - u \ge 2$ is strictly positive, the right-hand side of (1) is bounded below by replacing $(\sum_{i=u}^v s_i)^2$ with $0$ when $v - u + 1$ is even and $1$ when $v - u + 1$ is odd. The two alternating words $s_i = \pm (-1)^i$ attain this parity lower bound simultaneously on every interval $[u, v]$, proving that they minimize $\mathbb{E}[A_3(Y)\mid X=x]$ for every $n \ge 3$.

For equality characterization: a word $s \in \{-1, +1\}^n$ achieves the minimum iff $|\sum_{i=u}^v s_i| \le 1$ on every interval of length $\ge 3$. When $n \ge 7$, vanishing of every length-4 window forces $s_{i+4} = s_i$ for all $1 \le i \le n - 4$, so $s$ is 4-periodic with two $+1$s and two $-1$s per period. Up to cyclic shift, the period is either $(+,-,+,-)$ (alternating) or $(+,+,-,-)$. Any cyclic shift of $(+,+,-,-)$ of length $n \ge 7$ contains a contiguous block of length 6 of the form $(+,+,-,-,+,+)$ or $(-,-,+,+,-,-)$, whose window sum is $\pm 2 \ne 0$. Hence only the two alternating words attain the minimum for all $n \ge 7$. (For $n = 6$, the two non-alternating shifts $(+,-,-,+,+,-)$ and $(-,+,+,-,-,+)$ also avoid sum $\pm 2$, yielding 4 minimizers; for $n \in \{3, 4, 5\}$ there are 6 minimizers each.)

For an alternating word, three consecutive survivors $i < j < k$ are equal iff $j - i$ and $k - j$ are both even. Setting $g = k - i \ge 4$ even, there are $n - g$ pairs $(i, k)$ and $g/2 - 1$ valid interior indices $j \in \{i+2, i+4, \dots, k-2\}$, giving (3). Dividing (3) by $n$ and applying dominated convergence with $g = 2m$ yields
$$
\lim_{n \to \infty} \frac{1}{n}\min_x \mathbb{E}[A_3(Y)\mid X=x]
= p^3 \sum_{m=2}^{\infty} (m - 1) d^{2m - 2}
= \frac{p^3 d^2}{(1 - d^2)^2}
= \frac{p d^2}{(1 + d)^2}
= \frac{p(1 - p)^2}{(2 - p)^2},
$$
proving (4).

### 2. Sharpened fragmentation inequality

Retain the random-routing coupling and notation of [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md): route each input bit independently to branch $i$ with probability $\lambda_i$, let $Z = (Y_1,\dots,Y_m)$ be the separate branch traces, $Y$ the combined trace with run lengths $\ell_1,\dots,\ell_{b(Y)}$, and $S$ the route sequence of surviving positions. That proof establishes $I(X^n; S \mid Z) \le \mathbb{E}[\sum_{j=1}^{b(Y)} f(\ell_j)]$ where $f(k) = H(\operatorname{Multinomial}(k, r))$.

For i.i.d. one-hot vectors $E_1, E_2, \dots$ of law $r$, the first differences $f(k) - f(k-1) = I(E_1; E_1 + \cdots + E_k)$ are nonincreasing in $k$ by data processing, so the second differences $\Delta_m = 2f(m-1) - f(m) - f(m-2)$ satisfy $\Delta_m \ge 0$ for all $m \ge 2$. Summing by parts yields, for every integer $k \ge 1$,
$$
f(k) = k H(r) - \sum_{m=2}^k (k - m + 1)\Delta_m
\le k H(r) - \Delta_2 (k - 1) - \Delta_3 (k - 2)_+.
$$
Summing over all runs $j = 1, \dots, b(Y)$ of $Y$ (with $\sum_j \ell_j = |Y|$, $\sum_j (\ell_j - 1) = A_2(Y)$, and $\sum_j (\ell_j - 2)_+ = A_3(Y)$) gives
$$
I(X^n; S \mid Z) \le n p H(r) - \Delta_2(r)\,\mathbb{E}[A_2(Y)] - \Delta_3(r)\,\mathbb{E}[A_3(Y)].
$$
To evaluate $\Delta_3(r)$ explicitly, use the Markov chain $E_1 \to E_1 + E_2 \to E_1 + E_2 + E_3$:
$$
\Delta_3(r) = I(E_1; E_1 + E_2) - I(E_1; E_1 + E_2 + E_3) = I(E_1; E_1 + E_2 \mid E_1 + E_2 + E_3).
$$
Conditioning on the count vector $E_1 + E_2 + E_3$:
- Three identical labels $3 e_a$ (probability $S_3$): $E_1$ is deterministic, contribution $0$.
- Two of one label and one of another, $2 e_a + e_b$ ($a \ne b$, total probability $3(S_2 - S_3)$): $E_1$ takes $e_a$ with probability $2/3$ and $e_b$ with probability $1/3$, while $E_1 + E_2 = 2 e_a$ (prob $1/3$) forces $E_1 = e_a$ and $E_1 + E_2 = e_a + e_b$ (prob $2/3$) leaves $E_1$ fair on $\{e_a, e_b\}$. The conditional mutual information is $h_2(1/3) - \frac{2}{3} = \log_2 3 - \frac{4}{3} > 0$, contributing $(S_2 - S_3)(3\log_2 3 - 4)$.
- Three distinct labels $e_a + e_b + e_c$ (total probability $1 - 3S_2 + 2S_3$): $E_1$ has entropy $\log_2 3$ unconditionally and $1$ bit given the 2-subset $E_1 + E_2$, contributing $(1 - 3S_2 + 2S_3)(\log_2 3 - 1) \ge 0$.

Summing both nonnegative terms yields
$$
\Delta_3(r) = (S_2 - S_3)(3\log_2 3 - 4) + (1 - 3S_2 + 2S_3)(\log_2 3 - 1)
= (1 - S_3)\log_2 3 - 1 - S_2 + 2 S_3.
$$
If at least two $r_i$ are positive, then $S_2 - S_3 = \sum_i r_i^2(1 - r_i) > 0$, so $\Delta_3(r) > 0$. Substituting Claim 1 of [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md) for $\mathbb{E}[A_2(Y)]$ and Claim 1 above for $\mathbb{E}[A_3(Y)]$, dividing by $n$, and passing to the limit $n \to \infty$ yields (5).

As a concrete comparison on the benchmark point $(p_1, p_2, \lambda_1) = (1/4, 3/4, 3/4)$ ($p = 3/8$, $r = (1/2, 1/2)$), the $A_2$ deduction is $15/208 \approx 0.072115$ bits, and our $A_3$ term adds $\frac{75(3\log_2 3 - 4)}{5408} \approx 0.010469$ bits (an additional $14.5\%$ reduction of the interleaving charge).

### 3. Exact deletion-channel I-MMSE and cascade de Bruijn identities

**Proof of (6).** Let $I_k = I(X^n; Y_{[k]})$ be the mutual information when a uniformly random $k$-subset of positions survives ($0 \le k \le n$). Because $|Y(p)| \sim \operatorname{Bin}(n, p)$ is observed and independent of $X^n$, $I_P(X^n; Y(p)) = \sum_{k=0}^n \binom{n}{k} p^k (1-p)^{n-k} I_k$. Differentiating in $p$ and applying $k\binom{n}{k} = n\binom{n-1}{k-1}$ yields
$$
\frac{d}{dp} I_P(X^n; Y(p))
= n \sum_{k=0}^{n-1} \binom{n-1}{k} p^k (1-p)^{n-1-k}(I_{k+1} - I_k)
= \frac{1}{p} \sum_{k=1}^n \binom{n}{k} p^k (1-p)^{n-k} \cdot k(I_k - I_{k-1}).
$$
Now couple $Y_{[k]}$ and $Y_{[k-1]}$ by setting $Y_{[k-1]} = (Y_{[k]})_{-I}$ for an independent uniform $I \in \{1, \dots, k\}$. Then $X^n \to Y_{[k]} \to Y_{[k-1]}$ is a Markov chain, so
$$
I_k - I_{k-1} = I(X^n; Y_{[k]} \mid Y_{[k-1]})
= \mathbb{E}_{Y_{[k]}, I}\!\left[
  D_{\mathrm{KL}}\!\Big(P_{X^n \mid Y_{[k]}} \,\Big\|\, P_{X^n \mid (Y_{[k]})_{-I}}\Big)
\right].
$$
Because $\Pr(Y(p) = y \mid X^n = x) = \binom{x}{y} p^{|y|} (1-p)^{n - |y|}$, the factor $p^{|y|}(1-p)^{n-|y|}$ cancels in Bayes' rule, so $P_{X^n \mid Y_{[k]} = y} = P_{X^n \mid Y(p) = y} = \pi_P(\cdot \mid y)$ is independent of $p$. Moreover, deleting any position inside the $r$-th run of $y$ produces the same string $y_{-r}$, so summing over $i = 1, \dots, |y|$ groups into $\sum_{r=1}^{R(y)} \ell_r(y) D_{\mathrm{KL}}(\pi_P(\cdot \mid y) \| \pi_P(\cdot \mid y_{-r}))$. Averaging over $|Y(p)| \sim \operatorname{Bin}(n, p)$ proves (6).

For the block capacity $J_n(p) = \max_P I_P(X^n; Y(p))$: the objective is smooth in $(P, p)$ and strictly concave in $P$ on the compact simplex (from the full-survival term $p^n H(P)$), so the maximizer $P_n^*(p)$ is unique for every $p \in (0, 1)$. By Danskin's envelope theorem, $J_n'(p)$ exists and equals $\frac{\partial}{\partial p} I_P(X^n; Y(p))\big|_{P = P_n^*(p)}$.

**Proof of (7).** Fix $x \in \{0, 1\}^n$ and $0 < p < u \le 1$. For $0 < \varepsilon < u - p$, couple $Y(u) \to Y(u-\varepsilon) \to Y(p)$ by nested thinning: $Y(u-\varepsilon)$ deletes each bit of $Y(u)$ independently with probability $\varepsilon / u$, and $Y(p)$ keeps each bit of $Y(u-\varepsilon)$ independently with probability $p / (u - \varepsilon)$. By the chain rule on the Markov chain $Y(u) \to Y(u-\varepsilon) \to Y(p)$,
$$
H\big(Y(p) \mid Y(u)\big) - H\big(Y(p) \mid Y(u-\varepsilon)\big)
= I\big(Y(u-\varepsilon); Y(p) \mid Y(u)\big)
= \mathbb{E}_{z = Y(u)}\!\left[
  \sum_{w} \Pr\big(Y(u-\varepsilon)=w \mid Y(u)=z\big)\,
  D_{\mathrm{KL}}\!\Big(Q_w\!\left(\tfrac{p}{u-\varepsilon}\right) \,\Big\|\, Q_z\!\left(\tfrac{p}{u}\right)\Big)
\right].
$$
For each $z$ of length $m \le n$, as $\varepsilon \downarrow 0$:
- $w = z$ occurs with probability $1 - m\varepsilon/u + O(\varepsilon^2)$, and $D_{\mathrm{KL}}(Q_z(p/(u-\varepsilon)) \| Q_z(p/u)) = O(\varepsilon^2)$ because $Q_z(s)$ is smooth with fixed support on $s \in (0, 1)$ and KL divergence vanishes to second order along smooth perturbations.
- $w = z_{-r}$ occurs with probability $\ell_r(z)\varepsilon/u + O(\varepsilon^2)$, and $D_{\mathrm{KL}}(Q_{z_{-r}}(p/(u-\varepsilon)) \| Q_z(p/u)) = D_{\mathrm{KL}}(Q_{z_{-r}}(p/u) \| Q_z(p/u)) + O(\varepsilon)$ because $\operatorname{supp}(Q_{z_{-r}}(s)) \subseteq \operatorname{supp}(Q_z(s))$.
- Two or more deletions occur with probability $O(\varepsilon^2)$ and have uniformly bounded KL divergence.

Dividing by $\varepsilon$ and letting $\varepsilon \downarrow 0$ yields the left derivative, and continuity of the right-hand side in $u \in (p, 1]$ (finite sum of smooth functions of $u$) implies two-sided differentiability and (7). Integrating from $u = p_1$ to $1$ gives $I(Y(p_1); Y(p_1 p_2) \mid X^n = x) = H(Y(p_1 p_2)\mid X^n = x) - H(Y(p_1 p_2)\mid Y(p_1)) = \int_{p_1}^1 \frac{\partial}{\partial u} H(Y(p_1 p_2)\mid Y(u))\,du$.

## Verification

The script [code/verify_a3_and_debruijn.py](code/verify_a3_and_debruijn.py) independently verifies all three claims:
1. Exact rational (`Fraction`) verification of the matrix decomposition $c_{a,b} = \sum_{u \le a,\, v \ge b,\, v-u \ge 2} \alpha_{u,v}$ for all $3 \le n \le 12$ and $d \in \{1/5, 3/7, 4/5\}$.
2. Exact rational verification of (1)–(3) and the exact minimizer counts $(6, 6, 6, 4, 2, 2)$ for $n = 3, \dots, 8$ across all $2^n$ binary words and $d \in \{1/5, 1/2, 4/5\}$ (1,512 word-parameter pairs).
3. Exact verification of the closed-form $\Delta_2(r)$ and $\Delta_3(r)$ formulas against direct multinomial entropy enumeration on 2-, 3-, and 4-branch distributions.
4. Central-difference numerical verification ($\varepsilon = 10^{-6}$, max discrepancy $< 10^{-9}$) of both the deletion I-MMSE identity (6) and the cascade de Bruijn identity (7) across multiple block distributions, words, and survival parameters.

Novelty check: checked all seven prior attempts in `attempts/deletion-channel/`, Rahmati–Duman (2015), Mitzenmacher (2009), Kanoria–Montanari (2013), and web searches for deletion-channel I-MMSE/derivative KL identities and triple-run bounds. Claim 1 extends the $A_2(Y)$ quadratic theorem of [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md) to $A_3(Y)$ (including exact finite-$n$ boundary cancellation and the $n \ge 7$ uniqueness threshold), Claim 2 strictly improves its fragmentation bound, and Claim 3's exact deletion I-MMSE and cascade de Bruijn identities do not appear in the consulted literature.

## Dead ends

- **Higher run-length counts $A_m(Y)$ for $m \ge 4$.** While finite-length dynamic programming checks up to $n = 10$ (and structured periodic/Thue–Morse tests at $n = 40$) still show the alternating word minimizing $\mathbb{E}[A_4(Y)\mid X=x]$, the indicator $\mathbf{1}\{s_i = s_j = s_k = s_\ell\} = \frac{1}{8}(1 + \sum_{u<v} s_u s_v + s_i s_j s_k s_\ell)$ introduces a quartic interaction term $s_i s_j s_k s_\ell$. The pure quadratic window-square proof of Claim 1 therefore stops sharply at $m = 3$.
- **Proving convexity of $C(d)$ via fragmentation.** Even with both $\Delta_2$ and $\Delta_3$ deducted, the remaining mixing allowance $p H(r) - \Delta_2 p(1-p)/(2-p) - \Delta_3 p(1-p)^2/(2-p)^2$ stays strictly positive as $p_1, p_2 \to p$, so fragmentation cannot collapse the Jensen defect to zero.
- **Strictly sharpening the multiplicative composition bound $F(p_1 p_2) \le p_1 F(p_2)$ via the cascade deficit.** Although (7) expresses $I(Y_1; Y_2 \mid X^n = x) > 0$ as an integral of positive single-deletion KL divergences, and two-run words $0^\ell 1^\ell$ yield an excess $\frac{1}{2}\log_2\frac{1 - p_1 p_2}{1 - p_2}$ per transition as $\ell \to \infty$, we did not obtain a word-uniform lower bound on $\frac{1}{n}\mathbb{E}[I(Y_1; Y_2 \mid X^n)]$ in terms of $\frac{1}{n}I(X^n; Y_2)$: global statistics (such as Hamming weight or total transition count) capture only $O(\log n)$ bits, whereas local window statistics lose synchronization under $\Theta(\sqrt{n})$ cumulative length drift unless runs do not vanish.

## References

- M. Mitzenmacher, "A survey of results for deletion channels and related synchronization channels," Probability Surveys, 2009.
- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small deletion probability," IEEE Trans. Inf. Theory, 2013.
- M. Rahmati and T. M. Duman, "Upper bounds on the capacity of deletion channels using channel fragmentation," IEEE Trans. Inf. Theory 61(1), 146–156, 2015.
- Prior attempts consulted: [2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-solve-wave3.md](2026-12-02-codex-solve-wave3.md), [2026-12-03-codex-attack-deletion.md](2026-12-03-codex-attack-deletion.md), and [2026-12-03-codex-next-deletion.md](2026-12-03-codex-next-deletion.md).
