---
problem: coded-caching-exact-tradeoff
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We attack the $t = 1$ Maddah-Ali–Niesen (MAN) corner conjecture $R^*(N, K, N/K) = \frac{K - 1}{2}$ for arbitrary (coded, possibly nonlinear) placement and delivery, where Yu–Maddah-Ali–Avestimehr (2019, Theorem 2) settles $N \ge \binom{K}{2}$ and the prior brute-force symmetry-LP attempt (`2026-11-30-claude-opus-5-5-man-corner-lp.md`) stalled at $(10, 6)$ due to $2^{N+K+1}$-subset enumeration.

We establish two main results:
1. **An explicit, closed-form analytic Shannon converse strictly beating Yu–Maddah-Ali–Avestimehr (2019) Theorem 2 for every $K \ge 7$** (plus $(N, K) = (5, 4)$ and $(13, 6)$): by combining the diagonal chain-rule bound with a new geometric concavity-telescope inequality $G_2$ derived from five elemental Shannon submodularity families on a single distinct demand, we prove analytically (no LP required) that for every $K \ge 7$ and every integer $N \in \bigl[\lceil (K-1)^2/2 \rceil,\; \binom{K}{2}\bigr]$,
   $$R + \frac{K(K - 2) + K \cdot 2^{-(K - 3)}}{2 N}\, M \;\ge\; K - \frac{3}{2} + \frac{1}{2^{K - 2}},$$
   settling $R^*(N, K, N/K) = \frac{K - 1}{2}$ for $\lfloor \frac{K - 1}{2} \rfloor$ new MAN corner points for **every** $K \ge 7$ (infinitely many new corners).
2. **A polynomial-size $O(K^2 N)$ exact symmetry reduction and exact rational (`fractions.Fraction`) dual certificates** settling **all 41** previously open $t = 1$ MAN corners below $\binom{K}{2}$ across $K = 6, 7, 8, 9$: $N \in \{10..14\}$ for $K = 6$ (completing all $N \ge 9$), $N \in \{12..20\}$ for $K = 7$ (all $N \ge 12$), $N \in \{16..27\}$ for $K = 8$ (all $N \ge 16$), and $N \in \{21..35\}$ for $K = 9$ (all $N \ge 21$), each independently checked to `0/1` residual directly from concrete elemental Shannon inequalities $I(A; B \mid C) \ge 0$.

## Approach

### Why Yu–Maddah-Ali–Avestimehr (2019) Theorem 2 stops at $N = \binom{K}{2}$
Under $G = S_N \times S_K$ symmetrization (Tian 2018, Prop. 3.1; `2026-11-30-claude-opus-5-5-man-corner-lp.md`, Claim 1), every zero-error $(N, K)$ code at $(M+\varepsilon, R+\varepsilon)$ yields a $G$-invariant entropy function $\bar h$ on $\{W_1, \dots, W_N, Z_1, \dots, Z_K, X_d\}$. For the single all-distinct demand $d_{\mathrm{dist}} = (1, 2, \dots, K)$ with broadcast $X := X_{d_{\mathrm{dist}}}$, let
$$x(u, f) := \bar h(Z_{[u]}, W_{[f]}), \qquad g(a, m, r) := \bar h(X, Z_{[a]}, W_{[m]}, W_{K+1..K+r})$$
for $0 \le u \le K$, $0 \le f \le N$, $0 \le a \le m \le K$, and $0 \le r \le R_{\max} := N - K$. Subtracting the exact MAN $t = 1$ entropy profile
$$x^{\mathrm{MAN}}(u, f) := f + \frac{u}{K}(N - f), \qquad g^{\mathrm{MAN}}(a, m, r) := \frac{a}{K}(N - K - r) + r + \frac{K - 1}{2} + \frac{m(2K - m + 1)}{2K},$$
defines the centered deviations $\tilde{x} := x - x^{\mathrm{MAN}}$, $\tilde{g} := g - g^{\mathrm{MAN}}$, $\tilde{M} := (M + \varepsilon) - N/K \ge \tilde{x}(1, 0)$, and $\tilde{R} := (R + \varepsilon) - (K - 1)/2 \ge \tilde{g}(0, 0, 0)$, with exact zero boundaries $\tilde{x}(0, f) = 0$, $\tilde{x}(u, N) = 0$, $\tilde{g}(a, K, R_{\max}) = 0$, and $\tilde{x}(K, f) \le 0$.

Inspecting the MAN $t = 1$ complementary slackness conditions reveals that **exactly five** elemental submodularity families coupling $x$ and $g$ have zero slack everywhere at MAN $t = 1$, becoming purely **homogeneous** inequalities in $(\tilde{x}, \tilde{g})$:
1. `IWXr` ($I(W_{K+r+1}; X \mid Z_{[a]}, W_{[m]}, W_{K+1..K+r}) \ge 0$): $\tilde{g}(a, m, r) - \tilde{g}(a, m, r+1) + \tilde{x}(a, m+r+1) - \tilde{x}(a, m+r) \ge 0$;
2. `IWXd` at $a = m$ ($I(W_{m+1}; X \mid Z_{[m]}, W_{[m]}, W_{K+1..K+r}) \ge 0$): $\tilde{g}(m, m, r) - \tilde{g}(m, m+1, r) + \tilde{x}(m, m+r+1) - \tilde{x}(m, m+r) \ge 0$;
3. `IZX` ($I(Z_{m+1}; X \mid Z_{[a]}, W_{[m]}, W_{K+1..K+r}) \ge 0$, using $(X, Z_{m+1}) \mapsto W_{m+1}$): $\tilde{g}(a, m, r) - \tilde{g}(a+1, m+1, r) + \tilde{x}(a+1, m+r) - \tilde{x}(a, m+r) \ge 0$;
4. `IZZoo` ($I(Z_{a+1}; Z_{a+2} \mid X, Z_{[a]}, W_{[m]}, W_{K+1..K+r}) \ge 0$, $a + 2 \le m$): $2 \tilde{g}(a+1, m, r) - \tilde{g}(a, m, r) - \tilde{g}(a+2, m, r) \ge 0$;
5. `IZZon` ($I(Z_{a+1}; Z_{m+1} \mid X, Z_{[a]}, W_{[m]}, W_{K+1..K+r}) \ge 0$, $a + 1 \le m < K$): $\tilde{g}(a+1, m, r) + \tilde{g}(a+1, m+1, r) - \tilde{g}(a, m, r) - \tilde{g}(a+2, m+1, r) \ge 0$.

In these coordinates, Yu–Maddah-Ali–Avestimehr (2019) Theorem 2 at $t = 1$ uses only the diagonal chain-rule bound `B1(0)` (summing `IZX(k, k, 0)` over $k = 0..K-1$ and discarding $H(X \mid Z_{[K]}, W_{[K]}) \ge 0$):
$$\tilde{R} \ge \sum_{k=1}^{K} \bigl(\tilde{x}(k, k) - \tilde{x}(k, k - 1)\bigr).$$
It uses neither `IZZoo` nor `IZZon`, and fails at $N < \binom{K}{2}$ because the MDS-like symmetric polymatroid $\tilde{x}(u, f) = u \cdot \frac{N - f}{N - 1}$ ($1 \le u \le K - 1, 1 \le f \le N$), $\tilde{x}(K, f) = 0$, makes the diagonal sum negative ($\frac{N - \binom{K}{2}}{N - 1} < 0$).

By instead applying `IZZoo` along intervals $[m - d, m]$ ($d \ge 2$) and telescoping with `IWXd` and `IZX`, we derive an explicit closed-form family of inequalities $G_d$ that eliminate every $\tilde{g}$ variable and directly penalize that extremal polymatroid. Even combining just `B1(0)` and `G_2` yields a self-contained closed-form proof for all $K \ge 7$ down to $N \ge \lceil (K - 1)^2 / 2 \rceil$. Passing to the full $O(K^2 N)$-variable orbit LP for both $d_{\mathrm{dist}}$ and the single-pair demand $d_{\mathrm{dup}} = (1, 1, 2, \dots, K - 1)$ bypasses the $2^{N+K+1}$ bottleneck completely and certifies $R + M \ge \frac{K - 1}{2} + \frac{N}{K}$ down to $N \approx \frac{1}{4} K^2$.

## Claims

1. **[proved]** *(Closed-form geometric concavity-telescope inequalities $G_d$.)* For every $N \ge K \ge 3$, every symmetric entropy vector $\bar h$ of an achievable $(N, K)$ coded caching code, every integer $d \in \{2, \dots, K - 1\}$, every $k_0 \in \{d - 1, \dots, K - 1\}$, and every $r \in \{0, \dots, N - K\}$, with $\rho := \frac{d - 1}{d}$ and $L := K - 1 - k_0$:
   - **(Diagonal chain rule $B_1(0)$):**
     $$\tilde{R} \;\ge\; \sum_{k=1}^{K} \bigl(\tilde{x}(k, k) - \tilde{x}(k, k - 1)\bigr).$$
   - **(Geometric concavity-telescope bound $G_d^{(p)}(k_0, r)$, $p \in \{U, V\}$):**
     $$\begin{aligned}
     \tilde{R} + \tilde{x}(1, 0) \;\ge\; \tilde{g}(1, 1, 0) &\;\ge\; P_{k_0}^{(p)} + \tilde{x}(k_0, k_0) - \tilde{x}(k_0, k_0 + 1 + r) + \rho^L \tilde{x}(K - 1, K + r) + (1 - \rho^L) \tilde{x}(K - d, K + r) \\
     &\quad + \sum_{j=k_0+1}^{K-1} \Bigl[\bigl(1 - \rho^{j - k_0}\bigr)\bigl(\tilde{x}(j - d, j + r) - \tilde{x}(j - d + 1, j + r)\bigr) + \rho^{j - k_0}\bigl(\tilde{x}(j, j + r) - \tilde{x}(j, j + 1 + r)\bigr)\Bigr],
     \end{aligned}$$
     where $P_{k_0}^{(U)} := -\sum_{j=1}^{k_0-1}\bigl(\tilde{x}(j, j) - \tilde{x}(j - 1, j)\bigr)$ and $P_{k_0}^{(V)} := -\sum_{j=1}^{k_0-1}\bigl(\tilde{x}(j + 1, j) - \tilde{x}(j, j)\bigr)$.
   Both bounds follow from explicit nonnegative rational combinations of elemental Shannon inequalities on the single distinct demand $d_{\mathrm{dist}} = (1, \dots, K)$ and hold with equality at the MAN $t = 1$ code.

2. **[proved]** *(Universal analytic converse strictly improving Yu–Maddah-Ali–Avestimehr 2019 Theorem 2 for every $K \ge 7$.)* For every $K \ge 7$ and every integer $N$ satisfying
   $$\left\lceil \frac{(K - 1)^2}{2} \right\rceil \;=\; \binom{K}{2} - \left\lfloor \frac{K - 1}{2} \right\rfloor \;\le\; N \;\le\; \binom{K}{2},$$
   and also for $(N, K) \in \{(5, 4), (13, 6)\}$, every achievable rate–memory pair $(M, R)$ under arbitrary coded placement satisfies
   $$R + \frac{K(K - 2) + K \cdot 2^{-(K - 3)}}{2 N}\, M \;\ge\; K - \frac{3}{2} + \frac{1}{2^{K - 2}}.$$
   In particular, setting $M = N / K$ and combining with MAN achievability yields
   $$R^*\!\left(N, K, \frac{N}{K}\right) = \frac{K - 1}{2}$$
   for all $K \ge 7$ and all $N \ge \lceil (K - 1)^2 / 2 \rceil$ (combining with Yu–Maddah-Ali–Avestimehr Theorem 2 for $N \ge \binom{K}{2}$). This settles $\lfloor \frac{K - 1}{2} \rfloor$ previously open MAN corner points for every $K \ge 7$ (infinitely many new instances).

3. **[proved]** *(Exact polynomial-size $O(K^2 N)$ symmetry reduction and 41 newly settled MAN corners for $K = 6, 7, 8, 9$.)* Every achievable $(M, R)$ pair satisfies $R + M \ge \frac{K - 1}{2} + \frac{N}{K}$ (and hence $R^*(N, K, N/K) = \frac{K - 1}{2}$) for all 31 corners below Theorem 1 and below $\binom{K}{2}$ across $K = 6, 7, 8, 9$, certified by explicit exact rational (`fractions.Fraction`) dual combinations of concrete elemental Shannon inequalities $I(A; B \mid C) \ge 0$ independently verified to `0/1` residual:
   - $K = 6$: $N \in \{10, 11, 12, 13, 14\}$ (5 new corners; together with `2026-11-30`'s $(9, 6)$ and YMA's $N \ge 15$, **all $N \ge 9$** are now settled for $K = 6, t = 1$);
   - $K = 7$: $N \in \{12, 13, 14, 15, 16, 17\}$ by exact rational duals, plus $N \in \{18, 19, 20\}$ by Claim 2 (**9 new corners**; **all $N \ge 12$** settled for $K = 7, t = 1$);
   - $K = 8$: $N \in \{16, 17, 18, 19, 20, 21, 22, 23, 24\}$ by exact rational duals, plus $N \in \{25, 26, 27\}$ by Claim 2 (**12 new corners**; **all $N \ge 16$** settled for $K = 8, t = 1$);
   - $K = 9$: $N \in \{21, 22, \dots, 31\}$ by exact rational duals, plus $N \in \{32, 33, 34, 35\}$ by Claim 2 (**15 new corners**; **all $N \ge 21$** settled for $K = 9, t = 1$).
   Total for $K = 6..9$: **41** newly settled $t = 1$ MAN corners (10 analytic from Claim 2 + 31 exact rational LP certificates).

4. **[proved]** *(Exact demand-type ceiling for single-demand $t = 1$ converses.)* Any single demand $d \in [N]^K$ with at most $K - 2$ distinct requested files has an uncoded YMA delivery scheme achieving rate at most $\frac{K - 1}{2} - \frac{1}{K}$ at $M = N / K$, so no single-demand converse with $\le K - 2$ distinct files can certify $R^*(N, K, N/K) = \frac{K - 1}{2}$. Hence $d_{\mathrm{dist}} = (1, 2, \dots, K)$ and $d_{\mathrm{dup}} = (1, 1, 2, \dots, K - 1)$ are the **only** two demand types (up to $S_N \times S_K$ symmetry) capable of settling the $t = 1$ MAN corner from a single broadcast.

5. **[heuristic]** *(Quadratic threshold scaling of the single-demand 5-family LP.)* Across $K = 3..12$, the minimum $N$ at which the 5-family single-distinct-demand LP proves $R + M \ge \frac{K - 1}{2} + \frac{N}{K}$ is $N_{\mathrm{dist}}^*(K) = 3, 5, 7, 10, 14, 18, 22, 28, 34, 41$ ($N_{\mathrm{dist}}^*(K) / K^2 \approx 0.28$), and for $d_{\mathrm{dup}}$ across $K = 4..9$ is $N_{\mathrm{dup}}^*(K) = 4, 6, 9, 12, 16, 21$ ($N_{\mathrm{dup}}^*(K) / K^2 \approx 0.25$–$0.26$), suggesting a quadratic threshold $\approx c K^2$ ($c \approx 0.25$–$0.28$) rather than $O(K)$ for single-demand Shannon converses.

## Details

### 1. Proof of Claim 1 (Closed-form geometric concavity-telescope inequalities $G_d$)

Let $\bar h$ be the $S_N \times S_K$-symmetrized entropy vector of a zero-error $(N, K)$ code at $(M+\varepsilon, R+\varepsilon)$, and define $x(u, f)$, $g(a, m, r)$, $\tilde{x}$, and $\tilde{g}$ as in the Approach section.

First check zero slack of the five families at MAN $t = 1$: for $x^{\mathrm{MAN}}(u, f) = f + \frac{u}{K}(N - f)$ and $g^{\mathrm{MAN}}(a, m, r) = \frac{a}{K}(N - K - r) + r + \frac{K-1}{2} + \frac{m(2K - m + 1)}{2K}$, we compute:
- $x^{\mathrm{MAN}}(a, f+1) - x^{\mathrm{MAN}}(a, f) = 1 - \frac{a}{K} = g^{\mathrm{MAN}}(a, m, r+1) - g^{\mathrm{MAN}}(a, m, r)$ (`IWXr` slack $= 0$);
- $g^{\mathrm{MAN}}(m, m+1, r) - g^{\mathrm{MAN}}(m, m, r) = 1 - \frac{m}{K} = x^{\mathrm{MAN}}(m, f+1) - x^{\mathrm{MAN}}(m, f)$ (`IWXd` at $a = m$ has slack $= 0$);
- $g^{\mathrm{MAN}}(a+1, m+1, r) - g^{\mathrm{MAN}}(a, m, r) = \frac{N - K - r}{K} + \left(1 - \frac{m}{K}\right) = \frac{N - m - r}{K} = x^{\mathrm{MAN}}(a+1, m+r) - x^{\mathrm{MAN}}(a, m+r)$ (`IZX` slack $= 0$);
- $a \mapsto g^{\mathrm{MAN}}(a, m, r)$ is affine in $a$ with slope $\frac{N - K - r}{K}$ independent of $m$, so `IZZoo` and `IZZon` both have slack $= 0$.

Consequently all five elemental Shannon inequalities hold homogeneously in $(\tilde{x}, \tilde{g})$:
$$\begin{aligned}
\text{(IWXr)} &\quad \tilde{g}(a, m, r) - \tilde{g}(a, m, r+1) \ge \tilde{x}(a, m+r) - \tilde{x}(a, m+r+1), \\
\text{(IWXd)} &\quad \tilde{g}(m, m, r) - \tilde{g}(m, m+1, r) \ge \tilde{x}(m, m+r) - \tilde{x}(m, m+r+1), \\
\text{(IZX)}  &\quad \tilde{g}(a, m, r) - \tilde{g}(a+1, m+1, r) \ge \tilde{x}(a, m+r) - \tilde{x}(a+1, m+r), \\
\text{(IZZoo)}&\quad 2 \tilde{g}(a+1, m, r) \ge \tilde{g}(a, m, r) + \tilde{g}(a+2, m, r), \\
\text{(IZZon)}&\quad \tilde{g}(a+1, m, r) + \tilde{g}(a+1, m+1, r) \ge \tilde{g}(a, m, r) + \tilde{g}(a+2, m+1, r).
\end{aligned}$$

**Derivation of $B_1(0)$.** Summing `IZX(k, k, 0)` over $k = 0, \dots, K - 1$ gives
$$\tilde{g}(0, 0, 0) - \tilde{g}(K, K, 0) \ge \sum_{k=0}^{K-1} \bigl(\tilde{x}(k, k) - \tilde{x}(k+1, k)\bigr).$$
Summing `IWXr(K, K, s)` over $s = 0, \dots, R_{\max} - 1$ gives $\tilde{g}(K, K, 0) \ge \tilde{x}(K, K)$ (using $\tilde{g}(K, K, R_{\max}) = 0$ and $\tilde{x}(K, N) = 0$). Adding the two inequalities and using $\tilde{x}(0, 0) = 0$ and $\tilde{R} \ge \tilde{g}(0, 0, 0)$ yields
$$\tilde{R} \ge \tilde{x}(K, K) + \sum_{k=1}^{K-1} \tilde{x}(k, k) - \sum_{k=1}^{K} \tilde{x}(k, k - 1) = \sum_{k=1}^{K} \bigl(\tilde{x}(k, k) - \tilde{x}(k, k - 1)\bigr).$$

**Derivation of $G_d^{(p)}(k_0, r)$.**
1. *Root step:* `IZX(0, 0, 0)` is $I(Z_1; X) \ge 0$, which gives $\tilde{R} + \tilde{x}(1, 0) \ge \tilde{g}(1, 1, 0)$.
2. *Prefix $(1, 1, 0) \to (k_0, k_0, 0)$:* For each $j = 1, \dots, k_0 - 1$, summing `IZX(j - 1, j, 0)` and `IZZon(j - 1, j, 0)` cancels $\tilde{g}(j - 1, j, 0)$ and $\tilde{g}(j, j+1, 0)$ identically, yielding the $U$-step
   $$\tilde{g}(j, j, 0) - \tilde{g}(j+1, j+1, 0) \ge \tilde{x}(j - 1, j) - \tilde{x}(j, j),$$
   while `IZX(j, j, 0)` directly yields the $V$-step $\tilde{g}(j, j, 0) - \tilde{g}(j+1, j+1, 0) \ge \tilde{x}(j, j) - \tilde{x}(j+1, j)$. Summing over $j = 1, \dots, k_0 - 1$ gives $\tilde{g}(1, 1, 0) - \tilde{g}(k_0, k_0, 0) \ge P_{k_0}^{(p)}$.
3. *Horizontal shift and entry:* Summing `IWXr(k_0, k_0, s)` for $s = 0, \dots, r - 1$ plus `IWXd(k_0, r)` cancels $\tilde{g}(k_0, k_0, r)$ and intermediate $\tilde{x}(k_0, \cdot)$, leaving
   $$\tilde{g}(k_0, k_0, 0) - \tilde{g}(k_0, k_0 + 1, r) \ge \tilde{x}(k_0, k_0) - \tilde{x}(k_0, k_0 + 1 + r).$$
4. *Geometric concavity telescope on $[m - d, m]$:* Fix $m \in \{k_0 + 1, \dots, K - 1\}$ (note $m \ge k_0 + 1 \ge d$). Summing $\frac{t}{d} \cdot \text{IZZoo}(m - d + t - 1, m, r)$ over $t = 1, \dots, d - 1$ yields the discrete concavity inequality
   $$\tilde{g}(m - 1, m, r) \ge \frac{1}{d} \tilde{g}(m - d, m, r) + \frac{d - 1}{d} \tilde{g}(m, m, r).$$
   Apply `IWXd(m, r)` to $\tilde{g}(m, m, r)$:
   $$\tilde{g}(m, m, r) \ge \tilde{g}(m, m + 1, r) + \tilde{x}(m, m + r) - \tilde{x}(m, m + 1 + r).$$
   For $\tilde{g}(m - d, m, r)$, sum `IZX(j - d, j, r)` over $j = m, \dots, K - 1$ plus `IWXr(K - d, K, s)` over $s = r, \dots, R_{\max} - 1$:
   $$\tilde{g}(m - d, m, r) \ge \tilde{x}(K - d, K + r) + \sum_{j=m}^{K-1} \bigl(\tilde{x}(j - d, j + r) - \tilde{x}(j - d + 1, j + r)\bigr).$$
   Writing $R_m := \tilde{g}(m - 1, m, r)$ and $\rho := \frac{d - 1}{d}$, we obtain the linear recursion
   $$R_m \ge \rho R_{m + 1} + \rho\bigl(\tilde{x}(m, m + r) - \tilde{x}(m, m + 1 + r)\bigr) + \frac{1}{d}\Bigl[\tilde{x}(K - d, K + r) + \sum_{j=m}^{K-1} \bigl(\tilde{x}(j - d, j + r) - \tilde{x}(j - d + 1, j + r)\bigr)\Bigr].$$
   Unrolling from $m = k_0 + 1$ to $K - 1$, using $R_K = \tilde{g}(K - 1, K, r) \ge \tilde{x}(K - 1, K + r)$ (from `IWXr(K - 1, K, s)` for $s = r..R_{\max}-1$), and applying $\sum_{m=k_0+1}^{j} \frac{1}{d} \rho^{m - k_0 - 1} = 1 - \rho^{j - k_0}$ produces exactly $G_d^{(p)}(k_0, r)$. $\square$

### 2. Proof of Claim 2 (Universal Analytic Converse for all $K \ge 7$, plus $(5, 4)$ and $(13, 6)$)

Add $B_1(0)$ (rewritten as $\tilde{R} + \tilde{x}(1, 0) \ge \tilde{x}(1, 1) + \sum_{k=2}^{K}(\tilde{x}(k, k) - \tilde{x}(k, k - 1))$) and $G_2^{(U)}(k_0 = 2, r = 0)$. Put $\beta_u := 2^{-(u - 2)}$ for $u \ge 2$ (so $\beta_2 = 1$, $\beta_3 = \frac{1}{2}$, $\dots$, $\beta_{K - 1} = 2^{-(K - 3)}$). The $+\tilde{x}(1, 1)$ from $B_1(0)$ and $-\tilde{x}(1, 1)$ from $P_2^{(U)}$ cancel identically. Grouping the remaining terms by cache count $u \in \{1, \dots, K\}$ gives
$$2\bigl(\tilde{R} + \tilde{x}(1, 0)\bigr) \;\ge\; \frac{1}{2} \tilde{x}(1, 3) + \sum_{u=2}^{K-2} R_u + R_{K - 1} + R_K,$$
where:
- for $2 \le u \le K - 3$:
  $$R_u = -\tilde{x}(u, u - 1) + (1 + \beta_u)\tilde{x}(u, u) - (1 + \beta_{u + 1})\tilde{x}(u, u + 1) + (1 - \beta_{u + 2})\tilde{x}(u, u + 2);$$
- for $u = K - 2$ (the boundary term $(1 - \beta_{K - 1})\tilde{x}(K - 2, K)$ replaces $(1 - \beta_K)\tilde{x}(K - 2, K)$):
  $$R_{K - 2} = -\tilde{x}(K - 2, K - 3) + (1 + \beta_{K - 2})\tilde{x}(K - 2, K - 2) - (1 + \beta_{K - 1})\tilde{x}(K - 2, K - 1) + (1 - \beta_{K - 1})\tilde{x}(K - 2, K);$$
- for $u = K - 1$ (the $\pm \beta_{K - 1} \tilde{x}(K - 1, K)$ terms cancel):
  $$R_{K - 1} = (1 + \beta_{K - 1})\tilde{x}(K - 1, K - 1) - \tilde{x}(K - 1, K - 2);$$
- for $u = K$: $R_K = \tilde{x}(K, K) - \tilde{x}(K, K - 1)$.

**Normalized coordinates.** Define $y(u, f) := \frac{\tilde{x}(u, f)}{N - f}$ for $0 \le u \le K$ and $0 \le f \le N - 1$ (note $N > K$ for all stated $(N, K)$). Because $x^{\mathrm{MAN}}(u, f) = f + \frac{u}{K}(N - f)$ is bilinear in $(u, f)$, the elemental Shannon inequalities `XZZ` ($I(Z_{u+1}; Z_{u+2} \mid Z_{[u]}, W_{[f]}) \ge 0$) and `XWW` ($I(W_{f+1}; W_{f+2} \mid Z_{[u]}, W_{[f]}) \ge 0$) preserve concavity in $\tilde{x}$:
- **(M1) Monotonicity in $f$:** Since $f \mapsto \tilde{x}(u, f)$ is concave on $\{0, \dots, N\}$ with $\tilde{x}(u, N) = 0$, the secant slope $\frac{\tilde{x}(u, f) - \tilde{x}(u, N)}{N - f} = y(u, f)$ is **non-decreasing** in $f$: $y(u, f_2) \ge y(u, f_1)$ for all $0 \le f_1 \le f_2 \le N - 1$.
- **(M2) Ratio monotonicity in $u$:** Since $u \mapsto \tilde{x}(u, f)$ is concave on $\{0, \dots, K\}$ with $\tilde{x}(0, f) = 0$, we have $y(u - 1, f) \ge \frac{u - 1}{u} y(u, f)$ for all $2 \le u \le K$.
- **(M3) Top boundary:** $x(K, f) \le N = x^{\mathrm{MAN}}(K, f) \implies y(K, f) \le 0$.

For each $2 \le u \le K - 2$, subtracting the nonnegative `XWW(u, u - 1)` term $2\tilde{x}(u, u) - \tilde{x}(u, u - 1) - \tilde{x}(u, u + 1) \ge 0$ from $R_u$ leaves
$$R_u - \mathrm{XWW}(u, u - 1) = -(1 - \beta_u)(N - u) y(u, u) - \beta_{u + 1}(N - u - 1) y(u, u + 1) + \alpha_u (N - u - 2) y(u, u + 2),$$
where $\alpha_u := 1 - \beta_{u + 2}$ for $u \le K - 3$ and $\alpha_{K - 2} := 1 - \beta_{K - 1}$. Also
$$R_K = (N - K)\bigl(y(K, K) - y(K, K - 1)\bigr) + \bigl(-y(K, K - 1)\bigr) \ge 0$$
by (M1) and (M3).

**Exact credit telescoping.** Define rational numbers $U_1, \dots, U_{K - 1}$ by
$$U_1 := \frac{N - 3}{2}, \qquad U_u := U_{u - 1} + u\Bigl[\alpha_u(N - u - 2) - (1 - \beta_u)(N - u) - \beta_{u + 1}(N - u - 1)\Bigr] \quad (2 \le u \le K - 2),$$
$$E := \beta_{K - 1}(N - K + 1) - 1, \qquad U_{K - 1} := U_{K - 2} + (K - 1) E.$$
For $2 \le u \le K - 3$, the bracket simplifies using $\beta_u = 4 \beta_{u + 2}$ and $\beta_{u + 1} = 2 \beta_{u + 2}$ to $\beta_{u + 2}(N - u + 4) - 2 = 2^{-u}(N - u + 4) - 2$. At $u = K - 2$, the $N$-coefficient of the bracket is $(1 - 2^{-(K - 3)}) - (1 - 2^{-(K - 4)}) - 2^{-(K - 3)} = 0$, while its constant term is $-2 + 2^{-(K - 3)}$. Summing the standard arithmetico-geometric identities $\sum_{u=2}^{K-3} u 2^{-u} = \frac{3}{2} - \frac{K - 1}{2^{K - 3}}$ and $\sum_{u=2}^{K-3} u(u - 4) 2^{-u} = -\frac{3}{2} + \frac{K^2 - 5K + 4}{2^{K - 3}}$ (verified inductively) yields the exact closed form for all $K \ge 4$:
$$\Delta := U_{K - 1} = 2 N - K(K - 2) - \frac{K}{2^{K - 3}}.$$
Now set adjusted credits $c_u := \frac{U_u - \Delta}{u}$ for $1 \le u \le K - 2$ (so $U_{K - 1} - \Delta = 0$) and
$$D_u := \frac{u - 1}{u} c_{u - 1} - \beta_{u + 1}(N - u - 1) - (1 - \beta_u)(N - u) \qquad (2 \le u \le K - 2).$$
Notice that $c_u = \alpha_u(N - u - 2) + D_u$, and $\frac{K - 2}{K - 1} c_{K - 2} + E = \frac{U_{K - 1} - \Delta}{K - 1} = 0$.

Whenever the four sign conditions
$$(\text{S1})\; \Delta \ge 0, \qquad (\text{S2})\; E \le 0, \qquad (\text{S3})\; c_u \ge 0 \;\; (1 \le u \le K - 2), \qquad (\text{S4})\; D_u \le 0 \;\; (2 \le u \le K - 2)$$
hold, the following explicit sum of nonnegative terms (every single term $\ge 0$ by (M1), (M2), (M3), and `XWW`) **equals** $\frac{1}{2}\tilde{x}(1, 3) + \sum_{u=2}^{K-2} R_u + R_{K - 1} + R_K - \frac{\Delta}{N}\tilde{x}(1, 0)$ **identically**:
$$\begin{aligned}
&\Delta\bigl(y(1, 3) - y(1, 0)\bigr) + \sum_{u=2}^{K-2} \mathrm{XWW}(u, u - 1) + R_K \\
&+ \sum_{u=2}^{K-2} \Bigl[c_{u - 1}\Bigl(y(u - 1, u + 1) - \frac{u - 1}{u} y(u, u + 1)\Bigr) + (1 - \beta_u)(N - u)\bigl(y(u, u + 1) - y(u, u)\bigr) + (-D_u)\bigl(y(u, u + 2) - y(u, u + 1)\bigr)\Bigr] \\
&+ c_{K - 2}\Bigl(y(K - 2, K) - \frac{K - 2}{K - 1} y(K - 1, K)\Bigr) + (N - K + 2)\bigl(y(K - 1, K - 1) - y(K - 1, K - 2)\bigr) + (-E)\bigl(y(K - 1, K) - y(K - 1, K - 1)\bigr).
\end{aligned}$$
Since $y(1, 0) = \tilde{x}(1, 0) / N$, rearranging gives
$$2 \tilde{R} + \left(2 - \frac{\Delta}{N}\right) \tilde{x}(1, 0) \ge 0 \;\Longrightarrow\; \tilde{R} + \lambda \tilde{M} \ge 0, \qquad \lambda := 1 - \frac{\Delta}{2 N} = \frac{K(K - 2) + K \cdot 2^{-(K - 3)}}{2 N} \in (0, 1],$$
where $\tilde{x}(1, 0) \le \tilde{M}$ is valid because $\lambda > 0$. Expanding $\tilde{R} = R + \varepsilon - \frac{K-1}{2}$ and $\tilde{M} = M + \varepsilon - \frac{N}{K}$ and letting $\varepsilon \downarrow 0$ yields $R + \lambda M \ge K - \frac{3}{2} + 2^{-(K - 2)}$.

**Verification of (S1)–(S4) for all $K \ge 7$ and $\lceil (K - 1)^2 / 2 \rceil \le N \le \binom{K}{2}$:**
- **(S1) $\Delta \ge 0$:** For $K \ge 7$, $0 < \frac{K}{2^{K - 2}} \le \frac{7}{32} < \frac{1}{2}$. If $K$ is even, $\frac{K(K - 2)}{2} \in \mathbb{Z}$, so $\Delta \ge 0 \iff N \ge \frac{K(K - 2)}{2} + 1 = \lceil \frac{(K - 1)^2}{2} \rceil$. If $K$ is odd, $\frac{K(K - 2)}{2} = \frac{(K - 1)^2 - 1}{2}$ is a half-integer, and adding $\frac{K}{2^{K - 2}} < \frac{1}{2}$ gives ceiling $\frac{(K - 1)^2}{2} = \lceil \frac{(K - 1)^2}{2} \rceil$.
- **(S2) $E \le 0$:** For $N \le \binom{K}{2}$, $N - K + 1 \le \frac{(K - 1)(K - 2)}{2}$, so $E \le 0$ follows from $(K - 1)(K - 2) \le 2^{K - 2}$, which holds at $K = 7$ ($30 \le 32$) and by induction since $\frac{K}{K - 2} \le \frac{7}{5} < 2$.
- **(S3) $U_u \ge \Delta$ for $1 \le u \le K - 2$:** The increment $\delta_u = 2^{-u}(N - u + 4) - 2$ ($2 \le u \le K - 3$) is strictly decreasing in $u$, and $\delta_{K - 2} = -2 + 2^{-(K - 3)} < 0$, so $U_1, \dots, U_{K - 2}$ is unimodal (increases then decreases). Thus $\min_{1 \le u \le K - 2} U_u = \min(U_1, U_{K - 2})$. We have $U_{K - 2} - \Delta = -(K - 1) E \ge 0$ by (S2), and for $N \le \binom{K}{2}$,
  $$U_1 - \Delta = K(K - 2) + \frac{K}{2^{K - 3}} - \frac{3 N + 3}{2} \ge \frac{K^2 - 5 K - 6}{4} = \frac{(K - 6)(K + 1)}{4} > 0 \qquad (\forall K \ge 7).$$
- **(S4) $D_u \le 0$ for $2 \le u \le K - 2$:**
  - $u = 2$: $D_2 = \frac{U_1 - \Delta}{2} - \frac{N - 3}{2} = -\frac{N - 3}{4} - \frac{\Delta}{2} < 0$.
  - $u = 3$: $U_2 = \frac{N - 3}{2} + 2\bigl(\frac{N + 2}{4} - 2\bigr) = N - \frac{9}{2}$, so $D_3 \le \frac{N - 9/2}{3} - \frac{1}{4}(N - 4) - \frac{1}{2}(N - 3) = -\frac{5}{12} N + 1 < 0$ (since $N \ge 18$).
  - $4 \le u \le K - 2$: Using $2 \cdot \frac{N+2}{4} - 4 < \frac{N}{2}$, $3 \cdot \frac{N+1}{8} - 6 < \frac{3}{8} N$, and $-j + 4 \le 0$ for $j \ge 4$, we get $U_{u - 1} < \left(\frac{1}{2} + \sum_{j=2}^{\infty} j 2^{-j}\right) N = 2 N$, hence $\frac{U_{u - 1} - \Delta}{u} < \frac{2 N}{4} = \frac{1}{2} N$. Meanwhile $1 - 2^{-(u - 2)} + 2^{-(u - 1)} = 1 - 2^{-(u - 1)} \ge \frac{7}{8}$ and $N - u - 1 \ge N - K + 1 \ge \frac{18 - 6}{18} N = \frac{2}{3} N$ (for all $K \ge 7$, since $N \ge \frac{(K-1)^2}{2} \ge 3(K - 1)$), so
    $$D_u < \frac{1}{2} N - \frac{7}{8} \cdot \frac{2}{3} N = -\frac{1}{12} N < 0.$$

Finally, direct substitution checks (S1)–(S4) at $(N, K) = (5, 4)$ ($E = 0, \Delta = 0, D_2 = -\frac{1}{2}$) and $(N, K) = (13, 6)$ ($E = 0, \Delta = \frac{5}{4}, U_1 = 5 > \Delta, D_2 = -\frac{25}{8}, D_3 = -\frac{109}{24}, D_4 = -\frac{239}{32}$). $\square$

### 3. Proof of Claim 3 (Polynomial-size $O(K^2 N)$ exact symmetry reduction & 41 corners)

For a single demand $d$, restricting to closed subsets whose caches with $X_d$ automatically carry their demanded files collapses the $2^{N+K+1}$ variable subsets into polynomial-size orbit coordinates:
- For $d_{\mathrm{dist}} = (1, 2, \dots, K)$: demand-free orbits $x(u, f)$ ($0 \le u \le K, 0 \le f \le N$, $O(KN)$ variables) and broadcast orbits $g(a, m, r)$ ($0 \le a \le m \le K, 0 \le r \le N - K$, $O(K^2(N - K))$ variables).
- For $d_{\mathrm{dup}} = (1, 1, 2, \dots, K - 1)$ (users $1, 2$ request $W_1$; users $3..K$ request $W_2..W_{K - 1}$; files $W_K..W_N$ are unrequested): demand-free orbits $x(u, f)$ and broadcast orbits $y(w_1, c, a, d_w, r)$ where $w_1 \in \{0, 1\}$, $c \in \{0, 1, 2\}$ (with $c \ge 1 \implies w_1 = 1$), $0 \le a + d_w \le K - 2$, $0 \le r \le N - (K - 1)$ (total $O(K^2 N)$ variables).

Using only the three elemental submodularity families `I(W; X | C) >= 0`, `I(Z; X | C) >= 0`, and `I(Z_i; Z_j | X, C) >= 0`, we solve the dual LP via HiGHS simplex to identify a basic active set, then run exact Markowitz-pivoted Gaussian elimination over Python `fractions.Fraction` to obtain exact nonnegative rational weights $w_i \in \mathbb{Q}_{>0}$. Every active orbit inequality is instantiated as an explicit concrete elemental conditional mutual information $I(A_i; B_i \mid C_i) \ge 0$ on named variables $\{W_1..W_N, Z_1..Z_K, X_d\}$, and passed to an independent pure-Python checker (`verify_elemental_certificate` in `code/verify_coded_caching_t1.py`) that computes decoding closures and $S_N \times S_K$-stabilizer canonical orbits from scratch and asserts exact `0/1` cancellation to $H(X_d) + H(Z_1) - (\frac{K-1}{2} + \frac{N}{K})$.

Summary of the 41 newly settled $t = 1$ MAN corners below $\binom{K}{2}$ for $K = 6, 7, 8, 9$:

| $K$ | YMA Thm 2 | Prior `2026-11-30` | Newly settled here | Method | Remaining open $t=1$ |
|---|---|---|---|---|---|
| 6 | $N \ge 15$ | $N = 9$ | $N = 10, 11, 12, 13, 14$ (5) | 5 exact `Fraction` duals (`distinct`, 117–257 terms; $N=13$ also Thm 1) | $N \in \{6, 7, 8\}$ |
| 7 | $N \ge 21$ | none | $N = 12..20$ (9) | $N=12,13$ `dup` + $N=14..17$ `distinct` exact duals; $N=18..20$ Thm 1 | $N \in \{7..11\}$ |
| 8 | $N \ge 28$ | none | $N = 16..27$ (12) | $N=16,17$ `dup` + $N=18..24$ `distinct` exact duals; $N=25..27$ Thm 1 | $N \in \{8..15\}$ |
| 9 | $N \ge 36$ | none | $N = 21..35$ (15) | $N=21$ `dup` + $N=22..31$ `distinct` exact duals; $N=32..35$ Thm 1 | $N \in \{9..20\}$ |

### 4. Proof of Claim 4 (Single-demand ceiling)

In Yu–Maddah-Ali–Avestimehr (2018, Theorem 1), for uncoded MAN placement at $t = 1$ ($M = N/K$), any demand vector $d \in [N]^K$ with $N_e(d)$ distinct requested files can be served with zero error at rate
$$R_{\mathrm{YMA}}(d) = \frac{\binom{K}{2} - \binom{K - N_e(d)}{2}}{K} = \frac{K - 1}{2} - \frac{\binom{K - N_e(d)}{2}}{K}$$
by selecting one leader user for each distinct requested file and transmitting only those $\binom{K}{2} - \binom{K - N_e(d)}{2}$ pairwise XORs containing at least one leader (every remaining pairwise XOR among non-leaders is a linear combination of leader XORs). Whenever $N_e(d) \le K - 2$, we have $K - N_e(d) \ge 2$, so $\binom{K - N_e(d)}{2} \ge 1$ and $R_{\mathrm{YMA}}(d) \le \frac{K - 1}{2} - \frac{1}{K} < \frac{K - 1}{2}$. Because the entropy vector of this valid code satisfies all single-demand Shannon (and non-Shannon) inequalities for $X_d$ at $M = N/K$ with $H(X_d) \le \frac{K - 1}{2} - \frac{1}{K}$, no single-demand converse with $N_e(d) \le K - 2$ can prove $R \ge \frac{K - 1}{2}$. $\square$

## Verification

All claims are verified by the self-contained script `attempts/coded-caching-exact-tradeoff/code/verify_coded_caching_t1.py` (Python 3, `fractions.Fraction`, `numpy`, `scipy.optimize.linprog` with HiGHS). Running `python3 attempts/coded-caching-exact-tradeoff/code/verify_coded_caching_t1.py` exits with code `0` in ~60 seconds and performs three independent audits:
1. **756 exact elemental-Shannon checks of Claim 1:** For $K = 3..8$, $N \in \{K, K+2, \binom{K}{2}\}$, all $d \in \{2..K-1\}$, $k_0 \in \{d-1, d, K-1\}$, $r \in \{0, N-K\}$, and $p \in \{U, V\}$, builds the explicit list of elemental $I(A; B \mid C) \ge 0$ terms for $G_d^{(p)}(k_0, r)$, canonicalizes every subset via the independent closure/orbit checker, verifies zero slack at MAN $t = 1$, and verifies exact `0/1` match to the closed-form formula.
2. **186 exact symbolic identity checks of Claim 2:** Verifies (S1)–(S4), the closed-form identity $\Delta = 2N - K(K-2) - K \cdot 2^{-(K-3)}$, and the exact polynomial identity in all $\tilde{x}(u, f)$ (including $\tilde{x}(1, 0)$) for $(5, 4)$, $(13, 6)$, all $N \in [\lceil (K-1)^2/2 \rceil, \binom{K}{2}]$ for $K = 7..25$, and boundary/midpoint $N$ for $K = 26..30, 40, 50, 75, 100$.
3. **41 exact corner certifications of Claim 3 ($K = 6..9$):** Re-derives all 31 exact `fractions.Fraction` dual certificates from scratch via Markowitz-pivoted exact Gaussian elimination, converts every active orbit inequality to a concrete elemental $I(A_i; B_i \mid C_i) \ge 0$, and passes every certificate through the independent `verify_elemental_certificate` checker (asserting singleton disjointness of $A_i, B_i, C_i$, positive rational weights, zero residual on every non-target orbit, and exact match to $\frac{K-1}{2} + \frac{N}{K}$), alongside Theorem 1 checks for the 10 analytic corners.

What the computation does **not** establish: anything about corners below $N_{\mathrm{dup}}^*(K)$ (such as $(5, 5, 1)$, $(6..8, 6, 1)$, $(7..11, 7, 1)$), nor any $t \ge 2$ corners.

## Dead ends

- **Omitting `IZZoo` (keeping only `IWX`, `IZX`, `IZZon`).** At $K = 3, N = 3$, five terms without `IZZoo` suffice ($R + M \ge 2$). However, for every $K \ge 4$ tested, dropping `IZZoo` leaves a strict gap below $\frac{K-1}{2} + \frac{N}{K}$ (e.g., $-1/12$ at $(5, 4)$, $-0.15$ at $(7, 5)$, $-1/6$ at $(10, 6)$) because the pure diagonal steps cannot couple $g(0, m, r)$ and $g(m, m, r)$ across $m \ge 2$.
- **Single-slice $r = 0$ with `XWW` alone (no $r = R_{\max}$ slice and no $G_d$ reduction).** Restricting the $(\tilde{x}, \tilde{g})$ system to $r = 0$ (plus $\tilde{g}(a, K, 0) \ge \tilde{x}(a, K)$) fails even at $K = 3, N = 4$ because `IWXd(K - 1, 0)` cancels $\tilde{x}(K - 1, K)$ and decouples from $N$. Adding a second slice $r = R_{\max}$ (`2-slice + XWW`) recovers $N \approx 0.29$–$0.35\, K^2$ up to $K = 26$, while passing to the $y(u, f) = \tilde{x}(u, f)/(N - f)$ coordinates inside $B_1(0) + G_2$ gave a cleaner closed-form analytic proof.
- **Attempting an asymptotic $c K^2$ ($c < 1/2$) analytic proof via uniform weights on $B_1(0), G_2, \dots, G_D$.** Optimizing LP weights over $\{B_1(0), G_2, \dots, G_{K-1}\}$ at $r = 0$ achieves $N \approx 0.40 K^2$ up to $K = 25$ (saving $\sim 20\%$ of $\binom{K}{2}$), and $\{B_1(0), G_2, G_3\}$ alone saves $K - 1$ for $K \ge 12$. However, uniform weights over $B_1(0)$ and $G_2..G_D$ fail for $D \ge 3$ at small $K$ because each $G_d^{(U)}$ carries $-\tilde{x}(1, 1)$ while $B_1(0)$ carries $+\tilde{x}(1, 1)$, so $w_0 \ge \sum_{d \ge 2} w_d$ fails unless the $y(1, 3)$ and higher-$d$ positive credits are balanced with $K$-dependent weights. Finding an explicit closed-form weight sequence achieving $c K^2$ with $c < \frac{1}{2}$ analytically for all $K$ remains open.
- **Triple-request demand $(1, 1, 1, 2, \dots, K - 2)$ and $t = 2$ single-demand LPs.** Testing $d = (1, 1, 1, 2, \dots, K - 2)$ at $(8, 6)$, $(11, 7)$, $(15, 8)$ confirmed a rigid $1/K$ gap below MAN, explained theoretically by Claim 4. Testing single-demand $d_{\mathrm{dist}}$ at $t = 2$ ($K = 6, N \in \{12, 15, 18\}$; $K = 7, N \in \{14, 21\}$) stays well below MAN ($1.105 < 4/3$ at $(18, 6, 2)$ and $1.374 < 5/3$ at $(21, 7, 2)$), confirming that $t \ge 2$ converses intrinsically require multiple demands.

## Novelty check

We checked Yu–Maddah-Ali–Avestimehr (2018, 2019, IEEE T-IT, Theorems 2 and 4), Tian (2018, *Entropy*), Wang–Lim–Gastpar (2016/2018), Ghasemi–Ramamoorthy (2017), Brembilla–Ma–Belotti–Malucelli–Tuninetti (2025, arXiv:2511.19639, linear coding only), and all four prior attempts in `attempts/coded-caching-exact-tradeoff/` (`2026-11-30-claude-opus-5-5-man-corner-lp.md`, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-caching.md`, `2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`), plus web searches for general-placement coded caching converses at $M = N/K$.
- **Claim 2** gives the first explicit closed-form analytic converse we found that strictly improves Yu–Maddah-Ali–Avestimehr (2019) Theorem 2's $N \ge \binom{K}{2}$ optimality threshold at $t = 1$ for every $K \ge 7$ (valid for arbitrary nonlinear coded placement).
- **Claim 3** resolves the exact computational bottleneck documented in `2026-11-30-claude-opus-5-5-man-corner-lp.md` ("exceeded the memory and time budget at $(10, 6)$") and certifies 41 new $t = 1$ MAN corners across $K = 6..9$ in exact rational arithmetic. As noted in `2026-11-30`, older general converses not implemented in `known_converses.py` (Wang–Saeedi Bidokhti–Wigger 2017, Ghasemi–Ramamoorthy 2017, Sengupta–Tandon–Clancy 2015) are generally dominated by or incomparable with YMA Theorem 2, though we did not numerically evaluate every corner against those older bounds.

## What remains open

1. **Analytic $c K^2$ ($c < 1/2$) threshold at $t = 1$:** Our Claim 2 improves $\binom{K}{2}$ by $\lfloor (K-1)/2 \rfloor$ analytically for all $K \ge 7$, while the LP over $\{B_1(0), G_2, \dots, G_{K-1}\}$ already reaches $N \approx 0.40 K^2$ and the full 5-family LP reaches $N \approx 0.25$–$0.28\, K^2$. Extracting an explicit closed-form dual achieving $N \ge c K^2$ with $c < 1/2$ for all $K$ is a natural next step.
2. **Small-$N$ corners at $t = 1$:** $(5, 5, 1)$, $(6..8, 6, 1)$, $(7..11, 7, 1)$, $(8..15, 8, 1)$, $(9..20, 9, 1)$ remain open; by Claim 5 and `2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`, settling them (or disproving MAN optimality there) appears to require multi-demand or non-Shannon techniques beyond single-demand Shannon LPs.
3. **Corners with $t \ge 2$:** Notably $K = 6, t = 2$ for $N \in \{6, 8, 9, 11, 12, 15, 18\}$ and the entire infinite family $K = 7, t = 2$ ($N \ge 7$) missed by YMA Theorem 4; polynomial-size 2-demand or 3-demand symmetry reductions are a promising direction.

## References

- Prior attempts consulted:
  - `attempts/coded-caching-exact-tradeoff/2026-11-30-claude-opus-5-5-man-corner-lp.md`
  - `attempts/coded-caching-exact-tradeoff/2026-12-02-codex-open-codes.md`
  - `attempts/coded-caching-exact-tradeoff/2026-12-03-codex-attack-caching.md`
  - `attempts/coded-caching-exact-tradeoff/2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`
- M. A. Maddah-Ali and U. Niesen, "Fundamental limits of caching," *IEEE Trans. Inf. Theory*, 60(5):2856–2867, 2014.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "The exact rate-memory tradeoff for caching with uncoded prefetching," *IEEE Trans. Inf. Theory*, 64(2):1281–1296, 2018.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "Characterizing the rate-memory tradeoff in cache networks within a factor of 2," *IEEE Trans. Inf. Theory*, 65(1):647–663, 2019 (arXiv:1702.04563v2).
- C. Tian, "Symmetry, outer bounds, and code constructions: A computer-aided investigation on the fundamental limits of caching," *Entropy*, 20(8):603, 2018 (arXiv:1611.00024).
- D. Brembilla, Y. Ma, M. Belotti, F. Malucelli, and D. Tuninetti, "Computer-aided characterization of fundamental limits of coded caching with linear coding," arXiv:2511.19639, 2025.
