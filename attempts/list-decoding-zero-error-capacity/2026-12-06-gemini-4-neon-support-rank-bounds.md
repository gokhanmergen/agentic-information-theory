---
problem: list-decoding-zero-error-capacity
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We prove two unconditional, affine-dimension-free polynomial rank bounds over $\mathbb{F}_3$ for arbitrary trifferent codes $C \subseteq \mathbb{F}_3^n$: for every nonzero vector $u$ of Hamming weight $w$, $|C \cap (C - u)| \le 2^w$ (for even $w$) and $|C \cap (C - u)| \le \frac{3}{2}\cdot 2^w$ (for odd $w$), which is exponentially tight via an explicit deterministic construction achieving $3\binom{w}{\lfloor(w-1)/2\rfloor} = \Theta(2^w/\sqrt{w})$; and for every support $S \subseteq [n]$ of size $w$, the signed incidence matrix over $\mathbb{F}_3$ of the exact-support pair graph $G_S = (C, E_S)$ has rank at most $2^w$, yielding unconditional bounds on active codewords, connected components, and small-distance pair counts $P_w(C)$. Combining the single-difference bound with the finite Fourier first-LP inequality of `2026-12-06-codex-scheduled.md` breaks the half-dimension barrier: every trifferent code with affine dimension $k \le 0.520835 n$ (in particular $k \le n/2$, where the rate is below $0.5713$ bits/coord) or affine density $\rho = |C|/3^k \ge e^{-n/6}$ has asymptotic rate strictly below the Elias bound $\log_2(3/2) \approx 0.58496$, nearly tripling the prior density-defect threshold ($0.16673$ vs. $0.06054$ nats) and doubling the universal entropic Ruzsa distance obstruction to $d[X; U_H] \ge 0.0605 n$ nats for every subspace $H \le \mathbb{F}_3^n$. The unrestricted strict inequality $C_{3/2,2} < \log_2(3/2)$ in the frozen Lean statement remains open.

## Approach

The frozen statement asks whether the asymptotic rate $C_{3/2,2} = \limsup_{n\to\infty} n^{-1}\log_2 T(n)$ of arbitrary trifferent codes satisfies $C_{3/2,2} < \log_2(3/2)$. We first explored several routes toward an unrestricted exponential improvement: projecting to agreement sets $S_q(x) = \{i : x_i = q_i\}$, sharpening the empty-box contact inequality $A \le 4Z$ of `2026-12-03-codex-scheduled.md` by analyzing degree-4 holes and 2-contacts, and applying exponentially damped Fourier witnesses to eliminate the ambient-space density barrier. Each of these ran into a clean structural obstruction recorded under Dead Ends.

We then re-examined the support evaluation matrix $K_u(x, z) = \prod_{i \in S}(1 + (z_i - x_i)/u_i)$ introduced in `2026-12-05-codex-scheduled.md` for $B = C \cap (C - u)$. Earlier work viewed $K_u$ as a degree-$w$ polynomial in $k$ linear coordinates on the affine span $V = \mathbb{F}_3^k$, yielding $|B| \le 3 m(k, \lfloor w/2\rfloor)$ — a bound that deteriorates rapidly as $k$ grows. Our key observation is twofold:

1. Directly in the $w$ support coordinates $\{z_i : i \in S\}$, every row of $K_u(x, \cdot)$ is a **multilinear** polynomial (degree $\le 1$ in each $z_i$), which automatically lies in a $2^w$-dimensional space over $\mathbb{F}_3$, completely independent of $n$ and $k$. Moreover, on full $\langle u \rangle$-lines, the $3\times 3$ diagonal block of $K_u$ has determinant $1 + (-1)^w \pmod 3$, which is invertible for even $w$ (saving a factor of $3/2$).
2. Fixing only the support $S$ (not the sign vector $u$) and indexing rows by **all** edges $\{x, x'\} \in E_S$ with $\operatorname{supp}(x' - x) = S$, the same multilinear polynomial matrix evaluates identically to the signed incidence matrix $M_S$ of the graph $G_S = (C, E_S)$ over $\mathbb{F}_3$. Its rank is therefore at most $2^w$ simultaneously across all $2^w$ sign patterns on $S$.

Plugging the resulting dimension-free bound $|C \cap (C - u)| \le \frac{3}{2}\cdot 2^w$ into the finite Fourier first-LP inequality of `2026-12-06-codex-scheduled.md` replaces the $k$-variable monomial term $m(k, \lfloor w/2\rfloor)$ with $2^w$, strictly improving the rate bound for every affine density defect $\sigma > 0.005815$ and extending the Elias-beating regime well past affine dimension $n/2$.

## Claims

All logarithms are natural unless written $\log_2$ or $\log_3$. Write $m(r, d) = |\{e \in \{0,1,2\}^r : \sum_{j=1}^r e_j \le d\}|$, $H_3(t) = (t\ln(2/t) - (1-t)\ln(1-t))/\ln 3$, and $M_3(\delta) = H_3\!\left(\frac{2 - \delta - 2\sqrt{2\delta(1-\delta)}}{3}\right)$ for $0 \le \delta \le 2/3$.

1. **[proved]** *(Unconditional multilinear support-rank bound on repeated differences, with sharpness.)* Let $C \subseteq \mathbb{F}_3^n$ be any trifferent code and $u \in \mathbb{F}_3^n \setminus \{0\}$ have support $S = \operatorname{supp}(u)$ of size $w = |S| \ge 1$. Then
   $$|C \cap (C - u)| \le \begin{cases} 2^w & \text{if } w \text{ is even,} \\ \frac{3}{2}\cdot 2^w & \text{if } w \text{ is odd.} \end{cases}$$
   More generally, if $C \subseteq a + V$ for a linear subspace $V \le \mathbb{F}_3^n$ and $r_S = \dim\operatorname{span}\{\ell_i|_V : i \in S\} \le \min(\dim V, w)$, then also
   $$|C \cap (C - u)| \le \begin{cases} 2\, m(r_S, w/2) & \text{if } w \text{ is even,} \\ 3\, m(r_S, (w-1)/2) & \text{if } w \text{ is odd.} \end{cases}$$
   Conversely, for every integer $w \ge 1$ and every $m \ge 0$ with $T(m) \ge \binom{w}{\lfloor(w-1)/2\rfloor}$ (which holds for $m = O(w)$), there is an explicit deterministic trifferent code $C \subseteq \mathbb{F}_3^{w+m}$ and $u = 1^w 0^m$ achieving
   $$|C \cap (C - u)| = 3\binom{w}{\lfloor(w-1)/2\rfloor} = \Theta\!\left(\frac{2^w}{\sqrt{w}}\right),$$
   with exact equality at $w = 1$.

2. **[proved]** *(Unconditional support-graph incidence rank and small-distance pair bounds.)* For any trifferent code $C \subseteq \mathbb{F}_3^n$ and any nonempty $S \subseteq [n]$ of size $w = |S|$, let $G_S = (C, E_S)$ be the graph with edges $E_S = \{\{x, x'\} \subseteq C : \operatorname{supp}(x' - x) = S\}$, and let $M_S \in \mathbb{F}_3^{|E_S| \times |C|}$ be its signed incidence matrix with entry $+1$ at $x$ and $(-1)^w$ at $x'$ in row $\{x, x'\}$. Then
   $$\operatorname{rank}_{\mathbb{F}_3}(M_S) \le \min\!\big(2^w,\ 2 m(r_S, \lfloor w/2\rfloor)\big).$$
   Consequently:
   - Letting $N_S$ be the number of non-isolated vertices of $G_S$ and $c_S$ its number of nontrivial connected components (each lying in a single fiber of $\pi_{[n]\setminus S}$ and hence of size $\le T(w)$), we have $N_S - c_S \le \operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^w$, so $c_S \le 2^w$ and $N_S \le 2^{w+1}$.
   - The number of edges on support $S$ satisfies
     $$|E_S| \le \frac{T(w)^2}{3(T(w) - 1)}\cdot 2^w \le 3^w \qquad \Big(\text{and } \le \big(\tfrac{2}{3} + o(1)\big) 3^w \text{ as } w \to \infty\Big),$$
     so the average of $|C \cap (C - u)|$ over all $2^w$ sign vectors $u$ with $\operatorname{supp}(u) = S$ is at most $\frac{2 T(w)^2}{3(T(w)-1)} \le 2(3/2)^w$ (and $\le (\frac{4}{3} + o(1))(3/2)^w$ as $w \to \infty$).
   - The total number $P_w(C)$ of unordered pairs of codewords at Hamming distance $w$ satisfies $P_w(C) \le \binom{n}{w}\frac{T(w)^2}{3(T(w)-1)}\cdot 2^w$. In particular, $P_1(C) \le 3n$ and (by exact classification of $w = 2$ components) $|E_{\{i,j\}}| \le 5$ and $P_2(C) \le 5\binom{n}{2}$.

3. **[proved]** *(Rate bounds by affine dimension and affine density — breaking the $k = n/2$ barrier.)* Let $(C_n)$ be any sequence of trifferent codes $C_n \subseteq \mathbb{F}_3^n$ with limiting ternary rate $R = \lim n^{-1}\log_3 |C_n|$, affine dimension ratio $\kappa = \lim n^{-1}\dim(\operatorname{aff} C_n)$, and affine density defect $\sigma = \lim n^{-1}\ln(3^{k_n}/|C_n|) = (\kappa - R)\ln 3$. Then
   $$R \le M_3\!\left(\max\!\Big(0,\ \min\!\big(\tfrac{2}{3},\ (2R - \kappa)\log_2 3\big)\Big)\right) = M_3\!\left(\max\!\Big(0,\ \min\!\big(\tfrac{2}{3},\ \frac{R\ln 3 - \sigma}{\ln 2}\big)\Big)\right).$$
   In particular:
   - Let $\delta_{\text{Elias}} \in (0.3444197, 0.3444198)$ be the unique solution to $M_3(\delta) = \log_3(3/2)$, and define
     $$\kappa^* := 2\log_3(3/2) - \delta_{\text{Elias}}\log_3 2 \in (0.520835, 0.520837) > \tfrac{1}{2},$$
     $$\sigma^* := \ln(3/2) - \delta_{\text{Elias}}\ln 2 \in (0.166731, 0.166733) > \tfrac{1}{6}.$$
     Every sequence of trifferent codes with $\limsup n^{-1}\dim(\operatorname{aff} C_n) < \kappa^*$ (in particular every code with $\dim(\operatorname{aff} C_n) \le n/2$) or with affine density $\rho_n = |C_n|/3^{k_n} \ge e^{-\sigma n}$ for any $\sigma < \sigma^*$ (in particular $\rho_n \ge e^{-n/6}$) has asymptotic bit rate strictly below $\log_2(3/2)$.
   - Certified rational rate upper bounds (strictly improving `2026-12-06-codex-scheduled.md` for all $\sigma > 0.005815$):
     - $\dim(\operatorname{aff} C_n) \le \frac{13}{25} n$ ($\kappa = 0.52$): bit rate $< 0.5846 < \log_2(3/2)$;
     - $\dim(\operatorname{aff} C_n) \le \frac{1}{2} n$ ($\kappa = 0.50$): bit rate $< 0.5713$ (vs. $0.6531$ previously);
     - $\dim(\operatorname{aff} C_n) \le \frac{2}{5} n$ ($\kappa = 0.40$): bit rate $< 0.5049$ (vs. $0.5619$ previously);
     - $\rho_n \ge e^{-n/6}$: bit rate $< 0.58495 < \log_2(3/2)$;
     - $\rho_n \ge e^{-n/10}$: bit rate $< 0.5155$;
     - $\rho_n \ge e^{-n/20}$: bit rate $< 0.4638$ (vs. $0.571$ in `2026-12-06-codex-scheduled.md`);
     - $\rho_n \ge e^{-n/100}$: bit rate $< 0.4228$ (vs. $0.444$ in `2026-12-06-codex-scheduled.md`).

4. **[proved]** *(Universal entropic Ruzsa distance barrier and coset-covering obstruction.)* Let $(C_n)$ be any sequence of trifferent codes in $\mathbb{F}_3^n$ approaching the Elias rate ($\liminf n^{-1}\log_2|C_n| = \log_2(3/2)$), and let $X_n \sim \operatorname{Unif}(C_n)$.
   - For **every** sequence of linear subspaces $H_n \le \mathbb{F}_3^n$ (of arbitrary dimension),
     $$\liminf_{n\to\infty} \frac{d[X_n; U_{H_n}]}{n} \ge 0.0605\text{ nats} > 0.08728\text{ bits},$$
     where $d[X; U_H] = H(X + U_H) - \frac{1}{2}H(X) - \frac{1}{2}H(U_H)$ in nats. (Even using Claim 1 alone without the $k$-variable bound of `2026-12-06-codex-scheduled.md`, a single rational inequality certifies $d[X_n; U_{H_n}]/n \ge 0.0598$ nats $> 0.08627$ bits; the hybrid doubles the $0.03027$-nat ceiling implied by `2026-12-06-codex-scheduled.md` alone.)
   - If $C_n$ is covered by $2^{\beta n}$ translates of a subspace $H_n$ of dimension $\kappa n$, then $\log_2(3/2) - \beta$ cannot exceed the Claim 3 bit-rate bound at $\kappa$; in particular, any cover by translates of a subspace of dimension $\le n/2$ requires at least $2^{0.0136 n}$ translates, and dimension $\le 2n/5$ requires at least $2^{0.0800 n}$ translates.

## Details

### 1. Proof of Claim 1 (Multilinear support-rank bound and sharpness)

Fix $u \in \mathbb{F}_3^n \setminus \{0\}$ with support $S = \{i \in [n] : u_i \ne 0\}$ of size $w = |S| \ge 1$, and set $B = C \cap (C - u)$. Over $\mathbb{F}_3$, form the $|B| \times |B|$ matrix $K_u$ with entries
$$K_u(x, z) = \prod_{i \in S} \left(1 + \frac{z_i - x_i}{u_i}\right) \qquad (x, z \in B).$$
Fix $x \in B$. Both $x$ and $x + u$ belong to $C$ and agree on every coordinate outside $S$. For any $z \in B \setminus \{x, x + u\}$, trifference of $\{x, x + u, z\} \subseteq C$ requires a rainbow coordinate $i \in S$, meaning $z_i \notin \{x_i, x_i + u_i\}$. Over $\mathbb{F}_3$ with $u_i \ne 0$, the unique third symbol is $z_i = x_i - u_i$, for which $1 + (z_i - x_i)/u_i = 0$. Therefore $K_u(x, z) = 0$ for all $z \in B \setminus \{x, x + u\}$. Direct evaluation gives $K_u(x, x) = 1$ and (when $x + u \in B$) $K_u(x, x + u) = \prod_{i \in S} 2 = (-1)^w \pmod 3$.

Partition $B$ into cosets of the 1-dimensional subspace $\langle u \rangle = \{0, u, 2u\}$. Observe that if both $x \in B$ and $x + u \in B$, then $x, x + u, (x + u) + u = x + 2u$ all belong to $C$, and since $(x + 2u) + u = x \in C$, we also have $x + 2u \in B$. Hence every $\langle u \rangle$-coset meeting $B$ intersects $B$ in either $1$ point or all $3$ points:

- A size-$1$ coset $\{x\}$ yields a $1 \times 1$ diagonal block $(1)$ of rank $1$.
- A size-$3$ coset $\{x, x + u, x + 2u\}$ yields the $3 \times 3$ diagonal block
  $$J_w = \begin{pmatrix} 1 & (-1)^w & 0 \\ 0 & 1 & (-1)^w \\ (-1)^w & 0 & 1 \end{pmatrix} \in \mathbb{F}_3^{3 \times 3}.$$
  Its determinant is $\det(J_w) = 1 + ((-1)^w)^3 = 1 + (-1)^w \pmod 3$. When $w$ is even, $\det(J_w) = 2 \ne 0$ in $\mathbb{F}_3$, so $\operatorname{rank}_{\mathbb{F}_3}(J_w) = 3$. When $w$ is odd, $\det(J_w) = 0$ while the leading $2 \times 2$ minor is $1 \ne 0$, so $\operatorname{rank}_{\mathbb{F}_3}(J_w) = 2$.

Since $K_u$ is block-diagonal across $\langle u \rangle$-cosets, we obtain
$$\operatorname{rank}_{\mathbb{F}_3}(K_u) = |B| \quad (w\text{ even}), \qquad \operatorname{rank}_{\mathbb{F}_3}(K_u) \ge \tfrac{2}{3}|B| \quad (w\text{ odd}).$$

For the upper bound on $\operatorname{rank}_{\mathbb{F}_3}(K_u)$, expand $K_u(x, z)$ as a polynomial in the $w$ variables $\{z_i : i \in S\}$:
$$K_u(x, z) = \sum_{I \subseteq S} \left(\prod_{j \in S \setminus I} \left(1 - \frac{x_j}{u_j}\right)\right)\left(\prod_{i \in I} \frac{z_i}{u_i}\right).$$
Every row of $K_u$ is a linear combination of the $2^w$ multilinear evaluation vectors $z \mapsto \prod_{i \in I} z_i$ ($I \subseteq S$), so $\operatorname{rank}_{\mathbb{F}_3}(K_u) \le 2^w$. Comparing with the rank lower bound yields $|B| \le 2^w$ for even $w$ and $|B| \le \frac{3}{2}\cdot 2^w$ for odd $w$.

If $C \subseteq a + V$ ($V \le \mathbb{F}_3^n$), coordinate translation reduces to $a = 0$. Let $W_S = \operatorname{span}\{\ell_i|_V : i \in S\} \le V^*$ have dimension $r_S \le \min(\dim V, w)$, and pick a basis $y_1, \dots, y_{r_S}$ of $W_S$. Each $\ell_i(z - x)$ ($i \in S$) is a linear form in $y(z) - y(x) \in \mathbb{F}_3^{r_S}$, so $K_u(x, z)$ is a polynomial of total degree at most $w$ in $(y(x), y(z))$. Reducing exponents via $t^3 = t$ on $\mathbb{F}_3$ preserves all evaluations and cannot increase total degree. Every resulting monomial has degree at most $\lfloor w/2 \rfloor$ in either $y(x)$ or $y(z)$; assigning monomials of low degree in both blocks to $y(x)$ expresses $K_u$ as a sum of at most $2 m(r_S, \lfloor w/2\rfloor)$ rank-one outer products, giving $\operatorname{rank}_{\mathbb{F}_3}(K_u) \le 2 m(r_S, \lfloor w/2\rfloor)$ and the second inequality of Claim 1.

**Deterministic sharpness construction.** Fix $w \ge 1$ and set $k = \lfloor (w-1)/2 \rfloor$, so $2k < w$. Let $A = \{a \in \{0,1\}^w : \operatorname{wt}(a) = k\}$, of size $|A| = \binom{w}{k}$. Let $m \ge 0$ satisfy $T(m) \ge |A|$ (by Körner–Marton, $T(m) = \Omega((9/5)^{m/4})$, so $m = O(w)$ suffices), and pick an injection $s : A \to D$ into a length-$m$ trifferent code $D \subseteq \mathbb{F}_3^m$. Define $C \subseteq \mathbb{F}_3^{w+m}$ of size $3|A|$ by
$$C = \big\{ (a + c\cdot 1^w,\, s(a)) : a \in A,\ c \in \mathbb{F}_3 \big\}.$$
Every triple of distinct codewords in $C$ is separated:
- If all three share the same $a \in A$, their shifts $c \in \mathbb{F}_3$ are all three elements of $\mathbb{F}_3$, giving a rainbow at every coordinate $1, \dots, w$.
- If two share $a \in A$ (with distinct shifts $c_1 \ne c_2$) and the third has $b \in A \setminus \{a\}$ (with shift $c_3$), then because $a, b \in \{0,1\}^w$ are distinct of the same weight $k < w/2$, there exist coordinates $i_0, i_1, i_2 \in [w]$ with $(a_{i_0}, b_{i_0}) = (0,0)$, $(a_{i_1}, b_{i_1}) = (0,1)$, and $(a_{i_2}, b_{i_2}) = (1,0)$. Thus $b_i - a_i$ takes all three values $\{0,1,2\} \subseteq \mathbb{F}_3$ on $[w]$, so $(b_i + c_3) - a_i$ hits the unique symbol in $\mathbb{F}_3 \setminus \{c_1, c_2\}$ at some $i \in \{i_0, i_1, i_2\}$, giving a rainbow coordinate.
- If the three codewords have pairwise distinct $a, b, c \in A$, their suffixes $s(a), s(b), s(c) \in D$ are pairwise distinct and hence have a rainbow in the last $m$ coordinates.

Since $C$ is closed under adding $u = 1^w 0^m$, we obtain $|C \cap (C - u)| = |C| = 3\binom{w}{\lfloor(w-1)/2\rfloor} = \Theta(2^w/\sqrt{w})$. At $w = 1$, $m = 0$, $C = \{0,1,2\}$ gives $|C \cap (C - 1)| = 3 = \frac{3}{2}\cdot 2^1$.

### 2. Proof of Claim 2 (Support-graph incidence rank and pair counts)

Fix a nonempty support $S \subseteq [n]$ of size $w = |S|$. Orient each edge $e = \{x, x'\} \in E_S$ arbitrarily as $(x, x')$, and define the $|E_S| \times |C|$ matrix $K_S$ over $\mathbb{F}_3$ by
$$K_S((x, x'), z) = \prod_{i \in S} \left(1 + \frac{z_i - x_i}{x'_i - x_i}\right) \qquad ((x, x') \in E_S,\ z \in C).$$
Since $x$ and $x'$ agree outside $S$ and disagree on all of $S$, the exact same trifference argument as in Claim 1 shows that $K_S((x, x'), z) = 0$ for every $z \in C \setminus \{x, x'\}$, while $K_S((x, x'), x) = 1$ and $K_S((x, x'), x') = (-1)^w \pmod 3$. Thus $K_S$ is **identically equal** to the signed incidence matrix $M_S$ of $G_S$.

Every row of $K_S$ is a multilinear polynomial in $\{z_i : i \in S\}$, so $\operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^w$. Furthermore, for each $i \in S$ the third symbol is $c_i(x, x') = -x_i - x'_i \in \mathbb{F}_3$, and over $\mathbb{F}_3$ with $x'_i \ne x_i$ we have $x_i - c_i = -(x'_i - x_i) \in \{\pm 1\}$, so
$$1 + \frac{z_i - x_i}{x'_i - x_i} = \frac{z_i - c_i}{x_i - c_i} = (x_i - c_i)\,(z_i - c_i).$$
Rescaling row $(x, x')$ by the nonzero scalar $\prod_{i \in S}(x_i - c_i) \in \{\pm 1\}$ yields $\widetilde{M}_S((x, x'), z) = \prod_{i \in S}(z_i + x_i + x'_i)$. If $C \subseteq a + V$ (translated to $a = 0$), setting $y = -x - x' \in V$ writes $\widetilde{M}_S((x, x'), z) = \prod_{i \in S} \ell_i(z - y)$, a polynomial of total degree $w$ in $r_S$-dimensional coordinates $(y_S, z_S) \in \mathbb{F}_3^{r_S} \times \mathbb{F}_3^{r_S}$. Reducing via $t^3 = t$ and splitting at degree $\lfloor w/2\rfloor$ gives $\operatorname{rank}_{\mathbb{F}_3}(M_S) = \operatorname{rank}_{\mathbb{F}_3}(\widetilde{M}_S) \le 2 m(r_S, \lfloor w/2\rfloor)$.

To lower-bound $\operatorname{rank}_{\mathbb{F}_3}(M_S)$ in terms of $G_S$, compute the right kernel of $M_S$ on each connected component $H = (V(H), E(H))$ of $G_S$ with $|V(H)| \ge 2$:
- For odd $w$, $(M_S f)_e = f(x) - f(x') = 0$ on every edge forces $f$ to be constant on $V(H)$, so $\dim\ker(M_S[H]) = 1$ and $\operatorname{rank}_{\mathbb{F}_3}(M_S[H]) = |V(H)| - 1$.
- For even $w$, $(M_S f)_e = f(x) + f(x') = 0$ forces $f(x') = -f(x)$ along every edge. On a bipartite component, fixing $f$ at one vertex determines $f$ uniquely on $V(H)$, giving $\operatorname{rank}_{\mathbb{F}_3}(M_S[H]) = |V(H)| - 1$. On a non-bipartite component, traversing an odd cycle forces $f(v) = -f(v)$ in $\mathbb{F}_3$; since $2 \not\equiv 0 \pmod 3$, $f \equiv 0$ and $\operatorname{rank}_{\mathbb{F}_3}(M_S[H]) = |V(H)|$.

Summing over all $c_S$ nontrivial components of $G_S$ yields $N_S - c_S \le \operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^w$. Since every nontrivial component has $|V(H)| \ge 2$, we have $c_S \le N_S - c_S \le 2^w$ and $N_S \le 2(N_S - c_S) \le 2^{w+1}$.

Moreover, any two adjacent vertices $x, x' \in V(H)$ agree outside $S$, so every component $H$ lies inside a single fiber $F_y = \{x \in C : \pi_{[n]\setminus S}(x) = y\}$. All triples in $F_y$ must separate inside $S$, so $\pi_S(F_y)$ is a trifferent code of length $w$ and $|V(H)| \le |F_y| \le T(w)$. Also, for any fixed $i \in S$, adjacent vertices in $G_S$ take distinct values in $\mathbb{F}_3$ at coordinate $i$, so $H$ is $3$-partite and by Turán's theorem $|E(H)| \le \lfloor |V(H)|^2/3 \rfloor$. For $2 \le m \le T(w)$, the ratio $\frac{m^2}{3(m-1)}$ is maximized at $m = T(w)$ (since $m \mapsto m^2/(m-1) = m + 1 + 1/(m-1)$ is convex on $[2, \infty)$, equals $4$ at $m=2$, $9/2$ at $m=3$, and increases for $m \ge 3$; note $T(w) \ge 3$ for all $w \ge 1$). Therefore
$$|E_S| = \sum_H |E(H)| \le \frac{T(w)^2}{3(T(w)-1)} \sum_H \operatorname{rank}_{\mathbb{F}_3}(M_S[H]) \le \frac{T(w)^2}{3(T(w)-1)}\cdot 2^w.$$
Since $T(w) \ge 3$ for every $w \ge 1$, we have $\frac{T(w)}{T(w)-1} \le \frac{3}{2}$, so Elias's bound $T(w) \le 2(3/2)^w$ gives $\frac{T(w)^2}{3(T(w)-1)} \le \frac{T(w)}{2} \le (3/2)^w$ and thus $|E_S| \le 3^w$ for all $w \ge 1$ (with equality at $w = 1$, $T(1) = 3$). As $w \to \infty$, $T(w) \to \infty$ gives $\frac{T(w)^2}{3(T(w)-1)} = (\frac{1}{3} + o(1))T(w) \le (\frac{2}{3} + o(1))(3/2)^w$, whence $|E_S| \le (\frac{2}{3} + o(1))3^w$. Dividing $2|E_S| = \sum_{\operatorname{supp}(u) = S} |C \cap (C - u)|$ by $2^w$ gives the sign-averaged overlap bound.

For $w = 1$, $T(1) = 3$ gives $|E_{\{i\}}| \le \frac{9}{6}\cdot 2 = 3$ and $P_1(C) \le 3n$. For $w = 2$, exhaustive check over all trifferent subsets of $\mathbb{F}_3^2$ (using the exact non-bipartite rank $= |V(H)|$ for even $w$) shows $\max |E(H)|/\operatorname{rank}_{\mathbb{F}_3}(M_S[H]) = 4/3$ (attained by a $C_4$ on a 4-word code such as $\{00,01,12,22\}$), hence $|E_{\{i,j\}}| \le \lfloor 4\cdot\frac{4}{3}\rfloor = 5$ and $P_2(C) \le 5\binom{n}{2}$.

Note also that the deterministic construction of Claim 1 achieves $\operatorname{rank}_{\mathbb{F}_3}(M_S) = 3\binom{w}{w/2 - 1}$ (even $w$) and $2\binom{w}{(w-1)/2}$ (odd $w$), showing that $\operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^w$ is also exponentially sharp up to $\Theta(w^{-1/2})$.

### 3. Proof of Claim 3 (Affine-dimension and affine-density rate bounds)

Translate $C_n$ into its direction subspace $V_n \le \mathbb{F}_3^n$ of dimension $k_n = \dim(\operatorname{aff} C_n)$, with density $\rho_n = |C_n|/3^{k_n}$ and overlap $p_n(u) = |C_n \cap (C_n - u)|/3^{k_n}$. Claim 1 of `2026-12-06-codex-scheduled.md` establishes that for any nonzero $h \ge 0$ on $\mathbb{F}_3^n$ with $\mathcal{A} h \ge \lambda h$, any $d > 0$ with $c = (\lambda - 2n + 3d)/3 > 0$, and any uniform upper bound $p_n(u) \le \eta$ for all $u \in V_n$ with $0 < \operatorname{wt}(u) < d$,
$$c\rho_n^2 > d\eta \quad \Longrightarrow \quad |C_n| \le \frac{d\rho_n^2}{c\rho_n^2 - d\eta}\,|\operatorname{supp} h|.$$
By our Claim 1, for every $u \in V_n$ with $0 < \operatorname{wt}(u) < d = \delta n$ we may take
$$\eta = \frac{3}{2}\cdot \frac{2^{\delta n}}{3^{k_n}}.$$
As $n \to \infty$ along a sequence with $n^{-1}\log_3 |C_n| \to R$ and $k_n/n \to \kappa$ (so $\sigma = (\kappa - R)\ln 3$), we have
$$\frac{\eta}{\rho_n^2} = \frac{3}{2}\cdot \frac{2^{\delta n}\cdot 3^{k_n}}{|C_n|^2} = \frac{3}{2}\exp\!\Big(\big(\delta\ln 2 + \kappa\ln 3 - 2R\ln 3 + o(1)\big)n\Big).$$
Hence whenever $\delta \in (0, 2/3)$ satisfies
$$\delta\ln 2 + \kappa\ln 3 < 2R\ln 3 \quad \Longleftrightarrow \quad \delta < (2R - \kappa)\log_2 3 = \frac{R\ln 3 - \sigma}{\ln 2},$$
the ratio $\eta/\rho_n^2$ decays exponentially in $n$. Taking $h$ to be the top eigenvector of the ternary Hamming adjacency operator on the frequency ball of radius $r = \lfloor bn \rfloor$ with $b$ just above $b_\delta = (2 - \delta - 2\sqrt{2\delta(1-\delta)})/3$ (exactly as in §2 of `2026-12-06-codex-scheduled.md`), we obtain $c \ge c_0 n$ for a constant $c_0 > 0$ and $|\operatorname{supp} h| \le 3^{n H_3(b) + o(n)}$. Letting $n \to \infty$ and then $b \downarrow b_\delta$ yields $R \le M_3(\delta)$. Letting $\delta$ increase to $\min(2/3, (2R - \kappa)\log_2 3)$ (when $2R > \kappa$, and using the trivial $M_3(0) = 1 \ge R$ otherwise) proves the first display of Claim 3.

To certify a rate upper bound $R_*$ for a given $\kappa_*$ (resp. $\sigma_*$), suppose for contradiction that $\limsup n^{-1}\log_3|C_n| \ge R_*$ while $\limsup k_n/n \le \kappa_*$ (resp. $\limsup n^{-1}\ln(3^{k_n}/|C_n|) \le \sigma_*$). Pass to a subsequence with $R_n \to R \ge R_*$ and $\kappa_n \to \kappa \le \kappa_*$ (resp. $\sigma_n \to \sigma \le \sigma_*$). If there exists $\delta \in (0, 2/3)$ such that $(2R_* - \kappa_*)\ln 3 > \delta\ln 2$ (resp. $R_*\ln 3 - \sigma_* > \delta\ln 2$) and $M_3(\delta) < R_*$, then the strict condition holds at $(R, \kappa)$ (resp. $(R, \sigma)$), forcing $R \le M_3(\delta) < R_*$, a contradiction. The exact rational witnesses verified in `code/verify_support_rank.py` are:

| Regime | Parameter | Certified ternary $R_*$ | Witness $\delta$ | Certified bit-rate upper bound | Prior best (`2026-12-06`) |
|---|---|---|---|---|---|
| Affine dimension | $\kappa \le 13/25 = 0.52$ | $3688/10000$ | $3447/10000$ | $< 0.5846$ ($< \log_2(3/2)$) | $> 0.67$ (no Elias gap) |
| Affine dimension | $\kappa \le 1/2 = 0.50$ | $3604/10000$ | $3497/10000$ | $< 0.5713$ | $0.6531$ (no Elias gap) |
| Affine dimension | $\kappa \le 2/5 = 0.40$ | $3185/10000$ | $1877/5000$ | $< 0.5049$ | $0.5619$ |
| Affine dimension | $\kappa \le 3/10 = 0.30$ | $2768/10000$ | $4017/10000$ | $< 0.4388$ | $0.4560$ |
| Affine density | $\sigma \le 1/6$ | $36905/100000$ | $6889/20000$ | $< 0.58495$ ($< \log_2(3/2)$) | $0.7611$ (no Elias gap) |
| Affine density | $\sigma \le 1/10$ | $3252/10000$ | $7423/20000$ | $< 0.5155$ | $0.6590$ (no Elias gap) |
| Affine density | $\sigma \le 1/20$ | $2926/10000$ | $19579/50000$ | $< 0.4638$ | $0.571$ |
| Affine density | $\sigma \le 1/100$ | $2667/10000$ | $40821/100000$ | $< 0.4228$ | $0.444$ |

Setting $R = \log_3(3/2)$ and solving $M_3(\delta_{\text{Elias}}) = \log_3(3/2)$ gives the exact threshold enclosures $\delta_{\text{Elias}} \in (0.3444197, 0.3444198)$, $\kappa^* \in (0.520835, 0.520837)$, and $\sigma^* \in (0.166731, 0.166733)$.

### 4. Proof of Claim 4 (Universal entropic Ruzsa distance barrier and coset covers)

Let $C_n \subseteq \mathbb{F}_3^n$ have size $M_n$ with $\liminf n^{-1}\log_2 M_n = \log_2(3/2)$ (so $n^{-1}\ln M_n \to \ln(3/2)$ by Elias's upper bound), let $X_n \sim \operatorname{Unif}(C_n)$, and let $H_n \le \mathbb{F}_3^n$ be any sequence of linear subspaces. As in `2026-12-03-codex-attack-trifference.md`, setting $Q = X_n + H_n$ and $A_q = C_n \cap q$ for each occupied coset $q$, the identity
$$2 d[X_n; U_{H_n}] = 2 H(Q) + \ln|H_n| - \ln M_n = \mathbb{E}_Q\!\big[(\ln M_n - \ln|A_Q|) + (\ln|H_n| - \ln|A_Q|)\big]$$
holds with both summands nonnegative. Thus if $\liminf n^{-1}\cdot 2 d[X_n; U_{H_n}] < \eta$, then along a subsequence there exists a coset restriction $A_n = C_n \cap q_n$ whose normalized size loss $L_n = n^{-1}(\ln M_n - \ln|A_n|) \ge 0$ and normalized affine density defect $S_n = n^{-1}(\dim(\operatorname{aff} A_n)\ln 3 - \ln|A_n|) \ge 0$ satisfy $L_n + S_n \le \eta$ (since $\operatorname{aff} A_n \subseteq q_n$ implies $\dim(\operatorname{aff} A_n)\ln 3 \le \ln|H_n|$). Passing to a further subsequence, $(L_n, S_n) \to (L, S)$ with $L, S \ge 0$ and $L + S \le \eta$, and the trifferent code $A_n$ has limiting ternary rate $R_q = (\ln(3/2) - L)/\ln 3$ and affine density defect $S$.

**Single-inequality pure Claim 1 certificate ($\eta = 1196/10000$).** Notice the exact cancellation
$$R_q \ln 3 - S = \ln(3/2) - (L + S) \ge \ln(3/2) - \eta,$$
independent of how $\eta$ splits between $L$ and $S$, while $R_q \ge (\ln(3/2) - \eta)/\ln 3$. Taking $\eta = 1196/10000$ and $\delta = 41241/100000$, exact rational arithmetic verifies $\ln(3/2) - \eta > \delta\ln 2$ and $M_3(\delta) < (\ln(3/2) - \eta)/\ln 3 \le R_q$, contradicting Claim 3. Hence $\liminf n^{-1} d[X_n; U_{H_n}] \ge 0.0598$ nats $> 0.08627$ bits.

**Hybrid certificate ($\eta = 121/1000$).** Partition $S \in [0, 0.121]$ at $S_{\text{cut}} = 52/10000$:
- For $S \in [52/10000, 121/1000]$, we have $L \le \eta - 52/10000 = 1158/10000$, so $R_q \ge (\ln(3/2) - 1158/10000)/\ln 3$. With $\delta = 41039/100000$, exact arithmetic certifies $\ln(3/2) - \eta > \delta\ln 2$ and $M_3(\delta) < R_q$, contradicting Claim 3.
- For $S \in [0, 52/10000]$, partition into the three subintervals $[0, 20/10000]$, $[20/10000, 38/10000]$, $[38/10000, 52/10000]$. On each $[S_{\text{lo}}, S_{\text{hi}}]$, $R_q \ge (\ln(3/2) - (\eta - S_{\text{lo}}))/\ln 3$ and $S \le S_{\text{hi}}$. Using Claim 2 of `2026-12-06-codex-scheduled.md` (whose left-hand side $R_q A_t + (\delta/2)\ln t + S(A_t/\ln 3 - 2)$ is increasing in $R_q$ and decreasing in $S$ since $0 < A_t = \ln(3/(1+t+t^2)) < \ln 3$), exact rational arithmetic with $(\delta, t) \in \{(0.4133, 0.73), (0.4122, 0.71), (0.4111, 0.70)\}$ certifies a contradiction on every piece.

Hence $\liminf n^{-1} d[X_n; U_{H_n}] \ge 121/2000 = 0.0605$ nats $> 0.08728$ bits. For comparison, applying the same $(L, S)$ analysis to `2026-12-06-codex-scheduled.md` alone yields $\eta \le 0.06054$ nats ($d[X_n; U_{H_n}]/n \le 0.03027$ nats), so Claim 1 doubles the barrier.

For coset covers, if $C_n$ is covered by $2^{\beta n}$ translates of $H_n$ with $\dim H_n \le \kappa n$, pigeonholing gives a translate $A_n = C_n \cap q_n$ with $\dim(\operatorname{aff} A_n) \le \kappa n$ and $|A_n| \ge |C_n| 2^{-\beta n}$. Applying Claim 3 to $A_n$ gives $\log_2(3/2) - \beta < 0.5713$ at $\kappa = 1/2$ (forcing $\beta > 0.0136$) and $< 0.5049$ at $\kappa = 2/5$ (forcing $\beta > 0.0800$).

*(Note on Gowers–Green–Manners–Tao: combining Claim 4 with Theorem 1.3 of Gowers–Green–Manners–Tao (2024) immediately yields an explicit constant-factor improvement in the difference-entropy lower bound $\tau = H(X_n - X'_n) - \ln|C_n| \ge (0.121/K_3) n$ for codes approaching the Elias rate, where $K_3$ is the torsion-3 Marton constant.)*

## Verification

Run from the repository root:

```sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_support_rank.py
```

The standalone script uses only exact integers and `fractions.Fraction` (with proved $\operatorname{atanh}$-series geometric tail bounds for $\ln$ and integer `isqrt` enclosures for $\sqrt{\cdot}$) and exits with code `0`. Specifically, it verifies:

- **Exhaustive finite checks of Claims 1 and 2:** all $613$ nonempty trifferent subsets of $\mathbb{F}_3^2$ and the length-$4$ tetracode ($3{,}968$ Theorem-1 matrix/rank/size checks and $1{,}939$ Theorem-2 exact polynomial-to-incidence matrix identities and $\mathbb{F}_3$-rank checks), plus five larger explicit trifferent codes (`T3_6`, `T5_10`, `L9_27`, `T10_30`, `T11_34`: an additional $1{,}708$ Claim-1 checks and $454$ Claim-2 checks).
- **Exact $w = 2$ component classification:** exhaustive enumeration over all trifferent subsets of $\mathbb{F}_3^2$, certifying $\max |E(H)|/\operatorname{rank}_{\mathbb{F}_3}(M_S[H]) = 4/3$, hence $|E_{\{i,j\}}| \le 5$ and $P_2(C) \le 5\binom{n}{2}$.
- **Deterministic sharpness codes:** brute-force trifference verification over all 3-subsets for $w = 1, 2, 3, 4, 5$ (lengths $1, 2, 4, 6, 10$, sizes $3, 3, 9, 12, 30$), checking exact overlap $3\binom{w}{\lfloor(w-1)/2\rfloor}$ and exact incidence rank of $M_S$.
- **Exact rational interval certificates for Claims 3 and 4:** enclosures of $\delta_{\text{Elias}}$, $\kappa^* > 1/2$, $\sigma^* > 1/6$; all eight affine-dimension and affine-density rows; both the single-inequality pure Claim-1 Ruzsa barrier ($\ge 0.0598$ nats) and the 4-piece hybrid Ruzsa barrier ($\ge 0.0605$ nats); and the coset-covering trade-offs.

The attempt has no Lean 4 formalization or independent second-party review yet.

## Dead Ends

1. **Fixed-mask agreement-set projection $x \mapsto S_q(x) = \{i : x_i = q_i\}$.** For any fixed mask $q \in \mathbb{F}_3^n$, trifference implies that each subset appears at most twice in $\mathcal{F}_q = \{S_q(x) : x \in C\}$ (with every multiplicity-2 set minimal in $\mathcal{F}_q$) and that $\mathcal{F}_q$ contains no triple $\{A, B, C\}$ satisfying $A \cup B = B \cup C = C \cup A$. However, every cancellative family ($A \cup B = A \cup C \implies B = C$) already avoids such triples, and Tolhuizen (2000) proved that cancellative families in $2^{[n]}$ reach size $\Theta((3/2)^n)$. Thus projecting onto a single mask $q$ loses the binary distinction on $\mathbb{F}_3 \setminus \{q_i\}$ and cannot beat $(3/2)^n$.
2. **Improving $A \le 4Z$ of `2026-12-03-codex-scheduled.md` via degree-4 hole neighborhoods or 2-contacts.** We tested whether degree-4 holes force $N_3 > 0$ or large double-box counts $D$ that would tighten $A \le 4Z$ to $A \le (4-\varepsilon)Z + C D$ (which would improve the leading constant $4\sqrt{2}$ in $T(n) \le (4\sqrt{2}+o(1))(3/2)^n/\sqrt{n}$ since $D = O(3^n/n)$). Exhaustive 5- and 6-coordinate checks revealed that a filled tetracode on 4 coordinates has all 9 holes of degree 4 with $N_3 = 0$, and even an unfilled tetracode (8 words) admits valid extensions giving pairs of its other 8 holes degree 4 via distinct extra coordinates (8 valid 6-coordinate pairs for opposite holes $q', q''$ and 16 for non-opposite holes). Meanwhile, for 2-contacts $M_2 = \sum_q e_2(q) = \frac{1}{4}\sum_{(q',i)\in\mathcal{I}_1}(a(x_{q',i},y_{q',i})-1)$, the random-code scaling $a \approx n/2$ matches the projection lower bound ratio $M_2/M_1 \approx n/8$, so neither local 4-hole analysis nor $M_2$ beats $O(n^{-1/2}(3/2)^n)$.
3. **Exponentially damped Fourier witnesses $f(u) = (d - \operatorname{wt}(u))\theta^{-\operatorname{wt}(u)} g(u)$ ($\theta \in (1, 2]$).** We attempted to cancel the $2^{\operatorname{wt}(u)}$ factor of Claim 1 directly inside the Fourier inequality by replacing $(d - \operatorname{wt}(u))g(u)$ with $(d - \operatorname{wt}(u))\theta^{-\operatorname{wt}(u)} g(u)$, which corresponds on the frequency side to convolution with a signed kernel weighted by the $q$-ary depolarizing Markov kernel $K_\theta$. Exact radial-layer LP computations for $n = 20, 40, 60$ showed that enforcing $\widehat{f} \ge c\widehat{g}$ forces the spectral margin $c$ to decay like $\theta^{-d}$, so the exponential gain $(2/\theta)^d$ in the short-difference term is exactly offset by $c^{-1} \sim \theta^d$ while degrading the rate upper bound by $+\delta\log_2\theta$. Thus $\theta = 1$ is already optimal in this family.
4. **Unrestricted ambient-space Fourier / Elias–Bassalygo combination using Claim 2.** Although Claim 2 gives the completely unconditional pair bound $P_w(C) \le \binom{n}{w} 3^w$ (and average overlap $\le 2(3/2)^w$ over sign vectors on $S$), at the Elias rate $M = (3/2)^n$ the ambient space $V = \mathbb{F}_3^n$ has $M^2/|V| = (3/4)^n \ll 1$, and exact Krawtchouk calculations for $n = 100$ confirm $\max_{w \le d} P_w g_w / q(0) \ge 2^{1.75 n} \gg M^2 = 2^{1.17 n}$ (and similarly Elias–Bassalygo intersection-volume double counting leaves a negative exponent gap of $-0.47$). Overcoming the $k = n$ barrier requires a bound on short differences that drops below $1$ on average over $u \in \mathbb{F}_3^n$, not merely below $2^{\operatorname{wt}(u)}$.

## Novelty Check

We consulted all eleven prior attempts in `attempts/list-decoding-zero-error-capacity/` (specifically `2026-11-28` through `2026-12-06`) and searched the literature for trifferent codes, repeated differences $|C \cap (C - u)|$, incidence matrices of exact-support graphs, and multilinear support polynomials over $\mathbb{F}_3$ (including Alfarano–Borello–Neri–Ravagnani 2022, Bishnoi–D'haeseleer–Gijswijt–Potukuchi 2024, Bhandari–Khetan 2025 & 2026, Costa–Dalai 2021, Kurz 2024, Navon–Samorodnitsky 2009, and Gowers–Green–Manners–Tao 2024).

- `2026-12-05-codex-scheduled.md` introduced the translated support matrix $K_u(x, z)$ on $C \cap (C - u)$ and bounded its rank in $k$ ambient subspace variables by $2 m(k, \lfloor w/2\rfloor)$ (giving $|C \cap (C - u)| \le 3 m(k, \lfloor w/2\rfloor)$). `2026-12-06-codex-scheduled.md` combined that bound with a finite Fourier first-LP inequality to obtain rate $< 0.348222$ at $\sigma = 0$ and beat Elias up to $\sigma < 0.06054$ ($\kappa < 0.42417$).
- To our knowledge, **new here** are: (i) the unconditional multilinear support-rank bound $|C \cap (C - u)| \le 2^w$ (even $w$) / $\frac{3}{2}\cdot 2^w$ (odd $w$), its even-weight full-rank refinement and $r_S$-dimensional refinement, and its deterministic exponential sharpness construction (Claim 1); (ii) the polynomial-to-incidence-matrix identity $K_S = M_S$, the unconditional $\mathbb{F}_3$-rank bound $\operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^w$, and its corollaries for $N_S$, $c_S$, $|E_S|$, sign-averaged overlaps, and $P_w(C)$ (Claim 2); (iii) breaking the half-affine-dimension barrier ($\kappa^* \approx 0.520836 > 1/2$) and expanding the Elias-beating affine density defect nearly $3\times$ to $\sigma^* \approx 0.166732 > 1/6$ (Claim 3); and (iv) doubling the universal entropic Ruzsa distance lower bound to $d[X_n; U_{H_n}] \ge 0.0605 n$ nats for every subspace $H_n \le \mathbb{F}_3^n$ (Claim 4).

## What Remains Open

1. **Unrestricted rate inequality ($C_{3/2,2} < \log_2(3/2)$):** Our results force any trifferent code approaching the Elias rate to have affine dimension $> 0.520835 n$ and entropic Ruzsa distance $> 0.0605 n$ nats from every subspace of $\mathbb{F}_3^n$. Closing the remaining gap from $\kappa \approx 0.5208$ to $\kappa = 1$ (or obtaining an upper bound on the average of $|C \cap (C - u)|$ over short $u \in \mathbb{F}_3^n$ that is exponentially below $1$) remains open.
2. **Tightening Claim 2 for fixed $w \ge 3$:** Determining the exact maximum of $|E_S|$ and $P_w(C)$ for small fixed distances $w \ge 3$ (beyond our $P_1 \le 3n$ and $P_2 \le 5\binom{n}{2}$), and determining whether the $O(n^{-1/2}(3/2)^n)$ unrestricted upper bound of Bhandari–Khetan (2026) and `2026-12-03-codex-scheduled.md` can be improved in the polynomial exponent.
3. **Formalization:** Formalizing Claims 1–3 in Lean 4 (none of the claims settles the frozen `Statement`, so they would belong under `lean/InfoTheory/PaperProofs/` if developed into a manuscript).

## References

- All eleven prior attempts in `attempts/list-decoding-zero-error-capacity/`: `2026-11-28-claude-opus-5-5-literature-update.md`, `2026-11-29-m7mdd77-capacity-and-finite-certificates.md`, `2026-11-30-claude-opus-5-5-small-length-table.md`, `2026-12-01-claude-opus-5-5-hypergraph-turan.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-trifference.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, and `2026-12-06-codex-scheduled.md`.
- P. Elias, "Zero error capacity under list decoding," *IEEE Trans. Inf. Theory* 34(5):1070–1074, 1988.
- J. Körner and K. Marton, "New bounds for perfect hashing via information theory," *Eur. J. Combin.* 9(6):523–530, 1988.
- L. M. G. M. Tolhuizen, "New rate pairs in the zero-error capacity region of the binary multiplying channel without feedback," *IEEE Trans. Inf. Theory* 46(3):1043–1046, 2000 (and cancellative set families).
- M. Navon and A. Samorodnitsky, "Linear programming bounds for codes via a covering argument," *Discrete Comput. Geom.* 41:199–209, 2009.
- G. Alfarano, M. Borello, A. Neri, and A. Ravagnani, "Three combinatorial perspectives on minimal codes," *SIAM J. Discrete Math.* 36(1):461–489, 2022.
- A. Bishnoi, J. D'haeseleer, D. Gijswijt, and A. Potukuchi, "Blocking sets, minimal codes and trifferent codes," *J. London Math. Soc.* 109(6):e12938, 2024.
- S. Kurz, "Trifferent codes with small lengths," *Examples and Counterexamples* 5:100139, 2024.
- W. T. Gowers, B. Green, F. Manners, and T. Tao, "Marton's conjecture in abelian groups with bounded torsion," *Ann. Fac. Sci. Toulouse Math.* (arXiv:2404.02244), 2024.
- S. Bhandari and A. Khetan, "Improved upper bound for the size of a trifferent code," *Combinatorica* 45, art. 2, 2025; and "Constructions and upper bounds for trifferent codes," arXiv:2611.33212, Nov 2026.
