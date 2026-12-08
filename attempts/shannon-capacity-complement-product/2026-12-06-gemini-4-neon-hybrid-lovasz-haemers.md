---
problem: shannon-capacity-complement-product
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We first investigated whether the polylogarithmic complement-product question
$\Theta(G)\Theta(\bar G) \le (\log_2 N)^c$ could be resolved directly by optimizing
modular-polynomial or fixed-field Haemers constructions, and whether Alon's
subpolynomial upper bound $\exp(O(\sqrt{\ln N \ln\ln N}))$ could be matched or
beaten by combining Lovász's semidefinite bound $\vartheta$ on one side with an
algebraic Haemers rank bound on the other. Direct resolution of the polylogarithmic
problem stalls at the known matching-vector and random-graph barriers, and on full
modular-intersection layers $G(r, k, p)$ the hybrid product $\vartheta(\bar G)\Theta(G)$
turns out to have a strictly larger subpolynomial exponent ($2/3$ instead of $1/2$).

We prove an exact, non-asymptotic primal–dual formula for the Lovász theta number
$\vartheta(\overline{G(r, k, p)})$ uniformly across simultaneously growing $p, m, r$
whenever $r \ge 64 k^9$ (with $k = (m+1)p - 1$), via an explicit M-matrix Neumann
perturbation of the triangular Eberlein system in the Johnson scheme. As a consequence,
for **every sufficiently large $N$** we construct an explicit $N$-vertex graph $H$
achieving a subpolynomial hybrid complement product
$$\vartheta(\bar H)\,\Theta(H) \le \vartheta(\bar H)\,\operatorname{minrank}_{\mathbb F_p}(H)
  \le \exp\Bigl(\bigl(3^{2/3} + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr) = N^{o(1)},$$
and equivalently an explicit Lovász–Shannon gap
$$\frac{\vartheta(H)}{\Theta(H)} \ge \frac{\vartheta(H)}{\operatorname{minrank}_{\mathbb F_p}(H)}
  \ge N \cdot \exp\Bigl(-\bigl(3^{2/3} + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr) = N^{1-o(1)}.$$
Using prime-power moduli $q = \ell^a$ and Lucas's theorem, the same subpolynomial order
holds over any **fixed** prime field $\mathbb F_\ell$ (in particular $\mathbb F_2$, with
constant $c_2 = 3^{-1/3}(2^{3/4}+\sqrt{2}) \approx 2.1467$). This upgrades Linz's
(Combinatorica 2025) fixed-parameter gap $\Omega_\varepsilon(N^{1-\varepsilon})$
(valid for fixed $\varepsilon > 0$ and infinitely many $N$) to an explicit uniform
$N^{1-o(1)}$ bound for all large $N$. Finally, we prove that the exponent $2/3$ and
leading constant $3^{2/3}$ are asymptotically sharp across the entire $r \ge 64 k^9$
regime of $G(r, k, p)$.

## Approach

Lovász (1979) showed $\vartheta(G)\vartheta(\bar G) \ge N$ for every $N$-vertex graph,
whereas Haemers (1979) broke this lower bound on the Schläfli graph by pairing
$\vartheta$ on one side with an $\mathbb F_2$-fitting rank bound on the other, and Alon
(1998) achieved $\Theta(G)\Theta(\bar G) \le \exp(O(\sqrt{\ln N \ln\ln N}))$ by using
fitting-rank bounds over distinct characteristics on *both* sides. A natural intermediate
question for Problem #47 is how small the **hybrid complement product**
$\vartheta(\bar G)\Theta(G)$ (equivalently, how large the ratio $\vartheta(G)/\Theta(G)$)
can be made.

On the modular-intersection graph $G = G(r, k, p)$ (vertices $\binom{[r]}{k}$, distinct
$U, V$ adjacent iff $p \mid (k - |U\cap V|)$) with $k = (m+1)p - 1$:
- The non-edges of $\bar G$ are the $m$ distances $s_j = (m+1-j)p$ ($1 \le j \le m$),
  corresponding to intersections $\ell_j = k - s_j = j p - 1$.
- Evaluating the Johnson-scheme Eberlein matrix $P_{t, s} = E_t(s)/v_s$ at the $m$
  active eigenspaces $t_i = \ell_i + 1 = i p$ ($1 \le i \le m$) yields an $m \times m$
  system $A y = -\mathbf{1}$ whose lower-triangular part $-L$ is an M-matrix (positive
  diagonal of order $r^{-1}$, negative subdiagonal of order $1$) and whose strictly
  upper-triangular part $U$ decays as $r^{-(dp+1)}$ at distance $d = i - j \ge 1$ above
  the diagonal.
- A telescoping factorial identity controls all non-adjacent subdiagonal contributions
  uniformly in $(p, m)$, and a row-rescaled Neumann-series M-matrix lemma simultaneously
  establishes strict positivity of the dual solution $y = A^{-1}(-\mathbf{1})$ and
  global non-negativity of all $k + 1$ eigenspace constraints of the primal solution
  $a = (A^T)^{-1}(-\mathbf{1})$ once $r \ge 64 k^9$.
- Balancing the three logarithmic terms in $\ln(\vartheta(\bar G)\operatorname{minrank}_{\mathbb F_p}(G))$
  — namely $p \ln r$ from the $\mathbb F_p$-inclusion rank, $m \ln r$ from the $r^m$
  scaling of $\vartheta(\bar G)$, and $p m \ln m$ from the exact leading coefficient
  $c(k, p)$ — against $\ln N \approx m p \ln r$ via 3-term AM–GM forces $r$ to grow
  super-polynomially in $k$ ($\ln r \asymp p \ln p$), well inside the $r \ge 64 k^9$
  regime, and yields the exact optimal constant $3^{2/3}$.

## Claims

Throughout, logarithms are natural unless written $\log_2$. For integers $p \ge 2$,
$m \ge 1$, $k = (m+1)p - 1$, and $r \ge 2k$, let $G(r, k, p)$ denote the graph on
$\binom{[r]}{k}$ where distinct $U, V$ are adjacent iff $p \mid (k - |U\cap V|)$, and
define
$$c(k, p) := \frac{\prod_{t=2}^{m+1}\binom{t p - 1}{p - 1}}
                  {\prod_{j=1}^{m}\bigl(j(m+1-j)p^2\bigr)}.$$
Write $\operatorname{minrank}_{\mathbb F}(H)$ for the minimum rank over $\mathbb F$ of
a matrix $M$ fitting $H$ ($M_{u,u} \ne 0$ for all $u$, and $M_{u,v} = 0$ for all
distinct non-adjacent $u, v$).

1. **[proved]** *(Exact non-asymptotic Lovász theta of modular-intersection complements.)*
   For all integers $p \ge 2$, $m \ge 1$, $k = (m+1)p - 1$, and $r \ge 64 k^9$, let
   $G = G(r, k, p)$ and let $A \in \mathbb Q^{m \times m}$ be the normalized Eberlein
   submatrix $A_{j, i} = E_{ip}((m+1-j)p) / v_{(m+1-j)p}$ ($1 \le i, j \le m$). Then
   $A$ is invertible, the exact Lovász theta number of $\bar G$ is
   $$\vartheta(\bar G) = 1 + \mathbf{1}^T (-A)^{-1}\mathbf{1},$$
   and it satisfies the explicit two-sided bound
   $$\left(1 - \frac{32 k^9}{r}\right) c(k, p)\, r^m
     \;\le\; \vartheta(\bar G)
     \;\le\; \left(1 + \frac{32 k^9}{r}\right) c(k, p)\, r^m.$$
   By vertex-transitivity of $G$, $\vartheta(G) = \binom{r}{k}/\vartheta(\bar G)$ is
   simultaneously determined to within relative error $32 k^9 / r$.

2. **[proved]** *(Explicit subpolynomial hybrid complement product and $N^{1-o(1)}$
   Lovász–Shannon gap for all large $N$.)*
   For every sufficiently large integer $N$, there exists an explicit $N$-vertex simple
   graph $H$ (an $N$-vertex induced subgraph of $G(r, p^2 - 1, p)$ with $p$ prime)
   satisfying
   $$\vartheta(\bar H)\,\Theta(H)
     \;\le\; \vartheta(\bar H)\,\operatorname{minrank}_{\mathbb F_p}(H)
     \;\le\; \exp\Bigl(\bigl(3^{2/3} + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr)
     = N^{o(1)},$$
   and hence
   $$\frac{\vartheta(H)}{\Theta(H)}
     \;\ge\; \frac{\vartheta(H)}{\operatorname{minrank}_{\mathbb F_p}(H)}
     \;\ge\; N \cdot \exp\Bigl(-\bigl(3^{2/3} + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr)
     = N^{1 - o(1)}.$$
   Along the sequence $N = \binom{r}{p^2 - 1}$, $H = G(r, p^2 - 1, p)$ is vertex-transitive.

3. **[proved]** *(Fixed-characteristic version over $\mathbb F_\ell$, in particular $\mathbb F_2$.)*
   Fix any prime $\ell$. For every sufficiently large integer $N$, there exists an
   explicit $N$-vertex simple graph $H$ (an $N$-vertex induced subgraph of
   $G(r, (m+1)q - 1, q)$ with $q = \ell^a$) satisfying
   $$\vartheta(\bar H)\,\operatorname{minrank}_{\mathbb F_\ell}(H)
     \;\le\; \exp\Bigl(\bigl(c_\ell + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr)
     = N^{o(1)},$$
   where $c_\ell := 3^{-1/3}(2\ell^{-1/4} + \ell^{1/2})$. For $\ell = 2$,
   $c_2 = 3^{-1/3}(2^{3/4} + \sqrt{2}) \approx 2.146651$, and along an infinite sequence
   of $N$ the constant improves to $3^{2/3} \approx 2.080084$. Consequently, even over
   the fixed binary field $\mathbb F_2$,
   $$\frac{\vartheta(H)}{\operatorname{minrank}_{\mathbb F_2}(H)}
     \;\ge\; N \cdot \exp\Bigl(-\bigl(c_2 + o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}\Bigr)
     = N^{1 - o(1)}.$$

4. **[proved]** *(Sharpness of the exponent $2/3$ and constant $3^{2/3}$ in the
   triangular regime of $G(r, k, p)$.)*
   Uniformly over all integers $p \ge 2$, $m \ge 1$, $k = (m+1)p - 1$, and $r \ge 64 k^9$
   with $N = \binom{r}{k} \to \infty$, the graph $G = G(r, k, p)$ satisfies
   $$\ln\bigl(\vartheta(\bar G)\,\Theta(G)\bigr)
     \;\ge\; \ln\bigl(\vartheta(\bar G)\,\alpha(G)\bigr)
     \;\ge\; \bigl(3^{2/3} - o(1)\bigr)(\ln N)^{2/3}(\ln\ln N)^{1/3}.$$

## Details

### Preliminaries: Johnson scheme and Lovász primal–dual certificates (Lemma 1)

Fix $r \ge 2k \ge 4$ and let $N = \binom{r}{k}$. For $0 \le s \le k$, let $A_s$ be the
$N \times N$ symmetric $0$-$1$ matrix indexed by $\binom{[r]}{k}$ with $(A_s)_{U,V} = 1$
iff $k - |U \cap V| = s$, which is regular of valency $v_s = \binom{k}{s}\binom{r-k}{s}$.
The Bose–Mesner algebra of the Johnson scheme $J(r, k)$ (Delsarte 1973, §4.2) has
orthogonal idempotents $J_0, J_1, \dots, J_k$ satisfying $\sum_{t=0}^{k} J_t = I$,
$J_t \succeq 0$, $\operatorname{rank}(J_t) = d_t = \binom{r}{t} - \binom{r}{t-1}$
(with $\binom{r}{-1} = 0$), and the dual change-of-basis relations
$$A_s = \sum_{t=0}^{k} E_t(s)\, J_t, \qquad
  J_t = \frac{d_t}{N} \sum_{s=0}^{k} P_{t, s}\, A_s, \qquad
  P_{t, s} := \frac{E_t(s)}{v_s},$$
where the Eberlein polynomials are
$$E_t(s) = \sum_{u=0}^{\min(t, s)} (-1)^u \binom{t}{u}\binom{k - t}{s - u}\binom{r - k - t}{s - u},$$
with $\binom{a}{b} = 0$ unless $0 \le b \le a$. Note $P_{t, 0} = 1$ and $P_{0, s} = 1$.

Let $H$ be any graph on $\binom{[r]}{k}$ whose non-edges are precisely the pairs at
distances $S = \{s_1, \dots, s_m\} \subset \{1, \dots, k\}$.
- **Dual upper bound.** Suppose $y_1, \dots, y_m \ge 0$ and
  $T = \{t_1, \dots, t_m\} \subset \{1, \dots, k\}$ satisfy
  $\sum_{i=1}^{m} y_i P_{t_i, s_j} = -1$ for all $1 \le j \le m$. Set
  $$W := \sum_{i=1}^{m} \frac{N y_i}{d_{t_i}} J_{t_i}
       = \sum_{s=0}^{k} \left(\sum_{i=1}^{m} y_i P_{t_i, s}\right) A_s,
    \qquad
    B := \left(1 + \sum_{i=1}^{m} y_i\right) I - W.$$
  Then $B_{U,U} = (1 + \sum y_i) - \sum y_i = 1$, and for every non-edge $(U, V)$ of $H$
  (distance $s_j \in S$), $B_{U,V} = 0 - (-1) = 1$. Moreover,
  $(1 + \sum y_i) I - B = W \succeq 0$ because $y_i \ge 0$ and $J_{t_i} \succeq 0$, with
  equality on $V_0$ (since $0 \notin T$). By Lovász (1979, Theorem 3),
  $\vartheta(H) \le \lambda_{\max}(B) = 1 + \sum_{i=1}^{m} y_i$.
- **Primal lower bound.** Suppose $a_1, \dots, a_m \in \mathbb R$ satisfy
  $1 + \sum_{j=1}^{m} a_j P_{t, s_j} \ge 0$ for all $0 \le t \le k$. Set
  $$X := \frac{1}{N}\left(I + \sum_{j=1}^{m} \frac{a_j}{v_{s_j}} A_{s_j}\right).$$
  Then $\operatorname{tr}(X) = 1$, $X_{U,V} = 0$ on every edge of $H$, and the eigenvalue
  of $X$ on $V_t$ is $\frac{1}{N}(1 + \sum_{j=1}^{m} a_j P_{t, s_j}) \ge 0$, so
  $X \succeq 0$. By the primal SDP characterization of Lovász theta (Lovász 1979),
  $\vartheta(H) \ge \langle J, X \rangle = 1 + \sum_{j=1}^{m} a_j$.
- **Exact optimality.** If the matrix $A_{j, i} = P_{t_i, s_j}$ is invertible and
  $y = A^{-1}(-\mathbf{1}) \ge 0$ while $a = (A^T)^{-1}(-\mathbf{1})$ satisfies
  $1 + \sum_{j=1}^{m} a_j P_{t, s_j} \ge 0$ for all $0 \le t \le k$, then
  $\sum_{i=1}^{m} y_i = \mathbf{1}^T (-A)^{-1} \mathbf{1} = \sum_{j=1}^{m} a_j$, so
  $\vartheta(H) = 1 + \mathbf{1}^T (-A)^{-1} \mathbf{1}$ exactly.

### Generalized M-matrix Neumann perturbation (Lemma 2)

Let $M = L + U \in \mathbb R^{m \times m}$ where $L$ is lower triangular with $L_{j,j} < 0$
for all $j$ and $L_{j, i} \ge 0$ for all $i < j$, and $U$ is strictly upper triangular.
(The transpose case with $L$ upper triangular and $U$ strictly lower triangular follows
identically by reversing the index order $1, \dots, m$.) Since $-L$ is lower triangular
with positive diagonal and non-positive off-diagonal entries, $(-L)^{-1}$ is entrywise
non-negative with positive diagonal, so $x^{(0)} := (-L)^{-1}\mathbf{1} > 0$. Define
$$\eta := \sum_{j=1}^{m} \frac{\sum_{i=j+1}^{m} |U_{j, i}|\, x^{(0)}_i}{|L_{j, j}|\, x^{(0)}_j}.$$
We claim that if $\eta < 1/2$, then $M$ is invertible and $x := M^{-1}(-\mathbf{1})$
satisfies
$$\frac{1 - 2\eta}{1 - \eta}\, x^{(0)}_j \;\le\; x_j \;\le\; \frac{1}{1 - \eta}\, x^{(0)}_j
  \qquad (1 \le j \le m).$$

*Proof.* Set $D := \operatorname{diag}(x^{(0)})$ and $K := D^{-1}(-L)^{-1} U D$. Let
$P_j := \sum_{i=j+1}^{m} |U_{j,i}| x^{(0)}_i$, $w := (-L)^{-1} P$,
$\rho_j := w_j / x^{(0)}_j$, and $\delta_j := P_j / (|L_{j,j}| x^{(0)}_j)$. Because
$(-L)^{-1} \ge 0$ entrywise,
$$\|K\|_\infty
  = \max_{1 \le j \le m} \frac{1}{x^{(0)}_j} \sum_{i=1}^{m}
    \left|\sum_{h=1}^{m} ((-L)^{-1})_{j, h} U_{h, i}\right| x^{(0)}_i
  \le \max_{1 \le j \le m} \frac{w_j}{x^{(0)}_j} = \max_{1 \le j \le m} \rho_j.$$
From $(-L) w = P$, for every $j$ we have
$|L_{j,j}| x^{(0)}_j \rho_j = P_j + \sum_{h=1}^{j-1} L_{j,h} x^{(0)}_h \rho_h$.
Since $(-L) x^{(0)} = \mathbf{1}$, we have
$|L_{j,j}| x^{(0)}_j = 1 + \sum_{h=1}^{j-1} L_{j,h} x^{(0)}_h > \sum_{h=1}^{j-1} L_{j,h} x^{(0)}_h \ge 0$,
and therefore
$$\rho_j \le \delta_j + \left(\frac{\sum_{h=1}^{j-1} L_{j,h} x^{(0)}_h}{|L_{j,j}| x^{(0)}_j}\right)
             \max_{1 \le h < j} \rho_h
         \le \delta_j + \max_{1 \le h < j} \rho_h.$$
By induction on $j$, $\rho_j \le \sum_{h=1}^{j} \delta_h \le \eta$ for all $j$, so
$\|K\|_\infty \le \eta < 1/2$. Thus $I - K$ is invertible via the Neumann series
$(I - K)^{-1} = \sum_{n=0}^{\infty} K^n$, and $z := (I - K)^{-1}\mathbf{1}$ satisfies
$\|z - \mathbf{1}\|_\infty \le \sum_{n=1}^{\infty} \eta^n = \frac{\eta}{1 - \eta}$,
giving $\frac{1 - 2\eta}{1 - \eta} \le z_j \le \frac{1}{1 - \eta}$. Finally,
$x := D z$ satisfies
$$(-L - U) x = (-L)(I - (-L)^{-1} U) D z = (-L) D (I - K) z = (-L) D \mathbf{1} = (-L) x^{(0)} = \mathbf{1},$$
so $M x = -\mathbf{1}$. $\square$

### Non-asymptotic Eberlein bounds (Lemma 3)

Let $k \ge 3$ and $r \ge 2k + 2k^3$, and let $1 \le t, s \le k$. Write
$T_u := \binom{t}{u}\binom{k - t}{s - u}\binom{r - k - t}{s - u}$.

1. **Subdiagonal regime ($t + s \le k$).** Here $T_0 = \binom{k-t}{s}\binom{r-k-t}{s} > 0$,
   and for $0 \le u < \min(t, s)$,
   $$\frac{T_{u+1}}{T_u}
     = \frac{t - u}{u + 1} \cdot \frac{s - u}{k - t - s + u + 1}
       \cdot \frac{s - u}{r - k - t - s + u + 1}
     \le \frac{k^3}{r - 2k} \le \frac{1}{2}.$$
   Hence the alternating sum $E_t(s) = \sum_{u \ge 0} (-1)^u T_u$ satisfies
   $(1 - \frac{k^3}{r-2k}) T_0 \le E_t(s) \le T_0$. Moreover,
   $\frac{\binom{r-k-t}{s}}{\binom{r-k}{s}} = \prod_{a=0}^{s-1}(1 - \frac{t}{r-k-a})$
   lies in $[1 - \frac{t s}{r - 2k}, 1]$ by Bernoulli's inequality. Dividing by
   $v_s = \binom{k}{s}\binom{r-k}{s}$ and using $t s \le k^2 \le k^3$ yields
   $$\left(1 - \frac{2 k^3}{r - 2k}\right)\frac{\binom{k - t}{s}}{\binom{k}{s}}
     \;\le\; P_{t, s}
     \;\le\; \frac{\binom{k - t}{s}}{\binom{k}{s}}.$$

2. **Diagonal regime ($t + s = k + 1$).** Here $T_0 = 0$ and
   $T_1 = t \binom{r - k - t}{s - 1} > 0$. For $1 \le u < \min(t, s)$,
   $$\frac{T_{u+1}}{T_u}
     = \frac{t - u}{u + 1} \cdot \frac{s - u}{u} \cdot \frac{s - u}{r - 2k + u}
     \le \frac{k^3}{2(r - 2k)} \le \frac{1}{2},$$
   so $(1 - \frac{k^3}{2(r-2k)}) T_1 \le -E_t(s) \le T_1$. Also
   $$\frac{\binom{r - k - t}{s - 1}}{\binom{r - k}{s}}
     = \frac{s}{r - k} \prod_{a=0}^{s-2}\frac{r - k - t - a}{r - k - 1 - a}
     \in \left[\left(1 - \frac{k^2}{r - 2k}\right)\frac{s}{r - k},\; \frac{s}{r - k}\right],$$
   since $t \ge 1$ makes every product factor $\le 1$ and $\ge 1 - \frac{k}{r - 2k}$. Thus
   $$\left(1 - \frac{2 k^3}{r - 2k}\right)\frac{t s}{\binom{k}{s}(r - k)}
     \;\le\; -P_{t, s}
     \;\le\; \frac{t s}{\binom{k}{s}(r - k)}.$$

3. **Superdiagonal regime ($t + s \ge k + 2$).** Let $u_0 := t + s - k$. Since
   $t, s \le k$, we have $2 \le u_0 \le \min(t, s)$. For $u < u_0$, $s - u > k - t$ so
   $T_u = 0$, while $T_{u_0} = \binom{t}{u_0}\binom{r - k - t}{s - u_0}$. For
   $u_0 \le u < \min(t, s)$,
   $$\frac{T_{u+1}}{T_u}
     = \frac{t - u}{u + 1} \cdot \frac{s - u}{u - u_0 + 1} \cdot \frac{s - u}{r - 2k + u}
     \le \frac{k^3}{r - 2k} \le \frac{1}{2},$$
   so the alternating sum satisfies $|E_t(s)| \le T_{u_0}$. Because $t \ge u_0$,
   $$\frac{\binom{r - k - t}{s - u_0}}{\binom{r - k}{s}}
     = \frac{s(s-1)\cdots(s-u_0+1)}{(r-k)\cdots(r-k-u_0+1)}
       \prod_{a=0}^{s-u_0-1} \frac{r - k - t - a}{r - k - u_0 - a}
     \le \frac{s^{u_0}}{(r - 2k)^{u_0}}.$$
   Since $r - 2k \ge r/2$ and $2^{u_0}/u_0! \le 2$ for every integer $u_0 \ge 2$,
   $$|P_{t, s}|
     \;\le\; \frac{\binom{t}{u_0} s^{u_0}}{\binom{k}{s}(r - 2k)^{u_0}}
     \;\le\; \frac{k^{2 u_0}}{u_0! \binom{k}{s}(r - 2k)^{u_0}}
     \;\le\; \frac{2 k^{2 u_0}}{\binom{k}{s} r^{u_0}}.$$

### Proof of Claim 1

Fix $p \ge 2$, $m \ge 1$, $k = (m+1)p - 1 \ge 3$, and $r \ge 64 k^9$. For
$1 \le j \le m$, set $\ell_j = j p - 1$, $s_j = k - \ell_j = (m + 1 - j)p$, and
$t_j = \ell_j + 1 = j p$. Let $A_{j, i} := P_{t_i, s_j}$ ($1 \le i, j \le m$), and split
$A = L + U$ into its lower-triangular part $L$ and strictly upper-triangular part $U$.

Put $\delta := \frac{4 k^3}{r} \le \frac{1}{16 k^3} \le \frac{1}{432}$ and
$\epsilon_0 := 3\delta = \frac{12 k^3}{r}$. Since $r - 2k \ge r/2$, Lemma 3 gives
$\frac{2 k^3}{r - 2k} \le \delta$, and using $1 - \frac{k}{r} \ge 1 - \frac{\delta}{4}$
we obtain:
- $L_{j, j} < 0$ with $(1 - \delta)\frac{t_j s_j}{\binom{k}{\ell_j} r} \le -L_{j, j}
  \le \frac{1}{1 - \delta}\frac{t_j s_j}{\binom{k}{\ell_j} r}$ (where $t_j s_j = j(m+1-j)p^2$);
- $L_{j, i} > 0$ for $i < j$, with $(1 - \delta)\frac{\binom{k - t_i}{s_j}}{\binom{k}{\ell_j}}
  \le L_{j, i} \le \frac{\binom{k - t_i}{s_j}}{\binom{k}{\ell_j}}$;
- $|U_{j, i}| \le \frac{2 k^{2(dp + 1)}}{\binom{k}{\ell_j} r^{dp + 1}}$ for $i > j$,
  where $d := i - j \ge 1$ and $u_0 = t_i + s_j - k = d p + 1$.

**Step 1 (Telescoping binomial identity).** For any $0 \le i \le j - 2$ with
$d := j - i \ge 2$, expanding each binomial coefficient into factorials and cancelling
$((m + 1 - h)p)! = (m + 1 - h)p \cdot ((m + 1 - h)p - 1)!$ yields the exact identity
$$R(i, j) := \frac{\binom{(m + 1 - i)p - 1}{d p - 1}}
                  {\prod_{h=i+1}^{j}\binom{(m + 2 - h)p - 1}{p - 1}}
           = \frac{((p - 1)!)^d}{(d p - 1)!} \prod_{h=i+1}^{j-1} \bigl((m + 1 - h)p\bigr)
           \le k^{d - 1},$$
since $(d p - 1)! \ge ((p - 1)!)^d$ and $(m + 1 - h)p \le k$.

**Step 2 (Exact leading estimates for $y^{(0)} = (-L)^{-1}\mathbf{1}$ and
$a^{(0)} = (-L^T)^{-1}\mathbf{1}$).** Define
$$\widetilde{y}_j := \frac{\binom{k}{p - 1}\prod_{h=2}^{j}\binom{(m + 2 - h)p - 1}{p - 1}}
                          {\prod_{h=1}^{j}\bigl(h(m + 1 - h)p^2\bigr)}\, r^j,
  \qquad
  \widetilde{a}_i := \binom{k}{\ell_i}
                     \frac{\prod_{h=i+1}^{m}\binom{(m + 2 - h)p - 1}{p - 1}}
                          {\prod_{h=i}^{m}\bigl(h(m + 1 - h)p^2\bigr)}\, r^{m + 1 - i}.$$
Note that $\widetilde{y}_m = \widetilde{a}_1 = c(k, p)\, r^m$. We prove by induction on
$j = 1, \dots, m$ that $(1 - \epsilon_0)^j \widetilde{y}_j \le y^{(0)}_j \le (1 + \epsilon_0)^j \widetilde{y}_j$.
For $j = 1$, $y^{(0)}_1 = (-L_{1,1})^{-1}$ lies in
$[(1 - \delta)\widetilde{y}_1, \frac{1}{1-\delta}\widetilde{y}_1] \subset [(1-\epsilon_0)\widetilde{y}_1, (1+\epsilon_0)\widetilde{y}_1]$.
For $j \ge 2$, $y^{(0)}_j = (-L_{j,j})^{-1}(1 + \sum_{i=1}^{j-1} L_{j,i} y^{(0)}_i)$.
Dropping all terms except $i = j - 1$ gives
$y^{(0)}_j \ge (1 - \delta)^2 (1 - \epsilon_0)^{j-1} \widetilde{y}_j \ge (1 - \epsilon_0)^j \widetilde{y}_j$.
For the upper bound, noting that $\binom{k - t_i}{s_j} = \binom{(m + 1 - i)p - 1}{(j - i)p - 1}$
and using $h(m + 1 - h)p^2 \le \frac{(k+1)^2}{4} \le k^2$, Step 1 gives for every
$0 \le i \le j - 2$ (identifying $i = 0$ with the constant term $1 = \binom{k}{\ell_j}/\binom{k}{\ell_j}$):
$$\frac{\binom{k - t_i}{s_j} \widetilde{y}_i}{\binom{(m + 2 - j)p - 1}{p - 1} \widetilde{y}_{j-1}}
  = R(i, j)\,\frac{\prod_{h=i+1}^{j-1}(h(m+1-h)p^2)}{r^{j - i - 1}}
  \le \left(\frac{k^3}{r}\right)^{j - i - 1}
  = \left(\frac{\delta}{4}\right)^{j - i - 1}$$
(where for $i = 0$ we set $\widetilde{y}_0 := 1$ and $t_0 := 0$). Since
$(1 + \epsilon_0)^i \le (1 + \epsilon_0)^{j-1}$ for all $0 \le i \le j - 1$, summing
over $i$ yields
$$y^{(0)}_j \le (1 + \epsilon_0)^{j-1} \widetilde{y}_j \cdot \frac{1 + \sum_{d=2}^{j}(\delta/4)^{d-1}}{1 - \delta}
            \le (1 + \epsilon_0)^{j-1} \widetilde{y}_j \cdot \frac{1 + \delta/2}{1 - \delta}
            \le (1 + \epsilon_0)^j \widetilde{y}_j.$$
The identical backward induction on $i = m, m-1, \dots, 1$ for
$a^{(0)}_i = (-L_{i,i})^{-1}(1 + \sum_{j=i+1}^{m} L_{j,i} a^{(0)}_j)$ (using the same
ratio $R(i, j)$ for $j \ge i + 2$, and the fact that for $i \le m - 1$ the constant $1$
is at most $(k^2/r) L_{i+1, i} \widetilde{a}_{i+1} \le (\delta/4) L_{i+1, i} \widetilde{a}_{i+1}$)
yields
$$(1 - \epsilon_0)^{m + 1 - i} \widetilde{a}_i \;\le\; a^{(0)}_i \;\le\; (1 + \epsilon_0)^{m + 1 - i} \widetilde{a}_i
  \qquad (1 \le i \le m).$$
Because $m \epsilon_0 \le \frac{k}{2} \cdot \frac{12 k^3}{r} \le \frac{6}{64 k^5} < \frac{1}{10}$,
we have $\frac{1}{2} \widetilde{y}_j \le y^{(0)}_j \le 2 \widetilde{y}_j$ and
$\frac{1}{2} \widetilde{a}_i \le a^{(0)}_i \le 2 \widetilde{a}_i$ for all indices.

**Step 3 (Dual and primal M-matrix perturbations).** For any $1 \le j < i \le m$ with
$d = i - j \ge 1$, the binomial factor $\binom{k}{\ell_j}$ cancels between $|U_{j,i}|$
and $|L_{j,j}| \ge \frac{1}{2\binom{k}{\ell_j} r}$. Moreover, each step in
$\widetilde{y}_i / \widetilde{y}_j$ contributes at most $r \binom{k}{p-1} \le r k^{p-1}$,
so $y^{(0)}_i / y^{(0)}_j \le 4 r^d k^{d(p-1)}$. Thus
$$\frac{|U_{j, i}|\, y^{(0)}_i}{|L_{j, j}|\, y^{(0)}_j}
  \le 16\, \frac{k^{2(dp + 1) + d(p - 1)}}{r^{dp + 1 - 1 - d}}
  = 16 k^2\, \frac{k^{d(3p - 1)}}{r^{d(p - 1)}}
  \le 16 k^2 \left(\frac{k^5}{r}\right)^{d(p - 1)}
  \le \frac{16 k^7}{r},$$
using $\frac{3p - 1}{p - 1} = 3 + \frac{2}{p - 1} \le 5$ for all $p \ge 2$. Summing over
all $\binom{m}{2} < k^2 / 2$ pairs $(j, i)$ with $j < i$ gives
$$\eta_{\text{dual}} \le \frac{k^2}{2} \cdot \frac{16 k^7}{r} = \frac{8 k^9}{r} \le \frac{1}{8}.$$
By Lemma 2, $A$ is invertible and $y = A^{-1}(-\mathbf{1})$ satisfies
$\frac{1 - 2\eta_{\text{dual}}}{1 - \eta_{\text{dual}}} y^{(0)}_j \le y_j \le \frac{1}{1 - \eta_{\text{dual}}} y^{(0)}_j$;
in particular $y_j > 0$ for all $j$, so Lemma 1 certifies
$\vartheta(\bar G) \le 1 + \sum_{j=1}^{m} y_j$.

For the transpose $A^T = L^T + U^T$, the factors $\binom{k}{\ell_j}$ and
$\binom{k}{\ell_i}$ likewise cancel in $|U_{j, i}| a^{(0)}_j / (|L_{i,i}| a^{(0)}_i)$,
and $\frac{\widetilde{a}_j / \binom{k}{\ell_j}}{\widetilde{a}_i / \binom{k}{\ell_i}} \le r^d k^{d(p-1)}$,
giving the identical bound $\eta_{\text{primal}} \le \frac{8 k^9}{r} \le \frac{1}{8}$.
By Lemma 2, $a = (A^T)^{-1}(-\mathbf{1})$ satisfies
$\frac{6}{7} a^{(0)}_j \le a_j \le \frac{8}{7} a^{(0)}_j$, hence
$\frac{1}{3} \widetilde{a}_j \le a_j \le 3 \widetilde{a}_j$ for all $1 \le j \le m$.

**Step 4 (Primal feasibility on all $k + 1$ eigenspaces).** Define
$g(t) := 1 + \sum_{j=1}^{m} a_j P_{t, s_j}$ for $0 \le t \le k$. By construction,
$g(t_i) = 0$ for $1 \le i \le m$, and $g(0) = 1 + \sum_{j=1}^{m} a_j > 0$.
- *Case $t \in (t_{i-1}, t_i)$ for some $1 \le i \le m$ (with $t_0 := 0$).* Write
  $t = (i - 1)p + \tau$ with $1 \le \tau \le p - 1$. For every $j \ge i$,
  $t + s_j \le (t_i - 1) + (k - \ell_i) = k$, so $P_{t, s_j} > 0$ by Lemma 3(1).
  Keeping only the $j = i$ term gives
  $$a_i P_{t, s_i}
    \ge \frac{1}{3} \widetilde{a}_i (1 - \delta) \frac{\binom{k - t}{s_i}}{\binom{k}{\ell_i}}
    \ge \frac{1}{4} \frac{\widetilde{a}_i}{\binom{k}{\ell_i}}
        \binom{(m + 2 - i)p - 1 - \tau}{p - 1 - \tau}.$$
  For every $j < i$, set $d := i - j \ge 1$; then
  $u_0 := t + s_j - k = (d - 1)p + \tau + 1 \ge 2$, and Lemma 3(3) gives
  $|a_j P_{t, s_j}| \le 6 \frac{\widetilde{a}_j}{\binom{k}{\ell_j}} \frac{k^{2 u_0}}{r^{u_0}}$.
  Using
  $\frac{\widetilde{a}_j / \binom{k}{\ell_j}}{\widetilde{a}_i / \binom{k}{\ell_i}}
   \le r^d \binom{(m + 2 - i)p - 1}{p - 1} k^{(d - 1)(p - 1)}$
  and
  $\frac{\binom{(m + 2 - i)p - 1}{p - 1}}{\binom{(m + 2 - i)p - 1 - \tau}{p - 1 - \tau}}
   = \prod_{b=0}^{\tau - 1}\frac{(m + 2 - i)p - 1 - b}{p - 1 - b} \le k^{\tau}$,
  we obtain
  $$\frac{|a_j P_{t, s_j}|}{a_i P_{t, s_i}}
    \le 24\, \frac{k^{\tau + (d - 1)(p - 1) + 2 u_0}}{r^{u_0 - d}}
    = 24 k^2\, \frac{k^{(d - 1)(3p - 1) + 3\tau}}{r^{(d - 1)(p - 1) + \tau}}
    \le 24 k^2 \left(\frac{k^5}{r}\right)^{(d - 1)(p - 1) + \tau}
    \le \frac{24 k^7}{r}.$$
  Summing over the $i - 1 < k$ terms with $j < i$ yields
  $\sum_{j=1}^{i-1} |a_j P_{t, s_j}| \le \frac{24 k^8}{r} a_i P_{t, s_i} < a_i P_{t, s_i}$,
  so $g(t) > 1 > 0$.
- *Case $t > t_m$.* Write $t = m p + \tau$ with $1 \le \tau \le p - 1$. For every
  $1 \le j \le m$, set $d := m + 1 - j \ge 1$; then $u_0 = t + s_j - k = (d - 1)p + \tau + 1 \ge 2$
  and $\widetilde{a}_j / \binom{k}{\ell_j} \le r^d k^{(d - 1)(p - 1)}$, giving
  $$|a_j P_{t, s_j}|
    \le 6\, \frac{k^{(d - 1)(p - 1) + 2 u_0}}{r^{u_0 - d}}
    \le 6 k^2 \left(\frac{k^5}{r}\right)^{(d - 1)(p - 1) + \tau}
    \le \frac{6 k^7}{r}.$$
  Summing over $1 \le j \le m$ gives $\sum_{j=1}^{m} |a_j P_{t, s_j}| \le \frac{6 k^8}{r} < 1$,
  so $g(t) > 0$.

Thus Lemma 1 yields the exact identity $\vartheta(\bar G) = 1 + \mathbf{1}^T (-A)^{-1}\mathbf{1}$.

**Step 5 (Two-sided quantitative squeeze).** For $1 \le j \le m - 1$,
$\widetilde{y}_j / \widetilde{y}_{j+1} = \frac{(j+1)(m-j)p^2}{\binom{(m+1-j)p - 1}{p - 1} r} \le \frac{k^2}{r}$,
so $\sum_{j=1}^{m-1} \widetilde{y}_j \le \frac{2 k^2}{r}\widetilde{y}_m$, and similarly
$1 \le \frac{k^2}{r}\widetilde{y}_m$. Also $(1 - \epsilon_0)^m \ge 1 - m\epsilon_0 \ge 1 - \frac{12 k^4}{r}$
and $(1 + \epsilon_0)^m \le e^{m\epsilon_0} \le 1 + \frac{24 k^4}{r}$. Combining these
with $\frac{1 - 2\eta_{\text{dual}}}{1 - \eta_{\text{dual}}} \ge 1 - \frac{16 k^9}{r}$
and $\frac{1}{1 - \eta_{\text{dual}}} \le 1 + \frac{16 k^9}{r}$ (using
$\eta_{\text{dual}} \le \frac{8 k^9}{r} \le \frac{1}{8}$ and $k \ge 3$) gives
$$\left(1 - \frac{32 k^9}{r}\right) c(k, p)\, r^m
  \;\le\; \vartheta(\bar G)
  \;\le\; \left(1 + \frac{32 k^9}{r}\right) c(k, p)\, r^m.$$
Since $S_r$ acts transitively on $\binom{[r]}{k}$ by automorphisms of $G(r, k, p)$,
Lovász (1979, Theorem 8) gives $\vartheta(G)\vartheta(\bar G) = \binom{r}{k}$, completing
Claim 1. $\square$

### Proof of Claim 2

Given a large integer $N$, set $S := \ln N$. By the Prime Number Theorem, choose a prime
$p = (1 + o(1))(3 S / \ln S)^{1/3}$, and set $m := p - 1$ and $k := (m + 1)p - 1 = p^2 - 1$.
Let $r \ge 2k$ be the smallest integer with $\binom{r}{k} \ge N$. Since
$N \le \binom{r}{k} = \frac{r}{r - k}\binom{r - 1}{k} < 2 N$, we have
$S \le \ln\binom{r}{k} \le S + \ln 2$. Applying $(r/k)^k \le \binom{r}{k} \le (er/k)^k$
gives
$$\frac{S}{k} + \ln k - 1 \;\le\; \ln r \;\le\; \frac{S + \ln 2}{k} + \ln k.$$
Since $k = (1 + o(1))(3 S / \ln S)^{2/3}$, we obtain
$$\ln r = \bigl(3^{-2/3} + o(1)\bigr) S^{1/3}(\ln S)^{2/3},$$
so $r = \exp(\Omega(S^{1/3}(\ln S)^{2/3})) \ge 64 k^9$ for all sufficiently large $N$.

Let $H = G[W]$ be any $N$-vertex induced subgraph of $G := G(r, p^2 - 1, p)$.
1. **Haemers rank bound for $H$ over $\mathbb F_p$.** As in Alon (1998, §3), the matrix
   $M_{U, V} = \binom{|U \cap V|}{p - 1} \bmod p$ equals $1$ when
   $|U \cap V| \equiv p - 1 \equiv k \pmod p$ and $0$ otherwise, so $M$ fits $G$ over
   $\mathbb F_p$ and factors through the $\binom{r}{k} \times \binom{r}{p - 1}$ inclusion
   matrix. Restricting to $W \times W$ preserves the fitting property and cannot increase
   rank, so
   $$\Theta(H) \le \operatorname{minrank}_{\mathbb F_p}(H) \le \binom{r}{p - 1} \le \left(\frac{e r}{p - 1}\right)^{p - 1},$$
   whence $\ln \operatorname{minrank}_{\mathbb F_p}(H) \le p \ln r = (3^{-1/3} + o(1)) S^{2/3}(\ln S)^{1/3}$.
2. **Lovász theta bound for $\bar H$.** Since $\bar H = \bar G[W]$ is an induced subgraph
   of $\bar G$, restricting a dual certificate matrix to $W \times W$ yields
   $\vartheta(\bar H) \le \vartheta(\bar G)$. By Claim 1, $\vartheta(\bar G) \le 2 c(k, p)\, r^m$.
   For every $2 \le t \le m + 1$,
   $$\binom{t p - 1}{p - 1}
     \le \left(\frac{e(t p - 1)}{p - 1}\right)^{p - 1}
     \le (e t)^{p - 1}\left(1 + \frac{1}{p - 1}\right)^{p - 1}
     \le e^p\, t^{p - 1},$$
   so $c(k, p) \le e^{m p} ((m + 1)!)^{p - 1} \le e^{m p}(m + 1)^{m(p - 1)}$, giving
   $\ln c(k, p) \le m p + m(p - 1)\ln(m + 1) = (1 + o(1)) m p \ln m$. Since
   $\ln m = (\frac{1}{3} + o(1))\ln S$, we get
   $\ln c(k, p) \le (3^{-1/3} + o(1)) S^{2/3}(\ln S)^{1/3}$ and
   $m \ln r = (3^{-1/3} + o(1)) S^{2/3}(\ln S)^{1/3}$, hence
   $\ln \vartheta(\bar H) \le (2 \cdot 3^{-1/3} + o(1)) S^{2/3}(\ln S)^{1/3}$.

Adding the two logarithmic upper bounds gives
$$\ln\bigl(\vartheta(\bar H)\,\operatorname{minrank}_{\mathbb F_p}(H)\bigr)
  \le \bigl(3 \cdot 3^{-1/3} + o(1)\bigr) S^{2/3}(\ln S)^{1/3}
  = \bigl(3^{2/3} + o(1)\bigr) S^{2/3}(\ln S)^{1/3}.$$
Finally, $\vartheta(H)\vartheta(\bar H) = \vartheta(H \boxtimes \bar H) \ge \alpha(H \boxtimes \bar H) \ge N$
yields the stated lower bound on $\vartheta(H)/\operatorname{minrank}_{\mathbb F_p}(H)$
and $\vartheta(H)/\Theta(H)$. $\square$

### Proof of Claim 3

Fix a prime $\ell$, set $S := \ln N$, and set $q^* := (3 S / \ln S)^{1/3}$. Choose an
integer $a \ge 1$ so that $q := \ell^a$ satisfies $\rho := q / q^* \in [\ell^{-1/2}, \ell^{1/2}]$,
and set $m := \lfloor \rho^{-1/2} q^* \rfloor$ and $k := (m + 1)q - 1$. Let $r \ge 2k$
be minimal with $\binom{r}{k} \ge N$, and let $H$ be any $N$-vertex induced subgraph of
$G := G(r, k, q)$.

1. **Fitting matrix over the fixed field $\mathbb F_\ell$.** Write $q - 1 = \sum_{j=0}^{a-1}(\ell - 1)\ell^j$.
   By Lucas's theorem, for every integer $t \ge 0$ with base-$\ell$ expansion
   $t = \sum_{j \ge 0} t_j \ell^j$,
   $$\binom{t}{q - 1} \equiv \prod_{j=0}^{a-1} \binom{t_j}{\ell - 1} \pmod \ell,$$
   which equals $1 \pmod \ell$ iff $t_0 = \dots = t_{a-1} = \ell - 1$, i.e., iff
   $t \equiv q - 1 \pmod q$, and $0 \pmod \ell$ otherwise. Since
   $k = (m + 1)q - 1 \equiv q - 1 \pmod q$, the matrix
   $M_{U,V} = \binom{|U \cap V|}{q - 1} \bmod \ell$ fits $G(r, k, q)$ over $\mathbb F_\ell$
   and factors through the $\binom{r}{k} \times \binom{r}{q - 1}$ inclusion matrix. Hence
   $\operatorname{minrank}_{\mathbb F_\ell}(H) \le \binom{r}{q - 1}$.
2. **Asymptotic evaluation.** As in Claim 2, $k \sim \rho^{1/2}(q^*)^2$ gives
   $$\ln r = (1 + o(1))\frac{S}{k} = (1 + o(1))\rho^{-1/2}\, 3^{-2/3} S^{1/3}(\ln S)^{2/3},$$
   so $r \ge 64 k^9$ eventually and Claim 1 applies (Claim 1 requires only $q \ge 2$, not
   primality). The three logarithmic contributions are:
   - $\ln \operatorname{minrank}_{\mathbb F_\ell}(H) \le q \ln r = (1 + o(1)) \rho^{1/2}\, 3^{-1/3} S^{2/3}(\ln S)^{1/3}$;
   - $m \ln r = (1 + o(1)) \rho^{-1}\, 3^{-1/3} S^{2/3}(\ln S)^{1/3}$;
   - $\ln c(k, q) \le (1 + o(1)) m q \ln m = (1 + o(1)) \rho^{1/2}\, 3^{-1/3} S^{2/3}(\ln S)^{1/3}$.
   Summing gives $(1 + o(1)) 3^{-1/3} f(\rho)\, S^{2/3}(\ln S)^{1/3}$ where
   $f(\rho) := 2\sqrt{\rho} + \rho^{-1}$. Since $f'(\rho) = \rho^{-1/2} - \rho^{-2}$ is
   negative on $(0, 1)$ and positive on $(1, \infty)$, the maximum of $f$ on
   $[\ell^{-1/2}, \ell^{1/2}]$ is attained at an endpoint. Setting $u := \ell^{1/4} > 1$,
   $$f(\ell^{-1/2}) - f(\ell^{1/2}) = (2 u^{-1} + u^2) - (2 u + u^{-2}) = u^{-2}(u - 1)^3(u + 1) > 0,$$
   so $\max_{\rho \in [\ell^{-1/2}, \ell^{1/2}]} f(\rho) = 2\ell^{-1/4} + \ell^{1/2}$,
   yielding $c_\ell = 3^{-1/3}(2\ell^{-1/4} + \ell^{1/2})$. Along any infinite sequence of
   $N$ with $q^* = \ell^a$ (so $\rho = 1$), $3^{-1/3} f(1) = 3^{2/3}$. $\square$

### Proof of Claim 4

Consider any sequence of parameters $(p, m, r)$ with $p \ge 2$, $m \ge 1$,
$k = (m + 1)p - 1 \ge 3$, $r \ge 64 k^9$, and $S := \ln\binom{r}{k} \to \infty$. Put
$X := \ln r$, $A := \ln \alpha(G)$, and $B := \ln \vartheta(\bar G)$. To prove
$\liminf (A + B)/(S^{2/3}(\ln S)^{1/3}) \ge 3^{2/3}$, it suffices to pass to any
subsequence along which $A + B = O(S^{2/3}(\ln S)^{1/3}) = o(S)$.

1. Since $k \ge 3$ ($\ln k > 1$), $S = \ln\binom{r}{k} \le k \ln(er/k) \le k X \le (m + 1)p X \le 2 m p X$.
2. Fixing a common $(k - p + 1)$-subset gives an independent set in $G$ of size
   $\binom{r - k + p - 1}{p - 1}$ (as in `2026-12-03-codex-scheduled.md`), so
   $A \ge (p - 1)\ln\bigl(\frac{r - k + p - 1}{p - 1}\bigr) \ge (p - 1)(X - \ln(2p))$.
   Since $X \ge 9 \ln k \ge 9 \ln(2p - 1) \ge 2 \ln(2p)$ for all $p \ge 2$, we have
   $A \ge \frac{1}{4} p X$ uniformly.
3. By Claim 1, $\vartheta(\bar G) \ge \frac{1}{2} c(k, p)\, r^m$. For every $t \ge 2$ and
   $p \ge 2$, $\frac{t p - 1}{p - 1} \ge t$, so $\binom{t p - 1}{p - 1} \ge t^{p - 1}$,
   whence $\prod_{t=2}^{m+1}\binom{t p - 1}{p - 1} \ge ((m + 1)!)^{p - 1}$. Meanwhile the
   denominator of $c(k, p)$ is $(m!)^2 p^{2m} \le ((m + 1)!)^2 p^{2m}$, so
   $$B \ge m X + (p - 3)\ln\bigl((m + 1)!\bigr) - 2 m \ln p - \ln 2.$$
   Using $X \ge 9\ln k \ge 9\ln(m + 1) + 9\ln p$ and $\ln((m+1)!) \le m\ln(m+1)$, we obtain
   $B \ge \frac{1}{2} m X$ for all $p \ge 2, m \ge 1$ (including $p = 2$).
4. Combining $S \le 2 m p X$ with $A \ge \frac{1}{4} p X$ and $B \ge \frac{1}{2} m X$
   gives $m \ge \frac{S}{8 A} = \Omega(S^{1/3}/(\ln S)^{1/3}) \to \infty$ and
   $p \ge \frac{S}{4 B} = \Omega(S^{1/3}/(\ln S)^{1/3}) \to \infty$. In particular,
   $\ln m \ge (\frac{1}{3} - o(1))\ln S$. Using $\ln((m+1)!) \ge m(\ln m - 1)$ and
   $p \to \infty$, we get $(1 - o(1)) p m \ln m \le B = O(S^{2/3}(\ln S)^{1/3})$, so
   $p m = O(S^{2/3}/(\ln S)^{2/3})$ and hence
   $X \ge \frac{S}{2 m p} = \Omega(S^{1/3}(\ln S)^{2/3}) \gg \ln k$.
5. Because $p \to \infty$, $m \to \infty$, and $X \gg \ln k$, the estimates tighten to
   $S \le (1 + o(1)) m p X$, $A \ge (1 - o(1)) p X$, and
   $B \ge (1 - o(1))(m X + p m \ln m)$. By 3-term AM–GM,
   $$A + B
     \ge (1 - o(1))\bigl(p X + m X + p m \ln m\bigr)
     \ge (1 - o(1))\cdot 3\bigl((m p X)^2 \ln m\bigr)^{1/3}
     \ge \bigl(3^{2/3} - o(1)\bigr) S^{2/3}(\ln S)^{1/3}. \qquad \square$$

## Verification

All four claims have complete analytic proofs above. In addition, the supplementary
verification script `attempts/shannon-capacity-complement-product/code/verify_hybrid_lovasz_haemers.py`
(run from the repository root with
`python3 attempts/shannon-capacity-complement-product/code/verify_hybrid_lovasz_haemers.py`,
exit code `0`) checks:
1. Direct $N \times N$ construction and verification of both the Lovász dual matrix $B$
   and primal matrix $X$ from Lemma 1 on $G(r, 3, 2)$ for $r = 8, 10, 12$ ($N = 56, 120, 220$).
2. Exact rational (`fractions.Fraction`) verification of Lemma 3 across 242 $(r, k, t, s)$
   tuples in all three regimes.
3. Exact rational verification of the telescoping binomial identity $R(i, j)$ across 336
   tuples $(p, m, i, j)$.
4. Exact rational verification of Claim 1 — including the recurrence bounds
   $(1 \pm \epsilon_0)^j \widetilde{y}_j$ and $(1 \pm \epsilon_0)^{m+1-i} \widetilde{a}_i$,
   the M-matrix perturbation bounds $\eta_{\text{dual}}, \eta_{\text{primal}} \le 8 k^9/r$,
   strict dual positivity $y > 0$, primal feasibility across all $k + 1$ eigenspaces,
   exact primal–dual equality $\sum y_i = \sum a_j$, and the two-sided squeeze
   $(1 \pm 32 k^9/r) c(k, p) r^m$ — across 11 $(p, m)$ pairs at $r = 64 k^9$, including
   composite prime powers $q = 4 = 2^2$.
5. Exact verification of the Lucas-theorem prime-power fitting condition across 8 prime
   powers, exact $\mathbb F_2$ Gaussian-elimination rank verification on $G(11, 7, 4)$
   ($N = 330$, $\operatorname{rank}_{\mathbb F_2}(M) = 165 = \binom{11}{3}$), and the
   exact endpoint factorization for $c_\ell$.
6. Quantitative evaluation of Claim 2 along growing primes $p \in \{5, 7, 11, 17, 29, 53, 101\}$
   showing $\ln(\vartheta(\bar G)\operatorname{minrank}_{\mathbb F_p}(G)) / \ln N$
   dropping from $0.3675$ at $p = 5$ to $0.0295$ at $p = 101$ while
   $\ln(\vartheta(\bar G)\operatorname{minrank}_{\mathbb F_p}(G)) / (S^{2/3} (\ln S)^{1/3}) \to 3^{2/3} \approx 2.0801$.

These checks confirm the finite algebraic identities and finite-parameter behavior; the
all-$N$ asymptotic statements follow from the proofs. No Lean formalization of the frozen
statement was produced, as the frozen polylogarithmic problem remains open.

## Novelty Check

On 2026-12-06 we searched primary literature on the Lovász number of generalized Johnson
graphs, gaps between $\vartheta(G)$ and $\Theta(G)$ or $\operatorname{minrank}_{\mathbb F}(G)$,
and complement capacity products: Alon (1998), Haviv (2018), Bukh–Cox (2019), Linz
(Combinatorica 2025, arXiv:2402.05818), Lavi–Sason (AIMS Math. 2026), and all six prior
attempts in `attempts/shannon-capacity-complement-product/`.

- Linz (2025) determines the leading-order term of $\vartheta(G(r, k, L))$ as $r \to \infty$
  for **fixed** $k$ and $L$, and deduces as his main application that for every fixed
  $\varepsilon > 0$ and infinitely many $N$, there exist $N$-vertex graphs with
  $\vartheta(G)/\Theta(G) = \Omega_\varepsilon(N^{1-\varepsilon})$. Because $k$ and $L$
  are held fixed, that argument does not yield an explicit $N^{1-o(1)}$ bound, does not
  cover all sufficiently large $N$, and does not track the dependence of the threshold on
  $(k, p)$.
- Haviv (2018) proves large gaps in the opposite direction ($\operatorname{minrank}_{\mathbb F_p}(G) \ge N^\delta$
  while $\vartheta(G) = O(1)$), which does not certify $\vartheta(\bar G)\Theta(G) < N$.
- The prior attempts `2026-12-03-codex-scheduled.md` and `2026-12-06-codex-scheduled.md`
  analyze $\Theta(G)\Theta(\bar G)$ and Haemers-vs-Haemers certificates on $G(r, k, p)$
  (and explicitly note that Linz's results are fixed-parameter); `2026-12-03-codex-attack-complement.md`
  treats fixed-field Haemers-vs-Haemers certificates via matching vectors;
  `2026-12-02-codex-open-codes.md` proves Ramsey lower bounds; and
  `2026-11-30-claude-opus-5-5-small-n-search.md` and `2026-12-06-claude-opus-5-5-x24-minrank-exact.md`
  investigate small $n \le 27$.
- We did not find the uniform non-asymptotic primal–dual formula for
  $\vartheta(\overline{G(r, k, p)})$ at $r \ge 64 k^9$, the resulting explicit
  $\exp((3^{2/3}+o(1))(\ln N)^{2/3}(\ln\ln N)^{1/3})$ upper bound on the hybrid product
  $\vartheta(\bar H)\Theta(H)$ (and fixed-characteristic $\mathbb F_2$ version) for all
  large $N$, or the matching $3^{2/3}$ lower bound in the triangular regime anywhere in
  the literature checked.

## Dead Ends

1. **Matching Alon's $\sqrt{\ln N \ln\ln N}$ order via a PSD polynomial for $\bar G$ on
   $G(r, k, p)$.** Over $\mathbb Q$, Alon's fitting matrix $M_{U,V} = f(|U\cap V|)$ with
   $f(t) = \prod_{j=1}^{p-1}(t - (k - pj))$ has rank $\le \sum_{j=0}^{p-1}\binom{r}{j}$,
   and a PSD fitting matrix of rank $d$ would immediately yield $\vartheta(\bar G) \le d$
   via the tensor-square orthonormal representation $v_U \otimes v_U$. We tested both $f$
   and $f^2$ in the Johnson scheme $J(p^3, p^2 - 1)$ and found that both have large
   negative eigenvalues on odd eigenspaces $V_1, V_3, \dots$ already at $p = 3, 4, 5$.
   Solving the full Delsarte LP for $\vartheta(\overline{G(p^3, p^2 - 1, p)})$ revealed
   that $\vartheta(\bar G)$ stays around $N^{0.38\text{--}0.40}$ at $r = p^3$ for
   $p = 3, 4, 5, 6$, far above $\binom{r}{p-1}$. The obstruction is structural: in
   $J(r, k)$, a linear kernel $|U \cap V| - t_0$ is PSD only when $t_0 \le k^2 / r$,
   whereas the largest forbidden intersection $k - p$ vastly exceeds $k^2 / r$ whenever
   $r \gg k$; and Claim 4 shows that even after passing to large $r \ge 64 k^9$, the
   combinatorial factor $c(k, p) \approx (m!)^p$ imposes an unavoidable $(\ln N)^{2/3}(\ln\ln N)^{1/3}$
   barrier.
2. **Improving Alon's $\Theta(G)\Theta(\bar G) \le \exp((2\sqrt{2}+o(1))\sqrt{\ln N\ln\ln N})$
   via hypercube or $M$-ary Hamming two-prime constructions.** Evaluating Lucas-theorem
   binomial polynomials $\binom{d_H(x,y)+s_i-1}{s_i-1} \bmod p_i$ on $\{0,1\}^h$ with
   $s_1 s_2 > h$ gives $\ln(R_1 R_2) \asymp \sqrt{h}\ln h \asymp \sqrt{\ln N}\,\ln\ln N$,
   worse by $\sqrt{\ln\ln N}$ than Alon's bound. Passing to $[M]^h$ with $M = p^{\alpha-1}$
   recovers the exact $2\sqrt{2}\sqrt{\ln N \ln\ln N}$ constant of Alon's Johnson-graph
   construction (as $[M]^h$ embeds as a partite subfamily of $\binom{[hM]}{h}$), with no
   improvement.
3. **Extending Claim 4's $3^{2/3}$ lower bound to the small-$r$ regime $2k \le r < 64 k^9$.**
   Numerical Delsarte LP solves at $r = 2k, 3k, p^3$ ($p = 3, 4, 5, 6$) give
   $\ln \vartheta(\bar G) / \ln N \in [0.34, 0.40]$, strongly suggesting that the
   small-$r$ regime is even worse than $(\ln N)^{2/3}(\ln\ln N)^{1/3}$. However, the
   optimal dual basis shifts away from $\{jp : 1 \le j \le m\}$ at small $r$ (e.g., to
   $\{2, 5, 10, 18\}$ at $p = 5, r = 125$), so our triangular primal certificate does not
   directly certify a lower bound for $r < 64 k^9$.

## What Remains Open

1. **The catalog problem itself (`Statement`).** Whether there exists $c > 0$ such that
   $\min_{|V(G)|=N} \Theta(G)\Theta(\bar G) \le (\log_2 N)^c$ for all large $N$ remains
   completely open; the best known upper bound remains Alon's
   $\exp((2\sqrt{2}+o(1))\sqrt{\ln N\ln\ln N})$.
2. **Optimal order of the hybrid product $\vartheta(\bar G)\Theta(G)$.** Can any graph
   family achieve $\vartheta(\bar G)\Theta(G) \le \exp(O(\sqrt{\ln N \ln\ln N}))$ or
   $(\log_2 N)^{O(1)}$, or is there a stronger general lower bound on
   $\vartheta(\bar G)\Theta(G)$ than the Ramsey lower bound $\Omega((\log N)^2)$?
3. **Full-regime lower bound on $G(r, k, p)$.** Extending Claim 4 from $r \ge 64 k^9$ to
   all $r \ge 2k$ would show unconditionally that no parameter choice in $G(r, k, p)$
   can beat $\exp((3^{2/3}-o(1))(\ln N)^{2/3}(\ln\ln N)^{1/3})$ for $\vartheta(\bar G)\Theta(G)$.

## References

- Prior attempts consulted:
  `2026-11-30-claude-opus-5-5-small-n-search.md`,
  `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-complement.md`,
  `2026-12-03-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-x24-minrank-exact.md`,
  `2026-12-06-codex-scheduled.md`.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25,
  no. 1, pp. 1–7, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, 1979.
- P. Delsarte, "An algebraic approach to the association schemes of coding theory,"
  *Philips Res. Rep. Suppl.*, no. 10, 1973.
- N. Alon, "The Shannon capacity of a union," *Combinatorica*, vol. 18, no. 3,
  pp. 301–310, 1998.
- I. Haviv, "On minrank and the Lovász theta function," *Proc. APPROX/RANDOM 2018*,
  LIPIcs, vol. 116, pp. 13:1–13:15, 2018 (arXiv:1802.03920).
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf.
  Theory*, vol. 65, no. 5, pp. 3340–3348, 2019.
- W. Linz, "L-systems and the Lovász number," *Combinatorica*, vol. 45, 2025
  (arXiv:2402.05818).
- N. Lavi and I. Sason, "Advances in the Shannon capacity of graphs," *AIMS Mathematics*,
  vol. 11, 2026 (arXiv:2509.24600).
