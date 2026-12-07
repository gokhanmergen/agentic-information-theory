---
problem: dmc-reliability-limit-existence
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Combining exact rank-mixture list splitting with a self-contained finite-blocklength Method-of-Types list-decoding sphere-packing bound yields a unified two-rate transfer inequality linking arbitrary blocklengths $k < m$ through the sphere-packing exponent $E_{\mathrm{sp}}(W, R_1)$. This shows that the sphere-packing deficit $m(E_{\mathrm{sp}}(W, R) - e_m(R))$ and the dual sample-complexity excess $N_\lambda(t) - t/r_{\mathrm{sp}}(\lambda)$ are both almost non-decreasing up to $O(\log(m - k + 2))$, establishes two-sided sphere-packing straight-line regularity (including strict decreasingness and locally exact upper slopes) for both $E_-(W, R)$ and $E_+(W, R)$, strictly sharpens the rate moduli and necessary blocklength-gap bounds of earlier puncturing attempts, and proves a geometric-subsequence limit theorem: approaching $E_{\mathrm{sp}}(W, R)$ along any bounded-ratio subsequence forces the full reliability limit to exist and equal $E_{\mathrm{sp}}(W, R)$. Finally, an explicit two-rate barrier family $f_n(R) = H_{\psi(n)}(R)$ proves that the entire sphere-packing/list-splitting hierarchy plus padding monotonicity still admits oscillating sequences below $R_{\mathrm{cr}}(W)$, pinpointing why the general limit-existence problem remains open.

## Approach

Earlier puncturing attempts ([2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), and [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md)) split a length-$(n+k)$ code into a unique-decoding prefix ($K = 1$) and a pairwise-testing suffix, charging deleted coordinates by worst-case Chernoff, directed-cycle, Hamming-ball, or conditional-type transport costs $B$, $B_{\mathrm{cyc}}$, $2 b h_2^{-1}(1 - \kappa)$, or $F_a(\kappa)$. Those costs remain bounded away from $0$ even near capacity $C(W)$.

Here we invert the roles of the two blocks using the exact rank-mixture decomposition of the prefix posterior (as in Claim 3 of [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md) and Shannon–Gallager–Berlekamp Part I, Theorem 1): instead of keeping $K = 1$ on the prefix, we choose an exponential list size $K = \lceil 2^{k R_2} \rceil - 1$ on the length-$n$ prefix and unique decoding on the length-$k$ suffix. Because $\lceil 2^{(n+k)R} \rceil / (\lceil 2^{k R_2} \rceil - 1) > 2^{n R_1}$ holds with zero rounding loss whenever $n R_1 + k R_2 = (n+k)R$, an explicit non-asymptotic Method-of-Types list-$K$ sphere-packing bound replaces the puncturing cost by the exact sphere-packing exponent $E_{\mathrm{sp}}(W, R_1)$ (and by $0$ via 3-line list-decoding Fano at $R_1 = C(W)$).

### Notation

Let $W : \mathcal{X} \to \mathcal{Y}$ be a strictly positive finite-alphabet DMC with $q = |\mathcal{X}| \ge 2$, $v = |\mathcal{Y}| \ge 1$, $w_* = \min_{x, y} W(y \mid x) > 0$, and positive Shannon capacity $C = C(W) > 0$ (hence $v \ge 2$ and $w_* \le 1/2$). All logarithms are base $2$ unless written $\ln$. Consistent with the frozen Lean statement `InfoTheory.Problems.DmcReliabilityLimitExistence.Statement`, let $P_n(M) = P_e^*(W, n, M)$ denote the minimum average error probability over all $(n, M)$ block codes (allowing duplicate codewords), and let $P_{n, K}(M)$ denote the minimum average $K$-list error probability over all $(n, M)$ encoders and $K$-list decoders $g : \mathcal{Y}^n \to \binom{[M]}{\le K}$. Put
$$M_n(R) = \lceil 2^{nR} \rceil, \qquad e_n(R) = -\frac{1}{n}\log_2 P_n\big(M_n(R)\big),$$
$$E_-(W, R) = \liminf_{n \to \infty} e_n(R), \qquad E_+(W, R) = \limsup_{n \to \infty} e_n(R).$$
For $R > 0$, let $E_{\mathrm{sp}}(W, R)$ be the sphere-packing exponent
$$E_{\mathrm{sp}}(W, R) = \max_{P \in \Delta(\mathcal{X})} \min_{\substack{V : \mathcal{X} \to \mathcal{Y} \\ I(P, V) \le R}} D(V \| W \mid P) = \sup_{\rho \ge 0} \Big( \max_{P \in \Delta(\mathcal{X})} E_0(\rho, P) - \rho R \Big),$$
where $E_0(\rho, P) = -\log_2 \sum_y \big(\sum_x P(x) W(y \mid x)^{1/(1+\rho)}\big)^{1+\rho}$. By strict positivity of $W$, $E_{\mathrm{sp}}(W, R)$ is finite, convex, non-increasing, and continuous on $(0, \infty)$, with $E_{\mathrm{sp}}(W, 0^+) = \min_{Q \in \Delta(\mathcal{Y})} \max_{x \in \mathcal{X}} D(Q \| W(\cdot \mid x)) \le \log_2(1/w_*)$ and $E_{\mathrm{sp}}(W, R) = 0$ for all $R \ge C(W)$. Let $E_r(W, R) = \max_{0 \le \rho \le 1}(\max_P E_0(\rho, P) - \rho R)$ and $R_{\mathrm{cr}}(W) = \inf\{R \in (0, C(W)) : E_r(W, R) = E_{\mathrm{sp}}(W, R)\}$.

## Claims

1. **[proved]** *(Finite-blocklength list splitting, sphere-packing deficit monotonicity, and Fano redundancy monotonicity.)*
   - **(a)** For all integers $n, k \ge 1$ and $1 \le K < M$,
     $$P_{n+k}(M) \;\ge\; P_{n, K}(M) \cdot \min_{K < j \le M} \frac{j P_k(j)}{j - K} \;\ge\; P_{n, K}(M) \cdot P_k(K + 1). \tag{1}$$
   - **(b)** For every $R_1 > 0$, there exists an explicit constant $C(W, R_1) > 0$ depending only on $(W, R_1)$ such that for every $n \ge 1$ and every $1 \le K < M$ with $M / K \ge 2^{n R_1}$,
     $$-\log_2 P_{n, K}(M) \;\le\; n E_{\mathrm{sp}}(W, R_1) + C(W, R_1) \log_2(n + 2). \tag{2}$$
   - **(c)** For all $n, k \ge 1$ (with $m = n + k$) and all $R, R_1, R_2 > 0$ satisfying $n R_1 + k R_2 = m R$,
     $$m e_m(R) - k e_k(R_2) \;\le\; n E_{\mathrm{sp}}(W, R_1) + C(W, R_1) \log_2(n + 2). \tag{3}$$
     In particular, for any fixed $R \in (0, C(W))$, the sphere-packing deficit $a_m(R) := m\big(E_{\mathrm{sp}}(W, R) - e_m(R)\big)$ is almost non-decreasing:
     $$a_k(R) \;\le\; a_m(R) + C(W, R) \log_2(m - k + 2) \qquad \forall\, 1 \le k \le m. \tag{4}$$
   - **(d)** For all $n, k \ge 1$ and every redundancy $s \in (0, k C(W))$,
     $$P_{n+k}\!\big(\lceil 2^{(n+k) C(W) - s + 2} \rceil\big) \;\ge\; \frac{1}{n C(W) + 2} \cdot P_k\!\big(\lceil 2^{k C(W) - s} \rceil\big). \tag{5}$$

2. **[proved]** *(Two-sided sphere-packing straight-line regularity for both $E_-$ and $E_+$, strict decreasingness, and strict improvement over puncturing moduli.)*
   - **(a)** For both reliability branches $f \in \{E_-, E_+\}$, all $R_1 \in (0, C(W)]$, $R_2 \in (0, C(W))$, and $\alpha \in (0, 1)$,
     $$f\big(\alpha R_1 + (1 - \alpha) R_2\big) \;\le\; \alpha E_{\mathrm{sp}}(W, R_1) + (1 - \alpha) f(R_2). \tag{6}$$
   - **(b)** For all $0 < r < R < C(W)$ and both branches $f \in \{E_-, E_+\}$,
     $$0 < \frac{f(R)}{C(W) - R} \;\le\; \sup_{R < R_1 \le C(W)} \frac{f(R) - E_{\mathrm{sp}}(W, R_1)}{R_1 - R} \;\le\; \frac{f(r) - f(R)}{R - r} \;\le\; \inf_{0 < \kappa < r} \frac{E_{\mathrm{sp}}(W, \kappa) - f(r)}{r - \kappa}. \tag{7}$$
     Consequently, both $E_-(W, R)$ and $E_+(W, R)$ are strictly decreasing and locally Lipschitz on $(0, C(W))$, $R \mapsto f(R)/(C(W) - R)$ is non-increasing on $(0, C(W))$, and at every rate $r$ where $f(r) = E_{\mathrm{sp}}(W, r)$ (including all $r \ge R_{\mathrm{cr}}(W)$), the upper slope in (7) equals $-E_{\mathrm{sp}, -}'(W, r)$ (which vanishes as $r \uparrow C(W)$).
   - **(c)** For every binary symmetric channel $W = \mathsf{BSC}(p)$ ($0 < p < 1/2$), every $0 < r < R < C(W)$, and every feasible $E \in [0, E_{\mathrm{sp}}(W, r)]$ (with $b = -\log_2(2\sqrt{p(1-p)})$),
     $$\inf_{0 < \kappa < r} \frac{E_{\mathrm{sp}}(W, \kappa) - E}{r - \kappa} \;<\; \inf_{0 \le \kappa < r} \frac{2 b h_2^{-1}(1 - \kappa) - E}{r - \kappa}, \tag{8}$$
     strictly improving the optimized Hamming-ball and conditional-type rate moduli of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) and [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md) at every pair of rates in $(0, C(W))$.

3. **[proved]** *(Sharp sphere-packing blocklength-gap theorem and geometric-subsequence limit criterion.)*
   - **(a)** Fix $R \in (0, C(W))$ with $\Delta = E_+(W, R) - E_-(W, R) > 0$. For every $0 < \epsilon < \Delta$ and every $\theta > 0$ satisfying
     $$\theta \big(E_{\mathrm{sp}}(W, R) - E_+(W, R) + \epsilon\big) < \Delta - \epsilon, \tag{9}$$
     there exist arbitrarily large $n$ such that $e_m(R) < E_+(W, R) - \epsilon$ for every integer $m \in [n, (1+\theta) n]$. Equivalently, if $m_1 < m_2 < \dots$ is any increasing sequence of blocklengths with $\liminf_{j \to \infty} e_{m_j}(R) = E_+(W, R)$ and $\Lambda := \limsup_{j \to \infty} m_{j+1}/m_j < \infty$, then
     $$E_{\mathrm{sp}}(W, R) - E_-(W, R) \;\le\; \Lambda \cdot \big(E_{\mathrm{sp}}(W, R) - E_+(W, R)\big). \tag{10}$$
   - **(b)** *(Geometric-subsequence sphere-packing limit theorem.)* If there exists any increasing sequence $m_1 < m_2 < \dots$ with bounded successive ratios ($\limsup_{j \to \infty} m_{j+1}/m_j < \infty$) such that $\lim_{j \to \infty} e_{m_j}(R) = E_{\mathrm{sp}}(W, R)$, then the full limit $\lim_{n \to \infty} e_n(R)$ exists and equals $E_{\mathrm{sp}}(W, R)$. Conversely, if $E_+(W, R) = E_{\mathrm{sp}}(W, R) > E_-(W, R)$, then for every $\epsilon > 0$, the blocklengths satisfying $e_m(R) \ge E_{\mathrm{sp}}(W, R) - \epsilon$ have unbounded successive ratios ($\limsup m_{j+1}/m_j = \infty$).

4. **[proved]** *(Sample-complexity sphere-packing excess monotonicity.)*
   For $\lambda > 0$, let $N_\lambda(t) = \min\{n \in \mathbb{N} : P_n(\lceil 2^t \rceil) \le 2^{-\lambda t}\}$ and let $r_{\mathrm{sp}}(\lambda) \in (0, C(W))$ be the unique root of $E_{\mathrm{sp}}(W, r) = \lambda r$. There exists an explicit constant $C_2(W, \lambda) > 0$ such that the sphere-packing excess $S_\lambda(t) := N_\lambda(t) - t / r_{\mathrm{sp}}(\lambda)$ satisfies
   $$S_\lambda(t_1) \;\le\; S_\lambda(t_2) + C_2(W, \lambda) \log_2(t_2 - t_1 + 2) \qquad \forall\, 0 < t_1 < t_2. \tag{11}$$
   Writing $r_-(\lambda) = \liminf_{t \to \infty} t / N_\lambda(t)$ and $r_+(\lambda) = \limsup_{t \to \infty} t / N_\lambda(t)$ (from [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md)), any increasing sequence $t_1 < t_2 < \dots$ with $t_j / N_\lambda(t_j) \to r_+(\lambda)$ and $\Lambda := \limsup_{j \to \infty} t_{j+1}/t_j < \infty$ satisfies
   $$\frac{1}{r_-(\lambda)} - \frac{1}{r_{\mathrm{sp}}(\lambda)} \;\le\; \Lambda \left(\frac{1}{r_+(\lambda)} - \frac{1}{r_{\mathrm{sp}}(\lambda)}\right). \tag{12}$$
   In particular, convergence of $t_j / N_\lambda(t_j)$ to $r_{\mathrm{sp}}(\lambda)$ along any bounded-ratio sequence forces full convergence $\lim_{t \to \infty} t / N_\lambda(t) = r_{\mathrm{sp}}(\lambda)$.

5. **[proved]** *(Exact barrier for the two-rate sphere-packing system.)*
   Let $W$ be any strictly positive DMC with $R_{\mathrm{cr}}(W) > 0$ such that $E_r(W, r) < E_{\mathrm{sp}}(W, r)$ for all $r \in (0, R_{\mathrm{cr}}(W))$ (in particular, every $\mathsf{BSC}(p)$ with $0 < p < 1/2$). Fix $0 < a < b < 1$, let $G : [0, \infty) \to [0, \infty)$ be continuous and piecewise linear with $G(0) = 0$, slope $a$ on $[0, 4]$, and slopes alternating between $b$ on $[2^{2^{2j-1}}, 2^{2^{2j}}]$ and $a$ on $[2^{2^{2j}}, 2^{2^{2j+1}}]$ ($j \ge 1$). Set $\psi(n) = G(n)/n \in [a, b]$ and define for $R \ge 0$,
   $$f_n(R) := H_{\psi(n)}(R) := \inf_{\substack{0 \le \lambda \le \psi(n) \\ R_1, R_2 \ge 0 \\ (1 - \lambda) R_1 + \lambda R_2 = R}} \Big( (1 - \lambda) E_{\mathrm{sp}}(W, R_1) + \lambda E_r(W, R_2) \Big), \tag{13}$$
   where $E_{\mathrm{sp}}(W, 0) := E_{\mathrm{sp}}(W, 0^+)$. Then $\{f_n\}_{n \ge 1}$ satisfies:
   - (i) $E_r(W, R) \le f_n(R) \le E_{\mathrm{sp}}(W, R)$ for all $n \ge 1$, $R \ge 0$, with $f_n(R) = E_{\mathrm{sp}}(W, R)$ for all $R \ge R_{\mathrm{cr}}(W)$;
   - (ii) each $f_n$ is convex and non-increasing on $[0, \infty)$;
   - (iii) exact fixed-message-size padding monotonicity: $k f_k(t/k) \le m f_m(t/m)$ for all $1 \le k \le m$ and $t > 0$;
   - (iv) every exact two-rate sphere-packing transfer inequality: $m f_m(R) \le (m - k) E_{\mathrm{sp}}(W, R_1) + k f_k(R_2)$ for all $1 \le k < m$ and $R_1, R_2 \ge 0$ with $(m - k) R_1 + k R_2 = m R$;
   - (v) strict oscillation for every $R \in (0, (1 - a) R_{\mathrm{cr}}(W))$:
     $$\limsup_{n \to \infty} f_n(R) - \liminf_{n \to \infty} f_n(R) = H_a(R) - H_b(R) \;\ge\; (b - a) \inf_{0 \le r \le R/(1-a)} \big(E_{\mathrm{sp}}(W, r) - E_r(W, r)\big) > 0.$$

6. **[numerical-evidence]** *(Exact finite-blocklength replay and quantitative slope benchmarks.)*
   The script `code/list_sphere_packing_verify.py` verifies (1), (5), and the finite Method-of-Types sphere-packing inequality in exact rational/floating arithmetic across exhaustive small codes, confirms Haroutunian/CK vs. Gallager/SGB duality across binary and ternary channels, verifies 108 two-rate and 108 padding inequalities on the barrier $H_{\psi(n)}(R)$ for $\mathsf{BSC}(0.11)$, and benchmarks the new rate-modulus slope (7) at $E = E_r(r)$ against [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md), and [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md), reducing the upper slope by 21%–81% on $\mathsf{BSC}(0.11)$, 20%–76% on the asymmetric binary channel of the Dec 6 review, and 54% at $r = 1/16$ on the ternary channel of the Dec 6 attempt.

## Details

### 1. Proof of Claim 1

#### Part (a): Exact list splitting (1)

Let $(f, g)$ be any $(n+k, M)$ block code on $W^{\otimes (n+k)}$ with uniform message $I \in [M]$. Split each codeword as $f(i) = (f_1(i), f_2(i)) \in \mathcal{X}^n \times \mathcal{X}^k$ and the channel output as $(Y_1, Y_2) \in \mathcal{Y}^n \times \mathcal{Y}^k$. Fix a prefix output $y_1 \in \mathcal{Y}^n$, and sort the posterior probabilities $p_i = \Pr(I = i \mid Y_1 = y_1)$ in non-increasing order $p_1 \ge p_2 \ge \dots \ge p_M \ge 0$, with $p_{M+1} = 0$. Letting $U_j$ be the uniform distribution on the top $j$ messages, we have the rank-mixture identity
$$p = \sum_{j=1}^M \lambda_j U_j, \qquad \lambda_j = j(p_j - p_{j+1}) \ge 0, \qquad \sum_{j=1}^M \lambda_j = \sum_{j=1}^M p_j = 1.$$
Because $W$ is memoryless, $Y_2$ is conditionally independent of $Y_1$ given $I$. Thus the Bayes-optimal error probability given $Y_1 = y_1$ is the minimum over all suffix decoders $\hat g : \mathcal{Y}^k \to [M]$ of an affine function of $p$, hence is concave in $p$:
$$e_{\mathrm{post}}(y_1) \;\ge\; \sum_{j=1}^M \lambda_j \, e_{\mathrm{post}}(U_j) \;\ge\; \sum_{j=K+1}^M \lambda_j P_k(j),$$
since restricting the suffix code $f_2$ to the top $j$ messages under $U_j$ has error at least $P_k(j)$. On the other hand, the optimal prefix $K$-list error given $Y_1 = y_1$ is
$$e_{K\text{-list}}(y_1) = \sum_{i=K+1}^M p_i = \sum_{j=K+1}^M (j - K)(p_j - p_{j+1}) = \sum_{j=K+1}^M \lambda_j \left(1 - \frac{K}{j}\right).$$
Comparing term-by-term for $K < j \le M$ yields
$$e_{\mathrm{post}}(y_1) \;\ge\; e_{K\text{-list}}(y_1) \cdot \min_{K < j \le M} \frac{j P_k(j)}{j - K}.$$
Since $P_k(j)$ is non-decreasing in $j$ (retaining the $K+1$ lowest-error messages of any $(k, j)$ code cannot increase average error) and $j / (j - K) > 1$, the minimum is at least $P_k(K+1)$. Averaging over $Y_1$ gives $\mathbb{E}[e_{K\text{-list}}(Y_1)] \ge P_{n, K}(M)$, and minimizing over $(f, g)$ yields (1). (This is the $L = 1$ specialization of Claim 3 in [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md), included here in full for self-containment.)

#### Part (b): Explicit non-asymptotic list-$K$ sphere-packing bound (2)

Fix $n \ge 1$, $1 \le K < M$, and any $(n, M)$ encoder $f$ and $K$-list decoder $g : \mathcal{Y}^n \to \binom{[M]}{\le K}$. Partition $[M]$ into constant-composition subcodes $\mathcal{C}_P$ by the input $n$-type $P \in \mathcal{P}_n(\mathcal{X})$ of $f(i)$. Since $|\mathcal{P}_n(\mathcal{X})| \le (n+1)^q$, choosing $P$ to maximize $M_P = |\mathcal{C}_P|$ gives $M_P \ge M (n+1)^{-q}$ and
$$P_e(f, g) = \frac{1}{M} \sum_{P'} M_{P'} P_e(\mathcal{C}_{P'}, g) \;\ge\; (n+1)^{-q} P_e(\mathcal{C}_P, g).$$
Fix any conditional $n$-type $V_n : \mathcal{X} \to \mathcal{Y}$ compatible with $P$ (so $n P(x) V_n(y \mid x) \in \mathbb{Z}_{\ge 0}$ for all $x, y$), and let $Q_n(y) = \sum_x P(x) V_n(y \mid x)$. By the standard Method-of-Types volume bounds (Csiszár–Körner 1981, Lemmas 2.3 and 2.5), $|T_{Q_n}| \le 2^{n H(Q_n)}$ and $|T_{V_n}(x^n)| \ge (n+1)^{-qv} 2^{n H(V_n \mid P)}$ for every $x^n \in T_P$. Writing $D_i = \{y^n \in \mathcal{Y}^n : i \in g(y^n)\}$, we have $\sum_{i \in \mathcal{C}_P} \mathbf{1}_{D_i}(y^n) \le K$ for every $y^n$, so
$$\sum_{i \in \mathcal{C}_P} |D_i \cap T_{V_n}(x_i)| \;\le\; K |T_{Q_n}| \;\le\; K 2^{n H(Q_n)}.$$
Hence
$$\frac{1}{M_P} \sum_{i \in \mathcal{C}_P} |D_i^c \cap T_{V_n}(x_i)| \;\ge\; (n+1)^{-qv} 2^{n H(V_n \mid P)} - \frac{K}{M_P} 2^{n H(Q_n)}.$$
Because every $y^n \in T_{V_n}(x_i)$ has exact probability $W^{\otimes n}(y^n \mid x_i) = 2^{-n[D(V_n \| W \mid P) + H(V_n \mid P)]}$, multiplying by this probability and by $(n+1)^{-q}$ gives
$$P_{n, K}(M) \;\ge\; (n+1)^{-q} \left( (n+1)^{-qv} - \frac{K (n+1)^q}{M} 2^{n I(P, V_n)} \right)_+ 2^{-n D(V_n \| W \mid P)}. \tag{14}$$

Now let $V : \mathcal{X} \to \mathcal{Y}$ be any stochastic matrix. For each $x$ with $N_x = n P(x) \ge 1$, round the real vector $c_{x, y} = N_x V(y \mid x)$ to non-negative integers $\hat c_{x, y}$ summing to $N_x$ by taking $\lfloor c_{x, y} \rfloor$ and adding $1$ to the $N_x - \sum_y \lfloor c_{x, y} \rfloor$ coordinates with largest fractional parts. Since $|\hat c_{x, y} - c_{x, y}| < 1$ and $\sum_y (\hat c_{x, y} - c_{x, y}) = 0$, the positive differences sum to strictly less than $v / 2$ for each $x$. Thus the rounded joint $n$-type $J_n(x, y) = \hat c_{x, y} / n = P(x) V_n(y \mid x)$ and target joint law $J(x, y) = P(x) V(y \mid x)$ satisfy
$$\tau_n := \frac{1}{2} \|J_n - J\|_1 < \frac{q v}{2 n}, \qquad \frac{1}{2} \|Q_n - Q\|_1 \le \tau_n < \frac{q v}{2 n}.$$
For all $n \ge q v$, we have $\tau_n < 1/2$. Applying the Fannes–Audenaert entropy continuity bound $|H(p) - H(p')| \le \tau \log_2 A + h_2(\tau)$ (valid for $\tau = \frac{1}{2}\|p - p'\|_1 \le 1/2$ on an alphabet of size $A$) to $I(P, V) = H(P) + H(Q) - H(J)$ and $D(V \| W \mid P) = H(P) - H(J) - \sum_{x, y} J(x, y) \log_2 W(y \mid x)$ (centering $\log_2 W(y \mid x)$ around its midpoint, which has half-range at most $\frac{1}{2}\log_2(1/w_*)$) yields
$$|I(P, V_n) - I(P, V)| \;\le\; \frac{q v}{2 n} \log_2(q v^2) + 2 h_2\!\left(\frac{q v}{2 n}\right) =: \varepsilon_I(n),$$
$$|D(V_n \| W \mid P) - D(V \| W \mid P)| \;\le\; \frac{q v}{2 n} \log_2\!\left(\frac{q v}{w_*}\right) + h_2\!\left(\frac{q v}{2 n}\right) =: \varepsilon_D(n).$$
Define $\delta_n := \varepsilon_I(n) + \frac{q(v+1)\log_2(n+1) + 1}{n}$. Using $h_2(u) \le u \log_2(e/u)$ on $(0, 1/2]$, both $n \varepsilon_D(n)$ and $n \delta_n$ are $O(\log(n+2))$ uniformly in $P$.

Now suppose $M / K \ge 2^{n R_1}$ with $R_1 > 0$. Whenever $n \ge q v$ and $\delta_n \le R_1 / 2$, choose $V$ attaining $f_P(R_1 - \delta_n) := \min_{I(P, V') \le R_1 - \delta_n} D(V' \| W \mid P) \le E_{\mathrm{sp}}(W, R_1 - \delta_n)$ and round $V$ to $V_n$. Then $I(P, V_n) \le R_1 - \frac{q(v+1)\log_2(n+1) + 1}{n}$, so the parenthesis in (14) is at least $\frac{1}{2}(n+1)^{-qv}$, giving
$$-\log_2 P_{n, K}(M) \;\le\; n E_{\mathrm{sp}}(W, R_1 - \delta_n) + n \varepsilon_D(n) + q(v+1)\log_2(n+1) + 1.$$
Because $r \mapsto f_P(r)$ is convex and non-increasing on $[0, \infty)$ with $f_P(0) \le \log_2(1/w_*)$, for $r' = R_1 - \delta_n \ge R_1 / 2$ we have
$$f_P(R_1 - \delta_n) - f_P(R_1) \;\le\; \frac{f_P(0) - f_P(R_1 - \delta_n)}{R_1 - \delta_n} \delta_n \;\le\; \frac{2 \log_2(1/w_*)}{R_1} \delta_n,$$
uniformly in $P$, and hence $E_{\mathrm{sp}}(W, R_1 - \delta_n) \le E_{\mathrm{sp}}(W, R_1) + \frac{2 \log_2(1/w_*)}{R_1} \delta_n$. This establishes (2) for all $n$ with $n \ge q v$ and $\delta_n \le R_1 / 2$. For the finitely many remaining small $n \le n_0(W, R_1)$, every output $y^n$ leaves at least $M - K$ messages outside $g(y^n)$, so
$$P_{n, K}(M) \;\ge\; \frac{M - K}{M} \sum_{y^n} \min_x W^{\otimes n}(y^n \mid x) \;\ge\; (1 - 2^{-R_1}) w_*^n,$$
giving $-\log_2 P_{n, K}(M) \le n_0(W, R_1) \log_2(1/w_*) + \log_2(1/(1 - 2^{-R_1}))$. Choosing $C(W, R_1)$ to dominate both regimes completes the proof of (2).

*(Equivalence of Haroutunian/CK and Gallager/SGB definitions.)* For any $R > 0$ and $P \in \Delta(\mathcal{X})$, Slater's condition holds for $I(P, V) \le R$ (taking $V(y \mid x) = Q(y)$ gives $I = 0 < R$), and writing $I(P, V) = \min_Q D(V \| Q \mid P)$ yields $f_P(R) = \sup_{\rho \ge 0} (\min_Q [-(1+\rho)\sum_x P(x) \log_2 Z_x(Q)] - \rho R)$ where $Z_x(Q) = \sum_y W(y \mid x)^{1/(1+\rho)} Q(y)^{\rho/(1+\rho)}$. By the Augustin–Csiszár–Körner minimax theorem (Csiszár–Körner 1981, Ch. 2 §5), maximizing over $P$ makes $Z_x(Q^*)$ constant on $\operatorname{supp}(P^*)$, so Jensen's inequality in $x$ and Hölder's inequality in $Q$ are both tight and $\max_P f_P(R) = \sup_{\rho \ge 0}(\max_P E_0(\rho, P) - \rho R)$.

#### Part (c): Two-rate comparison (3) and sphere-packing deficit monotonicity (4)

Let $n, k \ge 1$, $m = n + k$, and $R, R_1, R_2 > 0$ satisfy $n R_1 + k R_2 = m R$. Set $M = M_m(R) = \lceil 2^{m R} \rceil$ and $K = M_k(R_2) - 1 = \lceil 2^{k R_2} \rceil - 1$. Since $k R_2 > 0$, we have $2^{k R_2} > 1$, so $K \ge 1$. Moreover, $K < 2^{k R_2}$ strictly and $M \ge 2^{m R} = 2^{n R_1 + k R_2} > 2^{k R_2}$, so $1 \le K < M$ and
$$\frac{M}{K} \;>\; \frac{2^{m R}}{2^{k R_2}} = 2^{n R_1}, \qquad K + 1 = M_k(R_2).$$
Applying (1) and (2) directly (with zero rounding slack) gives
$$m e_m(R) = -\log_2 P_m(M) \;\le\; -\log_2 P_{n, K}(M) - \log_2 P_k(K + 1) \;\le\; n E_{\mathrm{sp}}(W, R_1) + C(W, R_1)\log_2(n + 2) + k e_k(R_2),$$
which is (3). Setting $R_1 = R_2 = R$ and subtracting $m E_{\mathrm{sp}}(W, R)$ from both sides gives $m(e_m(R) - E_{\mathrm{sp}}(W, R)) \le k(e_k(R) - E_{\mathrm{sp}}(W, R)) + C(W, R)\log_2(m - k + 2)$; negating yields (4) for all $1 \le k < m$ (and trivially for $k = m$).

#### Part (d): Exact Fano redundancy monotonicity (5)

Fix $n, k \ge 1$ and $0 < s < k C$. Set $M = \lceil 2^{(n+k) C - s + 2} \rceil$ and $K = \lceil 2^{k C - s} \rceil - 1$. Since $k C - s > 0$, we have $K \ge 1$, $K < 2^{k C - s}$, $K + 1 = \lceil 2^{k C - s} \rceil$, and
$$\log_2 \frac{M}{K} \;>\; \big((n+k) C - s + 2\big) - (k C - s) = n C + 2 > 0,$$
so $1 \le K < M$. For any $(n, M)$ code with $K$-list decoder $g$ and error probability $p_e = \Pr(I \notin g(Y^n))$ under uniform $I \in [M]$, letting $E = \mathbf{1}\{I \notin g(Y^n)\}$ gives
$$H(I \mid Y^n) \;\le\; H(E) + H(I \mid Y^n, E) \;\le\; 1 + (1 - p_e)\log_2 K + p_e \log_2 M = 1 + \log_2 K + p_e \log_2(M/K).$$
On the other hand, $H(I \mid Y^n) = \log_2 M - I(I; Y^n) \ge \log_2 M - n C$ by data processing and memorylessness. Rearranging yields
$$P_{n, K}(M) \;\ge\; 1 - \frac{n C + 1}{\log_2(M/K)} \;>\; 1 - \frac{n C + 1}{n C + 2} = \frac{1}{n C + 2}.$$
Combining this with (1) proves (5).

### 2. Proof of Claim 2

#### Part (a): Global two-sided straight-line inequality (6)

Fix $R_1 \in (0, C(W))$, $R_2 \in (0, C(W))$, and $\alpha \in (0, 1)$, and set $R = \alpha R_1 + (1 - \alpha) R_2$.
- **For $f = E_+$:** Choose a subsequence $m_j \to \infty$ with $e_{m_j}(R) \to E_+(W, R)$. Put $n_j = \lfloor \alpha m_j \rfloor$ and $k_j = m_j - n_j$, so $n_j / m_j \to \alpha$ and $k_j / m_j \to 1 - \alpha$. Define $R_{1, j} := \frac{m_j R - k_j R_2}{n_j}$; then $R_{1, j} \to R_1 > 0$, so for large $j$ we have $R_{1, j} \in [R_1 / 2, 2 R_1]$ and $n_j R_{1, j} + k_j R_2 = m_j R$. Notice that the constant $C(W, R_{1, j})$ in (2) is uniformly bounded on $[R_1 / 2, 2 R_1]$ (since $R_1$ enters only through $1/R_1$ and $1/(1 - 2^{-R_1})$). Applying (3) and dividing by $m_j$ yields
  $$e_{m_j}(R) \;\le\; \frac{n_j}{m_j} E_{\mathrm{sp}}(W, R_{1, j}) + \frac{k_j}{m_j} e_{k_j}(R_2) + O\!\left(\frac{\log m_j}{m_j}\right).$$
  Taking $\limsup_{j \to \infty}$ and using continuity of $E_{\mathrm{sp}}(W, \cdot)$ at $R_1 > 0$ gives (6) for $E_+$.
- **For $f = E_-$:** Choose $k_j \to \infty$ with $e_{k_j}(R_2) \to E_-(W, R_2)$. Put $n_j = \lceil \frac{\alpha}{1-\alpha} k_j \rceil$, $m_j = n_j + k_j$, and $R_{1, j} = \frac{m_j R - k_j R_2}{n_j} \to R_1$. Applying (3), dividing by $m_j$, and taking $\liminf_{j \to \infty}$ gives $E_-(W, R) \le \alpha E_{\mathrm{sp}}(W, R_1) + (1-\alpha) E_-(W, R_2)$.

Finally, letting $R_1 \uparrow C(W)$ and using continuity of $E_{\mathrm{sp}}(W, \cdot)$ at $C(W)$ (where $E_{\mathrm{sp}}(W, C(W)) = 0$) extends (6) to $R_1 = C(W)$ (which also follows directly from (5)).

#### Part (b): Two-sided rate modulus (7) and strict decreasingness

Fix $0 < r < R < C(W)$ and $f \in \{E_-, E_+\}$.
- **Upper bound:** For any $\kappa \in (0, r)$, apply (6) with $R_1 = \kappa$, $R_2 = R$, and $\alpha = \frac{R - r}{R - \kappa} \in (0, 1)$ (so $\alpha R_1 + (1 - \alpha) R_2 = r$):
  $$f(r) \;\le\; \frac{R - r}{R - \kappa} E_{\mathrm{sp}}(W, \kappa) + \frac{r - \kappa}{R - \kappa} f(R).$$
  Subtracting $\frac{r - \kappa}{R - \kappa} f(r)$ from both sides and dividing by $\frac{(r - \kappa)(R - r)}{R - \kappa} > 0$ yields
  $$\frac{f(r) - f(R)}{R - r} \;\le\; \frac{E_{\mathrm{sp}}(W, \kappa) - f(r)}{r - \kappa}.$$
  Taking the infimum over $\kappa \in (0, r)$ gives the rightmost inequality of (7).
- **Lower bound:** For any $R_1 \in (R, C(W)]$, apply (6) with $R_2 = r$ and $\alpha = \frac{R - r}{R_1 - r} \in (0, 1)$ (so $\alpha R_1 + (1 - \alpha) r = R$):
  $$f(R) \;\le\; \frac{R - r}{R_1 - r} E_{\mathrm{sp}}(W, R_1) + \frac{R_1 - R}{R_1 - r} f(r).$$
  Subtracting $\frac{R_1 - R}{R_1 - r} f(R)$ from both sides and dividing by $\frac{(R_1 - R)(R - r)}{R_1 - r} > 0$ yields
  $$\frac{f(r) - f(R)}{R - r} \;\ge\; \frac{f(R) - E_{\mathrm{sp}}(W, R_1)}{R_1 - R}.$$
  Taking the supremum over $R_1 \in (R, C(W)]$ gives the middle inequality of (7). Specializing to $R_1 = C(W)$ (where $E_{\mathrm{sp}}(W, C(W)) = 0$ and $f(R) \ge E_r(W, R) > 0$) gives $\frac{f(r) - f(R)}{R - r} \ge \frac{f(R)}{C(W) - R} > 0$, proving that both $E_-$ and $E_+$ are strictly decreasing and that $f(R)/(C(W) - R)$ is non-increasing.

Since $f(r) \ge 0$ and $E_{\mathrm{sp}}$ is finite and bounded by $\log_2(1/w_*)$, choosing $\kappa = r/2$ in (7) gives $\frac{f(r) - f(R)}{R - r} \le \frac{2\log_2(1/w_*)}{r}$, so both $E_-$ and $E_+$ are locally Lipschitz on $(0, C(W))$. When $f(r) = E_{\mathrm{sp}}(W, r)$, convexity of $E_{\mathrm{sp}}$ makes $\kappa \mapsto \frac{E_{\mathrm{sp}}(W, \kappa) - E_{\mathrm{sp}}(W, r)}{r - \kappa}$ non-increasing on $(0, r)$, so its infimum as $\kappa \uparrow r$ equals $-E_{\mathrm{sp}, -}'(W, r)$, which tends to $0$ as $r \uparrow C(W)$ (since $E_{\mathrm{sp}}(W, R) = O((C - R)^2)$ near $C(W)$).

#### Part (c): Strict improvement on every $\mathsf{BSC}(p)$ (8)

For $W = \mathsf{BSC}(p)$ ($0 < p < 1/2$), the sphere-packing exponent is $E_{\mathrm{sp}}(W, \kappa) = D(t(\kappa) \| p)$ where $t(\kappa) = h_2^{-1}(1 - \kappa) \in (p, 1/2)$ for $\kappa \in (0, C(W))$. Meanwhile, the Hamming-ball / conditional-type cost of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) and [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md) is $F(\kappa) = 2 b \, t(\kappa)$, where $b = -\log_2(2\sqrt{p(1-p)}) = D(1/2 \| p)$. Consider $g(t) := D(t \| p) - 2 b t$ on $[p, 1/2]$. We have $g(p) = -2 b p < 0$, $g(1/2) = D(1/2 \| p) - b = 0$, and $g''(t) = \frac{1}{\ln 2}\big(\frac{1}{t} + \frac{1}{1-t}\big) > 0$, so $g$ is strictly convex on $[p, 1/2]$. Hence $g(t) < 0$ for all $t \in [p, 1/2)$, which means
$$E_{\mathrm{sp}}(W, \kappa) < F(\kappa) \qquad \forall\, \kappa \in (0, C(W)).$$
Now fix $r \in (0, C(W))$ and any feasible $E \in [0, E_{\mathrm{sp}}(W, r)]$, and consider $\phi(\kappa) := \frac{F(\kappa) - E}{r - \kappa}$ on $[0, r)$. As shown in [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md), $F'(0^+) = -\infty$ implies $\phi'(0^+) = -\infty$, so the infimum of $\phi$ is not attained at $\kappa = 0$. Moreover, since $E \le E_{\mathrm{sp}}(W, r) < F(r)$, we have $\lim_{\kappa \uparrow r} \phi(\kappa) = +\infty$. By continuity of $\phi$ on $[0, r)$, $\phi$ attains its global minimum at an interior point $\kappa^* \in (0, r)$. At $\kappa^*$, strict inequality $E_{\mathrm{sp}}(W, \kappa^*) < F(\kappa^*)$ yields
$$\inf_{0 < \kappa < r} \frac{E_{\mathrm{sp}}(W, \kappa) - E}{r - \kappa} \;\le\; \frac{E_{\mathrm{sp}}(W, \kappa^*) - E}{r - \kappa^*} \;<\; \frac{F(\kappa^*) - E}{r - \kappa^*} = \inf_{0 \le \kappa < r} \frac{F(\kappa) - E}{r - \kappa}.$$

### 3. Proof of Claim 3

Fix $R \in (0, C(W))$ and write $\delta_m := E_{\mathrm{sp}}(W, R) - e_m(R)$, $U := E_+(W, R)$, and $\Delta := U - E_-(W, R)$. By (4), for all $1 \le k \le m$,
$$k \delta_k \;\le\; m \delta_m + C(W, R)\log_2(m - k + 2). \tag{15}$$
- **Part (a):** Assume $\Delta > 0$, $0 < \epsilon < \Delta$, and $\theta(E_{\mathrm{sp}}(W, R) - U + \epsilon) < \Delta - \epsilon$. Pick a sequence $n_j \to \infty$ with $e_{n_j}(R) \to E_-(W, R)$, so $\delta_{n_j} \to E_{\mathrm{sp}}(W, R) - E_-(W, R)$. If for arbitrarily large $j$ there exists an integer $m_j \in [n_j, (1+\theta) n_j]$ with $e_{m_j}(R) \ge U - \epsilon$, then $\delta_{m_j} \le E_{\mathrm{sp}}(W, R) - U + \epsilon$. Dividing (15) (at $k = n_j, m = m_j$) by $n_j$ gives
  $$\delta_{n_j} \;\le\; \frac{m_j}{n_j} \delta_{m_j} + \frac{C(W, R)\log_2(\theta n_j + 2)}{n_j} \;\le\; (1 + \theta)\big(E_{\mathrm{sp}}(W, R) - U + \epsilon\big) + o(1).$$
  Letting $j \to \infty$ yields $E_{\mathrm{sp}}(W, R) - E_-(W, R) \le (1 + \theta)(E_{\mathrm{sp}}(W, R) - U + \epsilon)$, i.e., $\Delta - \epsilon \le \theta(E_{\mathrm{sp}}(W, R) - U + \epsilon)$, contradicting the strict hypothesis (9).

  For (10), let $m_1 < m_2 < \dots$ satisfy $\liminf_{j \to \infty} e_{m_j}(R) = U$ (so $\limsup_{j \to \infty} \delta_{m_j} = E_{\mathrm{sp}}(W, R) - U$) and $\Lambda = \limsup_{j \to \infty} m_{j+1}/m_j < \infty$. For every $k \ge m_1$, choose $j(k)$ such that $m_{j(k)} \le k \le m_{j(k)+1}$. Applying (15) with $m = m_{j(k)+1}$ and dividing by $k$ yields
  $$\delta_k \;\le\; \frac{m_{j(k)+1}}{m_{j(k)}} \delta_{m_{j(k)+1}} + \frac{C(W, R)\log_2(m_{j(k)+1} + 2)}{m_{j(k)}}.$$
  Taking $\limsup_{k \to \infty}$ gives $E_{\mathrm{sp}}(W, R) - E_-(W, R) = \limsup_{k \to \infty} \delta_k \le \Lambda \cdot (E_{\mathrm{sp}}(W, R) - U)$, proving (10).
- **Part (b):** If $e_{m_j}(R) \to E_{\mathrm{sp}}(W, R)$ along a sequence with $\Lambda < \infty$, then $U = E_{\mathrm{sp}}(W, R)$, so the right-hand side of (10) is $0$. Since $E_-(W, R) \le E_{\mathrm{sp}}(W, R)$, we get $E_-(W, R) = E_{\mathrm{sp}}(W, R) = U$, so $\lim_{n \to \infty} e_n(R) = E_{\mathrm{sp}}(W, R)$. Conversely, if $U = E_{\mathrm{sp}}(W, R) > E_-(W, R)$, then for any $0 < \epsilon < \Delta$, (9) holds for all $\theta < (\Delta - \epsilon)/\epsilon$, and if the blocklengths achieving $U - \epsilon$ had $\Lambda < \infty$, then taking $n_j \to \infty$ with $e_{n_j}(R) \to E_-(W, R)$ would give $\Delta \le \Lambda \epsilon$; as this applies for every $\epsilon > 0$, the threshold sequence must have $\Lambda \ge \Delta / \epsilon$ (and for any sequence achieving $e_{m_j}(R) \to E_{\mathrm{sp}}(W, R)$, $\Lambda = \infty$).

### 4. Proof of Claim 4

Fix $\lambda > 0$, and put $r_{\mathrm{sp}} = r_{\mathrm{sp}}(\lambda) \in (0, C(W))$, the unique root of $E_{\mathrm{sp}}(W, r) = \lambda r$ (unique because $E_{\mathrm{sp}}(W, r) - \lambda r$ is strictly decreasing on $(0, C(W)]$, positive near $0^+$, and negative at $C(W)$). Take any $0 < t_1 < t_2$, and set $\Delta t = t_2 - t_1 > 0$, $m = N_\lambda(t_2)$, and $k = N_\lambda(t_1) - 1$. Because $P_n(M)$ is non-decreasing in $M$ and $2^{-\lambda t_2} < 2^{-\lambda t_1}$, we have $m \ge N_\lambda(t_1) = k + 1$.

- **Case 1: $k \ge 1$.** Put $n = m - k = N_\lambda(t_2) - N_\lambda(t_1) + 1 \ge 1$, $M = \lceil 2^{t_2} \rceil$, and $K = \lceil 2^{t_1} \rceil - 1$. Since $t_1 > 0$, $K \ge 1$; since $t_2 > t_1$, $K < 2^{t_1} < 2^{t_2} \le M$, so $1 \le K < M$ and $M / K > 2^{\Delta t}$. By minimality of $N_\lambda(t_1) = k + 1$ and definition of $N_\lambda(t_2) = m$, we have $P_k(K + 1) > 2^{-\lambda t_1}$ and $P_m(M) \le 2^{-\lambda t_2}$. Applying (1) gives
  $$2^{-\lambda t_2} \;\ge\; P_m(M) \;\ge\; P_{n, K}(M) \cdot P_k(K + 1) \;>\; P_{n, K}(M) \cdot 2^{-\lambda t_1} \implies -\log_2 P_{n, K}(M) > \lambda \Delta t.$$
  If $n \ge \Delta t / r_{\mathrm{sp}}$, then $N_\lambda(t_2) - N_\lambda(t_1) = n - 1 \ge \Delta t / r_{\mathrm{sp}} - 1$. Otherwise $n < \Delta t / r_{\mathrm{sp}}$, so $M / K > 2^{\Delta t} > 2^{n r_{\mathrm{sp}}}$. Applying (2) at the fixed rate $R_1 = r_{\mathrm{sp}}$ and substituting $E_{\mathrm{sp}}(W, r_{\mathrm{sp}}) = \lambda r_{\mathrm{sp}}$ yields
  $$\lambda \Delta t \;<\; -\log_2 P_{n, K}(M) \;\le\; n \lambda r_{\mathrm{sp}} + C(W, r_{\mathrm{sp}}) \log_2(n + 2).$$
  Dividing by $\lambda r_{\mathrm{sp}}$ and using $n < \Delta t / r_{\mathrm{sp}}$ gives
  $$N_\lambda(t_2) - N_\lambda(t_1) = n - 1 \;\ge\; \frac{\Delta t}{r_{\mathrm{sp}}} - 1 - \frac{C(W, r_{\mathrm{sp}})}{\lambda r_{\mathrm{sp}}} \log_2\!\left(\frac{\Delta t}{r_{\mathrm{sp}}} + 2\right).$$
- **Case 2: $k = 0$ (i.e., $N_\lambda(t_1) = 1$).** For every $M \ge 2$, any two messages have single-use overlap $\sum_y \min(W(y\mid x_1), W(y\mid x_2)) \ge w_*$, so $P_1(M) \ge P_1(2) \ge \frac{1}{2} w_*$. Hence $N_\lambda(t_1) = 1$ forces $2^{-\lambda t_1} \ge \frac{1}{2} w_*$, i.e., $t_1 \le T_0(W, \lambda) := \frac{1}{\lambda} \log_2(2/w_*)$. Applying the same two-subcase argument directly to $P_m(\lceil 2^{t_2} \rceil) \le 2^{-\lambda t_2}$ with $K = 1$ in (2) gives $m \ge \frac{t_2}{r_{\mathrm{sp}}} - \frac{C(W, r_{\mathrm{sp}})}{\lambda r_{\mathrm{sp}}} \log_2(\frac{t_2}{r_{\mathrm{sp}}} + 2)$. Since $t_2 = \Delta t + t_1 \le \Delta t + T_0(W, \lambda)$, absorbing the bounded constant into $C_2(W, \lambda)$ proves (11) for all $0 < t_1 < t_2$.

For (12), if $t_1 < t_2 < \dots$ satisfies $t_j / N_\lambda(t_j) \to r_+(\lambda)$ and $\Lambda = \limsup t_{j+1}/t_j < \infty$, then for every $t \ge t_1$ pick $j$ with $t_j \le t \le t_{j+1}$. Dividing (11) (at $t, t_{j+1}$) by $t$ yields
$$\frac{N_\lambda(t)}{t} - \frac{1}{r_{\mathrm{sp}}(\lambda)} = \frac{S_\lambda(t)}{t} \;\le\; \frac{t_{j+1}}{t_j} \frac{S_\lambda(t_{j+1})}{t_{j+1}} + \frac{C_2(W, \lambda)\log_2(t_{j+1} + 2)}{t_j}.$$
Taking $\limsup_{t \to \infty}$ yields (12) since $\limsup_{t \to \infty} N_\lambda(t)/t = 1/r_-(\lambda)$ and $\lim_{j \to \infty} S_\lambda(t_j)/t_j = 1/r_+(\lambda) - 1/r_{\mathrm{sp}}(\lambda)$. When $r_+(\lambda) = r_{\mathrm{sp}}(\lambda)$ and $\Lambda < \infty$, the right-hand side of (12) is $0$, forcing $r_-(\lambda) = r_{\mathrm{sp}}(\lambda)$.

### 5. Proof of Claim 5

Let $G$ and $\psi(n) = G(n)/n \in [a, b]$ be as stated. Since $G'(x) \in \{a, b\} \subset (0, 1)$ everywhere off the breakpoints, both $x \mapsto G(x)$ and $x \mapsto x - G(x)$ are strictly increasing on $[0, \infty)$. Along the right endpoints $n_j = 2^{2^j}$, the last interval $[2^{2^{j-1}}, 2^{2^j}]$ has fraction $1 - 2^{-2^{j-1}} \to 1$ of the total length, so $\psi(2^{2^{2j}}) \to b$ and $\psi(2^{2^{2j+1}}) \to a$, whence $\liminf \psi(n) = a$ and $\limsup \psi(n) = b$.

- **(i) Sandwich and high-rate agreement:** Taking $\lambda = 0, R_1 = R$ in (13) gives $H_\psi(R) \le E_{\mathrm{sp}}(W, R)$. For any feasible $(\lambda, R_1, R_2)$, $E_{\mathrm{sp}} \ge E_r$ and convexity of $E_r$ give $(1-\lambda) E_{\mathrm{sp}}(W, R_1) + \lambda E_r(W, R_2) \ge (1-\lambda) E_r(W, R_1) + \lambda E_r(W, R_2) \ge E_r(W, R)$. Thus $E_r(W, R) \le H_\psi(R) \le E_{\mathrm{sp}}(W, R)$, and equality holds for $R \ge R_{\mathrm{cr}}(W)$ where $E_r = E_{\mathrm{sp}}$.
- **(ii) Convexity and non-increasingness:** Since $E_{\mathrm{sp}}$ and $E_r$ are non-increasing, increasing $R$ to $R' > R$ allows replacing $R_1$ by $R_1 + (R'-R)/(1-\lambda)$ (note $\lambda \le b < 1$), so $H_\psi(R') \le H_\psi(R)$. For convexity, if $(\lambda_u, R_{1,u}, R_{2,u})$ and $(\lambda_v, R_{1,v}, R_{2,v})$ are feasible at $R_u, R_v$ with $\lambda_u, \lambda_v \le \psi$, then for any $\theta \in (0, 1)$, setting $\bar\lambda = \theta \lambda_u + (1-\theta)\lambda_v \le \psi$, $\bar R_1 = \frac{\theta(1-\lambda_u) R_{1,u} + (1-\theta)(1-\lambda_v) R_{1,v}}{1 - \bar\lambda}$, and $\bar R_2 = \frac{\theta \lambda_u R_{2,u} + (1-\theta)\lambda_v R_{2,v}}{\bar\lambda}$ (or $0$ if $\bar\lambda = 0$) gives a feasible triple for $\theta R_u + (1-\theta) R_v$, and convexity of $E_{\mathrm{sp}}$ and $E_r$ yields $H_\psi(\theta R_u + (1-\theta) R_v) \le \theta H_\psi(R_u) + (1-\theta) H_\psi(R_v)$.
- **(iii) Fixed-message-size padding monotonicity:** Fix $1 \le k \le m$ and $t > 0$. Take any triple $(\lambda, R_1, R_2)$ feasible for $H_{\psi(m)}(t/m)$, so $w_2 := m \lambda \le G(m)$, $w_1 := m(1-\lambda) = m - w_2 > 0$, and $w_1 R_1 + w_2 R_2 = t$. Define $\tilde w_2 := \min(w_2, G(k)) \le G(k)$ and $\tilde w_1 := k - \tilde w_2$. We claim $\tilde w_1 \le w_1$: if $\tilde w_2 = w_2$, then $\tilde w_1 = k - w_2 \le m - w_2 = w_1$; if $\tilde w_2 = G(k)$, then since $x \mapsto x - G(x)$ is increasing, $\tilde w_1 = k - G(k) \le m - G(m) \le m - w_2 = w_1$. Moreover $\tilde w_1 \ge k - G(k) > 0$. Define $\tilde R_1 := (w_1 / \tilde w_1) R_1 \ge R_1$ and $\tilde R_2 := (w_2 / \tilde w_2) R_2 \ge R_2$ (if $\tilde w_2 = 0$, then $w_2 = 0$ and we set $\tilde R_2 = 0$). Then $\tilde w_1 \tilde R_1 + \tilde w_2 \tilde R_2 = t$, $\tilde\lambda := \tilde w_2 / k \le \psi(k)$, and monotonicity of $E_{\mathrm{sp}}, E_r$ together with $\tilde w_i \le w_i$ yields
  $$k H_{\psi(k)}(t/k) \;\le\; \tilde w_1 E_{\mathrm{sp}}(W, \tilde R_1) + \tilde w_2 E_r(W, \tilde R_2) \;\le\; w_1 E_{\mathrm{sp}}(W, R_1) + w_2 E_r(W, R_2).$$
  Taking the infimum over $(\lambda, R_1, R_2)$ gives $k f_k(t/k) \le m f_m(t/m)$.
- **(iv) Two-rate sphere-packing transfer:** Fix $1 \le k < m$ and $R_1, R_2 \ge 0$ with $(m-k) R_1 + k R_2 = m R$. For any $(\lambda, \tilde R_1, \tilde R_2)$ feasible for $H_{\psi(k)}(R_2)$ (so $0 \le \lambda \le \psi(k)$ and $(1-\lambda)\tilde R_1 + \lambda \tilde R_2 = R_2$), set $\lambda' := k \lambda / m$. Since $G$ is non-decreasing, $k \lambda \le k \psi(k) = G(k) \le G(m) = m \psi(m)$, so $\lambda' \le \psi(m)$. By convexity of $E_{\mathrm{sp}}$, putting $\bar R_1 := \frac{(m-k) R_1 + k(1-\lambda)\tilde R_1}{m - k\lambda}$ gives $(1-\lambda')\bar R_1 + \lambda'\tilde R_2 = R$ and
  $$(m-k) E_{\mathrm{sp}}(W, R_1) + k\big[(1-\lambda) E_{\mathrm{sp}}(W, \tilde R_1) + \lambda E_r(W, \tilde R_2)\big] \;\ge\; m\big[(1-\lambda') E_{\mathrm{sp}}(W, \bar R_1) + \lambda' E_r(W, \tilde R_2)\big] \;\ge\; m H_{\psi(m)}(R).$$
  Taking the infimum over $(\lambda, \tilde R_1, \tilde R_2)$ proves (iv).
- **(v) Strict oscillation:** Notice $\psi \mapsto H_\psi(R)$ is non-increasing and continuous on $[a, b]$ (by compactness of the feasible region with $R_1, R_2$ restricted to $[0, C(W)]$, since $E_{\mathrm{sp}}$ and $E_r$ vanish on $[C(W), \infty)$). Thus $\limsup_n f_n(R) = H_a(R)$ and $\liminf_n f_n(R) = H_b(R)$. Fix $R \in (0, (1-a) R_{\mathrm{cr}}(W))$, and let $(\lambda^*, R_1^*, R_2^*)$ attain $H_a(R)$ with $0 \le \lambda^* \le a$. Since $R_2^* \ge 0$, we have $(1-\lambda^*) R_1^* \le R < (1-a) R_{\mathrm{cr}}(W) \le (1-\lambda^*) R_{\mathrm{cr}}(W)$, hence $0 \le R_1^* \le \frac{R}{1-a} < R_{\mathrm{cr}}(W)$. Setting $\tilde\lambda = b$, $\tilde R_1 = R_1^*$, and $\tilde R_2 = \frac{(b - \lambda^*) R_1^* + \lambda^* R_2^*}{b}$ satisfies $(1-b)\tilde R_1 + b\tilde R_2 = R$, and convexity of $E_r$ gives
  $$H_b(R) \;\le\; (1-b) E_{\mathrm{sp}}(W, R_1^*) + b E_r(W, \tilde R_2) \;\le\; H_a(R) - (b - \lambda^*)\big(E_{\mathrm{sp}}(W, R_1^*) - E_r(W, R_1^*)\big).$$
  Since $b - \lambda^* \ge b - a > 0$ and $R_1^* \in [0, R/(1-a)] \subset [0, R_{\mathrm{cr}}(W))$, the continuous positive function $E_{\mathrm{sp}} - E_r$ on $[0, R/(1-a)]$ has strictly positive minimum, proving (v).

### 6. Quantitative benchmarks (Claim 6)

Running `python3 attempts/dmc-reliability-limit-existence/code/list_sphere_packing_verify.py` (16 seconds, exit code `0`) compares the upper rate-modulus slopes at $E = E_r(r)$ across three channels from the prior attempts:

- **$\mathsf{BSC}(0.11)$** ($C = 0.500084$, $b = B = 0.676274$, $R_{\mathrm{cr}} = 0.17308$):

  | $r/C$ | Dec 2 (`B`) | Dec 5/6 (`2b h_2^{-1}`) | New (`E_sp`) | Ratio New / Dec 5/6 |
  |---|---|---|---|---|
  | 0.1 | 8.5468 | 8.1586 | 6.4331 | 0.789 |
  | 0.2 | 4.7734 | 4.4152 | 2.6336 | 0.597 |
  | 0.3 | 3.5156 | 3.1851 | 1.3484 | 0.423 |
  | 0.5 | 2.4443 | 2.1520 | 0.6112 | 0.284 |
  | 0.7 | 1.8725 | 1.5921 | 0.3000 | 0.188 |

- **Asymmetric binary channel of [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md)** ($W(\cdot\mid 0) = (0.90, 0.07, 0.03)$, $W(\cdot\mid 1) = (0.15, 0.25, 0.60)$; $C = 0.481783$, $b = 0.657729$, $B = 0.661099$):

  | $r/C$ | $E_r(r)$ | $E_{\mathrm{sp}}(r)$ | $F_{\mathrm{Dec5}}(r)$ | Dec 2 | Dec 5/6 | New (`E_sp`) | Ratio New / Dec 5/6 |
  |---|---|---|---|---|---|---|---|
  | 0.1 | 0.2435 | 0.3270 | 0.4887 | 8.6673 | 8.2189 | 6.5870 | 0.801 |
  | 0.3 | 0.1472 | 0.1496 | 0.3683 | 3.5558 | 3.2104 | 1.4087 | 0.439 |
  | 0.6 | 0.0390 | 0.0390 | 0.2559 | 2.1520 | 1.8650 | 0.4500 | 0.241 |

- **Ternary channel of [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md)** (rows $(4000,4000,2000)$, $(4001,3999,2000)$, $(1000,1000,8000)$ divided by $10{,}000$; $C = 0.278072$) at $r = 1/16$: $E_r(1/16) = 0.089503$, $E_{\mathrm{sp}}(1/16) = 0.092221$ versus $2 h_2^{-1}(1-r) b_{\mathrm{col}} = 0.227859$. At $E = E_r(1/16)$, the Dec 6 slope lies in $[3.5574, 3.5634]$, while the new $E_{\mathrm{sp}}$ slope is $1.6485$ ($0.463\times$ the Dec 6 lower bound). Note that on asymmetric channels with $b < B = E_{\mathrm{sp}}(0^+)$, the Dec 5/6 cost $F_a(\kappa)$ can still be smaller than $E_{\mathrm{sp}}(W, \kappa)$ at very small $\kappa$ near $0$, so the sharp combined upper modulus uses $\min(E_{\mathrm{sp}}(W, \kappa), F_a(\kappa))$.

## Verification

- **Analytical checks:** Every inequality in Claims 1–5 was verified line by line, including exact ceiling/floor rounding with zero slack in Claim 1(c)–(d), uniform boundedness of $C(W, R_{1, j})$ on compact rate intervals in Claim 2(a), interior attainment of $\kappa^*$ in Claim 2(c), the $N_\lambda(t_1) = 1$ boundary case in Claim 4, and both $G$-monotonicity and $(n - G(n))$-monotonicity in Claim 5.
- **Computational checks (`code/list_sphere_packing_verify.py`, exit code `0`, runtime ~16s):**
  - 30 exhaustive exact-rational checks of (1) over all $(n+k, M)$ codes (allowing duplicate codewords) for $(n, k) \in \{(1,1),(1,2),(2,1)\}$, $2 \le M \le 5$, $1 \le K < M$ on the asymmetric binary channel $((8,2),(5,5))/10$.
  - 420 checks of the list-decoding Fano bound (used in (5)) and 16 checks of the finite Method-of-Types bound (14).
  - Independent numerical verification that the Haroutunian/Csiszár–Körner minimax formula agrees with Gallager's $E_{\mathrm{sp}}(W, R)$ to $< 10^{-5}$ on $\mathsf{BSC}(0.11)$ and the asymmetric binary channel.
  - 108 two-rate transfer checks and 108 fixed-message-size padding checks on the barrier family $f_n(R) = H_{\psi(n)}(R)$ for $\mathsf{BSC}(0.11)$, confirming strict oscillation $H_a(R) - H_b(R) \ge (b-a)(E_{\mathrm{sp}}(R/(1-a)) - E_r(R/(1-a))) > 0$.
- Independent review and Lean 4 formalization of Claims 1–5 are pending.

## Novelty Check

I reviewed all seven earlier repository attempts (`2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-sync-reliability.md`, `2026-12-03-codex-attack-dmc-reliability.md`, `2026-12-03-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-review-kappa-modulus.md`, and `2026-12-06-codex-scheduled.md`), together with primary literature: Shannon–Gallager–Berlekamp (1967, Parts I & II), Csiszár–Körner (1981, Ch. 2 §5), Tandon–Tan–Varshney (2020, Appendix C), Somekh-Baruch (2024), Boche–Deppe (2025), and Viaud–Kontoyiannis (2026). I also searched `"Shannon" "Gallager" "Berlekamp" "Theorem 1" "list" "straight-line"`, `"E_sp" "lim inf" "lim sup" "reliability function" "straight-line" OR "modulus" OR "Lipschitz"`, and `"sphere-packing deficit" OR "E_{sp}(R) - e_n(R)" blocklength gap reliability function`.

- The list-splitting inequality (1) is classical in essence (SGB 1967 Part I Theorem 1; sharpened via rank mixtures in Claim 3 of `2026-12-03-codex-attack-dmc-reliability.md`), and the high-rate direction ($R_1 > R_2$) of (6) for $E_+$ is the classical SGB straight-line principle (SGB 1967 Part II Theorem 1).
- What appears new here is: (i) the non-asymptotic zero-rounding-slack transfer (3) and almost-monotonicity of the sphere-packing deficit $m(E_{\mathrm{sp}}(W, R) - e_m(R))$ (4) and dual sample-complexity excess $N_\lambda(t) - t/r_{\mathrm{sp}}(\lambda)$ (11); (ii) the simultaneous two-sided straight-line regularity (6)–(7) for **both** $E_-$ and $E_+$, including the low-rate direction ($R_1 < R_2$) that replaces the puncturing costs $B, B_{\mathrm{cyc}}, 2bh_2^{-1}(1-\kappa), F_a(\kappa)$ by $E_{\mathrm{sp}}(W, \kappa)$ (strictly improving all prior rate moduli everywhere on $\mathsf{BSC}(p)$ and becoming exact at $E_{\mathrm{sp}}$); (iii) the sharp sphere-packing blocklength-gap bound (9)–(10) and geometric-subsequence sphere-packing limit criterion (Claim 3(b)); and (iv) the exact two-rate barrier construction $H_{\psi(n)}(R)$ (Claim 5) satisfying every two-rate sphere-packing inequality plus padding monotonicity while oscillating below $R_{\mathrm{cr}}(W)$.

## Dead Ends

1. **Random i.i.d. suffix extension of an arbitrary $(n, M)$ code.** Appending i.i.d. random suffix codewords $Z_1, \dots, Z_M \sim Q^{\otimes k}$ to an arbitrary $(n, M)$ code with average error $p_n = 2^{-n E_1}$ gives a Gallager upper bound $\mathbb{E}[P_e(\mathcal{C}_{n+k})] \le \mathbb{E}[\Phi_{\lambda, \rho}(\pi)] \cdot 2^{-k E_0(\lambda, \rho, Q)}$ where $\pi$ is the prefix posterior. However, if the prefix posterior is concentrated on the worst-case $M$-ary symmetric structure $\pi = (1-p_n, \frac{p_n}{M-1}, \dots, \frac{p_n}{M-1})$, then for any small suffix length $k$ with $k d_W < n E_1$ (where $d_W = \max_{x,x',y} |\log_2(W(y\mid x)/W(y\mid x'))|$), even in the binary case $M = 2$ we have $p_n W^{\otimes k}(v \mid z_2) < (1-p_n) W^{\otimes k}(v \mid z_1)$ for all $v \in \mathcal{Y}^k$, so the suffix MAP error equals $p_n$ identically with zero exponential gain. At larger $k$, the Type I vs. Type II tradeoff (for $i = 1$ vs. $i \ge 2$) still forces a strict loss below $E_1$ unless $E_0(\lambda, 1, Q) > E_1$, failing to propagate an arbitrary high exponent $E_+(r)$ to all blocklengths at the same rate.
2. **Closing the limit-existence gap via two-rate list-splitting / sphere-packing inequalities alone.** Although Claim 1(c) is tight on the prefix factor (since $-\frac{1}{n}\log_2 P_{n, K}(M) \to E_{\mathrm{sp}}(W, R_1)$ for every growing list size $K \to \infty$), Claim 5 proves that the entire system of exact two-rate inequalities $m f_m(R) \le (m-k) E_{\mathrm{sp}}(W, R_1) + k f_k(R_2)$ combined with convexity in $R$, $E_r \le f_n \le E_{\mathrm{sp}}$, and fixed-message-size padding monotonicity still admits strictly oscillating families $f_n(R) = H_{\psi(n)}(R)$ on $(0, (1-a) R_{\mathrm{cr}}(W))$. Resolving `dmc-reliability-limit-existence` therefore requires a genuinely constructive or structural mechanism that transfers a good code at length $n$ **upward** to length $m > n$ at the **same** rate $R$ without losing exponent (or rules out sparse good blocklengths by exploiting structure beyond pairwise/list splitting).

## What Remains Open

- **Main problem (`dmc-reliability-limit-existence`):** Whether $E_-(W, R) = E_+(W, R)$ for every strictly positive DMC $W$ and every $0 < R < R_{\mathrm{cr}}(W)$ remains open.
- **Tightening the prefix factor below $E_{\mathrm{sp}}$:** Since $P_{n, K}(M)$ genuinely achieves $E_{\mathrm{sp}}(W, R_1)$ as $K \to \infty$, further sharpening of splitting inequalities must either keep $K$ bounded (where the best low-rate list-$K$ converses such as Blinovsky/Somekh-Baruch improve on $E_{\mathrm{sp}}$) or combine prefix and suffix jointly rather than decoupling them through $P_{n, K}(M) P_k(K+1)$.
- **Upward blocklength transfer at fixed rate:** Establishing any non-trivial achievability inequality of the form $e_{n+k}(R) \ge \alpha e_n(R) + (1-\alpha) E_{\text{aux}}$ that does not vanish as $k/n \to 0$ or $k/n \to \infty$ (avoiding both the $1 - R/r$ concatenation loss and the random-suffix $p_n$-threshold obstruction) would directly attack the remaining gap.

## References

- Prior attempts consulted: [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md), [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md), [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md), [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md), [2026-12-06-claude-opus-5-5-review-kappa-modulus.md](2026-12-06-claude-opus-5-5-review-kappa-modulus.md), and [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md).
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I & II," *Information and Control*, vol. 10, no. 1, pp. 65–103, and no. 5, pp. 522–552, 1967.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011), Ch. 2 §§2, 5.
- K. M. R. Audenaert, "A sharp continuity estimate for the von Neumann entropy," *J. Phys. A: Math. Theor.*, vol. 40, no. 28, pp. 8127–8136, 2007.
- A. Tandon, V. Y. F. Tan, and L. R. Varshney, "The bee-identification error exponent with absentee bees," *IEEE Trans. Inf. Theory*, vol. 66, no. 12, pp. 7602–7614, 2020, Appendix C.
- A. Somekh-Baruch, "An upper bound on the reliability function of discrete memoryless channels," *IEEE Trans. Inf. Theory*, vol. 70, no. 5, pp. 3059–3081, 2024.
- H. Boche and C. Deppe, "The computability of the channel reliability function and related bounds," *Algorithms*, vol. 18, no. 6, art. 361, 2025.
- T. Viaud and I. Kontoyiannis, "The sample complexity of channel coding," arXiv:2611.21395v1, 2026.
