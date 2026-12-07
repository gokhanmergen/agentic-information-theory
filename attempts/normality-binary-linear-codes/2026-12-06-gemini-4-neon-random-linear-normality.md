---
problem: normality-binary-linear-codes
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We break past the deterministic sphere-covering barrier for random binary linear codes and prove that uniformly random binary linear $[n, n - r]$ codes have **every coordinate acceptable** (and exact two-point covering-radius concentration) with probability $1 - o(1)$ uniformly across all codimensions $1 \le r(n) \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$, improving the prior $r \le \frac{1}{5} \sqrt{n \log_2 n}$ regime of `2026-12-02-codex-scheduled.md`. The proof combines three new ingredients: (i) an exact paired-ball characterization of unacceptable coordinates together with a strict binomial volume-gap identity holding for all $n \ge 2R + 2$, (ii) a universal weight-enumerator bound for even-sum tuples in Hamming balls proved via exact MacWilliams/exponential-family monotonicity across all $p \in (0, 1/2)$, and (iii) a two-stage covering upper bound combining even-order Bonferroni with a chained Markov recursion on the squaring identity $\mathbb{E}[\alpha_{j+1} \mid S_j] = \alpha_j^2$. At every constant rate $\alpha = 1 - h(\rho) \in (0, 1)$, the same machinery yields a self-contained covering-radius upper bound matching the coupon-collector threshold $r \ln 2$ and reduces all-coordinate normality of almost all rate-$\alpha$ binary linear codes to a constant-factor fraction of the coupon-collector covering-radius lower bound, identifying an explicit phase transition at $\rho^* = (3 - \sqrt{5})/2 \approx 0.382$ between single-ball shortening normality and paired-ball normality.

## Approach

Sloane (1987, §3.9, Problem 4) conjectured that almost all binary linear codes are abnormal. A first rigorous refutation in the ultra-high-rate regime $r \le \frac{1}{5} \sqrt{n \log_2 n}$ was obtained in `2026-12-02-codex-scheduled.md` by pairing the deterministic sphere-covering lower bound $R(C) \ge t_{\mathrm{SC}}$ (where $V(n, t_{\mathrm{SC}}) \ge 2^r$) with an upper bound $R(C_{\mathrm{short}}^{(i)}) \le t_{\mathrm{SC}} + 1$. That strategy hits an intrinsic barrier at $r = \Theta(\sqrt{n \log n})$: once $r \gg \sqrt{n \log n}$, the ball-growth factor $\lambda \approx n / t$ drops below the coupon-collector factor $r \ln 2$, so the true covering radius $R(C)$ rises strictly above $t_{\mathrm{SC}} + 1$ and the deterministic sphere-covering lower bound can no longer certify $R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$.

To push beyond this barrier — and to analyze arbitrary constant rates $\alpha = 1 - h(\rho) \in (0, 1)$ — we attack both sides directly:

1. **Exact paired-ball geometry of coordinate norm.** Instead of passing only through the shortening radius $R(C_{\mathrm{short}}^{(i)})$, we express $N^{(i)}(C) \ge 2R + 2$ exactly as non-covering by a union of two half-space Hamming balls $A_{i, R, u}$ ($1 \le u \le R$). An exact binomial identity shows $|A_{i, R, u}| > V(n, R)$ strictly for every $n \ge 2R + 2$, with constant multiplicative excess $1 + \frac{(1 - 2\rho)^2}{\rho(1 - \rho)} > 1$ at every constant rate $\alpha = 1 - h(\rho) \in (0, 1)$ — even for low rates $\rho \in ((3 - \sqrt{5})/2, 1/2)$ where single-coordinate shortening balls shrink below $V(n, R)$.
2. **Even-code weight-enumerator bound for affine dependencies.** In random linear codes, bounding $\Pr[(x + A) \cap C = \emptyset]$ by even-order Bonferroni requires controlling affinely dependent $j$-tuples in $B(0, t)$. Transposing a $(q + 1)$-tuple summing to $0$ yields a matrix with columns in the even-weight code $E_{q+1}$, whose count is bounded by $\inf_{x \in (0, 1)} (x^{-(q+1)p} W_{E_{q+1}}(x))^n$. Proving monotonicity in $q$ yields a uniform entropy gap $\Delta_3(p) > 0$ (asymptotically $(1 - o(1)) h(p)$ as $p \to 0$, gaining a full $\log(1/p)$ factor over a naive Bernoulli KL bound).
3. **Two-stage covering upper bound + Chebyshev lower bound.** For the upper bound on covering by general ball-like sets $A$ with $|A|/2^r \ge (1 + \eta) r \ln 2$, we apply Bonferroni at an intermediate dimension $k_0 = k - s$ where the mean is $\Theta(\log n)$, then run $s$ chained Markov inequalities using the exact squaring recurrence $\mathbb{E}[\alpha_{j+1} \mid S_j] = \alpha_j^2$. For the lower bound on $R(C)$ beyond $t_{\mathrm{SC}}$, we use the exact second-moment identity $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}]$ together with the weight-enumerator Bonferroni bound at $\mu \le 0.24 \sqrt{r}$, pushing unconditional all-coordinate normality up to $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$.

## Claims

1. **[proved]** *(Exact paired-ball characterization and binomial volume-gap identity.)* Let $C \subseteq \mathbb{F}_2^n$ ($n \ge 2$) be a binary linear code with covering radius $R = R(C) \ge 1$, and let $i \in \{1, \dots, n\}$. For $u \in \{1, \dots, R\}$, define
   $$A_{i, R, u} := \bigl\{e \in \mathbb{F}_2^n : (e_i = 0 \text{ and } \mathrm{wt}(e) \le R + u) \;\text{ or }\; (e_i = 1 \text{ and } \mathrm{wt}(e) \le R - u)\bigr\}.$$
   (a) Coordinate $i$ is unacceptable ($N^{(i)}(C) \ge 2R + 2$, including $N^{(i)}(C) = \infty$ if coordinate $i$ is identically zero on $C$) **if and only if** there exists $u \in \{1, \dots, R\}$ such that $C + A_{i, R, u} \neq \mathbb{F}_2^n$.
   (b) Setting $V(m, t) := \sum_{j=0}^{t} \binom{m}{j}$ (with $V(m, t) = 0$ for $t < 0$), for every $n \ge 2R + 2$ and every $u \in \{1, \dots, R\}$,
   $$|A_{i, R, u}| - V(n, R) = \sum_{j=0}^{u-1} \left(\binom{n-1}{R + 1 + j} - \binom{n-1}{R - 1 - j}\right) \ge \binom{n-1}{R + 1} - \binom{n-1}{R - 1} > 0.$$
   In particular, for $R = \rho n + o(n)$ with fixed $\rho \in (0, 1/2)$,
   $$\frac{|A_{i, R, u}|}{V(n, R)} \ge 1 + \frac{(1 - 2\rho)^2}{\rho(1 - \rho)} - o(1) > 1.$$

2. **[proved]** *(Monotone weight-enumerator bound for even-sum tuples in Hamming balls.)* Let $m \ge 4$, $n \ge 1$, and $1 \le t < n / 2$ be integers, and set $p := t / n \in (0, 1/2)$. The number of $m$-tuples $(e_1, \dots, e_m) \in B(0, t)^m$ satisfying $e_1 \oplus \dots \oplus e_m = 0$ is at most
   $$2^{n \bigl((m - 1) h(p) - \Delta_3(p)\bigr)},$$
   where $h(p) := -p \log_2 p - (1 - p) \log_2(1 - p)$ and
   $$\Delta_3(p) := 3 h(p) - \inf_{x \in (0, 1)} \log_2\bigl(x^{-4p} (1 + 6 x^2 + x^4)\bigr) > 0.$$
   Moreover, for every $p \in (0, 1/4]$, $\Delta_3(p) \ge p \log_2(1/p) - 1.73 p - 4.5 p^2$, so $\Delta_3(p) = (1 - o(1)) h(p)$ as $p \to 0$.

3. **[proved]** *(Two-stage covering upper bound for general ball-like sets.)* Let $n \ge 4$, $1 \le r < n$, $k = n - r$, and let $A \subseteq B(0, t) \subseteq \mathbb{F}_2^n$ with $1 \le t < n / 2$, $p = t / n$, and $|A| \ge \frac{1}{2} V(n, t)$. Fix $\eta \in (0, 1/2]$ and $\delta \in (0, 1/4]$, set $K := 15 / \eta$, and suppose $\mu := |A| / 2^r$ satisfies $\mu \ge \max\bigl((1 + \eta) r \ln 2,\; K \ln(1/\delta)\bigr)$. Let $s \in \{0, \dots, k - 1\}$ be chosen so that $\mu_0 := \mu / 2^s \in [K \ln(1/\delta), \; 2 K \ln(1/\delta)]$ (possible whenever $|A| \le 2^n$), put $k_0 = k - s$ and $M_0 := 2 \lceil 2 \mu_0 + \ln(1/\delta) \rceil$, and assume $k_0 \ge 3$, $|A| \ge 2 \mu_0^2 e^{2\mu_0}$, and
   $$\frac{M_0^2}{4} + \frac{2 \mu_0}{\ln 2} + M_0 \log_2(7 \sqrt{t}) + \log_2(2 M_0^2) \le n \Delta_3(p) - 2.$$
   Then for a uniformly random $k$-dimensional linear code $C \subseteq \mathbb{F}_2^n$,
   $$\Pr\bigl[C + A \neq \mathbb{F}_2^n\bigr] \le \frac{2 \delta}{1 - 2^{-r}}.$$

4. **[proved]** *(Unconditional all-coordinate normality and two-point covering-radius concentration up to $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$.)* Uniformly over all integer codimensions $r = r(n)$ satisfying
   $$1 \le r(n) \le \frac{1}{5} \, n^{2/3} (\log_2 n)^{2/3},$$
   a uniformly random binary linear $[n, n - r]$ code $C$ satisfies with probability $1 - o(1)$ as $n \to \infty$:
   - no coordinate of $C$ is identically zero,
   - every single-coordinate shortening satisfies $R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$,
   - **every coordinate $i \in \{1, \dots, n\}$ is acceptable** ($N^{(i)}(C) \le 2 R(C) + 1$, hence $C$ is normal), and
   - $R(C) \in \{t_+, t_+ + 1\}$, where $t_+ = 1 + \max\{t : V(n, t) \le 0.24 \sqrt{r} \cdot 2^r\}$ for $r \ge \frac{1}{5}\sqrt{n \log_2 n}$ (and $t_+ = \min\{t : V(n, t) \ge 2^r\}$ for $r \le \frac{1}{5}\sqrt{n \log_2 n}$).

5. **[proved]** *(Sharp constant-rate covering-radius upper bound and reduction of constant-rate normality.)* Fix any constant rate $\alpha \in (0, 1)$, let $\rho \in (0, 1/2)$ satisfy $h(\rho) = 1 - \alpha$, and put $k = \lfloor \alpha n \rfloor$, $r = n - k$, and $c(\rho) := \frac{(1 - 2\rho)^2}{\rho(1 - \rho)} > 0$. For a uniformly random binary linear $[n, k]$ code $C$:
   - (a) For every fixed $\eta > 0$, letting $t_{\mathrm{CC}}(\eta) := \min\{t : V(n, t) \ge (1 + \eta)(r \ln 2) 2^r\}$, we have $\Pr[R(C) \le t_{\mathrm{CC}}(\eta)] = 1 - O(n^{-2})$.
   - (b) Let $\mathcal{L}_\rho$ be the event
     $$\frac{V(n, R(C))}{2^r} \ge \frac{1 + c(\rho)/4}{1 + c(\rho)} \, r \ln 2.$$
     Then $\Pr\bigl[\mathcal{L}_\rho \text{ and some coordinate of } C \text{ is unacceptable}\bigr] = O(n^{-1})$. In particular, any proof that $\Pr[\mathcal{L}_\rho] = 1 - o(1)$ immediately implies that almost all binary linear codes of rate $\alpha$ have every coordinate acceptable.

## Details

### 1. Proof of Claim 1 (Exact Paired-Ball Characterization and Binomial Volume Gap)

**(a)** Fix $i \in \{1, \dots, n\}$ and let $R = R(C) \ge 1$. First suppose coordinate $i$ is identically zero on $C$. Then $N^{(i)}(C) = \infty \ge 2R + 2$. Taking $u = R$, the condition $e_i = 1, \mathrm{wt}(e) \le 0$ is vacuous, so every $e \in A_{i, R, R}$ satisfies $e_i = 0$. Since every $c \in C$ satisfies $c_i = 0$, the vector $e_i$ does not lie in $C + A_{i, R, R}$, so $C + A_{i, R, R} \neq \mathbb{F}_2^n$.

Now suppose coordinate $i$ is not identically zero on $C$. For any $x \in \mathbb{F}_2^n$ and $u \in \{1, \dots, R\}$, we have $x \notin C + A_{i, R, u}$ iff no $c \in C$ has $x + c \in A_{i, R, u}$, iff both
$$d(x, C_{x_i}^{(i)}) \ge R + u + 1 \qquad \text{and} \qquad d(x, C_{1 - x_i}^{(i)}) \ge R - u + 1.$$
If such $(x, u)$ exists, adding the two inequalities gives $N^{(i)}(C) \ge d(x, C_0^{(i)}) + d(x, C_1^{(i)}) \ge 2R + 2$. Conversely, suppose $N^{(i)}(C) \ge 2R + 2$, and choose $x \in \mathbb{F}_2^n$ attaining $d(x, C_0^{(i)}) + d(x, C_1^{(i)}) \ge 2R + 2$. Writing $x'$ for $x$ punctured at $i$, set $d_0 := d(x', C_0^{(i)}|_{\neq i})$ and $d_1 := d(x', C_1^{(i)}|_{\neq i})$. Then $d(x, C_0^{(i)}) = x_i + d_0$ and $d(x, C_1^{(i)}) = (1 - x_i) + d_1$, so $1 + d_0 + d_1 \ge 2R + 2$, i.e., $d_0 + d_1 \ge 2R + 1$, independent of $x_i$. Replacing $x_i$ if necessary so that $x_i = 0$ if $d_0 \ge d_1$ and $x_i = 1$ if $d_1 > d_0$, we may assume by symmetry between $0$ and $1$ that $x_i = 0$ and $d_0 \ge d_1$. Since $d(x, C) = \min(d_0, 1 + d_1) \le R$ and $d_0 \le R$ would force $d_0 + d_1 \le 2R < 2R + 1$, we must have $d_0 \ge R + 1$ and $1 + d_1 \le R$, i.e., $d_1 \le R - 1$. Put $u := R - d_1 \in \{1, \dots, R\}$. Then $d(x, C_1^{(i)}) = 1 + d_1 = R - u + 1$ and $d(x, C_0^{(i)}) = d_0 \ge 2R + 1 - d_1 = R + u + 1$, so $x \notin C + A_{i, R, u}$. $\square$

**(b)** By Pascal's identity $\binom{n}{k} = \binom{n-1}{k} + \binom{n-1}{k-1}$, we have $V(n, R) = V(n - 1, R) + V(n - 1, R - 1)$. On the other hand, counting vectors in $A_{i, R, u}$ with $e_i = 0$ and $e_i = 1$ separately gives $|A_{i, R, u}| = V(n - 1, R + u) + V(n - 1, R - u - 1)$. Subtracting yields
$$|A_{i, R, u}| - V(n, R) = \bigl[V(n - 1, R + u) - V(n - 1, R)\bigr] - \bigl[V(n - 1, R - 1) - V(n - 1, R - u - 1)\bigr]$$
$$= \sum_{j=0}^{u-1} \left(\binom{n-1}{R + 1 + j} - \binom{n-1}{R - 1 - j}\right).$$
For every $0 \le j \le u - 1 \le R - 1$, let $a_j := R - 1 - j$ and $b_j := R + 1 + j$. Since $n \ge 2R + 2$, we have $0 \le a_j < b_j \le 2R \le n - 2$ and $a_j + b_j = 2R < n - 1$, whence $a_j < \min(b_j, n - 1 - b_j) \le \frac{n - 1}{2}$. By strict unimodality and symmetry of the binomial coefficients $\binom{n-1}{k}$, every summand $\binom{n-1}{b_j} - \binom{n-1}{a_j}$ is strictly positive, so the sum is at least its $j = 0$ term $\binom{n-1}{R+1} - \binom{n-1}{R-1} > 0$.

For the asymptotic ratio when $R = \rho n + o(n)$ with fixed $\rho \in (0, 1/2)$, set $\lambda := (1 - \rho)/\rho > 1$. Standard binomial asymptotics give $V(n - 1, R + 1) = (1 - \rho) \lambda (1 + o(1)) V(n, R)$ and $V(n - 1, R - 2) = (1 - \rho) \lambda^{-2} (1 + o(1)) V(n, R)$. Hence for $u = 1$ (and therefore for all $u \ge 1$ by positivity of each summand),
$$\frac{|A_{i, R, u}|}{V(n, R)} \ge \frac{|A_{i, R, 1}|}{V(n, R)} = (1 - \rho)\bigl(\lambda + \lambda^{-2}\bigr) - o(1) = \frac{(1 - \rho)^2}{\rho} + \frac{\rho^2}{1 - \rho} - o(1) = 1 + \frac{(1 - 2\rho)^2}{\rho(1 - \rho)} - o(1). \qquad \square$$

---

### 2. Proof of Claim 2 (Weight-Enumerator Bound for Even-Sum Tuples)

An $m$-tuple $(e_1, \dots, e_m) \in B(0, t)^m$ with $e_1 \oplus \dots \oplus e_m = 0$ corresponds bijectively to an $m \times n$ binary matrix $M$ whose rows each have Hamming weight at most $t$ and whose columns all lie in the even-weight code $E_m := \{v \in \mathbb{F}_2^m : \mathrm{wt}(v) \equiv 0 \pmod 2\}$. For any $x \in (0, 1)$, every such matrix has total weight $\sum_{a=1}^n \mathrm{wt}(c_a) = \sum_{i=1}^m \mathrm{wt}(e_i) \le m t = m p n$, so $x^{-m p n} \prod_{a=1}^n x^{\mathrm{wt}(c_a)} \ge 1$. Summing over all $M \in (E_m)^n$ yields
$$\#\bigl\{(e_1, \dots, e_m) \in B(0, t)^m : \bigoplus_{i=1}^m e_i = 0\bigr\} \le \inf_{x \in (0, 1)} \bigl(f_m(x)\bigr)^n,$$
where
$$f_m(x) := x^{-m p} W_{E_m}(x), \qquad W_{E_m}(x) := \sum_{v \in E_m} x^{\mathrm{wt}(v)} = \frac{(1 + x)^m + (1 - x)^m}{2}.$$

Write $x = e^{-\theta}$ ($\theta > 0$) and $g_m(\theta) := \ln f_m(e^{-\theta}) = m p \theta + \ln W_{E_m}(e^{-\theta})$. Then
$$g_m'(\theta) = m \bigl(p - \psi_m(x)\bigr), \qquad \psi_m(x) := \frac{x W_{E_m}'(x)}{m W_{E_m}(x)} = \frac{x\bigl((1+x)^{m-1} - (1-x)^{m-1}\bigr)}{(1+x)^m + (1-x)^m}.$$
Because $g_m''(\theta)$ is the variance of $\mathrm{wt}(v)$ under the exponential tilt $P_{\theta}(v) \propto e^{-\theta \mathrm{wt}(v)}$ on $E_m$ — which is strictly positive for $m \ge 4$ since $E_m$ contains both weight-$0$ and weight-$2$ vectors — $\psi_m(x)$ is strictly increasing on $(0, 1)$ with $\lim_{x \to 0^+} \psi_m(x) = 0$ and $\lim_{x \to 1^-} \psi_m(x) = 1/2$. Thus $\psi_m(x) = p$ has a unique solution $x_0(m) \in (0, 1)$, which uniquely minimizes $f_m(x)$ on $(0, 1)$.

Substituting $u := \frac{1 - x}{1 + x} \in (0, 1)$ (so $\frac{x}{1+x} = \frac{1-u}{2}$ and $\frac{x}{1-x} = \frac{1-u}{2u}$) gives
$$\psi_m(x) = \frac{1 - u}{2} \cdot \frac{1 - u^{m-1}}{1 + u^m}.$$
For every fixed $u \in (0, 1)$, $1 - u^{m-1}$ is strictly increasing in $m$ and $1 + u^m$ is strictly decreasing in $m$, so $\psi_m(x)$ is strictly increasing in $m$ with $\lim_{m \to \infty} \psi_m(x) = \frac{1-u}{2} = \frac{x}{1+x}$. Consequently, the unique roots satisfy
$$\frac{p}{1 - p} = x_0(\infty) < \dots < x_0(5) < x_0(4).$$

For $m = 4$, $W_{E_4}(x) = 1 + 6 x^2 + x^4$, so $\psi_4(x) = p$ is equivalent to $Q(x^2) = 0$, where $Q(y) := (1 - p) y^2 + (3 - 6p) y - p$. Since $Q$ is strictly increasing on $y > 0$, we compare $x_0(4)^2$ with $y_* := \frac{p(1+p)}{(1-p)(2-p)}$:
$$Q(y_*) = \frac{p}{(1-p)(2-p)^2}\Bigl[p(1+p)^2 + 3(1-2p)(1+p)(2-p) - (1-p)(2-p)^2\Bigr]$$
$$= \frac{2 p (1 - 2p)(1 + 2p - 2p^2)}{(1 - p)(2 - p)^2} > 0 \qquad \forall p \in (0, 1/2).$$
Hence $x_0(m) \le x_0(4) < x_* := \sqrt{y_*}$ for all $m \ge 4$ and all $p \in (0, 1/2)$.

Now fix $m \ge 4$, write $x = x_0(m)$ and $a := \frac{(1+x)^m}{(1+x)^m + (1-x)^m}$. The stationarity equation $\psi_m(x) = p$ reads $\frac{a x}{1+x} - \frac{(1-a)x}{1-x} = p$, which simplifies to $2a - 1 = x + \frac{p(1 - x^2)}{x}$. Therefore
$$\frac{f_{m+1}(x)}{f_m(x)} = x^{-p}\bigl(a(1+x) + (1-a)(1-x)\bigr) = x^{-p}\bigl(1 + (2a - 1)x\bigr) = x^{-p}\bigl(1 + p + (1-p)x^2\bigr) =: e^{\phi(x)}.$$
Differentiating gives
$$\phi'(x) = -\frac{p}{x} + \frac{2(1-p)x}{1 + p + (1-p)x^2} = \frac{(1-p)(2-p)x^2 - p(1+p)}{x\bigl(1 + p + (1-p)x^2\bigr)},$$
which is strictly negative on $(0, x_*)$. Since $\frac{p}{1-p} < x_0(m) < x_*$, we obtain
$$\phi(x_0(m)) < \phi\left(\frac{p}{1-p}\right) = \ln\left(\left(\frac{p}{1-p}\right)^{-p} \frac{1}{1-p}\right) = h(p) \ln 2,$$
and hence $f_{m+1}(x_0(m+1)) \le f_{m+1}(x_0(m)) < 2^{h(p)} f_m(x_0(m))$. By induction on $m \ge 4$,
$$f_m(x_0(m)) \le 2^{(m - 4) h(p)} f_4(x_0(4)) = 2^{(m - 1) h(p) - \Delta_3(p)}.$$

To see that $\Delta_3(p) > 0$ for every $p \in (0, 1/2)$, consider the exponential-family distribution $P(v) := x_0(4)^{\mathrm{wt}(v)} / W_{E_4}(x_0(4))$ on $E_4$. By symmetry and stationarity $\psi_4(x_0(4)) = p$, each coordinate $v_1, v_2, v_3, v_4$ has $\Pr_P[v_i = 1] = p$, and the Shannon entropy of $P$ is
$$H(P) = \log_2 W_{E_4}(x_0(4)) - \mathbb{E}_P[\mathrm{wt}(v)] \log_2 x_0(4) = \log_2 f_4(x_0(4)).$$
Since $v_4 = v_1 \oplus v_2 \oplus v_3$, subadditivity gives $H(P) = H(v_1, v_2, v_3) \le H(v_1) + H(v_2) + H(v_3) = 3 h(p)$, with equality iff $v_1, v_2, v_3$ are mutually independent $\mathrm{Bern}(p)$. Under independence, however, $\Pr[v_4 = 1] = \frac{1 - (1 - 2p)^3}{2} = p + 2p(1-p)(1-2p) > p$, contradicting $\Pr_P[v_4 = 1] = p$. Thus $\Delta_3(p) = 3 h(p) - H(P) > 0$.

Finally, for $p \in (0, 1/4]$, evaluating at $x = \sqrt{p/3} \in (0, 1/2)$ gives $1 + 6 x^2 + x^4 = 1 + 2p + p^2/9 \le \exp(2p + p^2/9)$, so
$$\log_2 f_4(\sqrt{p/3}) \le 2p \log_2(3/p) + \frac{2p + p^2/9}{\ln 2}.$$
Using $(1 - p)\log_2\frac{1}{1-p} \ge \frac{p(1 - p)}{\ln 2}$ in $3 h(p) = 3p \log_2(1/p) + 3(1-p)\log_2\frac{1}{1-p}$ and subtracting gives
$$\Delta_3(p) \ge p \log_2(1/p) - p\left(2 \log_2 3 - \frac{1}{\ln 2}\right) - \frac{3 + 1/9}{\ln 2} p^2 \ge p \log_2(1/p) - 1.73 p - 4.5 p^2. \qquad \square$$

---

### 3. Proof of Claim 3 (Two-Stage Covering Upper Bound)

For any linear subspace $C \subseteq \mathbb{F}_2^n$, set $S(C) := \mathbb{F}_2^n \setminus (C + A)$ and $\alpha(C) := |S(C)| / 2^n$. Generate a random subspace $C_k$ by first drawing $C_{k_0} \sim \mathcal{U}_{k_0}$ (uniform over $k_0$-dimensional subspaces, $k_0 = k - s$, $r_0 = r + s$) and then drawing $g_1, \dots, g_s \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\mathbb{F}_2^n)$ independently of $C_{k_0}$, setting $C_{k_0 + m} := C_{k_0} + \mathrm{span}(g_1, \dots, g_m)$ for $m = 0, \dots, s$ and $\alpha_m := \alpha(C_{k_0 + m})$.

**Stage 1 (Even-order Bonferroni at dimension $k_0$).** Let $H_0 \sim \mathrm{Unif}(\mathbb{F}_2^{r_0 \times n})$ and $s_0 \sim \mathrm{Unif}(\mathbb{F}_2^{r_0})$ be independent, and let $\mathcal{E}_{\mathrm{full}} := \{\mathrm{rank}(H_0) = r_0\}$. By a union bound over nonzero row combinations, $\Pr[\mathcal{E}_{\mathrm{full}}^c] \le (2^{r_0} - 1) 2^{-n} < 2^{-k_0} \le 1/8$. Conditional on $\mathcal{E}_{\mathrm{full}}$, $\ker(H_0) \sim \mathcal{U}_{k_0}$ and $H_0 x$ is uniform on $\mathbb{F}_2^{r_0}$ for $x \sim \mathrm{Unif}(\mathbb{F}_2^n)$, so
$$\mathbb{E}[\alpha_0] = \mathbb{E}[\alpha(\ker H_0) \mid \mathcal{E}_{\mathrm{full}}] \le \frac{\Pr_{H_0, s_0}[Z_0 = 0]}{\Pr[\mathcal{E}_{\mathrm{full}}]} \le \frac{8}{7} \Pr_{H_0, s_0}[Z_0 = 0],$$
where $Z_0 := |\{e \in A : H_0 e = s_0\}|$ has mean $\mu_0 = |A| 2^{-r_0}$.

For the even integer $M_0 = 2 \lceil 2 \mu_0 + \ln(1/\delta) \rceil$, the Bonferroni inequality $\mathbf{1}\{Z_0 = 0\} \le \sum_{j=0}^{M_0} (-1)^j \binom{Z_0}{j}$ gives
$$\Pr[Z_0 = 0] \le \sum_{j=0}^{M_0} (-1)^j \mathbb{E}\left[\binom{Z_0}{j}\right].$$
For each $e_1, \dots, e_j \in A$, write $\tilde{e}_\ell := (1, e_\ell) \in \mathbb{F}_2^{n+1}$ and $\widetilde{H}_0 := [s_0 \mid H_0] \in \mathbb{F}_2^{r_0 \times (n+1)}$ (uniform). Then $H_0 e_\ell = s_0 \iff \widetilde{H}_0 \tilde{e}_\ell = 0$, so $\Pr[H_0 e_1 = \dots = H_0 e_j = s_0] = 2^{-r_0 \cdot \mathrm{rank}(\tilde{e}_1, \dots, \tilde{e}_j)}$. Partitioning ordered $j$-tuples of distinct elements of $A$ by their affine rank $d = \mathrm{rank}(\tilde{e}_1, \dots, \tilde{e}_j)$ (noting that distinct vectors with $d < j$ must satisfy $2^{d-1} \ge j \ge d + 1$, hence $d \ge 3$) gives
$$\mathbb{E}\left[\binom{Z_0}{j}\right] = \frac{I_j(A)}{j!} 2^{-j r_0} + \frac{1}{j!} \sum_{d=3}^{j-1} D_{j, d}(A) 2^{-d r_0},$$
where $I_j(A)$ counts distinct $j$-tuples of affine rank $j$ and $D_{j, d}(A)$ counts those of affine rank $d$. Since $|A|^j - \binom{j}{2} |A|^{j-1} - \sum_{d=3}^{j-1} D_{j, d}(A) \le I_j(A) \le |A|^j$, we obtain
$$\Pr[Z_0 = 0] \le \sum_{j=0}^{M_0} (-1)^j \frac{\mu_0^j}{j!} + \sum_{j=2}^{M_0} \frac{\binom{j}{2} \mu_0^j}{j! \, |A|} + \sum_{j=4}^{M_0} \frac{2}{j!} \sum_{d=3}^{j-1} D_{j, d}(A) 2^{-d r_0}.$$

We bound the three sums in turn:
1. *Exponential tail.* Since $M_0 \ge 4 \mu_0 + 2 \ln(1/\delta)$ and $\mu_0 \ge 30 \ln 4 > 40$,
   $$\sum_{j=0}^{M_0} (-1)^j \frac{\mu_0^j}{j!} \le e^{-\mu_0} + \frac{\mu_0^{M_0 + 1}}{(M_0 + 1)!} \le e^{-\mu_0} + \left(\frac{e \mu_0}{M_0}\right)^{M_0} \le e^{-\mu_0} + \left(\frac{e}{4}\right)^{4 \mu_0} \le \frac{5}{4} e^{-\mu_0}.$$
2. *Collision term.* By hypothesis $|A| \ge 2 \mu_0^2 e^{2\mu_0}$, so $\sum_{j=2}^{M_0} \frac{\binom{j}{2} \mu_0^j}{j! |A|} \le \frac{\mu_0^2 e^{\mu_0}}{2 |A|} \le \frac{1}{4} e^{-\mu_0}$.
3. *Dependent-tuple term.* Fix $4 \le j \le M_0$ and $3 \le d \le j - 1$. In any ordered $j$-tuple $(e_1, \dots, e_j) \in A^j$ of distinct vectors with affine rank $d$, scan left to right to select the $d$ positions $i_1 < \dots < i_d$ where $\tilde{e}_{i_\ell}$ increases the rank ($\binom{j}{d}$ choices). Let $r^*$ be the first position not in $\{i_1, \dots, i_d\}$; then $\tilde{e}_{r^*} = \sum_{\ell \in S} \tilde{e}_{i_\ell}$ for a unique subset $S \subseteq [d]$ of odd size $q = |S| \ge 3$ ($q = 1$ is excluded by distinctness, and $q$ is odd because the leading coordinate of each $\tilde{e}$ is $1$). Choosing $S$ takes $\binom{d}{q}$ ways; choosing the $d - q$ basis vectors outside $S$ takes at most $|A|^{d - q}$ ways. Since $A \subseteq B(0, t)$, the $(q + 1)$-tuple $(\{e_{i_\ell}\}_{\ell \in S}, e_{r^*})$ lies in $B(0, t)^{q+1}$ and sums to $0$, so by Claim 2 there are at most $2^{n(q h(p) - \Delta_3(p))}$ choices for $\{e_{i_\ell}\}_{\ell \in S}$. By Stirling's inequality $\binom{n}{t} \ge (8 t)^{-1/2} 2^{n h(p)}$ (valid for $1 \le t < n / 2$) and $|A| \ge \frac{1}{2} V(n, t) \ge \frac{1}{2} \binom{n}{t}$, we have $2^{n h(p)} \le 2 \sqrt{8 t} |A| < 6 \sqrt{t} |A|$. Finally, each of the remaining $j - d - 1$ dependent vectors lies in $\mathrm{aff}(e_{i_1}, \dots, e_{i_d})$, which has size $2^{d - 1}$, giving at most $2^{(d-1)(j-d-1)}$ choices. Multiplying by $\frac{2}{j!} 2^{-d r_0}$ and using $|A| 2^{-r_0} = \mu_0$, $\frac{1}{j!}\binom{j}{d} \mu_0^d \le \frac{\mu_0^d}{d!} \le e^{\mu_0}$, $\sum_{q=3}^d \binom{d}{q} (6\sqrt{t})^q \le (7 \sqrt{t})^d$, and $(d - 1)(j - d - 1) \le M_0^2 / 4$:
   $$\sum_{j=4}^{M_0} \frac{2}{j!} \sum_{d=3}^{j-1} D_{j, d}(A) 2^{-d r_0} \le 2 M_0^2 e^{\mu_0} (7 \sqrt{t})^{M_0} 2^{M_0^2 / 4 - n \Delta_3(p)} \le \frac{1}{4} e^{-\mu_0},$$
   by the assumed inequality on $n \Delta_3(p)$.

Combining all three terms gives $\Pr[Z_0 = 0] \le \frac{7}{4} e^{-\mu_0}$, and hence $\mathbb{E}[\alpha_0] \le 2 e^{-\mu_0}$.

**Stage 2 (Chained Markov recursion).** For every $m \in \{1, \dots, s\}$, since $C_{k_0 + m} = C_{k_0 + m - 1} \cup (g_m + C_{k_0 + m - 1})$, we have $S(C_{k_0 + m}) = S(C_{k_0 + m - 1}) \cap (g_m + S(C_{k_0 + m - 1}))$. Averaging over the independent uniform shift $g_m \in \mathbb{F}_2^n$ gives the exact identity
$$\mathbb{E}[\alpha_m \mid C_{k_0 + m - 1}] = \frac{1}{2^{2n}} \sum_{g \in \mathbb{F}_2^n} \sum_{x \in \mathbb{F}_2^n} \mathbf{1}\{x \in S_{m-1}\} \mathbf{1}\{x + g \in S_{m-1}\} = \alpha_{m-1}^2.$$
Define deterministic thresholds $\tau_0 := \frac{2}{\delta} e^{-\mu_0}$ and, for $m = 1, \dots, s$, $\delta_m := \delta \cdot 2^{-m}$ and $\tau_m := \tau_{m-1}^2 / \delta_m$. By Markov's inequality at $m = 0$ and conditionally at each $m = 1, \dots, s$:
$$\Pr[\alpha_s > \tau_s] \le \Pr[\alpha_0 > \tau_0] + \sum_{m=1}^{s} \Pr[\alpha_m > \tau_m \text{ and } \alpha_{m-1} \le \tau_{m-1}] \le \delta + \sum_{m=1}^{s} \delta_m < 2 \delta.$$
Unrolling the recursion gives
$$\tau_s = \tau_0^{2^s} \prod_{m=1}^{s} (\delta \cdot 2^{-m})^{-2^{s - m}} = \left(\tau_0 \, \delta^{-(1 - 2^{-s})} \, 2^{\sum_{m=1}^{s} m 2^{-m}}\right)^{2^s} < \left(\frac{4 \tau_0}{\delta}\right)^{2^s} = \left(\frac{8}{\delta^2} e^{-\mu_0}\right)^{2^s}.$$
Since $\delta \le 1/4$, $\ln(8 / \delta^2) = 2 \ln(1/\delta) + \ln 8 \le 5 \ln(1/\delta)$. Using $\mu_0 = \mu / 2^s \ge K \ln(1/\delta)$ with $K = 15 / \eta$, and $\mu \ge (1 + \eta) r \ln 2$ with $\eta \in (0, 1/2]$,
$$\ln \tau_s < 2^s \ln(8 / \delta^2) - \mu \le -\left(1 - \frac{5}{K}\right) \mu = -\left(1 - \frac{\eta}{3}\right) \mu \le -\left(1 + \frac{2\eta}{3} - \frac{\eta^2}{3}\right) r \ln 2 < -r \ln 2,$$
so $\tau_s < 2^{-r}$. (When $s = 0$, $\tau_0 = \frac{2}{\delta} e^{-\mu} < 2^{-r}$ holds by the same estimate.)

Finally, let $\mathcal{E}_{\mathrm{dim}} := \{\dim C_k = k\}$. By a union bound over the $s$ added generators, $\Pr[\mathcal{E}_{\mathrm{dim}}^c] \le \sum_{j=0}^{s-1} 2^{-(r + s - j)} < 2^{-r}$. On $\mathcal{E}_{\mathrm{dim}}$, $S(C_k)$ is a union of cosets of $C_k$, so $\alpha_s = |S(C_k)| / 2^n \in 2^{-r} \mathbb{Z}_{\ge 0}$, and thus $\alpha_s \le \tau_s < 2^{-r}$ forces $S(C_k) = \emptyset$, i.e., $C_k + A = \mathbb{F}_2^n$. Conditional on $\mathcal{E}_{\mathrm{dim}}$, $C_k \sim \mathcal{U}_k$, so
$$\Pr_{C \sim \mathcal{U}_k}[C + A \neq \mathbb{F}_2^n] = \Pr[C_k + A \neq \mathbb{F}_2^n \mid \mathcal{E}_{\mathrm{dim}}] \le \frac{\Pr[\alpha_s > \tau_s]}{\Pr[\mathcal{E}_{\mathrm{dim}}]} \le \frac{2 \delta}{1 - 2^{-r}}. \qquad \square$$

---

### 4. Proof of Claim 4 (Unconditional All-Coordinate Normality up to $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$)

For $1 \le r(n) \le \frac{1}{5} \sqrt{n \log_2 n}$, every assertion of Claim 4 is proved in `2026-12-02-codex-scheduled.md` (Claims 1 and 2). It therefore suffices to treat the regime
$$\frac{1}{5} \sqrt{n \log_2 n} \;\le\; r(n) \;\le\; \frac{1}{5} \, n^{2/3} (\log_2 n)^{2/3}$$
uniformly as $n \to \infty$. Set $\alpha_0 := 0.24$, and define
$$t_- := \max\bigl\{t \ge 0 : V(n, t) \le \alpha_0 \sqrt{r} \cdot 2^r\bigr\}, \qquad t_+ := t_- + 1, \qquad \mu_- := \frac{V(n, t_-)}{2^r} \le \alpha_0 \sqrt{r}.$$
By maximality of $t_-$, $V(n, t_+) > \alpha_0 \sqrt{r} \cdot 2^r$. Notice that $r / n \le \frac{1}{5} n^{-1/3} (\log_2 n)^{2/3} \to 0$, so $p_- := t_- / n$ and $p_+ := t_+ / n$ satisfy $p_-, p_+ \to 0$, $n h(p_+) = r + O(\log n)$, and
$$t_+ = (1 + o(1)) \frac{r}{\log_2(n / r)}.$$

**Step 1: Lower bound $R(C) \ge t_+$ with probability $1 - o(1)$.**
- If $\mu_- < 1$, then $V(n, t_-) < 2^r$, so $R(C) \ge t_- + 1 = t_+$ deterministically by the sphere-covering bound $V(n, R(C)) \ge 2^r$.
- Now assume $1 \le \mu_- \le \alpha_0 \sqrt{r}$, and set $B := B(0, t_-)$. Draw $g_1, \dots, g_{k+1} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\mathbb{F}_2^n)$, let $C_j := \mathrm{span}(g_1, \dots, g_j)$, and let $\alpha_j := |\mathbb{F}_2^n \setminus (C_j + B)| / 2^n$ for $j \in \{0, 1, \dots, k + 1\}$.
  - *First moment (Jensen lower bound):* From $\mathbb{E}[\alpha_{j+1} \mid C_j] = \alpha_j^2$ and Jensen's inequality $\mathbb{E}[\alpha_{j+1}] = \mathbb{E}[\alpha_j^2] \ge (\mathbb{E}[\alpha_j])^2$, induction from $\alpha_0 = 1 - |B| / 2^n$ yields
    $$\mathbb{E}[\alpha_k] \ge \left(1 - \frac{|B|}{2^n}\right)^{2^k} = \left(1 - \mu_- 2^{-k}\right)^{2^k} = (1 - o(1)) e^{-\mu_-},$$
    since $\mu_-^2 2^{-k} = O(r \, 2^{-(n - r)}) = 2^{-\Omega(n)}$.
  - *Second moment (upper bound via $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}]$):* Taking expectations of $\mathbb{E}[\alpha_{k+1} \mid C_k] = \alpha_k^2$ gives $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}]$. Separating the event $\dim C_{k+1} < k + 1$ (probability $< 2^{-(r - 1)}$) and comparing $\mathcal{U}_{k+1}$ to a uniform matrix $H' \sim \mathrm{Unif}(\mathbb{F}_2^{(r-1) \times n})$ (full rank fails with probability $< 2^{-(k+1)}$) gives
    $$\mathbb{E}[\alpha_{k+1}] \le \frac{\Pr_{H', s'}[Z' = 0]}{1 - 2^{-(k+1)}} + 2^{-(r - 1)},$$
    where $Z' := |\{e \in B : H' e = s'\}|$ has mean $\nu := |B| / 2^{r-1} = 2 \mu_- \in [2, \, 2 \alpha_0 \sqrt{r}]$.
  - Apply the exact same even-order Bonferroni bound as in Stage 1 of Claim 3 to $Z'$ with $M := 2 \lceil 2 \nu + 2 \ln r \rceil$:
    1. *Exponential tail:* $\left(\frac{e \nu}{M}\right)^M \le \left(\frac{e}{4}\right)^{4 \nu + 4 \ln r} = e^{-1.545 \nu} r^{-1.545} \le r^{-1.5} e^{-\nu}$.
    2. *Collision term:* $\frac{\nu^2 e^{\nu}}{2 |B|} \le \frac{\nu^2 e^{\nu}}{2 \cdot 2^r} = 2^{-r + O(\sqrt{r})} \ll r^{-1.5} e^{-\nu}$.
    3. *Dependent-tuple term:* Using Claim 2 at $p_- = t_- / n \to 0$,
       $$\mathcal{E}_{\mathrm{dep}} \le 2 M^2 e^{\nu} (4 \sqrt{t_-})^M 2^{M^2 / 4 - n \Delta_3(p_-)}.$$
       Since $V(n, t_-) \ge 2^r$ implies $n h(p_-) \ge r$ (as $V(n, t) \le 2^{n h(t/n)}$ for $t \le n/2$) and $p_- \to 0$ gives $\Delta_3(p_-) = (1 - o(1)) h(p_-)$ by Claim 2, we have $n \Delta_3(p_-) \ge (1 - o(1)) r$. Meanwhile $M \le 4 \nu + O(\log r) \le 8 \alpha_0 \sqrt{r} + O(\log r) = 1.92 \sqrt{r} + O(\log r)$, so
       $$\frac{M^2}{4} + \frac{2 \nu}{\ln 2} + M \log_2(4 \sqrt{t_-}) + \log_2(2 M^2) = (16 \alpha_0^2 + o(1)) r = (0.9216 + o(1)) r < 0.95 \, r \le n \Delta_3(p_-) - 0.04 \, r$$
       for all sufficiently large $n$. Thus $\mathcal{E}_{\mathrm{dep}} \le 2^{-0.04 r} e^{-\nu} \ll r^{-1.5} e^{-\nu}$.
    Combining all terms (and $2^{-(r-1)} \ll r^{-1.5} e^{-\nu}$) gives $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}] \le (1 + O(r^{-1.5})) e^{-2 \mu_-}$.
  - By Chebyshev's inequality,
    $$\Pr[\alpha_k = 0] \le \frac{\mathbb{E}[\alpha_k^2]}{(\mathbb{E}[\alpha_k])^2} - 1 = O(r^{-1.5}) = o(1).$$
    Conditioning on $\dim C_k = k$ (which fails with probability $< 2^{-r}$) yields $\Pr_{C \sim \mathcal{U}_k}[R(C) \le t_-] = o(1)$, i.e., $\Pr_{C \sim \mathcal{U}_k}[R(C) \ge t_+] = 1 - o(1)$.

**Step 2: Uniform upper bound $R(C_{\mathrm{short}}^{(i)}) \le t_+ + 1$ for all $i$.**
Fix any $i \in \{1, \dots, n\}$ and let $A_i := B_0^{(i)}(0, t_+ + 1) = \{e \in \mathbb{F}_2^n : e_i = 0, \, \mathrm{wt}(e) \le t_+ + 1\}$. Since $p_+ = t_+ / n \to 0$,
$$|A_i| = V(n - 1, t_+ + 1) \ge \binom{n - 1}{t_+ + 1} = \frac{n - 1 - t_+}{t_+ + 1} \cdot \frac{n - t_+}{n} \binom{n}{t_+} = (1 - o(1)) \frac{n}{t_+} V(n, t_+).$$
Using $V(n, t_+) > \alpha_0 \sqrt{r} \cdot 2^r$ and $t_+ = (1 + o(1)) \frac{r}{\log_2(n / r)}$,
$$\frac{|A_i|}{2^r} \ge (1 - o(1)) \alpha_0 \frac{n \log_2(n / r)}{\sqrt{r}}.$$
The ratio $\frac{n \log_2(n / r)}{r^{3/2}}$ is strictly decreasing in $r$, so on $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$ it is minimized at the right endpoint $r = \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$ (where $\log_2(n / r) = (\frac{1}{3} - o(1)) \log_2 n$), yielding
$$\frac{|A_i|}{2^r} \ge (1 - o(1)) \frac{\alpha_0}{3 \ln 2 \cdot (1/5)^{3/2}} \, r \ln 2 = (1.2904 - o(1)) \, r \ln 2 \ge (1 + 0.20) \, r \ln 2$$
for all sufficiently large $n$.

We now apply Claim 3 in the $(n - 1)$-dimensional subspace $\{e : e_i = 0\}$ with $A = A_i$ (which is the full ball $B(0, t_+ + 1)$ of $\mathbb{F}_2^{n-1}$), $\eta = 0.20$, and $\delta = \frac{1}{3 n^2}$: here $\mu_0 = \Theta(\log n)$, $M_0 = \Theta(\log n)$, so the left-hand side of Claim 3's hypothesis is $O((\log n)^2)$, whereas $(n - 1) \Delta_3\bigl(\frac{t_+ + 1}{n - 1}\bigr) = (1 - o(1)) (n - 1) h\bigl(\frac{t_+ + 1}{n - 1}\bigr) \ge (1 - o(1)) r \ge \frac{1}{6} \sqrt{n \log_2 n} \gg (\log n)^2$. Hence Claim 3 gives $\Pr[C + A_i \neq \mathbb{F}_2^n] \le \frac{2}{3 n^2 (1 - 2^{-r})} < \frac{1}{n^2}$ for all large $n$.

By a union bound over all $n$ coordinates, with probability $1 - O(1/n) - o(1) = 1 - o(1)$, **both** $R(C) \ge t_+$ and $C + A_i = \mathbb{F}_2^n$ for every $i \in \{1, \dots, n\}$. On this joint event:
- For every $i$, covering $e_i \in C + A_i$ forces a codeword $c \in C$ with $c_i = 1$ (no identically-zero coordinate).
- For every $i$ and every $x$ with $x_i = 0$, $x \in C + A_i$ gives $c \in C_0^{(i)}$ with $d(x, c) \le t_+ + 1$, so $R(C_{\mathrm{short}}^{(i)}) \le t_+ + 1 \le R(C) + 1$.
- Consequently $R(C) \in \{t_+, t_+ + 1\}$, and by the shortening-jump criterion (`Claim 1` of `2026-12-01-gemini-4-neon-search-and-structure.md` and `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md`), $R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$ implies $N^{(i)}(C) \le 2 R(C) + 1$ for every $i \in \{1, \dots, n\}$. $\square$

---

### 5. Proof of Claim 5 (Constant-Rate Covering Upper Bound and Normality Reduction)

Fix $\alpha \in (0, 1)$, $\rho \in (0, 1/2)$ with $h(\rho) = 1 - \alpha$, $k = \lfloor \alpha n \rfloor$, and $r = n - k = (h(\rho) + o(1)) n$.

**(a)** Set $t := t_{\mathrm{CC}}(\eta)$. Then $t = \rho n + O(\log n)$, $p := t / n = \rho + o(1) \in (0, 1/2)$, and $\Delta_3(p) = \Delta_3(\rho) - o(1) > 0$ is bounded below by a positive constant (Claim 2). Applying Claim 3 to $A = B(0, t)$ with $\eta' = \min(\eta, 1/2)$ and $\delta = n^{-2}$ gives $M_0 = O(\log n)$, so the hypothesis $O((\log n)^2) \le n \Delta_3(p) - 2$ holds for all large $n$. Thus $\Pr[R(C) > t_{\mathrm{CC}}(\eta)] = \Pr[C + B(0, t) \neq \mathbb{F}_2^n] = O(n^{-2})$.

**(b)** Let $R_0 := \min\bigl\{R : V(n, R) \ge \frac{1 + c(\rho)/4}{1 + c(\rho)} (r \ln 2) 2^r\bigr\}$ and $t_{\max} := \min\bigl\{t : V(n - 1, t) \ge 2 (r \ln 2) 2^r\bigr\}$. Because $\frac{V(n, t+1)}{V(n, t)} = \frac{1 - \rho}{\rho} + o(1) > 1$ and $\frac{V(n-1, t)}{V(n, t)} = 1 - \rho + o(1) > 1/2$, both $R_0$ and $t_{\max}$ equal $\rho n + O(\log n)$, and $t_{\max} - R_0 \le C(\rho) = O(1)$ is bounded by a constant depending only on $\rho$.

Suppose $\mathcal{L}_\rho$ holds (i.e., $R := R(C) \ge R_0$) and some coordinate $i \in \{1, \dots, n\}$ is unacceptable.
- If coordinate $i$ is identically zero on $C$, then $e_i \notin C + B_0^{(i)}(0, t_{\max})$, so $C + B_0^{(i)}(0, t_{\max}) \neq \mathbb{F}_2^n$.
- Otherwise, $N^{(i)}(C) \le n$ (Graham–Sloane 1985, Theorem 10), so unacceptability forces $n \ge 2R + 2$, and by Claim 1(a) there exists $u \in \{1, \dots, R\}$ with $C + A_{i, R, u} \neq \mathbb{F}_2^n$.
  - If $R + u \ge t_{\max}$, then $A_{i, R, u} \supseteq B_0^{(i)}(0, t_{\max})$, so $C + B_0^{(i)}(0, t_{\max}) \neq \mathbb{F}_2^n$.
  - If $R + u < t_{\max}$, then $(R, u)$ belongs to the finite set $\mathcal{P} := \{(R, u) : R_0 \le R < t_{\max},\; 1 \le u < t_{\max} - R\}$ of size $|\mathcal{P}| \le C(\rho)^2 = O(1)$. For every $(R, u) \in \mathcal{P}$, $A_{i, R, u} \subseteq B(0, R + u)$ satisfies $|A_{i, R, u}| \ge V(n - 1, R + u) = (1 - \rho - o(1)) V(n, R + u) \ge \frac{1}{2} V(n, R + u)$ (since $\rho < 1/2$), $p = \frac{R + u}{n} = \rho + o(1)$, and by Claim 1(b),
    $$\frac{|A_{i, R, u}|}{2^r} \ge \bigl(1 + c(\rho) - o(1)\bigr) \frac{V(n, R_0)}{2^r} \ge \left(1 + \frac{c(\rho)}{8}\right) r \ln 2$$
    for all sufficiently large $n$.

Applying Claim 3 with $\delta = n^{-2}$ and $\eta = \min\bigl(\frac{c(\rho)}{8}, \frac{1}{2}\bigr)$ to $B_0^{(i)}(0, t_{\max})$ and to every $A_{i, R, u}$ with $(R, u) \in \mathcal{P}$ — a total of $n (1 + |\mathcal{P}|) = O(n)$ sets — gives
$$\Pr\bigl[\mathcal{L}_\rho \text{ and some coordinate of } C \text{ is unacceptable}\bigr] \le n (1 + C(\rho)^2) \cdot O(n^{-2}) = O(n^{-1}). \qquad \square$$

*Remark on the low-rate phase transition at $\rho^* = (3 - \sqrt{5})/2 \approx 0.381966$.* For $\rho < \rho^*$ (rate $\alpha > 1 - h(\rho^*) \approx 0.0406$), the single shortened ball satisfies $\frac{V(n-1, R+1)}{V(n, R)} = \frac{(1 - \rho)^2}{\rho} + o(1) > 1$, so the shortening-jump criterion $R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$ already suffices on $\mathcal{L}_\rho$. For $\rho \in (\rho^*, 1/2)$ (rate $0 < \alpha < 0.0406$), $\frac{(1 - \rho)^2}{\rho} < 1$, so single-coordinate shortenings can jump by $\ge 2$; nevertheless, the paired ball-union $A_{i, R, u}$ of Claim 1 retains $\frac{|A_{i, R, u}|}{V(n, R)} \ge 1 + \frac{(1 - 2\rho)^2}{\rho(1 - \rho)} - o(1) > 1$ across the entire interval $(0, 1/2)$.

## Verification

Run from the repository root with Python 3.10+:

```sh
python3 attempts/normality-binary-linear-codes/code/verify_random_normality_bounds.py
```

The script `attempts/normality-binary-linear-codes/code/verify_random_normality_bounds.py` exits with status `0` and verifies:
1. **Claim 1(b) (Exact integer identity):** Verified exact equality $|A_{i,R,u}| - V(n, R) = \sum_{j=0}^{u-1} (\binom{n-1}{R+1+j} - \binom{n-1}{R-1-j}) \ge \binom{n-1}{R+1} - \binom{n-1}{R-1} > 0$ on all $8{,}555$ triples $(n, R, u)$ with $2 \le n \le 60$, $1 \le R \le \lfloor(n-2)/2\rfloor$, $1 \le u \le R$.
2. **Claim 1(a) (Paired-ball iff characterization):** Verified exact equivalence between $N^{(i)}(C) \ge 2R + 2$ and $\exists u \in \{1, \dots, R\}$ with $H(A_{i, R, u}) \neq \mathbb{F}_2^r$ on all coordinates of the three explicit unacceptable-coordinate codes from prior attempts (`[10, 5]` from `2026-12-01-claude-opus-5-5`, `[13, 6, 3]` and `[17, 7, 5]` from `2026-12-01-gemini-4-neon`) plus $200$ random binary linear codes ($n \in \{10, 12, 14, 15\}$).
3. **Claim 2 (Weight-enumerator bound and calculus):** Verified the matrix-count upper bound by brute-force enumeration for $(q, n, t) \in \{(3,4,1), (3,5,1), (3,5,2), (3,6,2), (5,4,1)\}$, and verified the exact polynomial factorization $Q(y_*)$, $x_0(4) < x_*$, $\phi(x_0(4)) < h(p) \ln 2$, and the explicit lower bound $\Delta_3(p) \ge p \log_2(1/p) - 1.73 p - 4.5 p^2$ across $400$ grid points $p \in [10^{-6}, 0.499]$.
4. **Claim 3 & Claim 4 identities (Exact rational arithmetic):** Enumerated all $8^4 = 4{,}096$ matrices $H \in \mathbb{F}_2^{3 \times 4}$ and syndromes $s \in \mathbb{F}_2^3$ to check all even/odd Bonferroni inequalities for $\Pr[Z = 0] = 16{,}807 / 32{,}768$; verified $\mathbb{E}_g[\alpha(C \cup (g+C)) \mid C] = \alpha(C)^2$ and $\mathbb{E}[\alpha_2] = \mathbb{E}[\alpha_1^2] = 941 / 4{,}096$ over all generator pairs in $\mathbb{F}_2^4$.
5. **Claim 4 & Claim 5 constants:** Verified $16 \alpha_0^2 = 0.9216 < 1$, volume boost $\frac{\alpha_0}{3 \ln 2 \cdot (1/5)^{3/2}} = 1.2904 > 1.25$, and the constant-rate phase transition at $\rho^* = (3 - \sqrt{5})/2 \approx 0.381966$.

The proofs are mathematical and self-contained; they have not been formalized in Lean or independently refereed.

## Novelty Check

We checked all ten prior attempts in `attempts/normality-binary-linear-codes/` and searched primary literature (Graham & Sloane 1985; Delsarte & Piret 1986; Blinovskii 1987, 1990; Sloane 1987; Cohen, Honkala, Litsyn & Lobstein 1997; Doron et al. 2026 `arXiv:2606.24471`).
- Prior to this attempt, the strongest random-code normality theorem was `2026-12-02-codex-scheduled.md`, proving all-coordinate normality for $1 \le r \le \frac{1}{5} \sqrt{n \log_2 n}$ (where $R(C)$ remains within $+1$ of the deterministic sphere-covering bound $t_{\mathrm{SC}}$). Claim 4 breaks past that barrier to $1 \le r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$ with simultaneous two-point covering-radius concentration.
- While Blinovskii (1987, 1990) and Doron et al. (2026) establish covering-radius upper bounds and discrepancy theorems for random linear codes, we found no prior literature containing the exact paired-ball characterization and binomial volume-gap identity (Claim 1), the monotone even-code weight-enumerator bound for dependent ball tuples (Claim 2), the unconditional $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$ all-coordinate normality theorem (Claim 4), or the constant-rate reduction and $\rho^* = (3 - \sqrt{5})/2$ phase transition (Claim 5).

## Dead Ends

1. **Proving the unrestricted deterministic normality conjecture (`Statement`).** The probabilistic techniques here cannot exclude structured deterministic counterexamples, and the exact paired-ball characterization of Claim 1(a) only shows that *typical* linear codes cover $A_{i, R, u}$, not that every linear code has an acceptable coordinate.
2. **Unconditional constant-rate normality via raw second moment $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}]$.** Attempting to prove $\Pr[\mathcal{L}_\rho] = 1 - o(1)$ at constant rate $\alpha = 1 - h(\rho) \in (0, 1)$ via the raw second moment $\mathbb{E}[\alpha_k^2] = \mathbb{E}[\alpha_{k+1}]$ encounters two genuine obstructions:
   - *Low-weight dual-codeword blow-up:* Even conditioned on $\dim C_k = k$, the rare event that $C_k$ has an identically-zero coordinate (probability $\approx n \cdot 2^{-k}$) inflates $\alpha_k$ from $\approx 2^{-r}$ to $\approx 2^{-(1-\rho)r}$, contributing $n \cdot 2^{-k - 2(1-\rho)r}$ to $\mathbb{E}[\alpha_k^2]$, which strictly dominates $(\mathbb{E}[\alpha_k])^2 \approx 2^{-2r}$ whenever $\alpha < 2\rho(1 - \alpha)$ (e.g., $\rho = 0.25, \alpha \approx 0.189$). Thus an untruncated second moment literally diverges at low-to-moderate constant rates.
   - *High-order Bonferroni blow-up at $\mu = \Theta(n)$:* Bounding $\mathbb{E}[\alpha_{k+1}]$ to precision $(1 + o(1)) e^{-2\mu}$ requires Bonferroni order $M = \Theta(\mu)$. When $M = \Theta(\sqrt{r})$, the naive bound $2^{(d-1)(j-d-1)} \le 2^{M^2 / 4}$ on multiple dependent vectors inside an affine $(d - 1)$-flat already reaches $2^{\Theta(r)}$, matching our weight-enumerator gap $2^{-n \Delta_3(p)}$. Pushing past $M = \Theta(\sqrt{r})$ (hence past $r = \Theta(n^{2/3} (\log n)^{2/3})$) requires replacing $2^{(d-1)(j-d-1)}$ by a multi-dependency bound across arbitrary $[m, m - L]$ subcodes $V_S$ (including mixed block-sum codes such as $[59, 10] \oplus [91, 90]$ where the entropy gap is $\approx 11 h(p)$ rather than $\min(d_S, L) h(p)$).
3. **Resolving $R(C) \ge t_-$ by negative association of syndrome events.** Unlike an unstructured random map $f : B(0, t) \to \mathbb{F}_2^r$ whose uncovered-bin indicators are negatively associated, for a random linear map $H$ the identity $\Pr[s, s' \notin H(B)] = \mathbb{E}[\alpha_{k+1}] = \mathbb{E}[\alpha_k^2] \ge (\mathbb{E}[\alpha_k])^2$ proves that uncovered-syndrome events are *positively* correlated, so negative-association arguments cannot lower-bound $R(C)$.

## What Remains Open

- **Unrestricted normality:** Whether every nonzero binary linear code is normal remains open (in particular for $R = 4$ with $d = 5$ or with $d = 6$ and odd codewords, for $k = 6$, and for $RM(1, 9)$).
- **Unconditional constant-rate random normality:** Proving $\Pr[\mathcal{L}_\rho] = 1 - o(1)$ for fixed $\rho \in (0, 1/2)$ (even up to a constant factor $\frac{1 + c(\rho)/4}{1 + c(\rho)} < 1$ of the coupon-collector threshold $r \ln 2$) would immediately combine with Claim 5(b) to prove all-coordinate normality of almost all binary linear codes at every constant rate $\alpha \in (0, 1)$, completing the refutation of Sloane's 1987 conjecture across all positive rates.
- **Intermediate codimensions $n^{2/3} (\log n)^{2/3} \ll r \ll n$:** Replacing the single-dependency bound $2^{(d-1)(j-d-1) - n \Delta_3(p)}$ in Stage 1/Step 1 with a multi-dependency subcode-entropy decomposition would push unconditional all-coordinate normality further toward $r = o(n)$ and constant rate.

## References

- Prior attempts consulted:
  - `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md`
  - `2026-12-01-gemini-4-neon-search-and-structure.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-02-codex-scheduled.md` (directly extended by Claim 4 from $r \le \frac{1}{5} \sqrt{n \log_2 n}$ to $r \le \frac{1}{5} n^{2/3} (\log_2 n)^{2/3}$)
  - `2026-12-03-codex-attack-normality.md`
  - `2026-12-03-codex-wave-normality.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-cycle-code-norm-check.md`
  - `2026-12-06-codex-scheduled.md`
- R. L. Graham and N. J. A. Sloane, "On the covering radius of codes," *IEEE Trans. Inform. Theory*, vol. 31, no. 3, pp. 385–401, 1985.
- P. Delsarte and P. Piret, "Do most binary linear codes achieve the Goblick bound on the covering radius?," *IEEE Trans. Inform. Theory*, vol. 32, no. 6, pp. 826–828, 1986.
- N. J. A. Sloane, "Unsolved problems related to the covering radius of codes," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.9, pp. 51–56.
- V. M. Blinovskii, "Lower asymptotic bound on the number of linear code words in a sphere of given radius in $\mathbb{F}_q^n$," *Probl. Peredachi Inf.*, vol. 23, no. 2, pp. 50–53, 1987; and "Covering the Hamming space with sets of translated spheres," *Probl. Peredachi Inf.*, vol. 26, no. 3, pp. 21–26, 1990.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical Library 54, Elsevier, 1997.
- D. Doron, T. Leonov, J. Mosheiff, H. Navas, N. Resch, and J. Ribeiro, "Discrepancy for Random Linear Codes," arXiv:2606.24471, 2026.
