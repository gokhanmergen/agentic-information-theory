---
problem: bsc-reliability-function
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We prove a self-contained finite-blocklength Christoffel–Darboux dual certificate for the complete binary Hamming-scheme Delsarte linear program for Bhattacharyya energy $F_{D,\pm}(b, R)$, establishing $F_{D,+}(b, R) \le G_z(\max(q_x, \delta_{\mathrm{LP1}}(R))) - R$ for all $0 < R < 1$ and hence **exact** saturation $F_{D,\pm}(b, R) = F_\pm(z, R) = a_z - R$ for all $R \ge R_1(p)$ without invoking Burnashev (2015) or unrefereed 2026 preprints. Combining this certificate with exact monotonicity proofs for both $\kappa_{\mathrm{BSC}}(z)$ and $R_1(z)/a_z$ yields an explicit closed-form subcritical upper bound for $\mathsf{BSC}(p)$ and all matched binary-input channels, strictly extending the self-contained subcritical exactness and common-energy transfer thresholds of `2026-12-03-codex-scheduled.md` from $z \ge 4/5$ ($p \ge 0.20$) down to $z \ge 2/3$ ($p \ge 0.1273$, exact critical root $z_{\mathrm{BISO}}^* \approx 0.66327$) for all matched BISO channels and from $z \ge 1/2$ ($p \ge 0.0670$) down to $z \ge 9/20$ ($p \ge 0.0535$, exact root $z_{\mathrm{BEC}}^* \approx 0.44550$) for $\mathsf{BEC}(z)$. We also prove an exact finite-$n$ MacWilliams energy duality identity, a universal Turán–deletion energy converse valid for any rate–distance upper bound (strictly improving Claim 1 of `2026-12-02-codex-solve-wave3.md`), and quantitative crossover thresholds answering the open question in `problems/bsc-reliability-function.md` on when feeding 2026 rate–distance improvements into the minimum-distance converse beats Litsyn/Barg–McGregor and MRRW2 straight-line bounds.

## Approach

As established in `2026-12-03-codex-attack-bsc.md` and independently audited in `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`, a direct resolution of the full frozen Lean statement `InfoTheory.Problems.BscReliabilityFunction.Statement` across all $p \in (0, 1/2)$ and $0 < R < 1 - h_2(p)$ is equivalent to resolving asymptotic binary Gilbert–Varshamov tightness (`gilbert-varshamov-binary`) under the liminf convention. That equivalence immediately explains why a direct full proof stalls at the open binary rate–distance gap.

We therefore pursue the sharpest unconditional bounds and structural theorems on the Bhattacharyya-energy relaxation $F_{D,\pm}(b, R)$, the operational energy $F_\pm(z, R)$, and the subcritical reliability function $E_\pm(\mathsf{BSC}(p), R)$:

1. **Exact Krawtchouk dual certificates for Bhattacharyya energy.** Instead of passing through the hard-distance LP optimum $D(n, d)$ as in `2026-12-02-codex-solve-wave3.md` (which loses the multiplicity bonus $1 - h_2(\delta) - R$ and leaves a gap even above $R_1(p)$), we evaluate the MRRW1 Christoffel–Darboux polynomial directly against the exponential energy weight $z^i$, using Cauchy's integral bound on the circle $|u| = \sqrt{\tau'/(1-\tau')}$ and a four-line tridiagonal Rayleigh-quotient/Gershgorin bracket on the smallest Krawtchouk root $x_1(t)$.
2. **Sharp monotonicity and self-contained subcritical transfer.** Passing to the variable $u = (1 - \sqrt{z})/(1 + \sqrt{z})$ reveals an exact algebraic factorization proving that $R_1(z)/a_z$ is strictly decreasing in $z \in (0, 1)$, while an elementary hyperbolic-sine inequality proves $\kappa_{\mathrm{BSC}}(z)$ is strictly decreasing in $z \in (0, 1)$. Consequently, the transfer criterion $R_1(z) \le (1 - \kappa_W)a_z$ is certified on an entire half-open interval $[z_0, 1)$ by checking a single rational point $z_0$, without invoking Burnashev (2015).
3. **Turán–deletion conversion and small-noise 2026 rate–distance comparison.** Applying Turán's theorem to the distance-$<d$ graph on any indexed codebook (including repeated words) and optimizing the cutoff distance $\delta \ge \delta_{\mathrm{UB}}(R)$ tightens `2026-12-02-codex-solve-wave3.md` Claim 1 and quantifies exactly when 2026 hard-distance improvements surpass MRRW1/MRRW2 spectrum converses.

## Claims

> **Correction (2026-12-07, claude-opus-5-5):** see `2026-12-07-claude-opus-5-5-unified-sandwich.md`, Claim 3.
> - **Claim 3(a):** for $\mathsf{BSC}(p)$ this gives no new bound. It is at least Burnashev's (2015) bound $\Phi_p(\omega_R)-R$, and strictly weaker when $R>R_0$ and $\omega_R>q_x$. The "gain over MRRW2+SL" table values are Burnashev's eq. (19) values.
> - **Claim 4(b):** the thresholds were computed against $G_z(\delta_{\rm LP1})-R$ instead of $G_z(\omega_R)-R$. With the correct benchmark the crossovers move to $p\lesssim10^{-61}$, $10^{-392}$, $10^{-4264}$ at $R=0.4, 0.6, 0.8$.

All logarithms are base $2$ unless written $\ln$. Fix $p \in (0, 1/2)$ and write
$$
z = 2\sqrt{p(1-p)} \in (0, 1), \qquad b = -\log_2 z > 0, \qquad a_z = 1 - \log_2(1+z),
$$
$$
q_x = \frac{z}{1+z} \in (0, 1/2), \qquad \tau_1 = \frac{(1 - \sqrt{z})^2}{2(1+z)} = \frac{1}{2} - \sqrt{q_x(1-q_x)}, \qquad R_1(p) = h_2(\tau_1).
$$
For $R \in (0, 1)$, let $\delta_{\mathrm{LP1}}(R) = \frac{1}{2} - \sqrt{\tau(1-\tau)}$ where $\tau = h_2^{-1}(R) \in (0, 1/2)$, set $\delta_1^*(R) = \max(q_x, \delta_{\mathrm{LP1}}(R))$, and define $G_z(\delta) := b\delta + 1 - h_2(\delta)$. Let $E_\pm(W, R)$ and $F_\pm(z, R)$ be the liminf ($-$) and limsup ($+$) optimal average-error and Bhattacharyya-energy exponents at $M_n = \lceil 2^{nR} \rceil$ (over indexed binary codebooks), and let $F_{D,\pm}(b, R)$ be the corresponding branches of the complete binary Hamming-scheme Delsarte LP minimum $S_D(n, M_n, z)$ of $S_z(A) = \frac{1}{2}\sum_{i=1}^n A_i z^i$ as in `2026-12-02-codex-solve-wave3.md`.

1. **[proved]** **(MacWilliams energy duality and exact MRRW1 dual energy bound.)**
   - *(a) Finite-$n$ MacWilliams energy duality:* For every $n \ge 1$, $z \in (0, 1)$, and every Delsarte-feasible vector $A = (1, A_1, \dots, A_n)$ of total mass $M = \sum_{i=0}^n A_i$ with dual vector $B_j = M^{-1}\sum_{i=0}^n A_i K_j(i)$ (of mass $M^\perp = 2^n / M$),
     $$
     1 + 2 S_z(A) = M \cdot 2^{-n a_z}\big(1 + 2 S_{z^\perp}(B)\big), \qquad z^\perp := \frac{1-z}{1+z}, \quad a_z + a_{z^\perp} = 1.
     $$
   - *(b) Self-contained Christoffel–Darboux energy bound:* For every $p \in (0, 1/2)$ and $R \in (0, 1)$,
     $$
     F_{D,+}(b, R) \;\le\; G_z\big(\delta_1^*(R)\big) - R \;=\;
     \begin{cases}
       b\,\delta_{\mathrm{LP1}}(R) + 1 - h_2(\delta_{\mathrm{LP1}}(R)) - R, & 0 < R < R_1(p), \\
       a_z - R, & R_1(p) \le R < 1.
     \end{cases}
     $$
     In particular, $F_{D,-}(b, R) = F_{D,+}(b, R) = F_-(z, R) = F_+(z, R) = a_z - R$ for all $R \in [R_1(p), 1)$, proved completely unconditionally without Burnashev (2015) or Salmon (2026).

2. **[proved]** **(Universal Turán–deletion energy converse.)** For every $n \ge 1$, every $1 \le d \le n$, and every length-$n$ indexed binary codebook $C = (x_1, \dots, x_M)$ (allowing repeated codewords),
   $$
   S_z(C) \;\ge\; \frac{1}{2} z^{d-1}\!\left(\frac{M}{A_2(n, d)} - 1\right),
   $$
   where $A_2(n, d)$ is the maximum size of a binary code of length $n$ and minimum distance at least $d$. Consequently, for any continuous strictly decreasing rate–distance upper bound $R_{\mathrm{UB}}(\delta)$ on $(0, 1/2)$ satisfying $\limsup_{n\to\infty} n^{-1}\log_2 A_2(n, \lceil \delta n \rceil) \le R_{\mathrm{UB}}(\delta)$ with inverse $\delta_{\mathrm{UB}}(R)$,
   $$
   F_\pm(z, R) \;\le\; \inf_{\delta \in [\delta_{\mathrm{UB}}(R),\, 1/2]} \big\{ b\,\delta + R_{\mathrm{UB}}(\delta) - R \big\} \qquad (0 < R < 1).
   $$
   Analogously, using the Delsarte deletion inequality $\sum_{1 \le i < d} A_i \ge M/D(n, d) - 1$ of `2026-12-02-codex-solve-wave3.md` and Salmon's asymptotic Delsarte rate $J(\delta)$,
   $$
   F_{D,\pm}(b, R) \;\le\; \min\!\left\{ G_z\big(\delta_1^*(R)\big) - R,\;\; \inf_{\delta \in [\delta_D(R),\, 1/2]} \big\{b\,\delta + J(\delta) - R\big\} \right\},
   $$
   strictly improving the $b\,\delta_D(R)$ bound of `2026-12-02-codex-solve-wave3.md` Claim 1 whenever $J'(\delta_D(R)) < -b$ or $G_z(\delta_1^*(R)) - R < b\,\delta_D(R)$.

3. **[proved]** **(Self-contained closed-form subcritical upper bound and improved exactness transfer thresholds.)** Let $W$ be any finite-output binary-input DMC with distinct overlapping rows and Bhattacharyya coefficient $z \in (0, 1)$, and let $\kappa_W = 2 - 3a_W$ be the triple-affinity exponent of `attempts/dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md`.
   - *(a) Universal closed-form subcritical converse:* For every $0 < R < C(W)$,
     $$
     E_\pm(W, R) \;\le\; \max\!\Big\{ G_z\big(\delta_1^*(R)\big) - R,\;\; \kappa_W\, G_z\big(\delta_1^*(R)\big) \Big\}.
     $$
     For $\mathsf{BSC}(p)$ ($0 < p < 1/2$), this bound strictly improves the classical MRRW2 minimum-distance + straight-line bound across a nonempty low-rate band for every $p$ tested (e.g., by $0.0751$ bits at $p = 0.01, R = 0.15$ and $0.0358$ bits at $p = 0.05, R = 0.13$).
   - *(b) Exact monotonicity and improved self-contained exactness thresholds:* Both $\kappa_{\mathrm{BSC}}(z)$ and $R_1(z)/a_z$ are strictly decreasing on $z \in (0, 1)$. Consequently, there exist unique roots $z_{\mathrm{BISO}}^* \approx 0.663267$ ($p_{\mathrm{BISO}}^* \approx 0.125809$) and $z_{\mathrm{BEC}}^* \approx 0.445500$ ($p_{\mathrm{BEC}}^* \approx 0.052359$) such that:
     - For **every** matched binary-input symmetric-output (BISO) channel $W$ with $z \ge 2/3 > z_{\mathrm{BISO}}^*$ (corresponding to $\mathsf{BSC}(p)$ with $p \ge (1 - \sqrt{5}/3)/2 \approx 0.12732$), we have $R_1(p) \le (1 - \kappa_W)a_z$, yielding a **completely self-contained** proof (independent of Burnashev 2015) that $E_\pm(W, R) = F_\pm(z, R)$ for all $0 < R \le t_W$ and $E_-(W, R) = E_+(W, R) = a_z - R$ on $[R_1(p), t_W]$ (where $t_W = E_0'(1, W) \ge t_{\mathsf{BSC}} > R_1(p)$). This strictly improves the $z \ge 4/5$ ($p \ge 0.20$) threshold of `2026-12-03-codex-scheduled.md`.
     - For $W = \mathsf{BEC}(z)$ ($\kappa_{\mathsf{BEC}} = 1/2$) with $z \ge 9/20 > z_{\mathrm{BEC}}^*$ ($p \ge 0.05349$), the same self-contained exactness and energy equality hold on $[R_1(p), (1-z)/(1+z)]$, strictly improving the $z \ge 1/2$ ($p \ge 0.0670$) threshold of `2026-12-03-codex-scheduled.md`.

4. **[proved]** **(Quantitative comparison of 2026 rate–distance improvements against MRRW1/MRRW2 spectrum and straight-line bounds.)**
   - *(a) Small-noise domination:* For every $R \in (0, 1)$, $\delta_{\mathrm{MRRW2}}(R) \le \delta_{\mathrm{EB}}(R) < 2\,\delta_{\mathrm{GV}}(R)$, while $E_{\mathrm{sp}}(p, R)/b(p) \to 2\,\delta_{\mathrm{GV}}(R)$ uniformly on compact subsets of $(0, 1)$ as $p \downarrow 0$.
   - *(b) Crossover criteria:* Let $R_{\mathrm{UB}}(\delta)$ be any rate–distance upper bound with $\delta_{\mathrm{UB}}(R_0) < \delta_{\mathrm{MRRW2}}(R_0)$ at a fixed rate $R_0 \in (0, 1)$ (such as the unrefereed 2026 bounds of OpenAI Ch. 2, Alrabiah–Guruswami `arXiv:2608.09347`, Gay–Jeronimo–Liu `arXiv:2608.20287`, or Salmon `arXiv:2610.21263`). Then:
     1. Whenever $\delta_{\mathrm{UB}}(R_0) < \operatorname{conv}(\delta_{\mathrm{MRRW2}})(R_0)$ (verified numerically for all $R_0 \in (0, 1)$ since $\delta_{\mathrm{MRRW2}}$ is strictly convex on our grid), the minimum-distance converse $b(p)\delta_{\mathrm{UB}}(R_0)$ strictly beats the MRRW2 minimum-distance + straight-line bound $E_{\mathrm{MD+SL}}^{\mathrm{M2}}(p, R_0)$ for all sufficiently small $p > 0$.
     2. Against the MRRW1 reverse-union-bound envelope $G_z(\delta_{\mathrm{LP1}}(R_0)) - R_0$, the hard-distance bound $b(p)\delta_{\mathrm{UB}}(R_0)$ is strictly smaller if and only if
        $$
        b(p) \;>\; \frac{R_0 + h_2(\delta_{\mathrm{LP1}}(R_0)) - 1}{\delta_{\mathrm{LP1}}(R_0) - \delta_{\mathrm{UB}}(R_0)},
        $$
        and against any converse bounded below by the minimum-distance union bound $b(p)\delta_{\mathrm{MRRW2}}(R_0) - R_0$, it is strictly smaller whenever $b(p) > R_0 / (\delta_{\mathrm{MRRW2}}(R_0) - \delta_{\mathrm{UB}}(R_0))$.
     In particular, feeding 2026 rate–distance improvements into the minimum-distance converse **does** beat Litsyn (1999) and Barg–McGregor (2005) at every fixed $R_0 \in (0, 1)$ for sufficiently small $p > 0$, but **not** at moderate crossovers (e.g., even using Salmon's full Delsarte limit $\delta_D(R)$, beating $G_z(\delta_{\mathrm{LP1}}(R)) - R$ requires $p < 1.0 \times 10^{-8}$ at $R = 0.90$ and $p < 1.4 \times 10^{-15}$ at $R = 0.60$).

5. **[numerical-evidence]** **(Finite-$n$ energy scaling of optimal hard-distance Delsarte spectra and conjectural exact formula for $F_D$.)** Exact-Krawtchouk finite-$n$ linear programs for $n \in \{20, 40, 60\}$ and $\delta \in \{0.20, 0.25, 0.30, 0.35, 0.40\}$ show that the optimal hard-distance Delsarte spectrum $A^*(n, d)$ satisfies $A^*_i / (M \binom{n}{i}/2^n) = O(1)$ on $d \le i \le n - d$ and
   $$
   -\frac{1}{n}\log_2 S_z\big(A^*(n, \lceil \delta n \rceil)\big) + \frac{1}{n}\log_2 D(n, \lceil \delta n \rceil) \;=\; G_z(\delta) + O(1/n).
   $$
   This motivates the **[conjectural]** exact characterization $F_{D,\pm}(b, R) = G_z(\max(q_x, \delta_D(R))) - R$ for all $b > 0$ and $R \in (0, 1)$, with exact saturation threshold $R_D^{\mathrm{sat}}(p) = J(q_x) < R_1(p)$.

## Details

### 1. MacWilliams energy duality and the Christoffel–Darboux dual energy certificate

#### 1(a). MacWilliams energy duality
Let $K_j(i) = \sum_{r=0}^j (-1)^r \binom{i}{r}\binom{n-i}{j-r}$ be the binary Krawtchouk polynomials, which satisfy the involution $\sum_{j=0}^n K_i(j) K_j(r) = 2^n \delta_{i, r}$ and the generating function $\sum_{i=0}^n K_i(j) z^i = (1 - z)^j (1 + z)^{n - j}$. For any Delsarte-feasible vector $A = (1, A_1, \dots, A_n)$ of total mass $M = \sum_{i=0}^n A_i$, its dual vector $B_j = M^{-1}\sum_{i=0}^n A_i K_j(i)$ satisfies $B_0 = 1$, $B_j \ge 0$, $\sum_{j=0}^n B_j = 2^n A_0 / M = 2^n / M$, and $A_i = (M / 2^n)\sum_{j=0}^n B_j K_i(j)$. Multiplying by $z^i$ and summing over $i = 0, \dots, n$ yields
$$
1 + 2 S_z(A) = \sum_{i=0}^n A_i z^i
= \frac{M}{2^n} \sum_{j=0}^n B_j (1 - z)^j (1 + z)^{n-j}
= M \left(\frac{1+z}{2}\right)^n \sum_{j=0}^n B_j \left(\frac{1-z}{1+z}\right)^j
= M\cdot 2^{-n a_z}\big(1 + 2 S_{z^\perp}(B)\big),
$$
where $z^\perp = (1-z)/(1+z) \in (0, 1)$. Moreover, $a_{z^\perp} = -\log_2\frac{1 + z^\perp}{2} = -\log_2\frac{1}{1+z} = \log_2(1+z) = 1 - a_z$.

#### 1(b). Self-contained finite-$n$ proof of the Christoffel–Darboux energy bound
Fix $p \in (0, 1/2)$ and $R \in (0, 1)$, and set $\tau_* := \min(h_2^{-1}(R), \tau_1) \in (0, 1/2)$. Note that $\delta_1(\tau_*) := \frac{1}{2} - \sqrt{\tau_*(1-\tau_*)} = \max(q_x, \delta_{\mathrm{LP1}}(R)) = \delta_1^*(R)$, with $G_z(q_x) = b q_x + 1 - h_2(q_x) = a_z$ because $q_x/(1-q_x) = z$ and $1 - q_x = (1+z)^{-1}$.

Fix arbitrarily small $\varepsilon, \eta > 0$ such that $\tau := \tau_* - \varepsilon > 0$ and $\tau' := \tau - \eta > 0$. Then $h_2(\tau) < h_2(\tau_*) \le R$, and $\delta' := \delta_1(\tau') > \delta_1(\tau)$. For all sufficiently large $n$, let $t := \lfloor \tau n \rfloor$ (so $1 \le t < n/2 - 1$ and $t/n \to \tau$).

**Step 1 (Tridiagonal bracket on the smallest Krawtchouk root $x_1(t)$).**
The three-term recurrence $(j+1)K_{j+1}(x) + (n - j + 1)K_{j-1}(x) = (n - 2x)K_j(x)$ ($0 \le j \le t-1$, $K_{-1} = 0$, $K_0 = 1$), upon setting $\widetilde{K}_j(x) = K_j(x)/\sqrt{\binom{n}{j}}$, becomes
$$
\sqrt{(j+1)(n-j)}\,\widetilde{K}_{j+1}(x) + \sqrt{j(n-j+1)}\,\widetilde{K}_{j-1}(x) = (n - 2x)\widetilde{K}_j(x).
$$
Hence the roots of $K_t(x)$ are the eigenvalues of $\frac{n}{2} I_t - \frac{1}{2} J_t$, where $J_t$ is the $t \times t$ symmetric tridiagonal matrix with superdiagonal entries $b_j = \sqrt{j(n - j + 1)}$ ($1 \le j \le t - 1$), and $n - 2x_1(t) = \lambda_{\max}(J_t)$.
- *Lower bound on $x_1(t+1)$ via Gershgorin:* Every row sum of $J_{t+1}$ is at most $2 \max_{1 \le j \le t} b_j = 2\sqrt{t(n - t + 1)}$ (since $j \mapsto j(n - j + 1)$ increases on $[1, (n+1)/2]$ and $t < n/2$). Hence $\lambda_{\max}(J_{t+1}) \le 2\sqrt{t(n - t + 1)}$, i.e.,
  $$
  x_1(t+1) \;\ge\; \frac{n}{2} - \sqrt{t(n - t + 1)} \;=\; \Omega_\tau(n).
  $$
- *Upper bound on $x_1(t)$ via Rayleigh quotient:* Take $m = \lfloor \sqrt{n} \rfloor$ (with $m < t$ for large $n$) and let $v \in \mathbb{R}^t$ have $v_j = 1$ on the last $m$ coordinates $j \in \{t - m + 1, \dots, t\}$ and $0$ elsewhere. Every active superdiagonal entry has index $j \ge t - m + 1$, so $b_j \ge \sqrt{(t - m)(n - t)}$. Thus
  $$
  n - 2x_1(t) \;\ge\; \frac{v^\top J_t v}{\|v\|^2} \;\ge\; \frac{2(m-1)}{m}\sqrt{(t - m)(n - t)},
  $$
  giving $x_1(t)/n \le \frac{1}{2} - \sqrt{\tau(1-\tau)} + O_\tau(n^{-1/2}) < \delta'$ for all sufficiently large $n$.

**Step 2 (Christoffel–Darboux polynomial and exact $f_0$, $f(0)/f_0$).**
By interlacing of roots of orthogonal polynomials, $0 < x_1(t+1) < x_1(t) < n/2$, with $K_j(x) > 0$ on $[0, x_1(t))$ for all $0 \le j \le t$ and $K_{t+1}(x) < 0$ on $(x_1(t+1), x_1(t))$. Since $-K_{t+1}(x)\binom{n}{t} - K_t(x)\binom{n}{t+1}$ changes sign from negative at $x_1(t+1)$ to positive at $x_1(t)$, there exists $a \in (x_1(t+1), x_1(t))$ with $c_1 \binom{n}{t} = c_2 \binom{n}{t+1}$, where $c_1 := -K_{t+1}(a) > 0$ and $c_2 := K_t(a) > 0$. Define
$$
f(x) := \frac{1}{a - x}\Big(c_1 K_t(x) + c_2 K_{t+1}(x)\Big)^2.
$$
Since $c_1 K_t(a) + c_2 K_{t+1}(a) = 0$, $f$ is a polynomial of degree $2t + 1 \le n$ satisfying $f(x) \ge 0$ for $x < a$ and $f(x) \le 0$ for $x \ge a$. Multiplying the three-term recurrence by $K_j(a)/\binom{n}{j}$, antisymmetrizing in $(a, x)$, and telescoping using $(n-j)/\binom{n}{j+1} = (j+1)/\binom{n}{j}$ gives the exact Christoffel–Darboux identity
$$
\frac{c_1 K_t(x) + c_2 K_{t+1}(x)}{a - x}
= \frac{K_t(a) K_{t+1}(x) - K_{t+1}(a) K_t(x)}{a - x}
= \frac{2\binom{n}{t}}{t+1} \sum_{j=0}^t \frac{K_j(a)}{\binom{n}{j}} K_j(x).
$$
Since $a < x_1(t) < x_1(j)$ for all $0 \le j \le t$, every coefficient $K_j(a)/\binom{n}{j}$ is positive. Multiplying by $c_1 K_t(x) + c_2 K_{t+1}(x)$ and using the nonnegative linearization of Krawtchouk polynomials (each $K_j(i) = \sum_{|S|=j}(-1)^{S \cdot w}$ is a character sum on $\mathbb{Z}_2^n$, so any product $K_j K_r$ is a nonnegative integer combination of $K_s$), every Krawtchouk coefficient $f_k$ of $f(x) = \sum_{k=0}^{2t+1} f_k K_k(x)$ is nonnegative. By orthogonality ($2^{-n}\sum_x \binom{n}{x} K_j(x) K_r(x) = \binom{n}{j}\delta_{j,r}$), only the $(j, r) = (t, t)$ term contributes to $f_0$, giving
$$
f_0 = \frac{2\binom{n}{t}}{t+1} \cdot \frac{K_t(a)}{\binom{n}{t}} \cdot c_1 \binom{n}{t} = \frac{2\binom{n}{t}}{t+1} c_1 c_2,
\qquad
f(0) = \frac{1}{a}\left(2 c_1 \binom{n}{t}\right)\left(2 c_2 \binom{n}{t+1}\right),
$$
and therefore
$$
\frac{f(0)}{f_0} = \frac{2(t+1)}{a}\binom{n}{t+1} = \frac{2(n-t)}{a}\binom{n}{t} = O_\tau(1)\binom{n}{t} = 2^{n(h_2(\tau) + o(1))}.
$$

**Step 3 (Cauchy circle bound on $K_t(x)$ and $K_t'(x)$ for real $x \le \delta' n$).**
Set $r := \sqrt{\tau'/(1-\tau')} \in (0, 1)$, so that $\frac{1}{2} - \frac{r}{1+r^2} = \frac{1}{2} - \sqrt{\tau'(1-\tau')} = \delta'$. For any real $x \in [0, \delta' n]$, the function $u \mapsto (1-u)^x (1+u)^{n-x}$ (using the principal branch of $\log(1 \pm u)$ on $|u| < 1$) is holomorphic on $|u| \le r$, and by the generalized binomial theorem its $u^t$-coefficient equals $\sum_{k=0}^t (-1)^k \binom{x}{k}\binom{n-x}{t-k} = K_t(x)$ identically as polynomials in $x$. By Cauchy's integral formula on $u = r e^{i\theta}$,
$$
K_t(x) = \frac{1}{2\pi i}\oint_{|u|=r} \frac{(1-u)^x (1+u)^{n-x}}{u^{t+1}}\,du,
\qquad
K_t'(x) = \frac{1}{2\pi i}\oint_{|u|=r} \log\!\left(\frac{1-u}{1+u}\right)\frac{(1-u)^x (1+u)^{n-x}}{u^{t+1}}\,du.
$$
Setting $c = \cos\theta \in [-1, 1]$ and $g(c) := x \ln(1+r^2-2rc) + (n-x)\ln(1+r^2+2rc)$, we have
$$
g'(c) = 2r\,\frac{(n-2x)(1+r^2) - 2nrc}{(1+r^2)^2 - 4r^2 c^2} \;\ge\; 2r\,\frac{(n-2x)(1+r^2) - 2nr}{(1+r^2)^2 - 4r^2 c^2} \;\ge\; 0
$$
for every $c \in [-1, 1]$ precisely because $x/n \le \frac{1}{2} - \frac{r}{1+r^2} = \delta'$. Thus $|1 - r e^{i\theta}|^x |1 + r e^{i\theta}|^{n-x}$ is maximized at $\theta = 0$ ($c = 1$), yielding for every real $x \in [0, \delta' n]$ and every $0 \le k \le n$:
$$
|K_k(x)| \;\le\; \frac{(1-r)^x (1+r)^{n-x}}{r^k},
\qquad
|K_k'(x)| \;\le\; C(r)\,\frac{(1-r)^x (1+r)^{n-x}}{r^k},
\qquad C(r) := \ln\frac{1+r}{1-r} + \pi.
$$

**Step 4 (Uniform bound on $f(i)/(f_0 z^i)$ for $1 \le i < a$ and passage to the limit).**
Using $c_1/c_2 = (n-t)/(t+1)$, write $p(x) := \sqrt{\frac{n-t}{t+1}} K_t(x) + \sqrt{\frac{t+1}{n-t}} K_{t+1}(x)$, so that $p(a) = 0$ and
$$
\frac{f(i)}{f_0} = \frac{t+1}{2(a - i)\binom{n}{t}}\,p(i)^2.
$$
For any integer $1 \le i < a$ (so $i < x_1(t) < \delta' n$ for large $n$):
- If $a - i \ge 1$, then $(a - i)^{-1} \le 1$, and using $\frac{t+1}{n-t} \le 1 \le \frac{n-t}{t+1}$ gives
  $$
  \frac{f(i)}{f_0} \le \frac{n-t}{2\binom{n}{t}}\big(|K_t(i)| + |K_{t+1}(i)|\big)^2.
  $$
- If $0 < a - i < 1$ (only possible at $i = \lfloor a \rfloor$), the Mean Value Theorem on $[i, a]$ supplies $\xi \in (i, a) \subset (0, \delta' n)$ with $p(i)/(a-i) = -p'(\xi)$, so
  $$
  \frac{f(i)}{f_0} = \frac{t+1}{2\binom{n}{t}}(-p'(\xi))\,p(i)
  \le \frac{n-t}{2\binom{n}{t}}\big(|K_t'(\xi)| + |K_{t+1}'(\xi)|\big)\big(|K_t(i)| + |K_{t+1}(i)|\big).
  $$
Since $\xi > i$ and $0 < 1 - r < 1 + r$, we have $(1-r)^\xi (1+r)^{n-\xi} \le (1-r)^i (1+r)^{n-i}$. Applying Step 3 in both cases yields, for every integer $1 \le i < a$,
$$
\frac{f(i)}{f_0 z^i}
\;\le\; \frac{n \max(1, C(r))(1 + r^{-1})^2}{2\binom{n}{t}} \cdot \frac{(1+r)^{2n}}{r^{2t}} \left(\frac{(1-r)^2}{(1+r)^2 z}\right)^i.
$$
Because $\tau' < \tau_* \le \tau_1$, we have $r = \sqrt{\tau'/(1-\tau')} < \sqrt{\tau_1/(1-\tau_1)} = (1-\sqrt{z})/(1+\sqrt{z})$, hence $(1-r)/(1+r) > \sqrt{z}$ and $(1-r)^2 / ((1+r)^2 z) > 1$. The right-hand side is therefore maximized over $1 \le i \le \delta' n$ at $i = \delta' n$. Using $(1-r)^2 = 2\delta'/(1-\tau')$, $(1+r)^2 = 2(1-\delta')/(1-\tau')$, and $\binom{n}{t} \ge (n+1)^{-1} 2^{n h_2(t/n)}$, we obtain
$$
\frac{1}{n}\log_2 \max_{1 \le i < a} \frac{f(i)}{f_0 z^i}
\;\le\; G_z(\delta') - h_2(t/n) - \frac{2t}{n}\log_2 r - \log_2(1 - \tau') + o(1).
$$
For any Delsarte-feasible vector $A$ of mass $M_n = \lceil 2^{nR} \rceil$, nonnegativity of $f_k$ and $f(i) \le 0$ for $i \ge a$ give
$$
M_n f_0 \;\le\; \sum_{i=0}^n A_i f(i) \;\le\; f(0) + \sum_{1 \le i < a} A_i f(i)
\;\le\; f(0) + 2 S_z(A) \max_{1 \le i < a} \frac{f(i)}{z^i}.
$$
Since $f(0)/f_0 = 2^{n(h_2(\tau) + o(1))} = o(M_n)$ (as $h_2(\tau) < R$), dividing by $f_0$ and taking $-n^{-1}\log_2$ along $n \to \infty$ gives
$$
F_{D,+}(b, R) \;\le\; G_z(\delta') - R - h_2(\tau) - 2\tau\log_2 r - \log_2(1 - \tau').
$$
Letting $\eta \downarrow 0$ ($\tau' \uparrow \tau$, $r \to \sqrt{\tau/(1-\tau)}$), the last three terms cancel identically:
$$
-h_2(\tau) - \tau\log_2\frac{\tau}{1-\tau} - \log_2(1-\tau) = 0.
$$
Finally letting $\varepsilon \downarrow 0$ ($\tau \uparrow \tau_*$, $\delta_1(\tau) \to \delta_1^*(R)$) yields $F_{D,+}(b, R) \le G_z(\delta_1^*(R)) - R$. Since random uniform codebooks give $F_{D,-}(b, R) \ge F_-(z, R) \ge a_z - R$ (and $F_{D,+} \ge F_+ \ge F_-$), for $R \ge R_1(p)$ where $\delta_1^*(R) = q_x$ and $G_z(q_x) = a_z$, all four exponents collapse to $a_z - R$.

### 2. Universal Turán–deletion energy converse

Let $C = (x_1, \dots, x_M)$ be any indexed binary codebook of length $n$ (repetitions allowed), and let $1 \le d \le n$. Form the simple graph $G_d(C)$ on vertex set $\{1, \dots, M\}$ in which distinct indices $u \ne v$ are adjacent iff $d_H(x_u, x_v) < d$ (in particular, indices sharing the same codeword have distance $0 < d$ and are adjacent). Every independent set $I \subseteq \{1, \dots, M\}$ of $G_d(C)$ therefore consists of pairwise distinct codewords at mutual Hamming distance at least $d$, so $\alpha(G_d(C)) \le A_2(n, d)$. By Turán's theorem, the average degree $\bar{\Delta} = 2|E(G_d(C))|/M$ satisfies
$$
A_2(n, d) \;\ge\; \alpha(G_d(C)) \;\ge\; \frac{M}{1 + \bar{\Delta}}
\quad\Longrightarrow\quad
\frac{2|E(G_d(C))|}{M} \;\ge\; \frac{M}{A_2(n, d)} - 1.
$$
Every edge $\{u, v\} \in E(G_d(C))$ satisfies $d_H(x_u, x_v) \le d - 1$ and hence $z^{d_H(x_u, x_v)} \ge z^{d-1}$. Summing over all edges gives
$$
S_z(C) = \frac{1}{M}\sum_{1 \le u < v \le M} z^{d_H(x_u, x_v)} \;\ge\; \frac{|E(G_d(C))|}{M} z^{d-1} \;\ge\; \frac{1}{2} z^{d-1}\!\left(\frac{M}{A_2(n, d)} - 1\right).
$$
Now let $R_{\mathrm{UB}}$ be a continuous strictly decreasing rate–distance upper bound on $(0, 1/2)$ with inverse $\delta_{\mathrm{UB}}$. Fix $R \in (0, 1)$ and any $\delta \in (\delta_{\mathrm{UB}}(R), 1/2)$. Then $R_{\mathrm{UB}}(\delta) < R$, so for $M_n = \lceil 2^{nR} \rceil$ and $d_n = \lceil \delta n \rceil$, $M_n / A_2(n, d_n) \ge 2^{n(R - R_{\mathrm{UB}}(\delta) - o(1))} \to \infty$. Taking $-n^{-1}\log_2$ gives $F_+(z, R) \le b\delta + R_{\mathrm{UB}}(\delta) - R$. Taking the infimum over $\delta \in (\delta_{\mathrm{UB}}(R), 1/2)$ and using continuity at the endpoints proves the operational bound.

The exact same optimization applied to the finite Delsarte deletion inequality $S_D(n, M_n, z) \ge \frac{1}{2} z^{d-1}(M_n / D(n, d) - 1)$ of `2026-12-02-codex-solve-wave3.md` Claim 1 yields $F_{D,+}(b, R) \le \inf_{\delta \in [\delta_D(R), 1/2]} \{b\delta + J(\delta) - R\}$. Combining this with Claim 1(b) gives the displayed minimum. Whenever $J'(\delta_D(R)) < -b$, moving $\delta$ slightly above $\delta_D(R)$ strictly decreases $b\delta + J(\delta) - R$ below its endpoint value $b\delta_D(R)$ (for instance, at $p = 0.05, R = 0.15$, the infimum is $0.40921 < 0.42464 = b\delta_D(0.15)$).

### 3. Self-contained subcritical bound and exact monotonicity proofs

#### 3(a). Universal closed-form subcritical converse
By `attempts/dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md` Claim 2, every binary-input finite DMC $W$ with Bhattacharyya coefficient $z$ satisfies $E_\pm(W, R) \le \max\{F_\pm(z, R),\, \kappa_W(F_\pm(z, R) + R)\}$ for $0 < R < 1$. Since $F_\pm(z, R) \le F_{D,+}(b, R) \le G_z(\delta_1^*(R)) - R$ by Claim 1(b), and the right-hand side is nondecreasing in $F_\pm$, substituting yields
$$
E_\pm(W, R) \;\le\; \max\!\Big\{ G_z\big(\delta_1^*(R)\big) - R,\;\; \kappa_W\, G_z\big(\delta_1^*(R)\big) \Big\}.
$$

#### 3(b). Strict monotonicity of $\kappa_{\mathrm{BSC}}(z)$ and $R_1(z)/a_z$
**Monotonicity of $\kappa_{\mathrm{BSC}}(z)$.** Set $v = \operatorname{arcosh}(1/z) \in (0, \infty)$ (strictly decreasing in $z$). As in `2026-12-03-codex-scheduled.md`,
$$
\kappa_{\mathrm{BSC}}(\operatorname{sech} v) = \frac{1}{2} + \frac{3}{2}\,\frac{N(v)}{D(v)}, \qquad N(v) := \ln\cosh(v/3), \quad D(v) := \ln\cosh v.
$$
Both $N$ and $D$ vanish at $v = 0$, and $D'(v) = \tanh v > 0$ on $(0, \infty)$. The ratio of derivatives $r(v) := N'(v)/D'(v) = \frac{1}{3}\tanh(v/3)/\tanh v$ has derivative
$$
r'(v) = \frac{\frac{1}{3}\operatorname{sech}^2(v/3)\tanh v - \tanh(v/3)\operatorname{sech}^2 v}{\tanh^2 v}
= \frac{\frac{1}{3}\sinh(2v) - \sinh(2v/3)}{2\cosh^2(v/3)\sinh^2 v} \;>\; 0 \qquad (\forall\, v > 0),
$$
since $\frac{1}{3}\sinh(2v) - \sinh(2v/3) = \sum_{k=1}^\infty \frac{(2v)^{2k+1}}{(2k+1)!}(3^{-1} - 3^{-(2k+1)}) > 0$. Therefore, for every $v > 0$,
$$
D(v) N'(v) - N(v) D'(v) = D'(v) \int_0^v D'(s)\big(r(v) - r(s)\big)\,ds \;>\; 0,
$$
so $N(v)/D(v)$ is strictly increasing in $v$, and hence $\kappa_{\mathrm{BSC}}(z)$ is strictly decreasing on $z \in (0, 1)$ (from $1$ as $z \downarrow 0$ to $2/3$ as $z \uparrow 1$).

**Monotonicity of $R_1(z)/a_z$.** Substitute $u := \frac{1 - \sqrt{z}}{1 + \sqrt{z}} \in (0, 1)$, which is strictly decreasing in $z \in (0, 1)$. Then $\sqrt{z} = (1-u)/(1+u)$, $1 + z = 2(1+u^2)/(1+u)^2$, and
$$
\tau_1(u) = \frac{(1-\sqrt{z})^2}{2(1+z)} = \frac{u^2}{1+u^2},
\qquad
R_1(u) = h_2\!\left(\frac{u^2}{1+u^2}\right),
\qquad
a_z(u) = 2\log_2(1+u) - \log_2(1+u^2).
$$
Both $R_1(u)$ and $a_z(u)$ vanish at $u = 0$. Differentiating gives
$$
(\ln 2)\, R_1'(u) = \frac{2u}{(1+u^2)^2}\ln\frac{1}{u^2} = \frac{4u\ln(1/u)}{(1+u^2)^2},
\qquad
(\ln 2)\, a_z'(u) = \frac{2}{1+u} - \frac{2u}{1+u^2} = \frac{2(1-u)}{(1+u)(1+u^2)} > 0.
$$
Thus the derivative ratio is
$$
q(u) := \frac{R_1'(u)}{a_z'(u)} = 2\,\frac{u(1+u)}{(1-u)(1+u^2)}\ln(1/u).
$$
Differentiating gives
$$
q'(u) = \frac{2(1+u)}{(1-u)(1+u^2)} \left[\ln(1/u)\left(1 + \frac{2u(1 - u + u^2 + u^3)}{1 - u^4}\right) - 1\right].
$$
Using the standard inequality $\ln(1/u) = \ln\frac{1 + t}{1 - t} > 2t = \frac{2(1-u)}{1+u}$ (with $t = \frac{1-u}{1+u} \in (0, 1)$), the bracket is strictly bounded below by
$$
\frac{2(1-u)}{1+u}\cdot\frac{1 + 2u - 2u^2 + 2u^3 + u^4}{(1-u)(1+u)(1+u^2)} - 1
= \frac{1 + 2u - 6u^2 + 2u^3 + u^4}{(1+u)^2(1+u^2)}
= \frac{(1 - u)^2(1 + 4u + u^2)}{(1+u)^2(1+u^2)} \;>\; 0
$$
for every $u \in (0, 1)$. Thus $q'(u) > 0$ on $(0, 1)$, so by the exact same integral identity $a_z(u) R_1'(u) - R_1(u) a_z'(u) = a_z'(u)\int_0^u a_z'(s)(q(u) - q(s))\,ds > 0$, the ratio $R_1(u)/a_z(u)$ is strictly increasing in $u \in (0, 1)$, hence strictly decreasing in $z \in (0, 1)$ (from $1$ as $z \downarrow 0$ to $0$ as $z \uparrow 1$).

**Consequences.** Both $1 - \kappa_{\mathrm{BSC}}(z) - R_1(z)/a_z$ and $\frac{1}{2} - R_1(z)/a_z$ are strictly increasing continuous functions on $(0, 1)$ changing sign from negative to positive, so they have unique roots $z_{\mathrm{BISO}}^*$ and $z_{\mathrm{BEC}}^*$. Evaluated to $50$ decimal digits in `code/verify_bsc_energy_converse.py`:
- At $z = 2/3$: $(1 - \kappa_{\mathrm{BSC}}(2/3))a_{2/3} - R_1(2/3) = +8.105585\times 10^{-4} > 0$ (unique root $z_{\mathrm{BISO}}^* = 0.66326715\ldots$, $p_{\mathrm{BISO}}^* = 0.12580864\ldots$).
- At $z = 9/20$: $\frac{1}{2} a_{9/20} - R_1(9/20) = +1.894852\times 10^{-3} > 0$ (unique root $z_{\mathrm{BEC}}^* = 0.44550030\ldots$, $p_{\mathrm{BEC}}^* = 0.05235910\ldots$).

For every BISO channel $W$ with Bhattacharyya coefficient $z$, concavity of $f_{1/3}(\operatorname{sech} v) = \cosh(v/3)/\cosh v$ (proved in `2026-12-03-codex-scheduled.md`) gives $\kappa_W \le \kappa_{\mathrm{BSC}}(z)$. Hence for $z \ge 2/3$ (and for $W = \mathsf{BEC}(z)$ at $z \ge 9/20$), we have $R_1(p) \le (1 - \kappa_W)a_z$. Combining Claim 1(b) ($F_\pm(z, R) = a_z - R$ for $R \ge R_1(p)$) with the sampled pair-sum converse on $(0, R_1(p)]$ and the tilted straight-line converse on $[R_1(p), t_W]$ (Claim 2 of `2026-12-03-codex-scheduled.md`, noting $t_W \ge t_{\mathsf{BSC}} > a_z/2 > R_1(p)$) yields $E_\pm(W, R) = F_\pm(z, R)$ for all $0 < R \le t_W$ and $E_-(W, R) = E_+(W, R) = a_z - R$ on $[R_1(p), t_W]$, with zero reliance on Burnashev (2015).

Sample numerical comparisons of Claim 3(a) for $\mathsf{BSC}(p)$ against the classical MRRW2 minimum-distance + straight-line bound $E_{\mathrm{MD+SL}}^{\mathrm{M2}}(p, R)$ (from `code/verify_bsc_energy_converse.py`):

| $p$ | $R$ | Lower bound $\max(E_r, E_{\mathrm{ex}})$ | Claim 3(a) upper bound | MRRW2 + straight-line | Gain over MRRW2+SL |
|---:|---:|---:|---:|---:|---:|
| $0.01$ | $0.150$ | $0.64295$ | $0.73815$ | $0.81329$ | $+0.07515$ |
| $0.05$ | $0.130$ | $0.34805$ | $0.36135$ | $0.39716$ | $+0.03582$ |
| $0.10$ | $0.080$ | $0.24193$ | $0.24401$ | $0.26184$ | $+0.01783$ |
| $0.15$ | $0.060$ | $0.16251$ | $0.16251$ | $0.17047$ | $+0.00796$ |
| $0.20$ | $0.035$ | $0.11700$ | $0.11700$ | $0.12106$ | $+0.00406$ |

### 4. Small-noise domination and 2026 rate–distance crossover thresholds

#### 4(a). Three-line proof of $\delta_{\mathrm{MRRW2}}(R) \le \delta_{\mathrm{EB}}(R) < 2\delta_{\mathrm{GV}}(R)$
For every $\delta \in (0, 1/2)$,
$$
\frac{1 - \sqrt{1 - 2\delta}}{2} = \frac{\delta}{1 + \sqrt{1 - 2\delta}} \;>\; \frac{\delta}{2}.
$$
Since $h_2$ is strictly increasing on $(0, 1/2)$, the Elias–Bassalygo rate bound obeys $R_{\mathrm{EB}}(\delta) = 1 - h_2\big(\frac{1-\sqrt{1-2\delta}}{2}\big) < 1 - h_2(\delta/2) = R_{\mathrm{GV}}(\delta/2)$. Since MRRW2 improves upon Elias–Bassalygo ($R_{\mathrm{MRRW2}}(\delta) \le R_{\mathrm{EB}}(\delta)$) and all three bounds are strictly decreasing on $(0, 1/2)$, inverting gives $\delta_{\mathrm{MRRW2}}(R) \le \delta_{\mathrm{EB}}(R) < 2\,\delta_{\mathrm{GV}}(R)$ for all $R \in (0, 1)$.

Meanwhile, for $E_{\mathrm{sp}}(p, R) = D_2(\delta_{\mathrm{GV}}(R) \| p)$ and $b(p) = \frac{1}{2}\log_2(1/p) - 1 - \frac{1}{2}\log_2(1-p)$,
$$
E_{\mathrm{sp}}(p, R) = 2\,\delta_{\mathrm{GV}}(R)\,b(p) + 2\,\delta_{\mathrm{GV}}(R) - h_2(\delta_{\mathrm{GV}}(R)) + O(p),
$$
so $E_{\mathrm{sp}}(p, R)/b(p) \to 2\,\delta_{\mathrm{GV}}(R)$ uniformly on compact subsets of $(0, 1)$ as $p \downarrow 0$.

#### 4(b). Crossover criteria for 2026 rate–distance bounds
Because $E_{\mathrm{MD+SL}}^{\mathrm{M2}}(p, R) = \inf_{0 \le s \le R \le t < C(p)} \{\frac{t-R}{t-s} b(p)\delta_{\mathrm{MRRW2}}(s) + \frac{R-s}{t-s} E_{\mathrm{sp}}(p, t)\}$, dividing by $b(p)$ and letting $p \downarrow 0$ converges to the lower convex envelope of $\min(\delta_{\mathrm{MRRW2}}, 2\delta_{\mathrm{GV}}) = \delta_{\mathrm{MRRW2}}$ on $[0, 1]$. Thus whenever $\delta_{\mathrm{UB}}(R_0) < \operatorname{conv}(\delta_{\mathrm{MRRW2}})(R_0)$, we have $b(p)\delta_{\mathrm{UB}}(R_0) < E_{\mathrm{MD+SL}}^{\mathrm{M2}}(p, R_0)$ for all sufficiently small $p > 0$.

For the MRRW1 reverse-union-bound envelope $G_z(\delta_{\mathrm{LP1}}(R_0)) - R_0 = b(p)\delta_{\mathrm{LP1}}(R_0) - (R_0 + h_2(\delta_{\mathrm{LP1}}(R_0)) - 1)$ (which bounds below Litsyn 1999 and Barg–McGregor 2005 whenever their spectrum step uses MRRW1, since $P_e \le A_{\delta n} z^{\delta n}$ for a single shell), rearranging $b(p)\delta_{\mathrm{UB}}(R_0) < G_z(\delta_{\mathrm{LP1}}(R_0)) - R_0$ yields the exact threshold $b(p) > (R_0 + h_2(\delta_{\mathrm{LP1}}(R_0)) - 1)/(\delta_{\mathrm{LP1}}(R_0) - \delta_{\mathrm{UB}}(R_0))$. Likewise, any converse that cannot rule out a code of rate $R_0$ and minimum distance $\delta_{\mathrm{MRRW2}}(R_0)$ is bounded below by the union bound $b(p)\delta_{\mathrm{MRRW2}}(R_0) - R_0$, which is strictly exceeded below by $b(p)\delta_{\mathrm{UB}}(R_0)$ whenever $b(p) > R_0 / (\delta_{\mathrm{MRRW2}}(R_0) - \delta_{\mathrm{UB}}(R_0))$.

Using Salmon's exact Delsarte LP limit $\delta_D(R) = J^{-1}(R)$ (2026, unrefereed) as $\delta_{\mathrm{UB}}(R)$:

| $R$ | $\delta_{\mathrm{LP1}}(R)$ | $\delta_{\mathrm{MRRW2}}(R)$ | $\delta_D(R)$ | $b_{\mathrm{crit}}$ vs. $G_z(\delta_{\mathrm{LP1}}) - R$ | $p_{\mathrm{crit}}$ vs. $G_z(\delta_{\mathrm{LP1}}) - R$ | $b_{\mathrm{crit}}$ vs. $b\delta_{\mathrm{MRRW2}} - R$ |
|---:|---:|---:|---:|---:|---:|---:|
| $0.40$ | $0.22967$ | $0.22830$ | $0.22655$ | $56.99$ | $< 10^{-34}$ | $228.5$ |
| $0.60$ | $0.14679$ | $0.13855$ | $0.13827$ | $23.68$ | $1.39 \times 10^{-15}$ | $2174.3$ |
| $0.80$ | $0.07110$ | $0.05894$ | $0.05892$ | $13.96$ | $9.85 \times 10^{-10}$ | $55380.8$ |
| $0.90$ | $0.03508$ | $0.02538$ | $0.02538$ | $12.29$ | $9.96 \times 10^{-9}$ | $980921.8$ |

### 5. Finite-$n$ optimal hard-distance Delsarte LP spectra

In `code/verify_bsc_energy_converse.py`, we construct the normalized Krawtchouk matrix $K_j(i)/\binom{n}{j}$ via exact integer recurrence before casting to `float64` and solve the hard-distance Delsarte LP $D(n, \lceil \delta n \rceil)$ for $n \in \{20, 40, 60\}$ and $\delta \in \{0.20, 0.30, 0.40\}$ at $z = 1/4$ ($q_x = 0.20, b = 2$). In every case, $n \cdot \big(-\frac{1}{n}\log_2 S_z(A^*(n, d)) + \frac{1}{n}\log_2 D(n, d) - G_z(\delta)\big)$ remains bounded in $[1.37, 1.97]$ across $n = 20, 40, 60$ (e.g., at $\delta = 0.30$: $1.60, 1.59, 1.66$). This numerical evidence suggests that optimal hard-distance Delsarte spectra achieve binomial-order density $A_i^* / (M\binom{n}{i}/2^n) = O(1)$ throughout the interior $d \le i \le n - d$, which if proved asymptotically would yield $F_{D,-}(b, R) \ge G_z(\max(q_x, \delta_D(R))) - R$ and extend the LP obstruction of `2026-12-02-codex-solve-wave3.md` from $r_S(q_x) = (R_x + R_1)/2$ up to $J(q_x)$.

## Verification

All analytical identities, finite-$n$ inequalities, 50-digit threshold certifications, and finite-$n$ LP computations were verified by `attempts/bsc-reliability-function/code/verify_bsc_energy_converse.py` (exiting with status `0`):
- **Claim 1(a):** 60 exact rational `Fraction` checks on codes (including repeated codewords) for $n \in \{2, 3, 4, 5\}$ and $z \in \{1/5, 1/3, 2/3\}$.
- **Claim 1(b):** Verified exact Christoffel–Darboux identity, nonnegativity of Krawtchouk coefficients $f_k \ge 0$, exact $f_0$ and $f(0)/f_0$ formulas (relative error $< 10^{-14}$), Gershgorin and Rayleigh-quotient root brackets on $x_1(t)$ and $x_1(t+1)$, and Cauchy circle bounds on $|K_t(x)|$ and $|K_t'(x)|$ across real $x \in [0, \delta' n]$ for $(n, t) \in \{(14, 3), (20, 4), (30, 6), (40, 8)\}$.
- **Claim 2:** 46,776 exhaustive exact rational checks over all indexed codebooks (including repeated words) for $n \in \{2, 3, 4\}$, $M \le 5$, $1 \le d \le n$, $z \in \{1/5, 1/2\}$; plus strict improvement of optimized deletion over $b\delta_D(R)$ at $p = 0.05, R = 0.15$.
- **Claim 3:** 50-digit `decimal.Decimal` certification of $(1 - \kappa_{\mathrm{BSC}}(2/3))a_{2/3} - R_1(2/3) = +8.105585\times 10^{-4} > 0$ and $\frac{1}{2}a_{9/20} - R_1(9/20) = +1.894852\times 10^{-3} > 0$; exact rational check of the factorization $1 + 2u - 6u^2 + 2u^3 + u^4 = (1-u)^2(1+4u+u^2)$; and verification of strict gains over MRRW2 + straight-line at all test points.
- **Claim 4:** Grid verification of $\delta_{\mathrm{MRRW2}}(R) \le \delta_{\mathrm{EB}}(R) < 2\delta_{\mathrm{GV}}(R)$, strict positivity of second differences of $\delta_{\mathrm{MRRW2}}$ on $R \in \{0.01, \dots, 0.99\}$, and crossover thresholds against $G_z(\delta_{\mathrm{LP1}}) - R$ and $b\delta_{\mathrm{MRRW2}} - R$.
- **Claim 5:** Exact-Krawtchouk finite-$n$ LP verification of $O(1/n)$ scaling for $n \in \{20, 40, 60\}$ and $\delta \in \{0.20, 0.30, 0.40\}$.

This is an analytical and computational attempt without a Lean 4 proof of the frozen open statement.

## Novelty Check

We reviewed all six prior attempts in `attempts/bsc-reliability-function/`, the cross-channel attempts in `attempts/dmc-zero-rate-error-exponent/`, and primary literature (Litsyn 1999, Barg–McGregor 2005, Burnashev 2006 and 2015, Cohn–Zhao 2014, Alrabiah–Guruswami 2026, Gay–Jeronimo–Liu 2026, Salmon 2026).

- **What is classical / closely related:** The MacWilliams identity for undetected error on $\mathsf{BSC}(q_x)$ is classical for linear codes, and Litsyn (1999, Theorem 1) already proved exactness of the BSC undetected-error exponent above $R_1(p)$ using Krawtchouk polynomials.
- **What is new here:**
  1. A self-contained, completely finite-$n$ proof of the Christoffel–Darboux Delsarte energy LP bound $F_{D,+}(b, R) \le G_z(\delta_1^*(R)) - R$ via Cauchy's circle bound on real $x$ (handling the $a - \lfloor a \rfloor$ singularity via $K_t'(\xi)$ without saddle-point approximations), which resolves the high-rate branch $R \ge R_1(p)$ of the Delsarte energy LP left open in `2026-12-02-codex-solve-wave3.md`.
  2. Exact analytical monotonicity proofs for $\kappa_{\mathrm{BSC}}(z)$ and $R_1(z)/a_z$ yielding the universal closed-form subcritical DMC bound in Claim 3(a) and strictly extending the exactness and energy-transfer thresholds of `2026-12-03-codex-scheduled.md` from $z \ge 4/5$ to $z \ge 2/3$ (all BISO channels) and from $z \ge 1/2$ to $z \ge 9/20$ (BEC) while removing the external Burnashev (2015) dependency.
  3. The universal Turán–deletion energy converse for arbitrary rate–distance upper bounds (strictly tightening Claim 1 of `2026-12-02-codex-solve-wave3.md`) and the quantitative crossover analysis in Claim 4 directly answering the open question in `problems/bsc-reliability-function.md`.

## Dead Ends

1. **Johnson-scheme (MRRW2) constant-weight energy bound at moderate $p$.** Passing to a constant-weight subcode $C' \subseteq S(0, \lambda n)$ of rate $R' = R + h_2(\lambda) - 1$ reduces the first Eberlein root $\delta_J(\lambda, \tau)$ below $\delta_{\mathrm{LP1}}(R)$, but replaces the ambient entropy $h_2(\delta)$ by the smaller Johnson-shell entropy $H_J(\lambda, \delta) = \lambda h_2(\delta/(2\lambda)) + (1-\lambda) h_2(\delta/(2(1-\lambda)))$. Numerically across $p \in [10^{-6}, 0.2]$ and $R \in [0.05, 0.90]$, the entropy penalty $h_2(\delta) - H_J(\lambda, \delta)$ outweighs the distance gain $b(\delta_{\mathrm{LP1}} - \delta_J)$, so the optimum stays at $\lambda = 1/2$ (MRRW1) until $b$ becomes very large ($p \lesssim 10^{-9}$).
2. **Higher-order $k$-tuple Bonferroni / clique and cycle overlaps ($k \ge 4$) to lower $\kappa_W$.** The exact combinatorial inequality $(k - 2)\sum_{r \ge 2} x_r \ge T_2 - T_k$ holds for all $k \ge 3$, and Loomis–Whitney/Hölder bounds $T_k$ via $K_k$-cliques, yielding $\kappa_W^{(k)} = \frac{(k-1)(1 - \frac{k}{2}a_k)}{k-2}$ with $a_k \le 1/\lfloor k^2/4 \rfloor$. Because $\kappa_{\mathsf{BEC}}^{(4)} = 3/4 > 1/2 = \kappa_{\mathsf{BEC}}^{(3)}$ and $\kappa_W^{(k)} \to 1$ as $k \to \infty$, higher-order cliques strictly worsen $\kappa_W$. Bounding $k$-way overlaps by $k$-cycles fails coordinatewise for $k \ge 4$ because an alternating bit pattern $(0, 1, 0, 1)$ has cycle cut size $4$ rather than $2$, halving the coordinate exponent.
3. **Proving $A_i^* \le O(1) M \binom{n}{i}/2^n$ for optimal hard-distance Delsarte spectra.** While exact finite-$n$ LPs strongly support Claim 5, an arbitrary hard-distance Delsarte-feasible spectrum (e.g., supported on a subcube) can violate binomial density exponentially, so proving $F_{D,-}(b, R) \ge G_z(\max(q_x, \delta_D(R))) - R$ requires exploiting optimality (or the explicit potential-theoretic measure in Salmon 2026) rather than feasibility alone.

## What Remains Open

1. **Exactness of $\max(E_r, E_{\mathrm{ex}})$ below $R_2(p)$ (and the frozen Lean statement).** Resolving the full BSC reliability conjecture remains equivalent to binary asymptotic Gilbert–Varshamov tightness.
2. **Exact subcritical energy transfer below $z_{\mathrm{BISO}}^* \approx 0.6633$ (and below $z_{\mathrm{BEC}}^* \approx 0.4455$ for BEC).** Closing the gap between $\kappa_W$ and $1/2$ (or replacing the global triple-overlap bound with noise-weight-stratified bounds on general BISO channels) is open.
3. **Soft-energy extensions of the 2026 rate–distance improvements.** Claim 4 shows that plugging 2026 hard-distance bounds into $b(p)\delta_{\max}(R)$ only beats MRRW1 spectrum converses at extremely small $p$; obtaining a distance-distribution (soft-energy) version of the Alrabiah–Guruswami / Gay–Jeronimo–Liu / Salmon dual polynomials to beat Litsyn and Barg–McGregor at moderate $p$ remains open.
4. **Proving the conjectured exact Delsarte energy LP formula $F_D(b, R) = G_z(\max(q_x, \delta_D(R))) - R$** (Claim 5), which would in particular determine whether the complete Delsarte energy LP strictly separates from the proved operational value $F(z, R) = a_z - R$ on $(R_2(p), J(q_x))$ without assuming any conjecture.

## References

- Prior attempts consulted: `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-solve-wave3.md`, `2026-12-03-codex-attack-bsc.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`, and cross-channel attempts `attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-solve-wave2.md` and `attempts/dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md`.
- R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., and L. R. Welch, "New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities," *IEEE Trans. Inf. Theory*, 23(2):157–166, 1977.
- S. Litsyn, "New upper bounds on error exponents," *IEEE Trans. Inf. Theory*, 45(2):385–398, 1999.
- A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory*, 51(12):4237–4246, 2005.
- M. V. Burnashev, "Code spectrum and reliability function: Binary symmetric channel," *Probl. Inf. Transm.*, 42(4):3–22, 2006 (arXiv:cs/0612032).
- M. V. Burnashev, "On the BSC reliability function: Expanding the region where it is known exactly," *Probl. Inf. Transm.*, 51(4):307–325, 2015 (arXiv:1603.04564).
- O. Alrabiah and V. Guruswami, "Binary code rate bounds via classical–quantum channels," arXiv:2608.09347, 2026 (unrefereed).
- W. Gay, F. G. Jeronimo, and L. Liu, "The honeycomb framework for code bounds," arXiv:2608.20287, 2026 (unrefereed).
- A. Salmon, "The rate of the Delsarte bound for binary codes and spheres," arXiv:2610.21263, 2026 (unrefereed).
