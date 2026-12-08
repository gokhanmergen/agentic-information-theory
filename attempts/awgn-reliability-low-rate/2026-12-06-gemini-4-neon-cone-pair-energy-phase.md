---
problem: awgn-reliability-low-rate
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish a sharp radial/cone-conditioned analysis of the spherical Gaussian pair-energy representation $G^\pm(R, P)$ of the AWGN reliability function $F^\pm(R, P)$, together with its complete high-rate phase determination. First, conditioning the Gaussian noise on its radial component and transverse norm turns pairwise halfspace error events in each angular shell into spherical caps on $S^{n-1}$ whose overlap penalty strictly dominates all prior Euclidean two-competitor bounds and **saturates at the universal constant $F = 2$ nats**: whenever $F^\pm(R, P) \ge 2$ (for any $R, P > 0$), the competitor caps at the single-pair saddle-point cone angle are strictly pairwise disjoint across every shell, giving $G^\pm(R, P) = F^\pm(R, P)$ directly by additivity. On Gallager's expurgated branch $0 < R \le R_x(P)$, this certifies $G^\pm = F^\pm$ across the entire branch up to $P \le 2.44088$ (improving on $1.58371$ and $1.92763$) and reduces the uncertified width $R_x(P) - R_{\mathrm{cert}}(P)$ from $\frac{1}{2}\ln\ln P \to \infty$ to a uniform constant below $\ln 2 \approx 0.69315$ nats for all $P > 0$. Second, exact subcode averaging proves that $R \mapsto G^\pm(R, P) + R$ is nonincreasing, which combines with the sphere-packing converse and random coding to determine $G^-(R, P) = G^+(R, P) = R_0(P) - R$ identically for all $R \ge R_{\mathrm{crit}}(P)$, establishing $R_{\mathrm{crit}}(P)$ as a sharp upper phase boundary beyond which $G^\pm(R, P) < F^\pm(R, P)$ strictly everywhere up to capacity.

## Approach

Earlier attempts showed that resolving the frozen conjecture `InfoTheory.Problems.AwgnReliabilityLowRate.Statement` across all $P > 0$ is equivalent to sharpness of the Shannon–Chabauty–Wyner spherical-packing exponent (`2026-12-02-codex-scheduled.md`), and introduced the spherical Gaussian pair-energy exponent $G^\pm(R, P)$ as an intermediate variational object (`2026-12-03-codex-attack-awgn-reliability.md`, `2026-12-06-codex-scheduled.md`). Both prior pair-energy proofs bounded the overlap of two competitor halfspaces in $\mathbb{R}^n$ *after* integrating over all radial and angular noise realizations, yielding linear-in-$R$ exactness thresholds $F^\pm \ge 4R$ and $F^\pm \ge (1+\sqrt{5})R$ that diverge as $R \to \infty$ and therefore break down at every fixed offset below $R_x(P)$ at high SNR.

Here we attack the geometry *before* integrating out the cone angle. Lifting any power-ball code in $\mathbb{R}^n$ to the sphere of radius $\sqrt{nP}$ in $\mathbb{R}^{n+1}$ cannot increase ML error (proved in one line via the projected decoder), and decomposing the noise around a transmitted unit vector $v_i \in S^n$ into $(Y_\parallel, \|Y_\perp\|, \omega)$ with $\omega \sim \mathrm{Unif}(S^{n-1})$ independent of $(Y_\parallel, \|Y_\perp\|)$ reduces each thin angular shell to spherical caps on $S^{n-1}$. Evaluating the exact two-cap lens volume on a thin $(Y_\parallel, \|Y_\perp\|)$ rectangle centered at the single-pair saddle point produces an exponential overlap penalty $-\frac{1}{2}\ln(1 - \mu)$ that diverges to $+\infty$ (exact cap disjointness) once $\mu \ge 1$, which holds uniformly for all shells whenever $F \ge 2$. In the complementary high-rate regime, averaging $S(C_I)$ over uniformly random subcodes $C_I$ of size $M_1$ inside an optimal code of size $M_2$ proves monotonicity of $G^\pm(R, P) + R$, pinning $G^\pm(R, P)$ down to the Gallager cutoff line $R_0(P) - R$ for all $R \ge R_{\mathrm{crit}}(P)$.

### Notation and conventions

We follow the exact conventions of `problems/awgn-reliability-low-rate.md` and `lean/InfoTheory/Problems/AwgnReliabilityLowRate.lean`: unit noise variance, nats, per-codeword power constraint $\sum_{j=1}^n x_j(m)^2 \le nP$ for $P > 0$, message count $M_n(R) = \lceil e^{nR} \rceil$ for $R > 0$, optimal average error $P_e^*(n, M, P)$, and
$$F_n(R, P) = -\frac{1}{n}\ln P_e^*(n, M_n(R), P), \qquad F^-(R, P) = \liminf_{n\to\infty} F_n(R, P), \qquad F^+(R, P) = \limsup_{n\to\infty} F_n(R, P).$$
For an indexed spherical codebook $C = (x_1, \dots, x_M)$ on $S^{n-1}(\sqrt{nP}) = \{x \in \mathbb{R}^n : \|x\|^2 = nP\}$, define
$$S(C) = \frac{1}{M}\sum_{i=1}^M \sum_{j \ne i} \exp\!\left(-\frac{\|x_i - x_j\|^2}{8}\right), \qquad S_{\min}(n, M, P) = \inf_{C \subset S^{n-1}(\sqrt{nP})} S(C),$$
and $G_n(R, P) = -\frac{1}{n}\ln S_{\min}(n, M_n(R), P)$, with $G^-(R, P) = \liminf_{n\to\infty} G_n(R, P)$ and $G^+(R, P) = \limsup_{n\to\infty} G_n(R, P)$. Let $R_x(P) = \frac{1}{2}\ln\!\big(\frac{1}{2} + \frac{1}{2}\sqrt{1 + P^2/4}\big)$, $R_{\mathrm{crit}}(P) = \frac{1}{2}\ln\!\big(\frac{1}{2} + \frac{P}{4} + \frac{1}{2}\sqrt{1 + P^2/4}\big)$, $C(P) = \frac{1}{2}\ln(1+P)$, $E_{\mathrm{ex}}(R, P) = \frac{P}{4}(1 - \sqrt{1 - e^{-2R}})$, and Shannon's sphere-packing exponent $E_{\mathrm{sp}}(R, P) = \frac{P}{2} - \frac{1}{2}\sqrt{P}\,G(\theta)\cos\theta - \ln(G(\theta)\sin\theta)$, where $\sin\theta = e^{-R}$ and $G(\theta) = \frac{1}{2}(\sqrt{P}\cos\theta + \sqrt{P\cos^2\theta + 4})$.

## Claims

1. **[proved]** *(Cone-conditioned pair-energy representation and universal saturation at $F = 2$.)* Let $P > 0$, $R > 0$, and $\pm \in \{-, +\}$. For $F \in [0, P/4]$, define
   $$s_{\max}(F, R, P) := \begin{cases} \dfrac{4(F+R)}{P}\!\left(2 - \dfrac{4(F+R)}{P}\right) & \text{if } 4(F+R) \le P, \\ 1 & \text{if } 4(F+R) > P, \end{cases} \qquad \mu_P(F, R) := \frac{F \cdot s_{\max}(F, R, P)}{2 s_{\max}(F, R, P) - 4F/P},$$
   with the convention $\mu_P(0, R) = 0$, and define the spherical-curvature penalty $\psi_P(F, R)$ and universal power-independent penalty $\psi(F, R)$ by
   $$\psi_P(F, R) := \begin{cases} -\dfrac{1}{2}\ln\big(1 - \mu_P(F, R)\big) & \text{if } \mu_P(F, R) < 1, \\ +\infty & \text{if } \mu_P(F, R) \ge 1, \end{cases} \qquad \psi(F, R) := \begin{cases} -\dfrac{1}{2}\ln\!\left(1 - \dfrac{2F(F+R)}{3F+4R}\right) & \text{if } \dfrac{2F(F+R)}{3F+4R} < 1, \\ +\infty & \text{otherwise.} \end{cases}$$
   Then $0 \le F^\pm(R, P) \le P/4$, $\psi_P(F, R) \ge \psi(F, R) > \frac{F(F+R)}{3F+4R} > \frac{F}{4}$ for all $F \in (0, P/4]$ (with $\psi_P > \psi$ strictly whenever $\mu_P < 1$), and
   $$G^\pm(R, P) \le F^\pm(R, P) \le G^\pm(R, P) + \big(R - \psi_P(F^\pm(R, P), R)\big)_+ \le G^\pm(R, P) + \big(R - \psi(F^\pm(R, P), R)\big)_+.$$
   In particular, $G^\pm(R, P) = F^\pm(R, P)$ whenever $\psi_P(F^\pm(R, P), R) \ge R$, and unconditionally whenever
   $$F^\pm(R, P) \ge F_*(R) := \frac{3\eta - 2R + \sqrt{(3\eta - 2R)^2 + 32 R \eta}}{4}, \qquad \eta := 1 - e^{-2R},$$
   where $F_*(R) < \min\!\big((1+\sqrt{5})R,\, 2\big)$ strictly for every $R > 0$. In particular, **$F^\pm(R, P) \ge 2$ implies $G^\pm(R, P) = F^\pm(R, P)$ for all $R, P > 0$**.

2. **[proved]** *(Unconditional coverage of Gallager's expurgated branch and power-scaling consequences.)* For every $P > 0$, let $R_{\mathrm{cert}}(P) \in (0, R_x(P)]$ be the largest rate in $(0, R_x(P)]$ such that $\psi_P(E_{\mathrm{ex}}(R, P), R) \ge R$ for all $R \in (0, R_{\mathrm{cert}}(P)]$. Then $G^\pm(R, P) = F^\pm(R, P)$ holds unconditionally for all $R \in (0, R_{\mathrm{cert}}(P)]$, with:
   - $R_{\mathrm{cert}}(P) = R_x(P)$ (entire expurgated branch certified) for all $0 < P \le P_{\mathrm{cone}} \approx 2.440878$ (and $P \le 2.109396$ under the power-independent criterion $E_{\mathrm{ex}} \ge F_*$);
   - $0 \le R_x(P) - R_{\mathrm{cert}}(P) < \ln 2 \approx 0.693147$ nats for **every** $P > 0$, with $\lim_{P\to\infty}(R_x(P) - R_{\mathrm{cert}}(P)) = \ln 2$;
   - for every $P_2 \ge P_1 > 0$ and every $R > 0$ satisfying $\psi_{P_1}(F^\pm(R, P_1), R) \ge R$ (in particular, all $R \in (0, R_{\mathrm{cert}}(P_1)]$ or any $(R, P_1)$ with $F^\pm(R, P_1) \ge 2$), the two-sided power-scaling sandwich $0 \le \frac{F^\pm(R, P_2)}{P_2} - \frac{F^\pm(R, P_1)}{P_1} \le R\left(\frac{1}{P_1} - \frac{1}{P_2}\right)$ holds.

3. **[proved]** *(Exact subcode-averaging monotonicity and positive-definite kernel converse.)* For every $n \ge 2$, $P > 0$, and integers $2 \le M_1 \le M_2$,
   $$\frac{S_{\min}(n, M_1, P)}{M_1 - 1} \le \frac{S_{\min}(n, M_2, P)}{M_2 - 1}.$$
   Consequently, for every $P > 0$, $0 < R_1 \le R_2$, and $\pm \in \{-, +\}$,
   $$G^\pm(R_1, P) + R_1 \ge G^\pm(R_2, P) + R_2.$$
   Independently, for every $n \ge 2$, $M \ge 2$, $P > 0$, and every spherical code $C \subset S^{n-1}(\sqrt{nP})$ of size $M$,
   $$S(C) \ge M \, \mathbb{E}\!\left[e^{-\frac{nP}{4}(1 - T)}\right] - 1,$$
   where $T = \langle U, V \rangle$ for independent uniform unit vectors $U, V \in S^{n-1}$.

4. **[proved]** *(Complete high-rate determination of $G^\pm$, sharp phase boundary at $R_{\mathrm{crit}}(P)$, and low-rate slope bound.)* Define Gallager's cutoff rate
   $$R_0(P) := \inf_{t \in (-1, 1)} \left\{ \frac{P}{4}(1 - t) - \frac{1}{2}\ln(1 - t^2) \right\}.$$
   Then:
   - *(Four-way algebraic identity.)* For every $P > 0$, setting $S = \sqrt{1 + P^2/4}$,
     $$R_0(P) = E_{\mathrm{ex}}(R_x(P), P) + R_x(P) = E_{\mathrm{sp}}(R_{\mathrm{crit}}(P), P) + R_{\mathrm{crit}}(P) = \frac{1}{2}\ln\!\left(\frac{1 + S}{2}\right) + \frac{P}{4} - \frac{S - 1}{2}.$$
   - *(Exact high-rate pair-energy exponent and phase separation.)* For every $P > 0$ and every $R \ge R_{\mathrm{crit}}(P)$,
     $$G^-(R, P) = G^+(R, P) = R_0(P) - R.$$
     In particular, $G^-(R, P) = G^+(R, P) = F^-(R, P) = F^+(R, P) = E_r(R, P)$ at $R = R_{\mathrm{crit}}(P)$ (and throughout any interval below $R_{\mathrm{crit}}(P)$ where $F^+ = E_r$, such as Barg–McGregor's interval), whereas for **every** $R \in (R_{\mathrm{crit}}(P), C(P))$,
     $$G^\pm(R, P) = R_0(P) - R < E_{\mathrm{sp}}(R, P) = F^\pm(R, P) \quad \text{strictly},$$
     with $G^\pm(R_0(P), P) = 0$ and $G^\pm(R, P) < 0$ for all $R > R_0(P)$.
   - *(Slope $\le -1$ in the pair-energy regime.)* For every $P > 0$ and every $0 < R_1 < R_2$ such that $G^\pm(R_2, P) = F^\pm(R_2, P)$ (in particular, whenever $\psi_P(F^\pm(R_2, P), R_2) \ge R_2$, $F^\pm(R_2, P) \ge 2$, or $R_2 = R_{\mathrm{crit}}(P)$),
     $$F^\pm(R_1, P) - F^\pm(R_2, P) \ge R_2 - R_1.$$

## Details

### Proof of Claim 1

The lower bound $G^\pm(R, P) \le F^\pm(R, P)$ follows directly from the union bound: for any spherical code $C \subset S^{n-1}(\sqrt{nP})$ of size $M_n(R)$ with nearest-neighbor decoding (measurable with a fixed tie rule), $P_e^*(n, M_n(R), P) \le P_e(C) \le \frac{1}{M_n}\sum_{i}\sum_{j\ne i} Q(\|x_i - x_j\|/2) \le S(C)$ using $Q(t) \le e^{-t^2/2}$ for $t \ge 0$; taking the infimum over $C$ gives $G_n(R, P) \le F_n(R, P)$ for every $n$. Note also that $S(C) \le M_n - 1 < e^{nR}$ for every spherical code, so $G_n(R, P) \ge -R$ and hence $G^\pm(R, P) \ge -R$.

For the converse bound, fix $P > 0$ and $R > 0$. If $F^\pm(R, P) = 0$, then $\psi_P(0, R) = 0$ and the desired inequality $0 \le G^\pm(R, P) + R$ holds immediately from $G^\pm \ge -R$. Assume therefore that we work along a sequence of blocklengths $n$ (all sufficiently large $n$ for $F^- > 0$, or a subsequence with $F_n \to F^+$ for $F^+ > 0$) satisfying $F_n := F_n(R, P) \ge \eta > 0$ for a fixed constant $\eta > 0$.

**Step 1 (One-line spherical lift, expurgation, and minimum distance).**
For $M_n \ge 2$ and any power-ball code $C = (x_1, \dots, x_{M_n}) \subset B_n(\sqrt{nP})$, any two codewords satisfy $\|x_i - x_j\| \le 2\sqrt{nP}$, so binary Gaussian testing gives $P_e(C) \ge \frac{2}{M_n} Q(\sqrt{nP}) > 0$. Hence $P_e^*(n, M_n, P) > 0$, and there exists a code $C \subset B_n(\sqrt{nP})$ with measurable decoder $\phi : \mathbb{R}^n \to \{1, \dots, M_n\}$ achieving $P_e(C, \phi) \le 2 P_e^*(n, M_n, P) = 2 e^{-n F_n}$.

Lift $C$ to a spherical code $\tilde{C} = (\tilde{x}_1, \dots, \tilde{x}_{M_n}) \subset S^n(\sqrt{nP}) \subset \mathbb{R}^{n+1}$ by setting $\tilde{x}_i = (x_i, \sqrt{nP - \|x_i\|^2})$. Define the measurable decoder $\tilde{\phi}(y_1, \dots, y_n, y_{n+1}) := \phi(y_1, \dots, y_n)$ on $\mathbb{R}^{n+1}$. Because the $(n+1)$-st noise coordinate $Z_{n+1} \sim \mathcal{N}(0, 1)$ is independent of $(Z_1, \dots, Z_n)$ and unused by $\tilde{\phi}$, we have $P_e^{\mathrm{ML}}(\tilde{C}) \le P_e(\tilde{C}, \tilde{\phi}) = P_e(C, \phi) \le 2 e^{-n F_n}$.

By Markov's inequality, at least $L := \lceil M_n/2 \rceil$ messages form a subcode $\tilde{C}' \subset \tilde{C}$ whose conditional ML errors under $\tilde{C}$ satisfy $p_i(\tilde{C}) \le 4 e^{-n F_n}$. Deleting the remaining codewords only enlarges each Voronoi cell, so the conditional ML errors under $\tilde{C}'$ satisfy $p_i := p_i(\tilde{C}') \le 4 e^{-n F_n}$ for all $i \in \tilde{C}'$. For any two distinct $i, j \in \tilde{C}'$, collapsing the ML decoder to a binary test between $i$ and $j$ yields $8 e^{-n F_n} \ge p_i + p_j \ge 2 Q(\|\tilde{x}_i - \tilde{x}_j\|/2)$. Integrating the standard normal density on $[t, t + 1/(1+t)]$ gives $Q(t) \ge \frac{e^{-3/2}}{\sqrt{2\pi}(1+t)} e^{-t^2/2}$ for all $t \ge 0$; since $\|\tilde{x}_i - \tilde{x}_j\|/2 \le \sqrt{nP}$, the minimum squared distance $\Delta := \min_{i \ne j \in \tilde{C}'} \|\tilde{x}_i - \tilde{x}_j\|^2$ satisfies
$$\Delta \ge 8 n F_n - 8 \ln\!\big(4\sqrt{2\pi}\, e^{3/2} (1 + \sqrt{nP})\big) = 8 n F_n - O_P(\ln(n+1)).$$
For sufficiently large $n$ (since $F_n \ge \eta > 0$), $\Delta > 0$, so all codewords in $\tilde{C}'$ are distinct and ML tie boundaries have Lebesgue measure zero. Write $v_i = \tilde{x}_i / \sqrt{nP} \in S^n$, $d_n := \frac{\Delta}{2nP} = 1 - \cos\theta_{\min}$, and $\tilde{F}_n := \frac{P}{4} d_n = F_n - O_P(\frac{\ln(n+1)}{n}) \ge \eta/2$.

We also verify $d_n < 1$ (equivalently $\theta_{\min} \in (0, \pi/2)$ and $F_n \le P/4 + O_P(\frac{\ln(n+1)}{n})$) for all large $n$. By induction on dimension $m \ge 1$, any set of unit vectors in $S^{m-1}$ with all pairwise inner products $\le 0$ has cardinality at most $2m$: for $m = 1$ this is immediate; for $m \ge 2$, fix $v_1$; if $-v_1$ is present, every other vector is orthogonal to $v_1$ and lies in $S^{m-2}$ (at most $2 + 2(m-1) = 2m$ vectors); if $-v_1$ is absent, writing $v_i = -c_i v_1 + s_i w_i$ with $c_i \ge 0, s_i > 0, w_i \in S^{m-2}$ gives $0 \ge \langle v_i, v_j \rangle = c_i c_j + s_i s_j \langle w_i, w_j \rangle \implies \langle w_i, w_j \rangle \le 0$ for all $i \ne j \ge 2$ (hence $w_i$ are distinct and at most $2(m-1)$ in number, giving $\le 2m - 1$ vectors). Since $L = \lceil M_n/2 \rceil > 2(n+1)$ for all sufficiently large $n$ (as $R > 0$), some pair in $\tilde{C}'$ has strictly positive inner product, so $d_n < 1$ and $F^\pm(R, P) \le P/4$.

**Step 2 (Shell truncation and antipodal cap elimination).**
Fix any $i \in \tilde{C}'$ and write $\theta_j = \arccos\langle v_i, v_j \rangle \in [\theta_{\min}, \pi]$ for $j \in \tilde{C}' \setminus \{i\}$.
1. *Distant competitors:* Every $j$ with $\frac{P}{4}(1 - \cos\theta_j) > F_n + R$ contributes at most $e^{-n(F_n + R)}$ to the $i$-th row of $S(\tilde{C}')$; since there are at most $M_n - 1 < e^{nR}$ competitors, their total contribution is at most $e^{-n F_n}$.
2. *Antipodal cap:* If two distinct $j, \ell$ both satisfy $\theta_j, \theta_\ell > \pi - \frac{1}{2}\theta_{\min}$, then $\angle(v_j, -v_i) < \frac{1}{2}\theta_{\min}$ and $\angle(v_\ell, -v_i) < \frac{1}{2}\theta_{\min}$, so by the spherical triangle inequality $\angle(v_j, v_\ell) < \theta_{\min}$, contradicting the definition of $\theta_{\min}$. Hence at most one competitor lies in $\{\theta_j > \pi - \frac{1}{2}\theta_{\min}\}$, contributing at most $e^{-\Delta/8} = e^{-n \tilde{F}_n}$ to the row sum.

All remaining competitors have angles in the compact interval
$$\Theta_n := \left[\theta_{\min}, \; \min\!\left(\pi - \frac{1}{2}\theta_{\min}, \; \arccos\!\left(\max\!\left(-1, \; 1 - \frac{4(F_n + R)}{P}\right)\right)\right)\right].$$
Since $\tilde{F}_n \ge \eta/2$ and $d_n < 1$, we have $\theta_{\min} \ge \theta_0(P, \eta) > 0$, so $\sin\theta \ge \sin(\theta_0/2) > 0$ uniformly on $\Theta_n$. Partition $\Theta_n$ into $K_n \le \lceil \pi n \rceil$ intervals $I_k = [\theta_k, \theta_k + 1/n]$ (the last possibly shorter), and let $J_k = \{j \in \tilde{C}' \setminus \{i\} : \theta_j \in I_k\}$.

**Step 3 (Radial/cone decomposition and $(Y_\parallel, \rho)$ rectangle).**
Fix a nonempty shell $J_k$ with $N_k := |J_k| \ge 1$ and anchor angle $\theta_k \in \Theta_n$. Write $Y = \tilde{x}_i + Z = Y_\parallel v_i + Y_\perp$ with $Z \sim \mathcal{N}(0, I_{n+1})$, where $Y_\parallel \sim \mathcal{N}(\sqrt{nP}, 1)$ and $Y_\perp \sim \mathcal{N}(0, I_n)$ in $v_i^\perp \cong \mathbb{R}^n$ are independent. Set $\rho = \|Y_\perp\|$ (so $\rho^2 \sim \chi^2_n$) and $\omega = Y_\perp / \rho \sim \mathrm{Unif}(S^{n-1})$, independent of $(Y_\parallel, \rho)$. For each $j \in J_k$, write $v_j = \cos\theta_j\, v_i + \sin\theta_j\, u_j$ with $u_j \in S^{n-1} \subset v_i^\perp$. Competitor $j$ beats $i$ precisely on the event
$$B_j = \big\{ \langle Y, v_j \rangle \ge \langle Y, v_i \rangle \big\} = \left\{ \langle \omega, u_j \rangle \ge \tan\!\left(\frac{\theta_j}{2}\right) \frac{Y_\parallel}{\rho} \right\}.$$
Choose the single-pair saddle-point parameters for $\theta_k$:
$$y_0 := \sqrt{P}\cos^2\!\left(\frac{\theta_k}{2}\right), \qquad \rho_0 := \sqrt{1 + \frac{P}{4}\sin^2\theta_k},$$
and define the event $\mathcal{A}_k := \{ Y_\parallel \in [\sqrt{n}\, y_0 - n^{-1/2}, \; \sqrt{n}\, y_0], \; \rho \in [\sqrt{n}\,\rho_0, \; \sqrt{n}\,\rho_0 + n^{-1/2}] \}$.

Let us verify the exact exponent of $\Pr(\mathcal{A}_k)$:
- On $I_1 = [\sqrt{n}y_0 - n^{-1/2}, \sqrt{n}y_0]$, since $0 \le y_0 \le \sqrt{P}$, we have $0 \le \sqrt{nP} - Y_\parallel \le \sqrt{n}(\sqrt{P} - y_0) + n^{-1/2}$, so $(\sqrt{nP} - Y_\parallel)^2/2 \le n(y_0 - \sqrt{P})^2/2 + \sqrt{P} + 1/2$, giving
  $$\Pr(Y_\parallel \in I_1) \ge \frac{e^{-\sqrt{P}-1/2}}{\sqrt{2\pi n}} \exp\!\left(-n \frac{(y_0 - \sqrt{P})^2}{2}\right).$$
- For $W = \rho^2 \sim \chi^2_n$, its density is $f_W(w) = \frac{w^{n/2 - 1} e^{-w/2}}{2^{n/2}\Gamma(n/2)}$. On $W \in [n\rho_0^2, n\rho_0^2 + 2\rho_0 + n^{-1}]$ (length $\ge 2\rho_0$), Stirling's upper bound $\Gamma(n/2) \le \sqrt{2\pi}(n/2)^{(n-1)/2} e^{-n/2 + 1/(6n)}$ (valid for $n \ge 2$) together with $\rho_0 \in [1, \sqrt{1 + P/4}]$ yields
  $$\Pr\!\big(\rho \in [\sqrt{n}\rho_0, \sqrt{n}\rho_0 + n^{-1/2}]\big) \ge c_1(P)\, n^{-1/2} \exp\!\left(-n \frac{\rho_0^2 - 1 - \ln(\rho_0^2)}{2}\right).$$
- Summing the two exponents using $\sqrt{P} - y_0 = \sqrt{P}\sin^2(\theta_k/2)$ and $\rho_0^2 - 1 = \frac{P}{4}\sin^2\theta_k = P\sin^2(\theta_k/2)\cos^2(\theta_k/2)$ gives
  $$\frac{(y_0 - \sqrt{P})^2}{2} + \frac{\rho_0^2 - 1 - \ln(\rho_0^2)}{2} = \frac{P}{2}\sin^2\!\left(\frac{\theta_k}{2}\right) - \frac{1}{2}\ln\!\left(1 + \frac{P}{4}\sin^2\theta_k\right) = \frac{P}{4}(1 - \cos\theta_k) + \ln\sin\alpha_k,$$
  where $\alpha_k \in (0, \pi/2)$ is defined by
  $$\cos\alpha_k := \tan\!\left(\frac{\theta_k}{2}\right)\frac{y_0}{\rho_0} = \frac{\frac{\sqrt{P}}{2}\sin\theta_k}{\sqrt{1 + \frac{P}{4}\sin^2\theta_k}}, \qquad \sin^2\alpha_k = \frac{1}{1 + \frac{P}{4}\sin^2\theta_k}.$$
Hence, by independence of $Y_\parallel$ and $\rho$,
$$\Pr(\mathcal{A}_k) \ge c_2(P)\, n^{-1} \exp\!\left(-n\left[\frac{P}{4}(1 - \cos\theta_k) + \ln\sin\alpha_k\right]\right).$$

**Step 4 (Spherical cap and two-cap lens bounds on $S^{n-1}$).**
For $\omega \sim \mathrm{Unif}(S^{n-1})$ ($n \ge 6$), the coordinate $\omega_1$ has density $B(\frac{1}{2}, \frac{n-1}{2})^{-1} (1 - u^2)^{(n-3)/2}$ on $[-1, 1]$. For any $t \in (0, 1)$:
- *Upper bound:* $\int_t^1 (1 - u^2)^{(n-3)/2} du \le \frac{1}{t}\int_t^1 u(1-u^2)^{(n-3)/2} du = \frac{(1 - t^2)^{(n-1)/2}}{(n-1)t}$, and since $(n-1)B(\frac{1}{2}, \frac{n-1}{2}) \ge \sqrt{2\pi(n-1)} \ge 1$, we have $\Pr(\omega_1 \ge t) \le \frac{1}{t}(1 - t^2)^{(n-1)/2}$.
- *Lower bound:* With $\delta_n = (1 - t^2)/n < 1 - t$ (since $n \ge 3$), for $u \in [t, t + \delta_n]$ we have $1 - u^2 \ge (1 - t^2)(1 - 3/n)$, so integrating over $[t, t + \delta_n]$ and using $B(\frac{1}{2}, \frac{n-1}{2}) \le \pi$ gives $\Pr(\omega_1 \ge t) \ge \frac{e^{-3}}{\pi n}(1 - t^2)^{(n-1)/2}$.
- *Two-cap lens bound:* If $u_j, u_\ell \in S^{n-1}$ satisfy $\langle u_j, u_\ell \rangle \le \cos\psi$, then $\|u_j + u_\ell\| \le 2\cos(\psi/2)$. For any $\omega \in S^{n-1}$ with $\langle \omega, u_j \rangle \ge t > 0$ and $\langle \omega, u_\ell \rangle \ge t$, either $u_j + u_\ell = 0$ (impossible) or $e = (u_j + u_\ell)/\|u_j + u_\ell\| \in S^{n-1}$ satisfies $\langle \omega, e \rangle \ge t / \cos(\psi/2)$. Thus if $t > \cos(\psi/2)$ the intersection is empty, while if $t \le \cos(\psi/2)$ the cap upper bound yields
  $$\Pr(\langle \omega, u_j \rangle \ge t, \, \langle \omega, u_\ell \rangle \ge t) \le \frac{\cos(\psi/2)}{t}\left(1 - \frac{t^2}{\cos^2(\psi/2)}\right)^{\frac{n-1}{2}}.$$

Now fix any $(Y_\parallel, \rho) \in \mathcal{A}_k$. On $\mathcal{A}_k$, we have $\frac{y_0}{\rho_0} - \frac{y_0 + \rho_0}{n\rho_0^2} \le \frac{Y_\parallel}{\rho} \le \frac{y_0}{\rho_0}$. Since $\theta_k \in \Theta_n$ has $\sin\theta_k$ bounded away from $0$, $\cos\alpha_k$ is bounded away from both $0$ and $1$ uniformly on $\Theta_n$ by constants depending only on $(P, \eta)$. Thus for all $j \in J_k$ ($\theta_k \le \theta_j \le \theta_k + 1/n$) and sufficiently large $n$:
$$t_{\mathrm{lo}} := \tan\!\left(\frac{\theta_k}{2}\right)\!\left(\frac{y_0}{\rho_0} - \frac{y_0 + \rho_0}{n\rho_0^2}\right) = \cos\alpha_k - O_{P,\eta}\!\left(\frac{1}{n}\right) > 0, \qquad t_{\mathrm{hi}} := \tan\!\left(\frac{\theta_k + 1/n}{2}\right)\frac{y_0}{\rho_0} = \cos\alpha_k + O_{P,\eta}\!\left(\frac{1}{n}\right) < 1.$$
Hence $\Pr_\omega(B_j) \ge \Pr_\omega(\langle \omega, u_j \rangle \ge t_{\mathrm{hi}}) \ge c_3(P, \eta)\, n^{-1} \sin^{n-1}\alpha_k =: q_1$.

For any distinct $j, \ell \in J_k$, since $\langle v_j, v_\ell \rangle \le 1 - d_n$ and $|\theta_j - \theta_k|, |\theta_\ell - \theta_k| \le 1/n$,
$$\langle u_j, u_\ell \rangle = \frac{\langle v_j, v_\ell \rangle - \cos\theta_j \cos\theta_\ell}{\sin\theta_j \sin\theta_\ell} \le \frac{1 - d_n - \cos^2\theta_k}{\sin^2\theta_k} + \frac{C_{P,\eta}}{n} = -1 + \frac{2\sin^2\theta_k - d_n}{\sin^2\theta_k} + \frac{C_{P,\eta}}{n}.$$
Therefore $\cos^2(\psi_{j\ell}/2) = \frac{1 + \langle u_j, u_\ell \rangle}{2} \le \frac{2\sin^2\theta_k - d_n}{2\sin^2\theta_k} + \frac{C_{P,\eta}}{2n}$. Let $c_{\min}(P, \eta) > 0$ be a uniform lower bound on $t_{\mathrm{lo}}$ for large $n$.
- If $\frac{2\sin^2\theta_k - d_n}{2\sin^2\theta_k} \le \frac{1}{2} c_{\min}^2$, then for all large $n$ we have $\cos^2(\psi_{j\ell}/2) < t_{\mathrm{lo}}^2$, so $B_j \cap B_\ell = \emptyset$ and $\Pr_\omega(B_j \cap B_\ell) = 0$.
- Otherwise $\cos^2(\psi_{\min}(\theta_k)/2) := \frac{2\sin^2\theta_k - d_n}{2\sin^2\theta_k} > \frac{1}{2} c_{\min}^2$ is bounded away from $0$, so
  $$1 - \frac{t_{\mathrm{lo}}^2}{\cos^2(\psi_{j\ell}/2)} \le \gamma_0(\theta_k) + \frac{C'_{P,\eta}}{n}, \qquad \gamma_0(\theta_k) := 1 - \frac{\cos^2\alpha_k}{\cos^2(\psi_{\min}(\theta_k)/2)}.$$

Fix any auxiliary parameter $\tau > 0$. Using the elementary inequality $\max(a + b, 0) \le (1 + b/\tau)\max(a, \tau)$ for $b \ge 0$, we obtain uniformly over all $\theta_k \in \Theta_n$ and all distinct $j, \ell \in J_k$:
$$\Pr_\omega(B_j \cap B_\ell) \le C_{P, \eta, \tau} \big(\max(\gamma_0(\theta_k), \, \tau)\big)^{\frac{n-1}{2}} =: q_2.$$
Crucially, by exact algebra using $s_k := \sin^2\theta_k$, $\sin^2\alpha_k = (1 + \frac{P}{4}s_k)^{-1}$, $\cos^2\alpha_k = \frac{P}{4}s_k \sin^2\alpha_k$, and $\tilde{F}_n = \frac{P}{4}d_n$,
$$\frac{\gamma_0(\theta_k)}{\sin^2\alpha_k} = \left(1 + \frac{P}{4}s_k\right) - \frac{\frac{P}{4}s_k \cdot 2s_k}{2s_k - d_n} = 1 - \frac{\frac{P}{4} d_n s_k}{2s_k - d_n} = 1 - \frac{\tilde{F}_n s_k}{2s_k - d_n}.$$
Let $x_k = 1 - \cos\theta_k \in [d_n, \min(2, \frac{4(F_n + R)}{P})]$. Then $s_k = x_k(2 - x_k) \le s_{\max}(\tilde{F}_n, R + \delta_n, P)$ where $\delta_n := F_n - \tilde{F}_n = O_P(\frac{\ln(n+1)}{n})$. Because $s \mapsto \frac{\tilde{F}_n s}{2s - d_n} = \frac{\tilde{F}_n}{2 - d_n/s}$ is strictly decreasing on $(d_n/2, 1]$, we have for every shell with $2s_k > d_n$:
$$\frac{\tilde{F}_n s_k}{2s_k - d_n} \ge \mu_n := \mu_P(\tilde{F}_n, R + \delta_n),$$
and therefore $\frac{\max(\gamma_0(\theta_k), \tau)}{\sin^2\alpha_k} \le \max\!\big(1 - \mu_n, \, (1 + P/4)\tau\big)$.

**Step 5 (Cauchy–Schwarz on $S^{n-1}$, summation over shells, and shortening).**
For fixed $(Y_\parallel, \rho) \in \mathcal{A}_k$, let $N = \sum_{j \in J_k} \mathbf{1}_{B_j}$. By Paley–Zygmund (Cauchy–Schwarz) and the fact that $x \mapsto \frac{x^2}{x + y}$ is increasing for $x > 0, y \ge 0$,
$$\Pr_\omega(N > 0) \ge \frac{(\mathbb{E}_\omega N)^2}{\mathbb{E}_\omega N + \sum_{j \ne \ell} \Pr_\omega(B_j \cap B_\ell)} \ge \frac{(N_k q_1)^2}{N_k q_1 + N_k(N_k - 1)q_2} = \frac{N_k q_1}{1 + (N_k - 1) q_2 / q_1}.$$
Multiplying by $\Pr(\mathcal{A}_k)$ and noting that ML decoding errs a.s. on $\mathcal{A}_k \cap \{N > 0\}$, while $e^{-n\frac{P}{4}(1 - \cos\theta_j)} \le e^{P/4} e^{-n\frac{P}{4}(1 - \cos\theta_k)}$ for $j \in J_k$, the pair energy $W_k := \sum_{j \in J_k} e^{-n\frac{P}{4}(1 - \cos\theta_j)}$ of shell $J_k$ satisfies
$$W_k \le C'_{P,\eta,\tau}\, n^3 \, p_i \left[ 1 + (M_n - 2) \Big(\max\!\big(1 - \mu_n, \, (1 + P/4)\tau\big)\Big)^{\frac{n-1}{2}} \right].$$
Summing over the $K_n \le \lceil \pi n \rceil$ shells, restoring the discarded distant-shell energy ($\le e^{-n F_n}$) and the at-most-one antipodal codeword ($\le e^{-n\tilde{F}_n}$), and averaging over $i \in \tilde{C}'$ (where $p_i \le 4 e^{-n F_n}$), we obtain
$$S(\tilde{C}') \le 2 e^{-n\tilde{F}_n} + C''_{P,\eta,\tau}\, n^4 \, e^{-n F_n} \left[ 1 + (M_n - 2) \Big(\max\!\big(1 - \mu_n, \, (1 + P/4)\tau\big)\Big)^{\frac{n-1}{2}} \right].$$

Now apply the fixed-$k$ coordinate shortening of `2026-12-02-codex-scheduled.md` and `2026-12-03-codex-attack-awgn-reliability.md` to $\tilde{C}' \subset S^n(\sqrt{nP}) \subset \mathbb{R}^{n+1}$: with $k = \lceil (\ln 8)/R \rceil$, choose $k + 1$ coordinates whose mean squared norm over $\tilde{C}'$ is at most $\frac{k+1}{n+1} nP$, retain at least $\lceil L/2 \rceil \ge M_n/4 \ge M_{n-k}$ codewords whose squared norm on those coordinates is at most $\alpha n P$ with $\alpha = \frac{2(k+1)}{n+1}$, project off those coordinates, normalize to unit length in $\mathbb{R}^{n-k}$, select $M_{n-k}$ survivors, and scale to radius $\sqrt{(n-k)P}$. Every pairwise squared distance decreases by at most $4kP + 5\alpha nP \le (14k + 10)P$, and the message-count normalization changes by at most $L / M_{n-k} \le 2 e^{kR}$, so $S_{\min}(n - k, M_{n-k}, P) \le C_{P,R} S(\tilde{C}')$. Taking $-\frac{1}{n}\ln(\cdot)$ and using $\frac{n-k}{n} G_{n-k}(R, P) = G_{n-k}(R, P) + O_{P,R}(1/n)$ yields
$$F_n - \left(R + \frac{1}{2}\ln\max\!\big(1 - \mu_n, \, (1 + P/4)\tau\big)\right)_+ \le G_{n-k}(R, P) + O_{P,R,\eta,\tau}\!\left(\frac{\ln(n+1)}{n}\right).$$

**Step 6 (Monotonicity, limit passage, and universal dominance).**
For fixed $P, R > 0$, we check that $F \mapsto \mu_P(F, R)$ is continuous and strictly increasing on $[0, P/4]$: for $4(F+R) \le P$, $\frac{4F/P}{s_{\max}} = \frac{F}{(F+R)(2 - 4(F+R)/P)}$ strictly increases in $F$, so $\mu_P(F, R) = \frac{F}{2 - (4F/P)/s_{\max}}$ strictly increases in $F$; for $4(F+R) > P$, $\mu_P(F, R) = \frac{F}{2 - 4F/P}$ strictly increases in $F$; and the two branches match continuously at $4(F+R) = P$. Hence $F \mapsto F - \big(R + \frac{1}{2}\ln\max(1 - \mu_P(F, R), (1+P/4)\tau)\big)_+$ is continuous and strictly increasing on $[0, P/4]$.

Passing to the limit ($\liminf$ along the full tail when $F^- > 0$, or along a subsequence $F_{n_j} \to F^+$ when $F^+ > 0$, using the fixed shift $k$ and $\delta_n \to 0$) yields
$$F^\pm(R, P) - \left(R + \frac{1}{2}\ln\max\!\big(1 - \mu_P(F^\pm, R), \, (1 + P/4)\tau\big)\right)_+ \le G^\pm(R, P).$$
Letting $\tau \downarrow 0$ gives the claimed $\psi_P$ inequality.

For the universal power-independent bound: whenever $4(F+R) \le P$, $s_{\max} = x(2 - x) < 2x = \frac{8(F+R)}{P}$, while for $4(F+R) > P$, $s_{\max} = 1 < 2 < \frac{8(F+R)}{P}$ as well. Since $s \mapsto \frac{Fs}{2s - d}$ is strictly decreasing in $s > d/2$, replacing $s_{\max}$ by the strictly larger value $\frac{8(F+R)}{P}$ yields
$$\mu_P(F, R) > \frac{F \cdot \frac{8(F+R)}{P}}{\frac{16(F+R)}{P} - \frac{4F}{P}} = \frac{2F(F+R)}{3F+4R} = 2\phi_{\mathrm{old}}(F, R) > \frac{F}{2}.$$
Since $-\frac{1}{2}\ln(1 - u) > u/2$ strictly for all $u \in (0, 1)$, it follows that $\psi_P(F, R) \ge \psi(F, R) > \phi_{\mathrm{old}}(F, R) > F/4$ (with $\psi_P > \psi$ strictly whenever $\mu_P < 1$). Solving $\psi(F, R) \ge R \iff \frac{2F(F+R)}{3F+4R} \ge 1 - e^{-2R} =: \eta$ is equivalent to the quadratic inequality $2F^2 - (3\eta - 2R)F - 4R\eta \ge 0$, whose unique positive root is $F_*(R)$. Since $\eta < \min(2R, 1)$ strictly for all $R > 0$:
- At $F = (1+\sqrt{5})R$, $\frac{2F(F+R)}{3F+4R} = 2R > \eta$, so $F_*(R) < (1+\sqrt{5})R$.
- At $F = 2$, $\frac{2F(F+R)}{3F+4R} = \frac{4(2+R)}{6+4R} = 1 + \frac{2}{6+4R} > 1 > \eta$, so $F_*(R) < 2$. $\square$

---

### Proof of Claim 2

Gallager's expurgated lower bound gives $F^-(R, P) \ge E_{\mathrm{ex}}(R, P)$ for all $0 < R \le R_x(P)$ (proved completely in `2026-12-02-codex-scheduled.md`, Details §3). Since $F \mapsto \psi_P(F, R)$ is increasing in $F$, $\psi_P(E_{\mathrm{ex}}(R, P), R) \ge R$ implies $\psi_P(F^\pm(R, P), R) \ge R$, and therefore $G^\pm(R, P) = F^\pm(R, P)$ by Claim 1.

To prove $R_x(P) - R_{\mathrm{cert}}(P) < \ln 2$ for every $P > 0$, suppose $0 < R \le R_x(P) - \ln 2$ (nonempty only when $R_x(P) > \ln 2$, i.e., $P > 8\sqrt{3}$). Set $S = \sqrt{1 + P^2/4}$. Since $(P/2 + 1/P)^2 = 1 + P^2/4 + 1/P^2 > S^2$, we have $S < P/2 + 1/P$, and because $16P - 64 > 0$ for $P > 8\sqrt{3}$,
$$(16P - 64)(1 + S) < (16P - 64)\!\left(1 + \frac{P}{2} + \frac{1}{P}\right) = 8P^2 - 16P - 48 - \frac{64}{P} < 8P^2.$$
Dividing by $P^2(1 + S)$ yields
$$e^{-2R} \ge 4 e^{-2R_x(P)} = \frac{8}{1 + S} > \frac{16}{P} - \frac{64}{P^2} = 1 - \left(1 - \frac{8}{P}\right)^2,$$
so $E_{\mathrm{ex}}(R, P) = \frac{P}{4}(1 - \sqrt{1 - e^{-2R}}) > 2 > F_*(R)$, and Claim 1 unconditionally gives $G^\pm(R, P) = F^\pm(R, P)$. Hence $R_x(P) - R_{\mathrm{cert}}(P) < \ln 2$ for every $P > 0$.

As $P \to \infty$, write $R = R_x(P) - \Delta R$ for fixed $\Delta R > 0$. Since $e^{-2R_x(P)} = \frac{4}{P} + O(P^{-2})$, we have $E_{\mathrm{ex}}(R, P) = \frac{P}{4}(1 - \sqrt{1 - \frac{4}{P}e^{2\Delta R} + O(P^{-2})}) \to \frac{1}{2} e^{2\Delta R}$, while $R \to \infty$ and $\frac{4(E_{\mathrm{ex}} + R)}{P} \to 0$. Thus $\mu_P(E_{\mathrm{ex}}(R, P), R) \to \frac{1}{2} \cdot \frac{1}{2} e^{2\Delta R} = \frac{1}{4} e^{2\Delta R}$, which reaches $1$ precisely at $\Delta R = \ln 2$. For any $\Delta R < \ln 2$, $\mu_P \to \frac{1}{4} e^{2\Delta R} < 1$, so $\psi_P(E_{\mathrm{ex}}, R)$ stays bounded while $R \to \infty$, proving $\lim_{P\to\infty}(R_x(P) - R_{\mathrm{cert}}(P)) = \ln 2$.

For the numerical thresholds $P_{\mathrm{cone}} \approx 2.440878$ and $2.109396$, see Verification below (`code/cone_pair_energy_verify.py`). Finally, suppose $0 < P_1 \le P_2$ and $\psi_{P_1}(F^\pm(R, P_1), R) \ge R$. Put $F_1 := F^\pm(R, P_1)$, $F_2 := F^\pm(R, P_2)$, $d_1 := 4F_1/P_1$, and $\hat{F} := \frac{P_2}{P_1} F_1$. By power monotonicity of $F^\pm/P$ (`2026-12-06-codex-scheduled.md`, Claim 1), $F_2 \ge \hat{F} \ge F_1$. Since $4\hat{F}/P_2 = d_1$ while $\frac{4(\hat{F}+R)}{P_2} = d_1 + \frac{4R}{P_2} \le d_1 + \frac{4R}{P_1} = \frac{4(F_1+R)}{P_1}$, we have $s_{\max}(\hat{F}, R, P_2) \le s_{\max}(F_1, R, P_1)$ (whether $4(F_1+R) \le P_1$ or $> P_1$). Together with $F \mapsto \mu_{P_2}(F, R)$ increasing and $\hat{F} \ge F_1$, this gives
$$\mu_{P_2}(F_2, R) \ge \mu_{P_2}(\hat{F}, R) = \frac{\hat{F}}{2 - d_1 / s_{\max}(\hat{F}, R, P_2)} \ge \frac{F_1}{2 - d_1 / s_{\max}(F_1, R, P_1)} = \mu_{P_1}(F_1, R),$$
so $\psi_{P_2}(F_2, R) \ge \psi_{P_1}(F_1, R) \ge R$. Claim 1 therefore yields $G^\pm(R, P_j) = F^\pm(R, P_j)$ for $j \in \{1, 2\}$. Combining this with $L^P$-norm monotonicity of $S(C) = (M_n-1)\mathbb{E}[X^P]$ (`2026-12-06-codex-scheduled.md`, Details §3), namely $\frac{G^\pm(R, P_2) + R}{P_2} \le \frac{G^\pm(R, P_1) + R}{P_1}$, and power monotonicity of $F^\pm/P$ yields $0 \le \frac{F^\pm(R, P_2)}{P_2} - \frac{F^\pm(R, P_1)}{P_1} \le R\left(\frac{1}{P_1} - \frac{1}{P_2}\right)$. $\square$

---

### Proof of Claim 3

**Part 1 (Subcode averaging).**
Fix $n \ge 2$, $P > 0$, $2 \le M_1 \le M_2$, and any spherical codebook $C = (x_1, \dots, x_{M_2}) \subset S^{n-1}(\sqrt{nP})$. Let $I \subset \{1, \dots, M_2\}$ be a uniformly random subset of cardinality $M_1$, and let $C_I = (x_i)_{i \in I}$. For each ordered pair $(i, j)$ with $i \ne j$, $\Pr(i \in I \text{ and } j \in I) = \frac{\binom{M_2 - 2}{M_1 - 2}}{\binom{M_2}{M_1}} = \frac{M_1(M_1 - 1)}{M_2(M_2 - 1)}$. By linearity of expectation,
$$\mathbb{E}_I[S(C_I)] = \frac{1}{M_1}\sum_{i \ne j} \Pr(i, j \in I)\, e^{-\|x_i - x_j\|^2/8} = \frac{M_1 - 1}{M_2 - 1} \cdot \frac{1}{M_2}\sum_{i \ne j} e^{-\|x_i - x_j\|^2/8} = \frac{M_1 - 1}{M_2 - 1} S(C).$$
Hence some $I$ satisfies $S_{\min}(n, M_1, P) \le S(C_I) \le \frac{M_1 - 1}{M_2 - 1} S(C)$. Taking the infimum over $C$ proves $\frac{S_{\min}(n, M_1, P)}{M_1 - 1} \le \frac{S_{\min}(n, M_2, P)}{M_2 - 1}$.

For $0 < R_1 \le R_2$, set $M_1 = M_n(R_1) = \lceil e^{nR_1} \rceil \le \lceil e^{nR_2} \rceil = M_n(R_2) = M_2$ (with $M_1 \ge 2$ for all $n \ge 1$). Taking $-\frac{1}{n}\ln(\cdot)$ yields
$$G_n(R_1, P) + \frac{1}{n}\ln(M_n(R_1) - 1) \ge G_n(R_2, P) + \frac{1}{n}\ln(M_n(R_2) - 1).$$
Since $\frac{1}{n}\ln(M_n(R) - 1) \to R$ as $n \to \infty$ for every fixed $R > 0$, taking $\liminf_{n\to\infty}$ (or $\limsup_{n\to\infty}$) proves $G^\pm(R_1, P) + R_1 \ge G^\pm(R_2, P) + R_2$.

**Part 2 (Positive-definite kernel converse).**
Let $v_i = x_i / \sqrt{nP} \in S^{n-1}$, $\mu = \frac{1}{M}\sum_{i=1}^M \delta_{v_i}$, and $\sigma$ be the uniform probability measure on $S^{n-1}$. For every integer $k \ge 0$, the tensor inner product satisfies $\langle v, w \rangle^k = \langle v^{\otimes k}, w^{\otimes k} \rangle_{(\mathbb{R}^n)^{\otimes k}}$, so
$$\iint_{S^{n-1}\times S^{n-1}} \langle v, w \rangle^k \, d(\mu - \sigma)(v)\, d(\mu - \sigma)(w) = \left\| \int_{S^{n-1}} v^{\otimes k}\, d(\mu - \sigma)(v) \right\|_{(\mathbb{R}^n)^{\otimes k}}^2 \ge 0.$$
By rotational invariance of $\sigma$, $\int_{S^{n-1}} \langle v, w \rangle^k \, d\sigma(w) = \mathbb{E}[T^k]$ is independent of $v \in S^{n-1}$, so the cross terms equal $\mathbb{E}[T^k]$ and we get $\iint \langle v, w \rangle^k \, d\mu(v) d\mu(w) \ge \mathbb{E}[T^k]$ for every $k \ge 0$. Multiplying by $e^{-c} c^k / k! \ge 0$ with $c = \frac{nP}{4}$ and summing over $k \ge 0$ (justified by uniform convergence of $\sum_{k=0}^\infty \frac{c^k}{k!} t^k = e^{ct}$ on $[-1, 1]$) gives
$$\frac{1}{M} + \frac{1}{M} S(C) = \frac{1}{M^2}\sum_{i=1}^M \sum_{j=1}^M e^{-\frac{nP}{4}(1 - \langle v_i, v_j \rangle)} \ge \mathbb{E}\!\left[e^{-\frac{nP}{4}(1 - T)}\right].$$
Multiplying by $M$ and subtracting $1$ yields $S(C) \ge M\,\mathbb{E}[e^{-\frac{nP}{4}(1 - T)}] - 1$. $\square$

---

### Proof of Claim 4

**Part 1 (Four-way algebraic identity for $R_0(P)$).**
Set $S := \sqrt{1 + P^2/4} > 1$, so $P^2/4 = S^2 - 1 = (S - 1)(S + 1)$.
1. The function $g(t) = \frac{P}{4}(1 - t) - \frac{1}{2}\ln(1 - t^2)$ is strictly convex on $(-1, 1)$ ($g''(t) = \frac{1+t^2}{(1-t^2)^2} > 0$) and has a unique stationary point $t_* \in (0, 1)$ satisfying $\frac{t_*}{1 - t_*^2} = \frac{P}{4}$, namely $t_* = \frac{S - 1}{P/2}$. Then $1 - t_*^2 = \frac{t_*}{P/4} = \frac{2(S - 1)}{S^2 - 1} = \frac{2}{S + 1} = e^{-2R_x(P)}$. Hence $-\frac{1}{2}\ln(1 - t_*^2) = \frac{1}{2}\ln\frac{1+S}{2} = R_x(P)$ and $\frac{P}{4}(1 - t_*) = \frac{P}{4} - \frac{S - 1}{2} = \frac{P}{4}(1 - \sqrt{1 - e^{-2R_x(P)}}) = E_{\mathrm{ex}}(R_x(P), P)$. This proves $R_0(P) = E_{\mathrm{ex}}(R_x(P), P) + R_x(P) = \frac{1}{2}\ln\frac{1+S}{2} + \frac{P}{4} - \frac{S-1}{2}$.
2. At $R = R_{\mathrm{crit}}(P) = \frac{1}{2}\ln\frac{1 + P/2 + S}{2}$, let $\sin\theta_c = e^{-R_{\mathrm{crit}}(P)}$, so $\sin^2\theta_c = \frac{2}{1 + P/2 + S}$ and $\cos^2\theta_c = \frac{P/2 + S - 1}{1 + P/2 + S}$. Using $P^2/2 = 2(S - 1)(S + 1)$, direct expansion gives
   $$P\cos^2\theta_c = \frac{2(S-1)(S+1) + P(S-1)}{1 + P/2 + S} = 2(S - 1), \qquad P\cos^2\theta_c + 4 = 2(S + 1).$$
   Thus $G(\theta_c) = \frac{1}{2}(\sqrt{2(S-1)} + \sqrt{2(S+1)})$, so $G(\theta_c)^2 = S + \sqrt{S^2 - 1} = S + P/2$ and $\frac{1}{2}\sqrt{P}\,G(\theta_c)\cos\theta_c = \frac{S - 1 + P/2}{2}$. Moreover $(1 + P/2 + S)^2 = 2(S + 1)(S + P/2)$, so
   $$E_{\mathrm{sp}}(R_{\mathrm{crit}}(P), P) + R_{\mathrm{crit}}(P) = \frac{P}{2} - \frac{S - 1 + P/2}{2} - \frac{1}{2}\ln\!\left(S + \frac{P}{2}\right) + \ln\!\left(\frac{1 + P/2 + S}{2}\right) = \frac{P}{4} - \frac{S - 1}{2} + \frac{1}{2}\ln\!\left(\frac{1 + S}{2}\right) = R_0(P).$$

**Part 2 (Exact high-rate pair-energy exponent and phase separation).**
First, random coding gives $G^-(R, P) \ge R_0(P) - R$ for every $R > 0$: drawing $M_n$ i.i.d. uniform points on $S^{n-1}$ and scaling to radius $\sqrt{nP}$ yields $\mathbb{E}[S(C)] = (M_n - 1)\mathbb{E}[e^{-\frac{nP}{4}(1 - T)}]$. The density of $T$ is $c_n (1 - t^2)^{(n-3)/2}$ with $\frac{1}{n}\ln c_n \to 0$ (proved in `2026-12-02-codex-scheduled.md`, Details §3), so Laplace's method gives $-\frac{1}{n}\ln\mathbb{E}[e^{-\frac{nP}{4}(1 - T)}] \to \inf_{t \in (-1,1)}\{\frac{P}{4}(1-t) - \frac{1}{2}\ln(1-t^2)\} = R_0(P)$, hence $G^-(R, P) \ge R_0(P) - R$.

Second, we verify $F^+(R, P) \le E_{\mathrm{sp}}(R, P)$ for every $R \in (0, C(P))$ with the exact power-ball model and message count $M_n = \lceil e^{nR} \rceil$: lift any code $C \subset B_n(\sqrt{nP})$ to $\tilde{C} \subset S^n(\sqrt{nP}) \subset \mathbb{R}^{n+1}$ with $P_e^{\mathrm{ML}}(\tilde{C}) \le P_e(C)$ as in Step 1 of Claim 1. By Shannon's (1959, §II–III) spherical-cone rearrangement and Jensen's inequality on the surface areas of the $M_n$ Voronoi cones partitioning $S^n$, $P_e^{\mathrm{ML}}(\tilde{C}) \ge \Pr(\phi(Y, v_1) \ge \theta_n)$ where $\theta_n$ satisfies $\sigma_{n+1}(\theta_n) = 1/M_n$, so $\sin\theta_n = e^{-R} + O(\frac{\ln(n+1)}{n})$. Using the $(Y_\parallel, \rho)$ rectangle of Step 3 at $y_0 = G(\theta)\cos\theta$ and $\rho_0 = G(\theta)\sin\theta$ (with $\sin\theta = e^{-R}$ and $G = G(\theta)$ solving $G^2 - \sqrt{P}G\cos\theta - 1 = 0$), every point in $\{Y_\parallel \le \sqrt{n}y_0 - n^{-1/2}, \, \rho \ge \sqrt{n}\rho_0\}$ satisfies $Y_\parallel / \rho \le \cot\theta_n$ for large $n$ (or taking $R' = R - \varepsilon$ and letting $\varepsilon \downarrow 0$), and the rectangle exponent is
$$\frac{(G\cos\theta - \sqrt{P})^2}{2} + \frac{G^2\sin^2\theta - 1 - 2\ln(G\sin\theta)}{2} = \frac{P}{2} - \sqrt{P}G\cos\theta + \frac{G^2 - 1}{2} - \ln(G\sin\theta) = E_{\mathrm{sp}}(R, P).$$
Hence $F^+(R, P) \le E_{\mathrm{sp}}(R, P)$ for every $R \in (0, C(P))$.

Now combine this with Claim 3 and the union bound $G^+ \le F^+$. For every $R \ge R_{\mathrm{crit}}(P)$:
$$R_0(P) - R \le G^-(R, P) \le G^+(R, P) \le G^+(R_{\mathrm{crit}}(P), P) + R_{\mathrm{crit}}(P) - R \le F^+(R_{\mathrm{crit}}(P), P) + R_{\mathrm{crit}}(P) - R \le E_{\mathrm{sp}}(R_{\mathrm{crit}}(P), P) + R_{\mathrm{crit}}(P) - R = R_0(P) - R.$$
Thus $G^-(R, P) = G^+(R, P) = R_0(P) - R$ for every $R \ge R_{\mathrm{crit}}(P)$. (For $R > R_0(P)$, the positive-definite kernel bound of Claim 3 independently yields $S_{\min}(n, M_n, P) \ge M_n \mathbb{E}[e^{-\frac{nP}{4}(1-T)}] - 1 = e^{n(R - R_0(P) - o(1))} - 1$, proving $G^+(R, P) \le R_0(P) - R$ without invoking sphere packing.)

Because $R \mapsto E_{\mathrm{sp}}(R, P)$ is strictly convex on $(0, C(P))$ with derivative $\frac{\partial E_{\mathrm{sp}}}{\partial R}\big|_{R = R_{\mathrm{crit}}(P)} = -1$ (Gallager 1968, §7.4), we have $E_{\mathrm{sp}}(R, P) > R_0(P) - R$ strictly for every $R \in (R_{\mathrm{crit}}(P), C(P))$, while $F^-(R, P) = F^+(R, P) = E_{\mathrm{sp}}(R, P)$ on $[R_{\mathrm{crit}}(P), C(P))$ (Shannon 1959; Gallager 1968). Therefore $G^\pm(R, P) < F^\pm(R, P)$ strictly throughout $(R_{\mathrm{crit}}(P), C(P))$, whereas on any interval $[R_{\mathrm{BM}}(P), R_{\mathrm{crit}}(P)]$ where $F^+(R, P) = E_r(R, P) = R_0(P) - R$, we have $R_0(P) - R \le G^-(R, P) \le G^+(R, P) \le F^+(R, P) = R_0(P) - R$, so all four exponents coincide.

**Part 3 (Slope $\le -1$ in the pair-energy regime).**
If $0 < R_1 < R_2$ and $G^\pm(R_2, P) = F^\pm(R_2, P)$, then Claim 3 and the union bound give
$$F^\pm(R_1, P) + R_1 \ge G^\pm(R_1, P) + R_1 \ge G^\pm(R_2, P) + R_2 = F^\pm(R_2, P) + R_2,$$
i.e., $F^\pm(R_1, P) - F^\pm(R_2, P) \ge R_2 - R_1$. $\square$

## Verification

All algebraic identities, dominance relations, branch-coverage thresholds, finite-code subcode averaging, and the positive-definite kernel lower bound were independently verified by the reproducible Python script `attempts/awgn-reliability-low-rate/code/cone_pair_energy_verify.py` (exits with status `0`):

1. **Exact rational geometry checks:** 80 exact `fractions.Fraction` test cases confirmed $1 + \cos\theta_{\min} - 2\cos^2\theta = 2s - d$, $(1 - \cos^2\alpha/\cos^2(\psi_{\min}/2))/\sin^2\alpha = 1 - Fs/(2s - d)$, and $\mu_P(F, R) > \frac{2F(F+R)}{3F+4R} > F/2$.
2. **Analytic identities:** Four-way identity for $R_0(P)$ verified on $P \in [10^{-3}, 10^4]$ (max error $3.28 \times 10^{-10}$ limited by numerical `minimize_scalar` tolerance); $(Y_\parallel, \rho)$ saddle-point identities verified to $3.55 \times 10^{-15}$ (single pair) and $8.88 \times 10^{-15}$ ($E_{\mathrm{sp}}$).
3. **Strict dominance and monotonicity:** Checked $\psi_P \ge \psi > \phi_{\mathrm{old}} > F/4$, $F_*(R) < \min((1+\sqrt{5})R, 2)$, and monotonicity of $F \mapsto F - (R - \psi_P(F, R))_+$ across a grid of $(P, R, F)$.
4. **Expurgated-branch coverage comparison** (maximum $P$ where the full branch $(0, R_x(P)]$ is certified, and uncertified width $\Delta R = R_x(P) - R_{\mathrm{cert}}(P)$ in nats):

   | Criterion | Max $P$ for full $(0, R_x(P)]$ | $\Delta R$ at $P = 4$ | $\Delta R$ at $P = 16$ | $\Delta R$ at $P = 100$ | $\Delta R$ at $P = 10^6$ | Asymptotic $\Delta R$ as $P \to \infty$ |
   |---|---|---|---|---|---|---|
   | `2026-12-03` ($F \ge 4R$) | $1.583709$ | $0.1103$ | $0.4397$ | $0.8728$ | $1.7840$ | $\sim \frac{1}{2}\ln\ln P \to \infty$ |
   | `2026-12-06` ($F \ge (1+\sqrt{5})R$) | $1.927629$ | $0.0894$ | $0.4006$ | $0.8107$ | $1.6887$ | $\sim \frac{1}{2}\ln\ln P \to \infty$ |
   | Claim 1 universal ($\psi \ge R$) | $2.109396$ | $0.0726$ | $0.3235$ | $0.5467$ | $0.6606$ | $\uparrow \ln 2 \approx 0.6931$ |
   | Claim 1 curvature ($\psi_P \ge R$) | $2.440878$ | $0.0598$ | $0.3128$ | $0.5430$ | $0.6606$ | $\uparrow \ln 2 \approx 0.6931$ |

5. **Finite-dimensional exact tests:** Verified exact subcode averaging over all $\binom{9}{4} = 126$ subsets (diff $2.78 \times 10^{-17}$) and verified $S(C) \ge M\,\mathbb{E}[e^{-\frac{nP}{4}(1-T)}] - 1$ against quadrature on cross-polytopes and random spherical codes across $n \in \{4, 8, 12\}$ and $P \in \{0.5, 2, 6\}$.

No Lean formalization of these partial results was attempted; the frozen statement `InfoTheory.Problems.AwgnReliabilityLowRate.Statement` remains open.

## Novelty Check

Literature searches were conducted via web search for: `"pair energy" "reliability function" "Gaussian channel" OR "AWGN"`, `"spherical cap" "disjoint" "AWGN" OR "Gaussian channel" "error exponent" OR "union bound"`, `"cutoff rate" "spherical code" "Gaussian" "energy" OR "Bhattacharyya" "critical rate"`, `"Shannon" "cone" "Bonferroni" OR "second moment" "Gaussian channel" "reliability function"`, and `"Ashikhmin" "Barg" "Litsyn" "Gaussian" "two codewords" OR "pair" OR "cone" OR "union" error probability lower bound`, in addition to consulting all five prior attempts in `attempts/awgn-reliability-low-rate/`.

- **Classical / prior ingredients:** Shannon's (1959) cone decomposition and sphere-packing bound; Gallager's (1968) expurgated exponent and cutoff rate; the Euclidean two-competitor intersection exponent of Ashikhmin–Barg–Litsyn (2000) and Burnashev (2007); Rankin's $2m$ bound for nonpositive inner products (1955); Barg–McGregor's (2005, §5) exact random-coding interval below $R_{\mathrm{crit}}$; the fixed-$k$ coordinate shortening of `2026-12-02-codex-scheduled.md`; the pair-energy formulation and $4R$ threshold of `2026-12-03-codex-attack-awgn-reliability.md`; and the $(1+\sqrt{5})R$ threshold and power-monotonicity results of `2026-12-06-codex-scheduled.md`.
- **What appears genuinely new:** (1) Conditioning on $(Y_\parallel, \|Y_\perp\|)$ before applying Paley–Zygmund on $S^{n-1}$ to obtain the logarithmic spherical-cap penalty $\psi_P(F, R) \ge \psi(F, R) = -\frac{1}{2}\ln(1 - 2\phi_{\mathrm{old}})$, establishing exact cap disjointness and universal saturation of the pair-energy representation at $F \ge 2$ (replacing diverging $\frac{1}{2}\ln\ln P$ uncertified widths on the expurgated branch by a uniform $\ln 2$ ceiling); (2) the exact subcode-averaging monotonicity of $G^\pm(R, P) + R$; (3) the complete high-rate determination $G^-(R, P) = G^+(R, P) = R_0(P) - R$ for all $R \ge R_{\mathrm{crit}}(P)$, identifying $R_{\mathrm{crit}}(P)$ as the sharp upper phase boundary of $G^\pm = F^\pm$; and (4) the resulting slope-$\le -1$ theorem for $F^\pm(R, P)$ in the pair-energy regime.

## Dead Ends

1. **Direct resolution of `Statement` via pair-energy / Delsarte LP bounds.** As shown in `2026-12-02-codex-scheduled.md`, resolving `Statement` for all $P > 0$ is equivalent to sharpness of the Shannon–Chabauty–Wyner spherical-packing exponent. Even where Claim 1 proves $G^\pm(R, P) = F^\pm(R, P)$ unconditionally (e.g., all of $(0, R_x(P)]$ for $P \le 2.44088$), `2026-12-03-codex-attack-awgn-reliability.md` proves that the full spherical Delsarte relaxation $G_{\mathrm{LP}}^\pm$ still misses $E_{\mathrm{ex}}$ by $\Theta(\sqrt{R})$ as $R \downarrow 0$. Thus closing the conjecture requires non-LP packing obstructions beyond pair spectra.
2. **Higher-order ($k \ge 3$) Euclidean moment bounds in a shell.** We tested replacing Cauchy–Schwarz ($k = 2$) with Hölder's inequality for the $k$-th moment $\mathbb{E}[N_\alpha^k]$ of $k$ competitors at squared distance $\alpha$ from $x_i$ and mutual squared distance $\ge D$. Using $\|\sum_{r=1}^k u_r\|^2 \le k^2 \alpha - \binom{k}{2} D$ gives $\Pr(\bigcap_{r=1}^k B_{j_r}) \le \exp\!\big(-\frac{\alpha^2}{8(\alpha - \frac{k-1}{2k}D)}\big)$, and Hölder's exponent simplifies cleanly (the $k-1$ factor cancels identically) to $\Phi_k(\alpha, D) = \frac{\alpha(\alpha - D/2)}{8(\alpha - \frac{k-1}{2k}D)}$. However, $\Phi_k$ is *strictly increasing* in $k$ (from $\Phi_2 = \frac{\alpha(2\alpha-D)}{4(4\alpha-D)}$ up to $\Phi_\infty = \frac{\alpha}{8}$), making the resulting lower bound on $\Pr(N_\alpha > 0)$ strictly *worse* for $k \ge 3$ than for $k = 2$. Geometrically, this obstruction is real: $k$ competitors can form a regular simplex of radius $\sqrt{D/2}$ around a common center $c$, so a single noise vector in the direction $c - x_i$ triggers all $k$ events simultaneously with exponent $\frac{\alpha^2}{8(\alpha - D/2)}$.
3. **Duty-cycle bursting (time-sharing with zero).** Padding an $m = \lfloor \lambda n \rfloor$-dimensional code at rate $R/\lambda$ and power $P/\lambda$ with zeros gives $F^-(R, P) \ge \lambda F^-(R/\lambda, P/\lambda)$ (equivalently, $s \mapsto F^-(sR, sP)/s$ is nonincreasing). Numerical and analytical checks show that $\lambda E_{\mathrm{ex}}(R/\lambda, P/\lambda)$ and $\lambda E_r(R/\lambda, P/\lambda)$ are always maximized at $\lambda = 1$, so bursting never improves on Gallager's achievability bounds.
4. **Optimizing the cone angle $\phi$ away from $\phi^*$ to eliminate the remaining gap near $R_x(P)$ for $P > 2.44088$.** At any cone angle $\phi \ne \phi^*(\theta, P)$, $E_{\mathrm{cone}}(\phi, P) - \ln\sin\alpha(\phi) > \frac{P}{4}(1 - \cos\theta)$ strictly. Consequently, while choosing a smaller cone angle $\phi < \phi^*$ shrinks the non-zero gap $\Delta_{\mathrm{cone}}$ when $\psi_P < R$, it can *never* reduce the violation to zero if $\phi^*$ itself fails to satisfy $E_{\mathrm{cone}}(\phi^*, P) + \mathrm{overlap}(\phi^*) \le F$. Thus the exact threshold $R_{\mathrm{cert}}(P)$ for zero gap is intrinsic to the two-cap cone method.

## What Remains Open

1. **The main conjecture (`Statement`):** Whether $F^-(R, P) = E_{\mathrm{ex}}(R, P)$ for all $P > 0$ and $0 < R \le R_x(P)$ (equivalently, spherical GV sharpness $D^-(R) = 2(1 - \sqrt{1 - e^{-2R}})$).
2. **Exactness of $G^\pm = F^\pm$ on the entire interval $(0, R_{\mathrm{crit}}(P)]$.** Claim 1 establishes $G^\pm = F^\pm$ on $(0, R_{\mathrm{cert}}(P)]$ (within $\ln 2$ nats of $R_x(P)$ for all $P$, and all of $(0, R_x(P)]$ for $P \le 2.44088$), and Claim 4 establishes $G^\pm = F^\pm$ at $R_{\mathrm{crit}}(P)$ and on Barg–McGregor's window below $R_{\mathrm{crit}}(P)$, while proving strict separation $G^\pm < F^\pm$ everywhere on $(R_{\mathrm{crit}}(P), C(P))$. Whether $G^\pm(R, P) = F^\pm(R, P)$ holds throughout the remaining strip $(R_{\mathrm{cert}}(P), R_{\mathrm{BM}}(P))$—in particular, at $R = R_x(P)$ for $P > 2.44088$—remains open.
3. **Single-point tightness of $E_{\mathrm{ex}}$ at finite $P$.** By Claim 1 of `2026-12-06-codex-scheduled.md`, proving $F^-(R, P) = E_{\mathrm{ex}}(R, P)$ at even a single pair $(R, P)$ with $0 < R \le R_x(P)$ (for example, extending Barg–McGregor's exact random-coding window down to $R_x(P)$ at some $P$) would be a landmark first positive-rate resolution, even without settling spherical GV sharpness at $P \to \infty$.

## References

- **Prior attempts consulted:**
  - `2026-12-02-codex-open-entropy.md` (joint vanishing-power and low-rate limit).
  - `2026-12-02-codex-scheduled.md` (high-SNR spherical packing reduction and fixed-$k$ coordinate shortening).
  - `2026-12-03-codex-attack-awgn-reliability.md` (spherical pair-energy representation at $F \ge 4R$ and spherical Delsarte LP obstruction).
  - `2026-12-05-claude-opus-5-5-classical-gap-table.md` (classical KL/straight-line gap table and failure of nonincreasing $E/P$).
  - `2026-12-06-codex-scheduled.md` (nondecreasing $F^\pm/P$, improved pair-energy threshold $(1+\sqrt{5})R$, and $L^P$ two-sided power scaling).
- **Primary literature:**
  - C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell Syst. Tech. J.*, vol. 38, no. 3, pp. 611–656, 1959.
  - R. A. Rankin, "The closest packing of spherical caps in $n$ dimensions," *Proc. Glasgow Math. Assoc.*, vol. 2, pp. 139–144, 1955.
  - R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §7.4, eqs. (7.4.34)–(7.4.53).
  - A. E. Ashikhmin, A. Barg, and S. Litsyn, "A new upper bound on the reliability function of the Gaussian channel," *IEEE Trans. Inf. Theory*, vol. 46, no. 6, pp. 1945–1961, 2000.
  - A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory*, vol. 51, no. 12, pp. 4237–4246, 2005, §V.
  - M. V. Burnashev, "Code spectrum and reliability function: Gaussian channel," *Probl. Inf. Transm.*, vol. 43, no. 2, pp. 69–88, 2007 (arXiv:0706.0682).
