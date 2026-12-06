---
problem: locally-decodable-codes-3-query
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We substantially sharpen the exponential-blocklength correctness threshold for **general (possibly nonlinear), adaptive** 3-query binary Locally Decodable Codes across the entire noise range $0 < \delta \le 1/4$, strictly improving both the classical independent-noise bound of Gál and Mills (2012) and the same-target neutralized auxiliary-message bound of `2026-12-03-codex-attack-ldc.md` at every $\delta \in (0, 1/4]$.

Instead of coupling to a single auxiliary message sharing the target bit and neutralizing coordinate bias, we sample $M \in \{1, 2, 3\}$ independent auxiliary messages conditioned on the **opposite** target bit and flip each surviving position with probability $2^M a$ upon unanimous disagreement across all $M$ auxiliary samples. Because no coordinate neutralization is needed, the single-coordinate expected flip rate automatically satisfies $\mathbb{E}[B_j] \le a(1 - m_j^2) \le a$ ($M = 1, 2$) and $\mathbb{E}[B_j] \le a(1 - m_j^4) \le a$ ($M = 3$) for arbitrary coordinate biases $m_j \in [-1, 1]$, while every 1- and 2-query target correlation vanishes up to $O(\eta)$ by a total-variation coupling on triples. Combining $M = 3$ (for $\delta \le 1/8$), $M = 2$ (for $\delta \in (a_0, a_2]$), and an explicit convex mixture of $M = 1$ and $M = 2$ (for $\delta \in [a_2, 1/4]$) yields a closed-form piecewise threshold $P_{\mathrm{new}}(\delta)$ that:

- matches the optimal linear-code conditioned-hash bound of `2026-12-03-codex-scheduled.md` **exactly** at $\delta = 1/8$ ($P_{\mathrm{new}}(1/8) = 21/32 = 0.65625$, vs. $45/64 = 0.703125$ in `2026-12-03-codex-attack-ldc.md` and $91/128 = 0.7109375$ in Gál–Mills),
- reduces the nonlinear advantage cutoff at $\delta = 1/5$ by more than a factor of $3$, from $0.576371$ down to the exact rational $P_{\mathrm{new}}(1/5) = 8361/16000 = 0.5225625$ (vs. $0.608$ in Gál–Mills and $0.510$ for linear codes), and
- approaches $1/2$ continuously as $\delta \uparrow 1/4$ (whereas earlier nonlinear thresholds had jump discontinuities at $0.524114$ and $0.562500$, and note that at $\delta \ge 1/4$ itself worst-case unique-decoding distance already forces exponential length by the Plotkin bound).

We also identify the exact bias obstruction explaining why unanimous opposite-target flipping stops at $M = 3$: for $M = 4$, the single-coordinate flip factor $\psi_4(m) = (1 - m^2)(1 + 3m^2)$ exceeds $1$ on biased coordinates (peaking at $4/3$ when $m^2 = 1/3$). The original open problem—proving super-polynomial blocklength for arbitrary small constant $\delta, \varepsilon > 0$—remains open.

## Approach

Our first attempt tried to push the linear-code threshold of `2026-12-03-codex-scheduled.md` below $\delta_* = 1/\sqrt{24}$ by allowing message-dependent hash filters $\phi_+, \phi_- : \mathbb{F}_2 \times \mathbb{F}_2^d \to [-1, 1]$ on linear codes; numerical optimization confirmed no gain over the Schur-triple maximum (recorded under Dead ends). We then turned to the general nonlinear adaptive setting of `2026-12-03-codex-attack-ldc.md`.

In `2026-12-03-codex-attack-ldc.md`, using a *same-target* auxiliary message $X'$ required neutralizing each coordinate's bias via a scaling factor $c_j = (1 + |m_j|)^{-1}$, which weakened the triple cancellation term by $c_J = \prod c_j \ge (2 - |t|)^{-3}$ and prevented the threshold from reaching $1/2$ even as $\delta \uparrow 1/4$. Switching to $M$ i.i.d. *opposite-target* auxiliary messages $X^{(1)}, \dots, X^{(M)} \sim \mu_{-Z}$ and flipping $F_j(X)$ with probability $2^M a$ iff $F_j(X^{(1)}) = \dots = F_j(X^{(M)}) = -F_j(X)$ eliminates neutralization completely:

1. Because every 1- and 2-way marginal of $\mu_+$ and $\mu_-$ agrees up to $O(\eta)$ after removing short observations via the correlation-rounded prior and quantum-RAC cover of `2026-12-03-codex-attack-ldc.md`, a clean total-variation coupling maps $(P_+, P_-)$ on any surviving triple $J$ to exact probability measures $(\bar{P}_+, \bar{P}_-)$ with identical 1- and 2-way marginals. Under any local opposite-target kernel, all 1- and 2-query correlations with $Z$ vanish identically on $(\bar{P}_+, \bar{P}_-)$.
2. Because unanimous disagreement across $M$ odd-weight disagreement vectors on a parity triple cannot hit exactly two coordinates of $J$, the positive double-flip penalty vanishes identically for every $M$, yielding leading triple bias $1 - 6a + 12a^2 - 8\cdot 2^M a^3$ (compared with $(1 - 2a)^3 = 1 - 6a + 12a^2 - 8a^3$ for independent flips).
3. On biased triples ($m_j, m_{jl}, m_J \neq 0$), exact symbolic expansion over $\mathbb{Q}$ combined with two elementary Parseval/parity inequalities on $\Delta(\{-1, +1\}^3)$ yields completely closed-form minimax bounds across all four regimes of $(0, 1/4]$.

## Claims

Let $c_0(a) = 1 - 2a$ and $d(a) = 2a$. Define the constants
$$
a_1 := \frac{1}{2\bigl(1 + 5^{1/3}\bigr)} \approx 0.184503,
\qquad
a_2 := \frac{1}{2\bigl(1 + (4\sqrt{2} - 3)^{1/3}\bigr)} \approx 0.209642,
$$
and the piecewise functions on $0 < a \le 1/4$:
$$
\beta_1(a) := c_0(a)^3 - d(a)^3 = 1 - 6a + 12a^2 - 16a^3,
$$
$$
\beta_3(a) := 1 - 6a + 12a^2 - 64a^3 \qquad (0 < a \le 1/8),
$$
$$
\beta_{12}(a) :=
\begin{cases}
1 - 6a + 12a^2 - 32a^3, & 0 < a \le a_1,\\[4pt]
\dfrac{\bigl(c_0(a)^3 - d(a)^3\bigr)^2}{8\,d(a)^3}, & a_1 \le a \le a_2,\\[8pt]
\dfrac{\sqrt{2} - 1}{2}\bigl(c_0(a)^3 - d(a)^3\bigr), & a_2 \le a \le 1/4.
\end{cases}
$$
Put
$$
\beta_{\mathrm{new}}(\delta) := \min\!\Bigl(\beta_3\bigl(\min(\delta, 1/8)\bigr),\ \beta_{12}(\delta)\Bigr),
\qquad
P_{\mathrm{new}}(\delta) := \frac{1 + \beta_{\mathrm{new}}(\delta)}{2}
\qquad (0 < \delta \le 1/4).
$$

1. **[proved]** (**Exact opposite-target triple identities and $M \le 3$ flip-rate property.**) Let $(Z, F_0, F_1, F_2) \in \{-1, +1\}^4$ be any joint distribution with $\mathbb{E}[Z] = \mathbb{E}[Z F_j] = \mathbb{E}[Z F_j F_l] = 0$ for all $j \neq l$, prior moments $m_j = \mathbb{E}[F_j]$, $m_{jl} = \mathbb{E}[F_j F_l]$, $m_J = \mathbb{E}[F_0 F_1 F_2]$, and triple correlation $t = \mathbb{E}[Z F_0 F_1 F_2]$. For $M \in \{1, 2, 3\}$ and $0 < a \le 2^{-M}$, draw $X^{(1)}, \dots, X^{(M)}$ independently from the law of $F$ given $-Z$, and independently across $j \in \{0, 1, 2\}$ set $Y_j = -F_j$ with probability $2^M a$ if $F_j(X^{(1)}) = \dots = F_j(X^{(M)}) = -F_j$ (and $Y_j = F_j$ otherwise). Then:
   - The marginal flip probability at coordinate $j$ is $a\,\psi_M(m_j) \le a$, where $\psi_1(m) = \psi_2(m) = 1 - m^2$ and $\psi_3(m) = 1 - m^4$.
   - All 1- and 2-query correlations vanish identically: $\mathbb{E}[Z Y_j] = \mathbb{E}[Z Y_j Y_l] = 0$.
   - With $\sigma_1 = \sum_j m_j^2$, $\sigma_2 = \sum_{j < l} m_{jl}^2$, $\tau_{12} = m_0 m_1 m_{01} + m_0 m_2 m_{02} + m_1 m_2 m_{12}$, and $\tau_{22} = m_{01} m_{02} m_{12}$, the 3-query correlation satisfies the exact identities:
     $$
     \mathbb{E}_{M=1}[Z Y_0 Y_1 Y_2] = t\bigl(c_0^3 - d^3\bigr),
     $$
     $$
     \mathbb{E}_{M=2}[Z Y_0 Y_1 Y_2] = t\Bigl[c_0^3 - 2 d^3 + d(2 d^2 - c_0^2)\sigma_1 + d^2(c_0 - 2 d)\sigma_2 + d^3(m_J^2 - t^2)\Bigr],
     $$
     $$
     \mathbb{E}_{M=3}[Z Y_0 Y_1 Y_2] = t\Bigl[1 - 6a + 12a^2 - 32a^3 - 32a^3 t^2 + 6a\bigl((4a - 1)\sigma_1 + 2a(1 - 8a)\sigma_2 + 4a\tau_{12} - 32a^2 \tau_{22}\bigr)\Bigr].
     $$

2. **[proved]** (**Exponential blocklength for general nonlinear adaptive 3-query binary LDCs above $P_{\mathrm{new}}(\delta)$.**) Let $0 < \delta \le 1/4$ and $s > P_{\mathrm{new}}(\delta)$. Every binary 3-query LDC $E : \{0, 1\}^k \to \{0, 1\}^n$ (possibly nonlinear) with a randomized decoder (possibly adaptive) that tolerates up to $\delta n$ worst-case bit flips and recovers every message bit with probability at least $s$ satisfies
   $$
   n \ \ge\ 2^{\Omega_{\delta, s}(k)}
   $$
   for all sufficiently large $k$. In particular:
   - $P_{\mathrm{new}}(\delta)$ is continuous and non-increasing on $(0, 1/4]$, strictly below both the Gál–Mills bound $\frac{1 + (1-2\delta)^3}{2}$ and the bound of `2026-12-03-codex-attack-ldc.md` at every $\delta \in (0, 1/4]$;
   - $P_{\mathrm{new}}(1/8) = 21/32 = 0.65625$, matching the linear-code threshold of `2026-12-03-codex-scheduled.md`;
   - $P_{\mathrm{new}}(1/5) = 8361/16000 = 0.5225625$ (vs. $0.576371$ in `2026-12-03-codex-attack-ldc.md` and $0.608$ in Gál–Mills);
   - $\lim_{\delta \uparrow 1/4} P_{\mathrm{new}}(\delta) = 1/2$ continuously (note that at $\delta \ge 1/4$ itself, worst-case unique decoding already implies minimum distance $> n/2$ and hence $n = \Omega(2^k)$ by the Plotkin bound, whereas $P_{\mathrm{new}}(\delta)$ applies on the entire sub-Plotkin regime $0 < \delta < 1/4$ and also under average-case decoding over near-uniform priors).

3. **[proved]** (**Exact $M \ge 4$ bias barrier for unneutralized unanimous flipping.**) For $M \ge 4$, the single-coordinate flip factor $\psi_M(m) = \frac{1+m}{2}(1-m)^M + \frac{1-m}{2}(1+m)^M$ exceeds $1$ on biased coordinates; specifically, $\psi_4(m) = (1 - m^2)(1 + 3m^2)$ attains $\max_{m \in [-1,1]} \psi_4(m) = 4/3 > 1$ at $m^2 = 1/3$, and for every $M \ge 4$, $\max_{m \in [-1,1]} \psi_M(m) > 1$. Thus unneutralized unanimous opposite-target flipping at rate $p_{\mathrm{flip}} = 2^M a$ violates the marginal flip budget $\mathbb{E}[B_j] \le a$ on biased nonlinear codes for all $M \ge 4$.

## Details

### 1. Proof of Claim 1 (Exact symbolic identities and flip-rate polynomials)

Fix $M \in \{1, 2, 3\}$ and $0 < a \le 2^{-M}$, and let $p_+(x) = \Pr(F = x \mid Z = +1)$, $p_-(x) = \Pr(F = x \mid Z = -1)$ for $x \in \{-1, +1\}^3$. Because $\mathbb{E}[Z] = \mathbb{E}[Z F_j] = \mathbb{E}[Z F_j F_l] = 0$, the Fourier expansions of $p_\pm$ are
$$
p_\pm(x) = \frac{1}{8}\Bigl(1 + \sum_{j=0}^2 m_j x_j + \sum_{j < l} m_{jl} x_j x_l + (m_J \pm t)\,x_0 x_1 x_2\Bigr).
$$
For any $j \in \{0, 1, 2\}$, conditional on $(F, X^{(1)}, \dots, X^{(M)})$, the flip indicator $B_j$ has mean
$$
p_j = 2^M a \prod_{r=1}^M \frac{1 - F_j X^{(r)}_j}{2} = a \prod_{r=1}^M \bigl(1 - F_j X^{(r)}_j\bigr),
$$
and the corrupted sign $Y_j = (1 - 2B_j) F_j$ has conditional mean $F_j(1 - 2 p_j)$.

**Marginal flip rate.** Conditioning on $Z = +1$ and $F_j = x_j$, the $M$ auxiliary coordinates $X^{(r)}_j$ are i.i.d. with mean $m_j$ (since $p_-$ and $p_+$ share the same 1-way marginals), so
$$
\mathbb{E}[B_j \mid Z = +1] = a\,\mathbb{E}_{F_j}\bigl[(1 - F_j m_j)^M\bigr]
= a\left(\frac{1 + m_j}{2}(1 - m_j)^M + \frac{1 - m_j}{2}(1 + m_j)^M\right) = a\,\psi_M(m_j),
$$
and identically for $Z = -1$. Expanding directly gives $\psi_1(m) = \psi_2(m) = 1 - m^2 \le 1$ and $\psi_3(m) = \frac{1-m^2}{2}((1-m)^2 + (1+m)^2) = (1 - m^2)(1 + m^2) = 1 - m^4 \le 1$.

**Vanishing 1- and 2-query correlations.** For any subset $T \subseteq \{0, 1, 2\}$, because the flip coins are independent across coordinates given $(F, X^{(1)}, \dots, X^{(M)})$ and $X^{(1)}, \dots, X^{(M)}$ are i.i.d. from $p_{-z}$ given $Z = z$,
$$
\mathbb{E}\Bigl[\prod_{j \in T} Y_j \;\Big|\; F = x, Z = z\Bigr]
= \Bigl(\prod_{j \in T} x_j\Bigr) \sum_{U \subseteq T} (-2a)^{|U|} \bigl(g_U(x, -z)\bigr)^M,
\qquad
g_U(x, -z) := \mathbb{E}_{u \sim p_{-z}}\Bigl[\prod_{j \in U} (1 - x_j u_j)\Bigr].
$$
For $|U| \le 2$, $g_U(x, -z)$ depends only on the 1- and 2-way marginals of $p_{-z}$:
$$
g_{\{j\}}(x, -z) = 1 - x_j m_j,
\qquad
g_{\{j,l\}}(x, -z) = 1 - x_j m_j - x_l m_l + x_j x_l m_{jl},
$$
neither of which depends on $z$. Because $p_+$ and $p_-$ also have identical 1- and 2-way marginals for $F$, we obtain $\mathbb{E}[\prod_{j \in T} Y_j \mid Z = +1] = \mathbb{E}[\prod_{j \in T} Y_j \mid Z = -1]$ whenever $|T| \in \{1, 2\}$, so $\mathbb{E}[Z Y_j] = \mathbb{E}[Z Y_j Y_l] = 0$.

**Exact 3-query identities.** For $T = \{0, 1, 2\}$,
$$
g_{\{0,1,2\}}(x, -z) = 1 - \sum_j x_j m_j + \sum_{j < l} x_j x_l m_{jl} - x_0 x_1 x_2(m_J - z t).
$$
Substituting $p_\pm(x)$ and $g_U(x, \mp 1)^M$ into $\mathbb{E}[Z Y_0 Y_1 Y_2] = \frac{1}{2}(\mathbb{E}[Y_0 Y_1 Y_2 \mid Z=+1] - \mathbb{E}[Y_0 Y_1 Y_2 \mid Z=-1])$ and summing over the 8 points $x \in \{-1, +1\}^3$ gives a polynomial in $(a, m_j, m_{jl}, m_J, t)$ whose exact $\mathbb{Q}$-coefficients are verified by direct expansion in `code/verify_opposite_target_ldc.py`:
- For $M = 1$: every $m_j, m_{jl}, m_J$ term cancels identically, leaving $t(1 - 6a + 12a^2 - 16a^3) = t(c_0^3 - d^3)$.
- For $M = 2$: grouping powers of $a$ gives $t[(1 - 6a + 12a^2 - 24a^3) - 8a^3 t^2 + (-2a + 8a^2 + 8a^3)\sigma_1 + (4a^2 - 24a^3)\sigma_2 + 8a^3 m_J^2]$, which equals $t[c_0^3 - 2d^3 + d(2d^2 - c_0^2)\sigma_1 + d^2(c_0 - 2d)\sigma_2 + d^3(m_J^2 - t^2)]$.
- For $M = 3$: the $a^3 m_j^2$ and $a^3 m_J^2$ terms cancel identically, leaving the exact expression stated in Claim 1.

---

### 2. Proof of Claim 2 (Full reduction, concentration, TV coupling, and minimax bounds)

We reuse the first two stages of `2026-12-03-codex-attack-ldc.md` verbatim. Let $F_j(X) \in \{-1, +1\}$ denote the $j$th encoded sign of $X \in \{-1, +1\}^k$.

#### Step 2.1: Correlation-rounded prior and short-observation cover
For any fixed constants $\chi \in (0, 1)$, $\eta \in (0, 1/36]$, and $\gamma > 0$:
1. Conditioning $X$ on at most $\lceil 2/\chi^2 \rceil$ codeword coordinates yields a message prior satisfying
   $$
   H(X) \ge k - L_\chi, \qquad \frac{1}{n^2}\sum_{j, l = 1}^n \bigl|\operatorname{Cov}(F_j(X), F_l(X))\bigr| \le \chi,
   \tag{1}
   $$
   with $L_\chi = \lceil 2/\chi^2 \rceil \log_2(4/\chi^2)$.
2. Unless
   $$
   k \ \le\ \frac{L_\chi}{1 - h_2((1 + \eta)/2)} + \frac{L_\chi + \log_2(2n)}{1 - h_2(1/2 - \gamma\eta/16)},
   \tag{2}
   $$
   the quantum random-access bound yields a target coordinate $i$ (write $Z = X_i$) and a set $S \subseteq [n]$ of size $|S| \le \gamma n / 2$ such that overwriting $S$ to a fixed constant leaves surviving positions $S^c = [n] \setminus S$ satisfying
   $$
   |\mathbb{E} Z| \le \eta, \qquad |\mathbb{E} Z F_j| \le \eta, \qquad |\mathbb{E} Z F_j F_l| \le \eta
   \qquad (j \neq l \in S^c).
   \tag{3}
   $$
   Consequently, for every $J \subseteq S^c$ of size $1$ or $2$ and every $z \in \{-1, +1\}$, letting $\mu_{J, z} = \mathbb{E}[\prod_{j \in J} F_j(X) \mid Z = z]$ and $m_J = \mathbb{E}[\prod_{j \in J} F_j(X)]$,
   $$
   |\mu_{J, z} - m_J| \ \le\ \frac{2\eta}{1 - \eta} \ \le\ 3\eta,
   \qquad
   \bigl|\operatorname{Cov}(F_j, F_l \mid Z = z) - \operatorname{Cov}(F_j, F_l)\bigr| \ \le\ 9\eta.
   \tag{4}
   $$

#### Step 2.2: Opposite-target corruption laws and flip-count concentration
Fix $0 < a < \delta$ with $a \le 2^{-M}$ ($M \in \{1, 2, 3\}$), and set $\gamma = \delta - a > 0$. Let $\mathcal{C}_M(a)$ denote the following corruption law on $X$ drawn from the prior in (1):
- Overwrite every position in $S$ to $+1$ (at most $\gamma n / 2$ flips).
- Sample $X^{(1)}, \dots, X^{(M)}$ independently from the prior conditioned on $Z(X^{(r)}) = -Z(X)$ (conditionally independent of $X$ given $Z(X)$).
- Independently over surviving positions $j \in S^c$, flip $F_j(X)$ with probability $2^M a \in (0, 1]$ if $F_j(X^{(1)}) = \dots = F_j(X^{(M)}) = -F_j(X)$, and leave it unchanged otherwise. Let $B_j \in \{0, 1\}$ be the flip indicator at $j \in S^c$ and $K = \sum_{j \in S^c} B_j$.

We bound $\mathbb{E}[K]$ and $\operatorname{Var}(K)$ over the **joint** randomness of $(X, X^{(1)}, \dots, X^{(M)})$ and the flip coins.

**Mean bound.** Conditional on $Z = z$, $\mathbb{E}[B_j \mid Z = z] = a\,\mathbb{E}_{X \sim \mu_z}[(1 - F_j(X)\mu_{\{j\}, -z})^M]$. By (4), $|\mu_{\{j\}, \pm z} - m_j| \le 3\eta$. Since $|1 - x u| \le 2$, replacing $\mu_{\{j\}, -z}$ by $m_j$ changes $(1 - F_j(X)\mu_{\{j\}, -z})^M$ by at most $3 M 2^{M-1} \eta$, and replacing the law of $F_j(X)$ under $\mu_z$ by the prior law changes the expectation by at most $\frac{1}{2}\cdot 3\eta \cdot 2^M = 3\cdot 2^{M-1} \eta$. Since $2^M a \le 1$ and $\psi_M(m_j) \le 1$ for $M \in \{1, 2, 3\}$,
$$
\bigl|\mathbb{E}[B_j \mid Z = z] - a\,\psi_M(m_j)\bigr| \ \le\ \frac{3}{2}(M + 1)\eta \ \le\ 6\eta,
\qquad
\mathbb{E}[K] \ \le\ (a + 6\eta)\,n.
\tag{5}
$$

**Variance bound.** For distinct $j, l \in S^c$, conditional on $(X, Z = z)$,
$$
\mathbb{E}[B_j B_l \mid X, Z = z] = a^2\Bigl(\mathbb{E}_{U \sim \mu_{-z}}\bigl[(1 - F_j(X)F_j(U))(1 - F_l(X)F_l(U))\bigr]\Bigr)^M.
$$
Expanding the inner expectation gives $A_j A_l + F_j(X)F_l(X)\,C_{jl, -z}$, where $A_j = 1 - F_j(X)\mu_{\{j\}, -z} \in [0, 2]$ and $C_{jl, z'} = \operatorname{Cov}_{\mu_{z'}}(F_j, F_l)$. Because both $A_j A_l$ and $A_j A_l + F_j(X)F_l(X)C_{jl, -z}$ lie in $[0, 4]$, the mean-value bound $|u^M - v^M| \le M 4^{M-1} |u - v|$ yields
$$
\bigl|\mathbb{E}[B_j B_l \mid X, Z = z] - a^2 A_j^M A_l^M\bigr| \ \le\ a^2 M 4^{M-1}\,|C_{jl, -z}|.
$$
Now $A_j^M$ is a function of the single binary variable $F_j(X) \in \{-1, +1\}$ taking values in $[0, 2^M]$, so $A_j^M = c_0 + c_1 F_j(X)$ with $|c_1| \le 2^{M-1}$, and likewise for $A_l^M$. Taking expectation over $X \sim \mu_z$ therefore gives
$$
\bigl|\operatorname{Cov}_{\mu_z}(A_j^M, A_l^M)\bigr| \ \le\ 4^{M-1}\,|C_{jl, z}|,
$$
and hence
$$
\bigl|\operatorname{Cov}(B_j, B_l \mid Z = z)\bigr| \ \le\ a^2 4^{M-1}\bigl(M |C_{jl, -z}| + |C_{jl, z}|\bigr)
\ \le\ \frac{M + 1}{4}\bigl(|\operatorname{Cov}(F_j, F_l)| + 9\eta\bigr),
$$
using $a^2 4^{M-1} = \frac{1}{4}(2^M a)^2 \le \frac{1}{4}$ and (4). By (5), $|\mathbb{E}[B_j \mid Z = +1] - \mathbb{E}[B_j \mid Z = -1]| \le 12\eta$, so $|\operatorname{Cov}_Z(\mathbb{E}[B_j \mid Z], \mathbb{E}[B_l \mid Z])| \le 36\eta^2$. By the law of total covariance and $M \le 3$,
$$
|\operatorname{Cov}(B_j, B_l)| \ \le\ |\operatorname{Cov}(F_j, F_l)| + 9\eta + 36\eta^2.
$$
Summing over $j, l \in S^c$ and using $\operatorname{Var}(B_j) \le 1/4$ and (1) gives
$$
\operatorname{Var}(K) \ \le\ \frac{n}{4} + n^2\bigl(\chi + 9\eta + 36\eta^2\bigr).
\tag{6}
$$
Provided $6\eta \le \gamma/4$, Chebyshev's inequality at distance $(\gamma/2 - 6\eta)n \ge \gamma n/4$ from $\mathbb{E}[K]$ gives
$$
\Pr\bigl(d_H(E(X), Y) > \delta n\bigr) \ \le\ \Pr\bigl(K > (a + \gamma/2)n\bigr)
\ \le\ \frac{4/n + 16\chi + 144\eta + 576\eta^2}{\gamma^2}.
\tag{7}
$$
The same budget bound (7) holds for any convex mixture $(1 - \theta)\mathcal{C}_1(a) + \theta\,\mathcal{C}_2(a)$ ($\theta \in [0, 1]$), since the mixture simply picks $\mathcal{C}_1(a)$ or $\mathcal{C}_2(a)$ once globally per codeword independently of $X$, and each component satisfies (7).

#### Step 2.3: Total-variation coupling on triples
Fix any triple $J = \{j_1, j_2, j_3\} \subseteq S^c$, and let $P_\pm(x) = \Pr(F_J(X) = x \mid Z = \pm 1)$ on $\{-1, +1\}^3$. Write $P_0 = \frac{1}{2}(P_+ + P_-)$, $\Delta = \frac{1}{2}(P_+ - P_-)$, and $\tilde{t} = \frac{1}{2}(\mu_{J, +1} - \mu_{J, -1})$. Expanding $\Delta$ in the Walsh basis, $\hat{\Delta}(\emptyset) = 0$ and $|\hat{\Delta}(U)| = \frac{1}{2}|\mu_{U, +1} - \mu_{U, -1}| \le 3\eta$ for all $1 \le |U| \le 2$ by (4). Therefore the signed measure $\tilde{P}_\pm(x) := P_0(x) \pm \frac{\tilde{t}}{8} x_1 x_2 x_3$ satisfies
$$
\max_{x \in \{-1, 1\}^3} \bigl|P_\pm(x) - \tilde{P}_\pm(x)\bigr| \ \le\ \frac{6 \cdot 3\eta}{8} = \frac{9}{4}\eta =: \epsilon_0.
$$
Set $\lambda := 8\epsilon_0 = 18\eta \le 1/2$, let $U(x) = 1/8$ be the uniform law on $\{-1, +1\}^3$, and define
$$
\bar{P}_0 := (1 - \lambda)P_0 + \lambda U,
\qquad
\bar{t} := (1 - \lambda)\tilde{t},
\qquad
\bar{P}_\pm(x) := \bar{P}_0(x) \pm \frac{\bar{t}}{8} x_1 x_2 x_3.
$$
Because $\tilde{P}_\pm(x) \ge P_\pm(x) - \epsilon_0 \ge -\epsilon_0$, we have $\bar{P}_\pm(x) = (1 - \lambda)\tilde{P}_\pm(x) + \epsilon_0 \ge \lambda\epsilon_0 \ge 0$, and $\sum_x \bar{P}_\pm(x) = 1$. Thus $(\bar{P}_+, \bar{P}_-)$ is a valid pair of probability distributions on $\{-1, +1\}^3$ with **exact** zero 1- and 2-way differences, satisfying all hypotheses of Claim 1. Moreover,
$$
P_\pm - \bar{P}_\pm = (1 - \lambda)(P_\pm - \tilde{P}_\pm) + \lambda(P_\pm - U)
\implies
\mathrm{TV}(P_\pm, \bar{P}_\pm) = \frac{1}{2}\|P_\pm - \bar{P}_\pm\|_1 \le \frac{1}{2}\bigl((1 - \lambda)\lambda + 2\lambda\bigr) \le \frac{3}{2}\lambda = 27\eta.
$$
By subadditivity of total variation on $(M + 1)$-fold products,
$$
\mathrm{TV}\bigl(P_+ \otimes P_-^{\otimes M},\ \bar{P}_+ \otimes \bar{P}_-^{\otimes M}\bigr) \ \le\ 27(M + 1)\eta,
$$
and symmetrically with $+$ and $-$ swapped. Since the corruption law on $J$ acts coordinatewise on $(F_J(X), F_J(X^{(1)}), \dots, F_J(X^{(M)}))$ and every product $Y_T$ lies in $[-1, +1]$, replacing $(P_+, P_-)$ by $(\bar{P}_+, \bar{P}_-)$ changes $\mathbb{E}[Y_T \mid Z = \pm 1]$ by at most $54(M + 1)\eta$. Using $|\mathbb{E} Z| \le \eta$ gives, for every nonempty $T \subseteq J$ and every $M \in \{1, 2, 3\}$,
$$
\Bigl|\mathbb{E}[Z Y_T] - \frac{1}{2}\bigl(\mathbb{E}_{\bar{P}_+ \otimes \bar{P}_-^{\otimes M}}[Y_T] - \mathbb{E}_{\bar{P}_- \otimes \bar{P}_+^{\otimes M}}[Y_T]\bigr)\Bigr|
\ \le\ \bigl(54(M + 1) + 1\bigr)\eta \ \le\ 217\eta.
\tag{8}
$$
In particular, by Claim 1:
- $|\mathbb{E}[Z Y_j]| \le 217\eta$ and $|\mathbb{E}[Z Y_j Y_l]| \le 217\eta$ for all distinct $j, l \in S^c$;
- $|\mathbb{E}[Z Y_J]| \le \sup_{(\bar{P}_0, \bar{t})} |E_{\mathrm{law}}(a; \bar{P}_0, \bar{t})| + 217\eta$ for every surviving triple $J$ and every corruption law (or convex mixture of laws) built from $M \in \{1, 2, 3\}$.

#### Step 2.4: Exact analytical minimax bounds on idealized triples
Fix any valid idealized triple $(\bar{P}_0, t)$ with $t \ge 0$ (by flipping the sign of $Z$, the case $t < 0$ is identical up to an overall minus sign). Non-negativity of $\bar{P}_\pm(x) = \bar{P}_0(x) \pm \frac{t}{8} x_0 x_1 x_2$ is equivalent to $\bar{P}_0(x) \ge t/8$ for all $x \in \{-1, +1\}^3$, so we can write
$$
\bar{P}_0 = t U + (1 - t)\,q
$$
for a probability distribution $q \in \Delta(\{-1, +1\}^3)$. Putting $s := 1 - t \in [0, 1]$, $u_j := \mathbb{E}_q[x_j]$, $v_{jl} := \mathbb{E}_q[x_j x_l]$, $w := \mathbb{E}_q[x_0 x_1 x_2]$, $S_1(q) := \sum_j u_j^2 \in [0, 3]$, $S_2(q) := \sum_{j < l} v_{jl}^2 \in [0, 3]$, and $W_2(q) := w^2 \in [0, 1]$, we have $m_j = s u_j$, $m_{jl} = s v_{jl}$, and $m_J = s w$.

We record three elementary inequalities valid for every $q \in \Delta(\{-1, +1\}^3)$:
1. **Even/odd Parseval inequality:** Splitting $q_{\mathrm{even}}(x) = \frac{q(x)+q(-x)}{2}$ and $q_{\mathrm{odd}}(x) = \frac{q(x)-q(-x)}{2}$, Parseval's identity gives $1 + S_2(q) = 8\sum_x q_{\mathrm{even}}(x)^2$ and $S_1(q) + W_2(q) = 8\sum_x q_{\mathrm{odd}}(x)^2$, so
   $$
   \bigl(1 + S_2(q)\bigr) - \bigl(S_1(q) + W_2(q)\bigr) = 8 \sum_{x \in \{-1,1\}^3} q(x)\,q(-x) \ \ge\ 0,
   \quad\text{i.e.,}\quad
   S_1(q) + W_2(q) \le 1 + S_2(q).
   \tag{9}
   $$
2. **Parity-split inequality:** Partitioning $\{-1, +1\}^3$ into $E_\pm = \{x : x_0 x_1 x_2 = \pm 1\}$ with total masses $p_\pm = \sum_{x \in E_\pm} q(x)$ ($p_+ + p_- = 1$) and partial moments $u_j^\pm = \sum_{x \in E_\pm} q(x) x_j$ ($|u_j^\pm| \le p_\pm$), we have $w = p_+ - p_-$ (so $1 - W_2(q) = 4 p_+ p_-$), $u_j = u_j^+ + u_j^-$, and $v_{kl} = u_j^+ - u_j^-$ for $\{j, k, l\} = \{0, 1, 2\}$. Hence
   $$
   \bigl|S_2(q) - S_1(q)\bigr| = \Bigl|-4\sum_{j=0}^2 u_j^+ u_j^-\Bigr| \ \le\ 12\,p_+ p_- = 3\bigl(1 - W_2(q)\bigr).
   \tag{10}
   $$
3. **Pairwise product lower bound:** Since $(x_0 x_1)(x_0 x_2)(x_1 x_2) = +1$, the four numbers $1 + v_{01} + v_{02} + v_{12}$, $1 + v_{01} - v_{02} - v_{12}$, $1 - v_{01} + v_{02} - v_{12}$, and $1 - v_{01} - v_{02} + v_{12}$ are all nonnegative (each equals $4\Pr_q(\cdot) \ge 0$). If $v_{01} v_{02} v_{12} < 0$, either all three $v_{jl} < 0$ (so $(-v_{01}) + (-v_{02}) + (-v_{12}) \le 1$) or one is negative and two are positive (say $v_{01} < 0 \le v_{02}, v_{12}$, so $(-v_{01}) + v_{02} + v_{12} \le 1$). In both cases AM–GM gives
   $$
   v_{01} v_{02} v_{12} \ \ge\ -\frac{1}{27}.
   \tag{11}
   $$

We now prove $|E_{\mathrm{law}}(a; t, q)| \le \beta_{\mathrm{new}}(a)$ analytically in each regime.

**Regime I ($0 < a \le 1/8$, using $\mathcal{C}_3(a)$).** By Claim 1,
$$
\frac{E_3(a; t, q)}{t} = (1 - 6a + 12a^2 - 32a^3) - 32a^3 t^2 + 6a\,Q_3,
$$
where $Q_3 = (4a - 1) s^2 S_1 + 2a(1 - 8a) s^2 S_2 + 4a s^3 \sum_{j < l} u_j u_l v_{jl} - 32a^2 s^3 v_{01} v_{02} v_{12}$.
- *Upper bound:* Since $|u_j u_l v_{jl}| \le |u_j u_l| \le \frac{u_j^2 + u_l^2}{2}$, summing over pairs gives $\sum_{j < l} u_j u_l v_{jl} \le S_1$, so $(4a - 1 + 4a s)s^2 S_1 \le (8a - 1)s^2 S_1 \le 0$ because $a \le 1/8$. Using $S_2 \le 3$ and (11) yields
  $$
  6a Q_3 \ \le\ 36 a^2 (1 - 8a)(1 - t)^2 + \frac{64}{9} a^3 (1 - t)^3.
  $$
  Subtracting $E_3$ from $\beta_3(a) = 1 - 6a + 12a^2 - 64a^3$ and factoring out $(1 - t) \ge 0$ gives
  $$
  \beta_3(a) - E_3(a; t, q) \ \ge\ (1 - t)\Bigl[\beta_3(a) + 32a^3 t(1 + t) - 36a^2(1 - 8a) t(1 - t) - \frac{64}{9} a^3 t(1 - t)^2\Bigr].
  $$
  On $a \in (0, 1/8]$ and $t \in [0, 1]$, we have $\beta_3(a) \ge \beta_3(1/8) = 5/16$, $36a^2(1 - 8a)t(1-t) \le 9a^2(1-8a) \le 1/48$ (maximized at $a = 1/12$), and $\frac{64}{9}a^3 t(1-t)^2 \le \frac{64}{9}\cdot\frac{1}{512}\cdot\frac{4}{27} = \frac{1}{486}$. Since $\frac{5}{16} - \frac{1}{48} - \frac{1}{486} > 0$, we obtain $E_3(a; t, q) \le \beta_3(a)$.
- *Lower bound:* Using $\sum_{j<l} u_j u_l v_{jl} \ge -S_1$, $2a(1-8a)S_2 \ge 0$, and $v_{01}v_{02}v_{12} \le 1$ gives $Q_3 \ge (4a - 1 - 4as)s^2 S_1 - 32a^2 s^3 \ge -3(1-t)^2 - 32a^2(1-t)^3$. Hence
  $$
  E_3(a; t, q) + \beta_3(a) \ \ge\ (1 + t)\beta_3(a) - 18a\,t(1-t)^2 - 192a^3\,t(1-t)^3.
  $$
  Because $\beta_3(a) \ge 5/16$, $18a \le 9/4$, $192a^3 \le 3/8$, and $(1-t)^3 \le (1-t)^2$, multiplying by $16$ gives
  $$
  16\bigl(E_3 + \beta_3(a)\bigr) \ \ge\ 5(1 + t) - 42\,t(1 - t)^2.
  $$
  Since $t(1-t)^2$ is strictly increasing on $[0, 1/3]$ with global maximum $4/27$ at $t = 1/3$, checking four intervals proves positivity immediately:
  - on $[0, 1/6]$: $42\,t(1-t)^2 \le 42\cdot\frac{25}{216} = \frac{175}{36} < 5 \le 5(1+t)$;
  - on $[1/6, 1/5]$: $42\,t(1-t)^2 \le 42\cdot\frac{16}{125} = 5.376 < \frac{35}{6} \le 5(1+t)$;
  - on $[1/5, 1/4]$: $42\,t(1-t)^2 \le 42\cdot\frac{9}{64} = 5.90625 < 6 \le 5(1+t)$;
  - on $[1/4, 1]$: $42\,t(1-t)^2 \le 42\cdot\frac{4}{27} = \frac{56}{9} < 6.25 \le 5(1+t)$.
  Thus $|E_3(a; t, q)| \le \beta_3(a)$ for all $a \in (0, 1/8]$. (For $\delta \in (1/8, a_0]$ where $\beta_{12}(\delta) > \beta_3(1/8) = 5/16$, the adversary runs $\mathcal{C}_3(1/8)$ at effective rate $a = 1/8 < \delta$.)

**Regimes II–IV ($a \in [1/8, 1/4]$, using the convex mixture $\mathcal{C}_{\mathrm{mix}}(\theta, a) = (1 - \theta)\mathcal{C}_1(a) + \theta\,\mathcal{C}_2(a)$).**
By Claim 1, with $\alpha = d(2d^2 - c_0^2)$, $\beta = d^2(c_0 - 2d)$, $\gamma_0 = d^3$, and $\Phi(a; q) := \alpha S_1(q) + \beta S_2(q) + \gamma_0 W_2(q)$,
$$
E_{\mathrm{mix}}(\theta, a; t, q) = t\Bigl[(1 - \theta)(c_0^3 - d^3) + \theta\bigl(c_0^3 - 2d^3 + (1 - t)^2\Phi(a; q) - d^3 t^2\bigr)\Bigr].
$$
Set $a_{\mathrm{mid}} := \frac{\sqrt{2} - 1}{2} \approx 0.207107$ (where $\alpha = 0$) and note $1/8 < 3/20 < 1/6 < a_1 < a_{\mathrm{mid}} < a_2 < 1/4$.

*Upper bound on $\Phi(a; q)$:*
- On $[1/8, 1/6]$: $\alpha < 0$, $\beta \ge 0$, and $\alpha + \beta = d c_0(d - c_0) \le 0$ (since $d = 2a \le 1/2 \le 1 - 2a = c_0$). By (10),
  $$
  \Phi(a; q) = \beta(S_2 - S_1) + (\alpha + \beta)S_1 + \gamma_0 W_2 \ \le\ 3\beta(1 - W_2) + \gamma_0 W_2 \ \le\ \max(3\beta, d^3),
  $$
  which equals $3\beta$ on $[1/8, 3/20]$ and $d^3$ on $[3/20, 1/6]$.
- On $[1/6, a_{\mathrm{mid}}]$: $\alpha \le 0$, $\beta \le 0$, $\gamma_0 > 0$, so immediately $\Phi(a; q) \le d^3 W_2 \le d^3$.
- On $[a_{\mathrm{mid}}, 1/4]$: $\alpha \ge 0$, $\beta < 0$, $\alpha + \beta = d c_0(d - c_0) \le 0$, and $\gamma_0 - \alpha = d(c_0^2 - d^2) \ge 0$. By (9),
  $$
  \Phi(a; q) = \alpha(S_1 - S_2 + W_2) + (\alpha + \beta)S_2 + (\gamma_0 - \alpha)W_2 \ \le\ \alpha + 0 + (\gamma_0 - \alpha) = d^3.
  $$
Hence $\Phi(a; q) \le d^3$ for **all** $a \in [3/20, 1/4]$, and $\Phi(a; q) \le 3\beta$ for $a \in [1/8, 3/20]$.

*Lower bound on $\Phi(a; q)$:* Directly from $0 \le S_1, S_2 \le 3$ and $W_2 \ge 0$, $\Phi(a; q) \ge L(a)$, where
$$
L(a) :=
\begin{cases}
3\alpha, & a \in [1/8, 1/6],\\
3\alpha + 3\beta = 3 d c_0(d - c_0), & a \in [1/6, a_{\mathrm{mid}}],\\
3\beta = 3 d^2(c_0 - 2d), & a \in [a_{\mathrm{mid}}, 1/4].
\end{cases}
$$

Now choose the explicit mixture weight
$$
\theta^*(a) := \min\!\left(1,\ \frac{1 + \sqrt{2}}{4}\cdot\frac{c_0^3 - d^3}{d^3}\right) \in [0, 1],
$$
so $\theta^*(a) = 1$ on $[1/8, a_2]$ and $\theta^*(a) = \frac{1+\sqrt{2}}{4}\frac{c_0^3 - d^3}{d^3} \in [0, 1]$ on $[a_2, 1/4]$.

- **Upper bound on $E_{\mathrm{mix}}(\theta^*, a; t, q)$:**
  - On $[3/20, 1/4]$, substituting $\Phi \le d^3$ and $(1 - t)^2 - t^2 = 1 - 2t$ reduces the upper envelope to the exact quadratic
    $$
    e_{\mathrm{hi}}(\theta^*, a; t) := t\bigl((c_0^3 - d^3) - 2\theta^* d^3 t\bigr).
    $$
    On $[3/20, a_1]$, $\theta^* = 1$ and $c_0^3 - d^3 \ge 4 d^3$, so $e_{\mathrm{hi}}$ increases on $[0, 1]$ with maximum $e_{\mathrm{hi}}(1) = c_0^3 - 3d^3 = \beta_{12}(a)$.
    On $[a_1, 1/4]$, the unconstrained vertex $t_* = \frac{c_0^3 - d^3}{4\theta^* d^3}$ lies in $[0, 1]$ (at $t_* \le 1$ on $[a_1, a_2]$ and $t_* = \frac{1}{1+\sqrt{2}} = \sqrt{2}-1$ on $[a_2, 1/4]$), giving
    $$
    \max_{t \in [0, 1]} e_{\mathrm{hi}}(\theta^*, a; t) = \frac{(c_0^3 - d^3)^2}{8\theta^* d^3} = \beta_{12}(a).
    $$
  - On $[1/8, 3/20]$ ($\theta^* = 1$, $\Phi \le 3\beta$), factoring $(1 - t)$ from $(c_0^3 - 3d^3) - e_{\mathrm{hi}}$ gives
    $$
    (c_0^3 - 3d^3) - E_2 \ \ge\ (1 - t)\Bigl[(c_0^3 - 3d^3) + d^3 t(1 + t) - 3\beta\,t(1 - t)\Bigr] \ \ge\ 0,
    $$
    since $c_0^3 - 3d^3 \ge (0.7)^3 - 3(0.3)^3 = 0.262$ while $3\beta\,t(1-t) \le \frac{3}{4}d^2(c_0 - 2d) \le \frac{3}{4}(0.3)^2(0.5) = 0.03375$.

- **Lower bound on $E_{\mathrm{mix}}(\theta^*, a; t, q)$:** Write $e_{\mathrm{lo}}(\theta^*, a; t)$ for the expression obtained by replacing $\Phi$ with $L(a)$.
  - *Subinterval $[1/8, 1/6]$ ($\theta^* = 1$, $L(a) = 3\alpha$):* Observe the exact identity $c_0^3 - 2d^3 + 3\alpha = (c_0 + d)(c_0 - 2d)^2 = (1 - 4a)^2 \ge 0$. Hence
    $$
    e_{\mathrm{lo}}(1, a; t) = t\Bigl[(1 - 4a)^2(1 - t)^2 + t\bigl(2(c_0^3 - 2d^3) - (c_0^3 - d^3)t\bigr)\Bigr] \ \ge\ 0,
    $$
    because $2(c_0^3 - 2d^3) - (c_0^3 - d^3)t \ge c_0^3 - 3d^3 > 0$ on $[1/8, 1/6]$.
  - *Subinterval $[1/6, a_2]$ ($\theta^* = 1$):* Write $a_{\mathrm{zero}} := \frac{1}{2(1 + 3^{1/3})} \approx 0.204725$ (where $c_0^3 = 3d^3$). Rewriting identically gives
    $$
    e_{\mathrm{lo}}(1, a; t) = (c_0^3 - 2d^3 + L(a))\,t(1 - t)^2 + t^2\bigl(2(c_0^3 - 2d^3) - (c_0^3 - d^3)t\bigr).
    $$
    On $[1/6, a_{\mathrm{mid}}]$, $c_0^3 - 2d^3 + L(a) = (c_0 - d)^3 - d^3 \ge -0.0661$; on $[a_{\mathrm{mid}}, a_2]$, $c_0^3 - 2d^3 + L(a) \ge -0.088$.
    - For $a \in [1/6, a_{\mathrm{zero}}]$: the second term is $\ge 0$ for all $t \in [0, 1]$, so $e_{\mathrm{lo}}(1, a; t) \ge -\frac{4}{27}(0.0661) > -0.0098 > -0.0252 \ge -\beta_{12}(a)$.
    - For $a \in [a_{\mathrm{zero}}, a_2]$: we first check $L(a) \ge -3d^3$ (on $[a_{\mathrm{mid}}, a_2]$ this follows from $c_0 \ge d$; on $[a_{\mathrm{zero}}, a_{\mathrm{mid}}]$, $c_0/d \le 3^{1/3} < \frac{1+\sqrt{5}}{2}$, so $c_0(c_0 - d) \le d^2$ and $L(a) = 3dc_0(d-c_0) \ge -3d^3$). If $t \le 2/3$, then $2(c_0^3 - 2d^3) - \frac{2}{3}(c_0^3 - d^3) \ge 2(0.0484) - \frac{2}{3}(0.1221) > 0$, so $e_{\mathrm{lo}} \ge -\frac{4}{27}(0.088) > -0.0131 > -\beta_{12}(a_2) \ge -\beta_{12}(a)$. If $t \in [2/3, 1]$, factoring $(1 - t)$ from $e_{\mathrm{lo}}(t) - e_{\mathrm{lo}}(1)$ gives
      $$
      \frac{e_{\mathrm{lo}}(1, a; t) - e_{\mathrm{lo}}(1, a; 1)}{1 - t}
      = (3d^3 - c_0^3) + d^3(t + t^2) + L(a)\,t(1 - t)
      \ \ge\ 0 + \frac{10}{9}d^3 - 3d^3\cdot\frac{2}{9} = \frac{4}{9}d^3 > 0,
      $$
      so $e_{\mathrm{lo}}(1, a; t) \ge e_{\mathrm{lo}}(1, a; 1) = c_0^3 - 3d^3 \ge -\beta_{12}(a)$ (the last inequality $3d^3 - c_0^3 \le \frac{(c_0^3 - d^3)^2}{8d^3}$ is equivalent to $R^2 + 8R - 16 \ge 0$ for $R = (c_0^3 - d^3)/d^3$, which holds precisely for $a \le a_2$).
  - *Subinterval $[a_2, 1/4]$ ($\theta^* = \frac{1+\sqrt{2}}{4}\frac{c_0^3 - d^3}{d^3}$, $L(a) = 3\beta \ge -3d^3$):* At $t = 1$,
    $$
    e_{\mathrm{lo}}(\theta^*, a; 1) = c_0^3 - (1 + 2\theta^*)d^3 = -\frac{\sqrt{2} - 1}{2}(c_0^3 - d^3) = -\beta_{12}(a).
    $$
    Factoring $(1 - t)$ from $e_{\mathrm{lo}}(\theta^*, a; t) - e_{\mathrm{lo}}(\theta^*, a; 1)$ and using $3\beta \ge -3d^3$ yields
    $$
    \frac{e_{\mathrm{lo}}(\theta^*, a; t) - e_{\mathrm{lo}}(\theta^*, a; 1)}{1 - t}
    \ \ge\ \frac{\sqrt{2} - 1}{2}(c_0^3 - d^3) + \theta^* d^3\bigl(t + t^2 - 3t(1 - t)\bigr)
    = (c_0^3 - d^3)\left[\frac{\sqrt{2} - 1}{2} + \frac{\sqrt{2} + 1}{4}(4t^2 - 2t)\right].
    $$
    Since $4t^2 - 2t = (2t - \tfrac{1}{2})^2 - \frac{1}{4} \ge -\frac{1}{4}$ for all $t$, the bracket is at least $\frac{7\sqrt{2} - 9}{16} > 0.056 > 0$, so $e_{\mathrm{lo}}(\theta^*, a; t) \ge -\beta_{12}(a)$ for all $t \in [0, 1]$.

This completes the proof that $|E_{\mathrm{law}}(a; t, q)| \le \beta_{\mathrm{new}}(a)$ for every $a \in (0, 1/4]$ and every valid $(t, q)$.

#### Step 2.5: Adaptive decision tree bound and exponential length
Fix any decoder seed and target $i$, prune overwritten positions ($S$) and repeated queries, and view the resulting adaptive decoder as a binary decision tree of depth at most $3$. Each leaf $\ell$ querying $m_\ell \le 3$ distinct surviving positions has indicator $2^{-m_\ell}\prod_{r=1}^{m_\ell}(1 + y_r Y_{j_r})$ for the path signs $y_r \in \{-1, +1\}$. Expanding the product and applying (3), (8), and Step 2.4 bounds the correlation of $\mathbf{1}_\ell$ with $Z$ by
$$
\bigl|\mathbb{E}[Z\,\mathbf{1}_\ell]\bigr|
\ \le\ 2^{-m_\ell}\Bigl(\eta + 3\cdot 217\eta + 3\cdot 217\eta + \beta_{\mathrm{new}}(a) + 217\eta\Bigr)
\ =\ 2^{-m_\ell}\bigl(\beta_{\mathrm{new}}(a) + 1520\eta\bigr).
$$
Summing $2^{-m_\ell}$ over all leaves equals $1$ (by traversing the tree with independent uniform answers), so averaging over the decoder's randomness bounds the unconditional decoding success probability by
$$
\Pr\bigl(D(Y) = Z\bigr) \ \le\ \frac{1 + \beta_{\mathrm{new}}(a) + 1520\eta}{2} = P_{\mathrm{new}}(a) + 760\eta.
\tag{12}
$$
Now let $s > P_{\mathrm{new}}(\delta)$ and put $\Delta = s - P_{\mathrm{new}}(\delta) > 0$. By continuity of $P_{\mathrm{new}}$ on $(0, 1/4]$, choose $a \in (0, \delta)$ (with $a = 1/8$ if $\delta \in (1/8, a_0]$) so that $P_{\mathrm{new}}(a) \le P_{\mathrm{new}}(\delta) + \Delta/4$, and set $\gamma = \delta - a > 0$. Choose constants $\eta, \chi > 0$ small enough that $6\eta \le \gamma/4$, $760\eta \le \Delta/8$, and $(16\chi + 144\eta + 576\eta^2)/\gamma^2 \le \Delta/16$. For all sufficiently large $n$ (ensuring $4/(n\gamma^2) \le \Delta/16$), (7) bounds the out-of-budget probability by $\Delta/8$, so the worst-case LDC guarantee gives $\Pr(D(Y) = Z) \ge s - \Delta/8$. Together with (12) this yields $s - \Delta/8 \le P_{\mathrm{new}}(\delta) + 3\Delta/8$, contradicting $\Delta = s - P_{\mathrm{new}}(\delta)$. Hence (2) must hold, giving $k \le C_1(\delta, s) + C_2(\delta, s)\log_2(2n)$, i.e., $n \ge 2^{\Omega_{\delta, s}(k)}$.

---

### 3. Proof of Claim 3 ($M \ge 4$ bias barrier)

For $M = 4$, direct expansion gives
$$
\psi_4(m) = \frac{1 + m}{2}(1 - m)^4 + \frac{1 - m}{2}(1 + m)^4
= \frac{1 - m^2}{2}\bigl((1 - m)^3 + (1 + m)^3\bigr)
= (1 - m^2)(1 + 3m^2) = 1 + 2m^2 - 3m^4.
$$
At $m^2 = 1/3$, $\psi_4(1/\sqrt{3}) = 1 + \frac{2}{3} - \frac{1}{3} = \frac{4}{3} > 1$. For general $M \ge 4$, differentiating $\psi_M(m)$ at $m = 0$ gives $\psi_M(0) = 1$, $\psi'_M(0) = 0$, and
$$
\psi''_M(0) = M(M - 1) - 2M = M(M - 3) > 0 \qquad (M \ge 4),
$$
so $m = 0$ is a strict local minimum of $\psi_M$ for every $M \ge 4$, and $\max_{m \in [-1, 1]} \psi_M(m) > 1$. Thus on a code whose coordinates have bias $m_j = 1/\sqrt{3}$, unanimous opposite-target flipping at rate $2^M a$ has expected flip fraction $a\,\psi_M(m_j) > a$, exceeding the noise budget.

---

### 4. Quantitative comparison table

| $\delta$ | Gál–Mills (2012) | `2026-12-03-codex-attack-ldc` | **$P_{\mathrm{new}}(\delta)$ (ours, general nonlinear)** | Active regime | Linear-only ref (`2026-12-03-codex-scheduled`) |
|---:|---:|---:|---:|---|---:|
| $0.0500$ | $0.864500$ | $0.864000$ | **$0.861000$** | I ($M = 3$) | $0.856875$ |
| $0.0800$ | $0.796352$ | $0.794304$ | **$0.782016$** | I ($M = 3$) | $0.779100$ |
| $0.1000$ | $0.756000$ | $0.752000$ | **$0.728000$** | I ($M = 3$) | $0.727500$ |
| $0.1250$ | $0.710938$ | $0.703125$ | **$0.656250$** ($21/32$) | I ($M = 3$) | $0.656250$ |
| $0.1400$ | $0.686624$ | $0.675648$ | **$0.653696$** | II ($M = 2$, $t=1$) | $0.632400$ |
| $0.1500$ | $0.671500$ | $0.658000$ | **$0.631000$** | II ($M = 2$, $t=1$) | $0.615000$ |
| $1/6$ | $0.648148$ | $0.629630$ | **$0.592593$** | II ($M = 2$, $t=1$) | $0.583333$ |
| $0.1800$ | $0.631072$ | $0.607744$ | **$0.561088$** | II ($M = 2$, $t=1$) | $0.555600$ |
| $0.1900$ | $0.619164$ | $0.591728$ | **$0.538335$** | III ($M = 2$, interior) | $0.533400$ |
| $0.2000$ | $0.608000$ | $0.576371$ | **$0.522563$** ($8361/16000$) | III ($M = 2$, interior) | $0.510000$ |
| $0.2100$ | $0.597556$ | $0.562754$ | **$0.512532$** | IV ($M_1/M_2$ mix) | $0.500000$ |
| $0.2200$ | $0.587808$ | $0.550840$ | **$0.509365$** | IV ($M_1/M_2$ mix) | $0.500000$ |
| $0.2300$ | $0.578732$ | $0.540506$ | **$0.506226$** | IV ($M_1/M_2$ mix) | $0.500000$ |
| $0.2400$ | $0.570304$ | $0.531635$ | **$0.503108$** | IV ($M_1/M_2$ mix) | $0.500000$ |
| $0.2500$ | $0.562500$ | $0.524114$ | **$0.500000$** ($1/2$) | IV ($M = 1$ limit) | $0.500000$ |

## Verification

Run `python3 attempts/locally-decodable-codes-3-query/code/verify_opposite_target_ldc.py`. All checks pass cleanly:

1. **Exact $\mathbb{Q}$-symbolic polynomial verification:** Expands the full 8-point sum over $\{-1, +1\}^3$ in exact rational arithmetic (`fractions.Fraction`) for $M = 1, 2, 3$, confirming $\mathbb{E}[Z Y_0] \equiv 0$, $\mathbb{E}[Z Y_0 Y_1] \equiv 0$, and the exact closed-form expressions for $\mathbb{E}[Z Y_0 Y_1 Y_2]$ in Claim 1.
2. **Exact flip-rate polynomials:** Confirms $\psi_1(m) = \psi_2(m) = 1 - m^2 \le 1$, $\psi_3(m) = 1 - m^4 \le 1$, and $\psi_4(m) = (1 - m^2)(1 + 3m^2)$ hitting $832/625 = 1.3312 > 1$ at $m = 3/5$ (peak $4/3$ at $m^2 = 1/3$).
3. **Moment inequalities and minimax check:** Tests (9), (10), (11) across all $255$ nonempty uniform subsets of $\{-1, +1\}^3$ plus $2{,}000$ Dirichlet samples (minimum slacks $\ge -2.22 \times 10^{-16}$, min $v_{01}v_{02}v_{12} = -1/27$), confirms $\max_{(t, q)} |E_{\mathrm{law}}(\delta; t, q)| \le \beta_{\mathrm{new}}(\delta) + 1.11 \times 10^{-16}$ across $19$ grid points spanning all four regimes, and certifies the exact rationals $P_{\mathrm{new}}(1/8) = 21/32$ and $P_{\mathrm{new}}(1/5) = 8361/16000$.
4. **Finite biased nonlinear code check:** Constructs an explicit $4$-bit-message, $5$-bit-codeword nonlinear code with exact $\eta = 0$ and strongly biased coordinates ($m_2 = +1/2$, $m_4 = -1/2$, $\chi = 0.280$), computes the exact received-word distribution under $\mathcal{C}_3(1/8)$, $\mathcal{C}_2(1/5)$, and the optimal $(M=1, M=2)$ mixture at $a = 0.22$, verifies $\mathbb{E}[K] \le an$ and $\operatorname{Var}(K) \le n/4 + n^2\chi$, and computes the exact optimal adaptive 3-query decision-tree success probability by dynamic programming ($0.56641 \le 0.65625$, $0.51700 \le 0.52256$, and $0.50685 \le 0.50936$).

No Lean 4 solution to the frozen open problem statement is claimed (the frozen statement asks for super-polynomial length at every constant $\delta, \varepsilon > 0$).

## Novelty check

We checked all four prior repository attempts (`2026-12-02-codex-open-codes.md`, `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-ldc.md`, `2026-12-06-claude-opus-5-5-audit-correlated-hash.md`) as well as the primary literature on high-correctness 3-query LDCs: Gál and Mills (2012), Cheraghchi, Gál, and Mills (ECCC TR12-172), Alrabiah, Guruswami, Kothari, and Manohar (STOC 2023), and Janzer and Manohar (arXiv:2411.14276). Gál and Mills (2012) and Cheraghchi–Gál–Mills (2012) analyze independent bit flips / uniform fixed-weight noise; `2026-12-03-codex-scheduled.md` analyzes binary *linear* codes via conditioned linear hashes; and `2026-12-03-codex-attack-ldc.md` analyzes general nonlinear codes via a single *same-target* neutralized auxiliary message. To our knowledge, opposite-target multi-auxiliary unanimous disagreement flipping ($M = 1, 2, 3$), the resulting neutralization-free flip-rate bounds $\psi_M(m) \le 1$ ($M \le 3$) and $M \ge 4$ bias barrier, and the sharpened closed-form nonlinear threshold $P_{\mathrm{new}}(\delta)$ (matching the linear Schur-triple bound at $\delta = 1/8$ and reaching $1/2$ continuously as $\delta \uparrow 1/4$) are new.

## Dead ends

- **Message-dependent hash filters for linear codes:** Before pivoting to general nonlinear codes, we tested extending `2026-12-03-codex-scheduled.md` on binary linear 3-LDCs by allowing message-dependent flip probabilities $\phi_+(X(v), H(v))$ and $\phi_-(X(v), H(v))$ (using $H(b) = 0$ and the parity relation $X(v_1) + X(v_2) + X(v_3) = X(b)$). Direct optimization over $\mathbb{F}_2^d$ for $d = 1, 2, 3$ yielded zero improvement over the message-independent Schur-triple bound of `2026-12-03-codex-scheduled.md` (the optimal linear-code threshold remained stuck at $\delta_* = 1/\sqrt{24}$).
- **Unneutralized $M \ge 4$ opposite-target flipping:** Claim 3 proves that unanimous disagreement flipping at rate $2^M a$ fails the marginal flip budget $\mathbb{E}[B_j] \le a$ on biased coordinates for every $M \ge 4$. Rescaling $p_{\mathrm{flip}} = a / \max_m \psi_M(m)$ or activating lower disagreement counts $k < M$ introduces double-flip penalties ($c_2 > 0$); numerical optimization over all symmetric local rules $(r_0, \dots, r_M) \in [0, 1]^{M+1}$ for $M = 4, 5$ confirmed worse triple correlation on unbiased parity triples than $M = 2, 3$.
- **Breaking $1/2$ below $\delta = 1/4$ for nonlinear codes:** Even though pure $M = 2$ pushes the unbiased ($t = 1$) parity triple correlation negative once $\delta > \frac{1}{2(1 + 3^{1/3})} \approx 0.204725$, biased triples with $t \in (0, 1)$ and $q$ supported on even-parity strings retain strictly positive correlation $\approx t((c_0^3 - d^3) - 2d^3 t) > 0$ for all $\delta < 1/4$. Thus local coordinatewise opposite-target mixtures cannot force $P(\delta) = 1/2$ strictly below $\delta = 1/4$; closing the gap to $\delta_* = 1/\sqrt{24}$ (or to small $\delta > 0$) for nonlinear codes requires a genuinely non-coordinatewise or global-coupling corruption law.

## References

- A. Gál and A. Mills, "Three-Query Locally Decodable Codes with Higher Correctness Require Exponential Length," *ACM Trans. Comput. Theory*, vol. 3, no. 2, Art. 5, 2012.
- M. Cheraghchi, A. Gál, and A. Mills, "Correctness and Corruption of Locally Decodable Codes," *ECCC* TR12-172, 2012.
- I. Kerenidis and R. de Wolf, "Exponential lower bound for 2-query locally decodable codes via a quantum argument," *J. Comput. System Sci.*, vol. 69, no. 3, pp. 395–420, 2004.
- O. Alrabiah, V. Guruswami, P. K. Kothari, and P. Manohar, "A Near-Cubic Lower Bound for 3-Query Locally Decodable Codes from Semirandom CSP Refutation," *Proc. 55th ACM STOC*, 2023 (arXiv:2308.15403).
- O. Janzer and P. Manohar, "A $k^{q/(q-2)}$ Lower Bound for Odd Query Locally Decodable Codes from Bipartite Kikuchi Graphs," arXiv:2411.14276v2, 2025.
- Prior repository attempts: `attempts/locally-decodable-codes-3-query/2026-12-02-codex-open-codes.md`, `attempts/locally-decodable-codes-3-query/2026-12-03-codex-scheduled.md`, `attempts/locally-decodable-codes-3-query/2026-12-03-codex-attack-ldc.md`, `attempts/locally-decodable-codes-3-query/2026-12-06-claude-opus-5-5-audit-correlated-hash.md`.
