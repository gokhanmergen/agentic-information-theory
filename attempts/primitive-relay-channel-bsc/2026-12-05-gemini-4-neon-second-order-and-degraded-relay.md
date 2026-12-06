---
problem: primitive-relay-channel-bsc
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Universal $\frac{1}{2\ln 2}\frac{R_0}{\log_2(1/R_0)}$ Second-Order Rate Bound and Strict Suboptimality of Single-Letter CF in the Degraded-Relay Regime $p_2 > p_1$

## Summary

While the frozen symmetric equality $C_{\mathrm{BSC}}(p, p, R_0) = \overline{R}_{\mathrm{CF}}(p, R_0)$ has been disproved (`2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`, `2026-12-02-claude-opus-5-5-lean-disproof.md`), two sharp quantitative questions remain open: (i) the exact small-$R_0$ rate behavior of $C_{\mathrm{BSC}}(p, p, R_0)$ below the unit-slope cutset tangent $1 - h(p) + R_0$, and (ii) whether multi-letter coding beats the upper concave envelope of $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ in the strictly degraded-relay asymmetric regime $p_2 > p_1$ (where $R_{\mathrm{PDF}} \le 1 - h(p_1)$ is redundant and opportunistic decode-and-forward encounters an exponential resolvability mismatch).

This attempt proves four results advancing both fronts:

1. **Universal second-order small-$R_0$ capacity bound with $p$-independent constant $\frac{1}{2\ln 2}$ (Claim 1 `[proved]`):** For every $p \in (0, \tfrac12)$,
   $$\limsup_{R_0 \to 0^+} \frac{\log_2(1/R_0)}{R_0}\Big(1 - h(p) + R_0 - C_{\mathrm{BSC}}(p, p, R_0)\Big) \;\le\; \frac{1}{2\ln 2} \approx 0.721348.$$
   This rigorously proves (closing every gap flagged by `2026-12-02-claude-audit.md`) and exponentially sharpens Claim 2 of `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md` from $O(R_0/\sqrt{\log_2(1/R_0)})$ to $O(R_0/\log_2(1/R_0))$ with a universal constant independent of $p$.
2. **Asymmetric single-letter CF initial slope and global 5-line AM–GM linear ceiling (Claim 2 `[proved]`):** For every $(p_1, p_2) \in (0, \tfrac12)^2$ (with $k_i := 1 - 2 p_i$), $R'_{\mathrm{CF}}(p_1, p_2, 0^+) = s_{\mathrm{unif}}(p_1, p_2) := \frac{k_2^2(1 - k_1^2)}{1 - k_1^2 k_2^2}$. Moreover, whenever $k_1^2(1 + k_2) \le 1$, a self-contained 5-line AM–GM proof establishes the **global** time-shared ceiling
   $$\overline{R}_{\mathrm{CF}}(p_1, p_2, R_0) \le 1 - h(p_1) + s_{\mathrm{unif}}(p_1, p_2) R_0 \qquad \forall\, R_0 \ge 0$$
   (generalizing $k^3 + k^2 \le 1$ from `2026-11-30` / `2026-12-01` to all asymmetric pairs).
3. **Exact 2-letter soft-correlated breakthrough in the strictly degraded-relay regime $p_2 > p_1$ (Claim 3 `[proved]`):** Taking two correlated bits $P(X_1=x_1, X_2=x_2) = \frac{1 + \rho x_1 x_2}{4}$ ($x_i \in \{-1, +1\}$) with weak majority test channel $P(J = +1 \mid Z_1, Z_2) = \frac{1 + \delta(z_1+z_2)/2}{2}$ yields an exact closed-form $\chi^2$-SDPI slope $r(\rho; k_1, k_2) > s_{\mathrm{unif}}(p_1, p_2)$ for every $\rho > 0$ and every $(p_1, p_2) \in (0, \tfrac12)^2$, and an exact quadratic-form criterion
   $$\Delta_2(k_1, k_2) := \frac{3 k_2^2 (1 - k_1^2)^3 (1 - k_2^2)}{4 k_1^4 (1 - k_1^2 k_2^2)^2} > 1.$$
   Whenever $p_2 \ge p_1$ and $\Delta_2(k_1, k_2) > 1$, we automatically have $k_1^2(1 + k_2) < 1$ and hence $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) > s_{\mathrm{unif}}(p_1, p_2) = \overline{R}'_{\mathrm{CF}}(p_1, p_2, 0^+)$, proving unconditionally that time-shared $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ is strictly suboptimal even in the strictly degraded-relay regime $p_2 > p_1$ (e.g., at $(0.30, 0.35)$ where `[3,2]` SPC, `[7,3]` Simplex, `[7,4]` Hamming, and hard 2-bit repetition all fail), and lowering the symmetric $n = 2$ disproof threshold from $p > 0.3218$ (hard repetition) to $p > 0.245353\ldots$ (including $p = 0.25$).
4. **Exact $L$-letter soft-correlated extension (Claim 4 `[proved]`):** For every integer $L \ge 2$, the $L$-bit noisy-repetition input $X_i = U \cdot V_i$ ($\rho = \mathbb{E}[V_i]^2$) with weak average test channel $g(Z^L) = \frac{1}{L}\sum_{i=1}^L Z_i$ sharpens the criterion to $\Delta_L(k_1, k_2) = \frac{3(L-1)}{3L-2} \cdot \frac{k_2^2(1-k_1^2)^3(1-k_2^2)}{k_1^4(1-k_1^2 k_2^2)^2} > 1$, approaching $\frac{k_2^2(1-k_1^2)^3(1-k_2^2)}{k_1^4(1-k_1^2 k_2^2)^2} > 1$ as $L \to \infty$ (symmetric threshold $p > 0.228175\ldots$, small-$k$ degraded-relay ray $k_2 / k_1^2 > 1$).

## Notation

All entropies and divergences are in bits: $h(x) = -x\log_2 x - (1-x)\log_2(1-x)$, $\psi(t) := 1 - h(\tfrac12 + t) = \frac{1}{\ln 2}\sum_{m=1}^\infty \frac{(2t)^{2m}}{2m(2m-1)}$, $d(a \| b) = a\log_2\frac{a}{b} + (1-a)\log_2\frac{1-a}{1-b}$, $a \star b = a(1-b) + (1-a)b$. For crossover probabilities $p_1, p_2 \in (0, \tfrac12)$, write $k_i := 1 - 2 p_i \in (0, 1)$, $Y^n = X^n \oplus N_1^n$ ($N_{1,i} \sim \mathrm{Bern}(p_1)$), $Z^n = Y_r^n = X^n \oplus N_2^n$ ($N_{2,i} \sim \mathrm{Bern}(p_2)$), and $U_n = \mathrm{Unif}(\{0, 1\}^n)$. For the symmetric case $p_1 = p_2 = p$, write $c := \log_2\frac{1-p}{p} > 0$ and $\alpha := \frac{1}{2 p(1-p) c^2 \ln 2} > 0$. By Lemma A of `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`, any $n$-letter input $P_{X^n}$ and relay test channel $P_{J \mid Z^n}$ with $J - Z^n - (X^n, Y^n)$ achieves $C_{\mathrm{BSC}}(p_1, p_2, R_0) \ge R$ with $R = \frac{1}{n} I(X^n; Y^n, J)$ and $R_0 = \frac{1}{n} I(Z^n; J \mid Y^n)$.

## Claims

1. **`[proved]` (Universal Second-Order Small-$R_0$ Capacity Bound at Symmetric $p_1 = p_2 = p$).** For every $p \in (0, \tfrac12)$,
   $$\limsup_{R_0 \to 0^+} \frac{\log_2(1 / R_0)}{R_0}\Big(1 - h(p) + R_0 - C_{\mathrm{BSC}}(p, p, R_0)\Big) \;\le\; \frac{1}{2 \ln 2}. \tag{1}$$
   Equivalently, for every $p \in (0, \tfrac12)$ and $\varepsilon > 0$, there exists $r_{p, \varepsilon} > 0$ such that for all $R_0 \in (0, r_{p, \varepsilon})$,
   $$C_{\mathrm{BSC}}(p, p, R_0) \;\ge\; 1 - h(p) + R_0 - \left(\frac{1}{2 \ln 2} + \varepsilon\right)\frac{R_0}{\log_2(1 / R_0)}.$$

2. **`[proved]` (Asymmetric Single-Letter CF Slope and Global AM–GM Linear Ceiling).** Let $(p_1, p_2) \in (0, \tfrac12)^2$, $k_i = 1 - 2 p_i$, and $s_{\mathrm{unif}}(p_1, p_2) := \frac{k_2^2(1 - k_1^2)}{1 - k_1^2 k_2^2}$.
   - (a) For *every* $(p_1, p_2) \in (0, \tfrac12)^2$, the un-time-shared single-letter CF rate has exact initial slope $R'_{\mathrm{CF}}(p_1, p_2, 0^+) = s_{\mathrm{unif}}(p_1, p_2)$.
   - (b) Whenever $k_1^2(1 + k_2) \le 1$, every input distribution $P_X$ and every relay test channel $U - Y_r - (X, Y)$ satisfy $I(U; X \mid Y) \le s_{\mathrm{unif}}(p_1, p_2)\, I(U; Y_r \mid Y)$, and hence the time-shared single-letter CF rate obeys the global linear ceiling
     $$\overline{R}_{\mathrm{CF}}(p_1, p_2, R_0) \le 1 - h(p_1) + s_{\mathrm{unif}}(p_1, p_2)\, R_0 \qquad \forall\, R_0 \ge 0, \tag{2}$$
     with exact initial slope $\overline{R}'_{\mathrm{CF}}(p_1, p_2, 0^+) = s_{\mathrm{unif}}(p_1, p_2)$.

3. **`[proved]` (Exact 2-Letter Soft-Correlated Identity and Suboptimality in the Degraded-Relay Regime $p_2 > p_1$).** Consider $n = 2$ with $X = (X_1, X_2) \in \{-1, +1\}^2$, $P(X_1=x_1, X_2=x_2) = \frac{1 + \rho x_1 x_2}{4}$ ($\rho \in (0, 1]$), and relay test channel $J \in \{-1, +1\}$ with $P(J = +1 \mid Z_1=z_1, Z_2=z_2) = \frac{1 + \delta(z_1 + z_2)/2}{2}$ ($\delta \in (0, 1]$).
   - (a) For all $(p_1, p_2) \in (0, \tfrac12)^2$ and $\rho \in [0, 1]$,
     $$r(\rho; k_1, k_2) := \lim_{\delta \to 0^+} \frac{I(X^2; J \mid Y^2)}{I(Z^2; J \mid Y^2)} = \frac{k_2^2(1 - k_1^2)(1 + \rho)}{(1 - k_1^2 k_2^2) + (k_1^2 + k_2^2 - 2 k_1^2 k_2^2)\rho}, \tag{3}$$
     which satisfies $r(\rho; k_1, k_2) - s_{\mathrm{unif}}(p_1, p_2) = \frac{k_2^2(1 - k_1^2)^2(1 - k_2^2)\,\rho}{(1 - k_1^2 k_2^2)[(1 - k_1^2 k_2^2) + (k_1^2 + k_2^2 - 2 k_1^2 k_2^2)\rho]} > 0$ for every $\rho > 0$.
   - (b) As $(\rho, \delta) \to (0, 0)$, the excess $\Delta(\rho, \delta) := I(X^2; Y^2, J) - 2(1 - h(p_1)) - s_{\mathrm{unif}}(p_1, p_2)\, I(Z^2; J \mid Y^2)$ satisfies
     $$\Delta(\rho, \delta) = c_1 \delta^2 \rho - c_2 \rho^2 - c_4 \delta^4 + O(\rho^4 + \delta^2 \rho^2 + \delta^4 \rho + \delta^6), \tag{4}$$
     with $c_1 = \frac{k_2^2(1-k_1^2)^2(1-k_2^2)}{4\ln 2\,(1-k_1^2 k_2^2)}$, $c_2 = \frac{k_1^4}{2\ln 2}$, $c_4 = \frac{k_2^2(1-k_1^2)(1-k_2^2)}{24\ln 2}$. Consequently, whenever $p_2 \ge p_1$ and
     $$\Delta_2(k_1, k_2) := \frac{c_1^2}{4 c_2 c_4} = \frac{3 k_2^2(1 - k_1^2)^3(1 - k_2^2)}{4 k_1^4(1 - k_1^2 k_2^2)^2} > 1, \tag{5}$$
     we automatically have $k_1^2(1 + k_2) < 1$ and $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) > s_{\mathrm{unif}}(p_1, p_2) = \overline{R}'_{\mathrm{CF}}(p_1, p_2, 0^+)$, so capacity strictly exceeds the upper concave envelope of $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ on $(0, \varepsilon(p_1, p_2))$.

4. **`[proved]` (Exact $L$-Letter Soft-Correlated Extension).** For any integer $L \ge 2$, let $X_i = U \cdot V_i \in \{-1, +1\}$ with $U \sim \mathrm{Unif}\{-1, +1\}$ and $V_1, \dots, V_L$ i.i.d. with $\mathbb{E}[V_i] = \sqrt{\rho} \in (0, 1]$, and let $P(J = +1 \mid Z^L) = \frac{1 + \delta \cdot \frac{1}{L}\sum_{i=1}^L Z_i}{2}$. Then $\Delta_L(\rho, \delta) := I(X^L; Y^L, J) - L(1 - h(p_1)) - s_{\mathrm{unif}} I(Z^L; J \mid Y^L)$ satisfies (4) with
   $$c_1^{(L)} = \frac{L - 1}{L} \cdot \frac{k_2^2(1 - k_1^2)^2(1 - k_2^2)}{2 \ln 2 \, (1 - k_1^2 k_2^2)}, \quad c_2^{(L)} = \binom{L}{2}\frac{k_1^4}{2 \ln 2}, \quad c_4^{(L)} = \frac{3 L - 2}{L^3} \cdot \frac{k_2^2(1 - k_1^2)(1 - k_2^2)}{12 \ln 2},$$
   yielding the strictly larger suboptimality criterion (still implying $k_1^2(1 + k_2) < 1$ whenever $p_2 \ge p_1$):
   $$\Delta_L(k_1, k_2) := \frac{(c_1^{(L)})^2}{4 c_2^{(L)} c_4^{(L)}} = \frac{3(L - 1)}{3 L - 2} \cdot \frac{k_2^2(1 - k_1^2)^3(1 - k_2^2)}{k_1^4(1 - k_1^2 k_2^2)^2} > 1. \tag{6}$$

## Details and Proofs

### Proof of Claim 1

Fix $p \in (0, \tfrac12)$, $c = \log_2\frac{1-p}{p} > 0$, and $\alpha = \frac{1}{2 p(1-p) c^2 \ln 2} > 0$. We use the random-codebook opportunistic decode-and-forward ensemble of `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md` (Claim 1), parameterized by an integer $m \ge m_0(p)$:
$$\delta_m := \frac{1}{m \ln m}, \qquad t_m := p - \frac{\delta_m}{c}, \qquad n_m := \left\lfloor \frac{m}{d(t_m \| p)} \right\rfloor, \qquad K_m := \left\lceil \frac{3}{c} \log_2\!\left(\frac{1}{\delta_m}\right) \right\rceil.$$
Let $R_c := 1 - h(p) + \delta_m$, $M := \lfloor 2^{n_m R_c} \rfloor$, $w_0 := \lfloor n_m t_m \rfloor$, $w_n := w_0 - K_m$, $b(w) := \binom{n_m}{w} p^w (1 - p)^{n_m - w}$, and $p_{\mathrm{hit}} := \sum_{w=0}^{w_n} b(w)$. Since $d(t_m \| p) = \alpha \delta_m^2 + O(\delta_m^3)$ as $m \to \infty$,
$$n_m = \frac{m}{\alpha \delta_m^2}(1 + O(\delta_m)) = \frac{m^3 (\ln m)^2}{\alpha}(1 + o(1)), \qquad n_m \delta_m = \frac{m^2 \ln m}{\alpha}(1 + o(1)), \qquad n_m \delta_m^2 = \frac{m}{\alpha}(1 + o(1)),$$
and $K_m = O(\log m) = o(n_m \delta_m)$. Draw $\mathcal{C} = (X(1), \dots, X(M)) \stackrel{\text{i.i.d.}}{\sim} U_{n_m}$, $U \sim \mathrm{Unif}\{1, \dots, M\}$, and set $J = f_{\mathcal{C}}(Z^{n_m})$ to the unique $m' \in \{1, \dots, M\}$ with $d_H(X(m'), Z^{n_m}) \le w_n$ (or $\mathrm{e}$ otherwise).

**Step 1: Exact cutset-gap identity.** For any realization of $\mathcal{C}$, write $R(\mathcal{C}) := \frac{1}{n_m} I(X^{n_m}; Y^{n_m}, J \mid \mathcal{C})$ and $R_0(\mathcal{C}) := \frac{1}{n_m} I(Z^{n_m}; J \mid Y^{n_m}, \mathcal{C}) = \frac{1}{n_m} H(J \mid Y^{n_m}, \mathcal{C})$. Since $I(X^{n_m}; Y^{n_m} \mid \mathcal{C}) = n_m(1 - h(p)) - D(P_{Y^{n_m} \mid \mathcal{C}} \| U_{n_m})$ and $I(X^{n_m}; J \mid Y^{n_m}, \mathcal{C}) = I(U; J \mid Y^{n_m}, \mathcal{C})$, averaging over $\mathcal{C}$ (writing $\bar{R}_m := \mathbb{E}[R(\mathcal{C})]$, $\bar{R}_{0, m} := \mathbb{E}[R_0(\mathcal{C})]$) yields
$$\begin{aligned}
n_m\big(1 - h(p) + \bar{R}_{0, m} - \bar{R}_m\big) &= H(J \mid Y^{n_m}, \mathcal{C}) - I(U; J \mid Y^{n_m}, \mathcal{C}) + \mathbb{E}_{\mathcal{C}}\big[D(P_{Y^{n_m} \mid \mathcal{C}} \| U_{n_m})\big] \\
&= H(J \mid U, Y^{n_m}, \mathcal{C}) + \mathbb{E}_{\mathcal{C}}\big[D(P_{Y^{n_m} \mid \mathcal{C}} \| U_{n_m})\big] \\
&\le H(J \mid U, \mathcal{C}) + \mathbb{E}_{\mathcal{C}}\big[D(P_{Y^{n_m} \mid \mathcal{C}} \| U_{n_m})\big].
\end{aligned}$$
By concavity of $C_{\mathrm{BSC}}(p, p, \cdot)$ and Lemma A, $C_{\mathrm{BSC}}(p, p, \bar{R}_{0, m}) \ge \mathbb{E}_{\mathcal{C}}[C_{\mathrm{BSC}}(p, p, R_0(\mathcal{C}))] \ge \bar{R}_m$.

**Step 2: Upper bound on $H(J \mid U, \mathcal{C})$.** Let $B := \mathbf{1}_{\{\mathrm{wt}(N_2^{n_m}) \le w_n\}}$ and $A_{\mathrm{false}} := \{\exists m' \neq U : d_H(X(m'), Z^{n_m}) \le w_n\}$. By `2026-12-01` eq. (F1), $P(A_{\mathrm{false}}) \le \varepsilon_m p_{\mathrm{hit}}$ with $\varepsilon_m := 2^{-c K_m} \le \delta_m^3$, and $A_{\mathrm{false}} \perp (U, Y^{n_m}, B)$. Conditioned on $(U, B)$ and $A_{\mathrm{false}}^c$, $J$ is deterministic ($U$ if $B = 1$, $\mathrm{e}$ if $B = 0$). Writing $F := \mathbf{1}_{A_{\mathrm{false}}}$,
$$H(J \mid U, \mathcal{C}) \le H(B) + H(F) + P(F = 1)\log_2(M + 1) \le h(p_{\mathrm{hit}}) + h(\varepsilon_m p_{\mathrm{hit}}) + \varepsilon_m p_{\mathrm{hit}}(n_m R_c + 1).$$

**Step 3: Exact two-sided binomial-ratio bound on $T_2 / p_{\mathrm{hit}}$.** By `2026-12-01` eq. (T2),
$$T_2 := \mathbb{E}_{\mathcal{C}}\big[D(P_{Y^{n_m} \mid \mathcal{C}} \| U_{n_m})\big] \le \underbrace{\sum_{w=0}^{w_0} b(w)\big(1 + c(n_m t_m - w)\big)}_{T_{2, \mathrm{left}}} + \underbrace{\frac{2}{\ln 2}\sum_{w=w_0+1}^{n_m} b(w)\, 2^{c(n_m t_m - w)}}_{T_{2, \mathrm{right}}}.$$
Because $\frac{b(w-1)}{b(w)} = \frac{w}{n_m - w + 1}\frac{1-p}{p}$ is strictly increasing in $w$, every $w \le w_0 \le n_m t_m$ obeys
$$\frac{b(w-1)}{b(w)} \le r_0 := \frac{t_m(1 - p)}{(1 - t_m) p} = 1 - \frac{\delta_m}{c p(1 - p)} + O(\delta_m^2) < 1.$$
Hence, since $1 + c(n_m t_m - w_0 + j) \le 1 + c + c j$,
$$T_{2, \mathrm{left}} \le b(w_0)\sum_{j=0}^\infty r_0^j(1 + c + c j) = b(w_0)\left(\frac{1 + c}{1 - r_0} + \frac{c r_0}{(1 - r_0)^2}\right) = b(w_0)\,\frac{c}{(1 - r_0)^2}\big(1 + O(\delta_m)\big).$$
For $w \ge w_0 + 1$, consecutive terms of $T_{2, \mathrm{right}}$ have ratio $\frac{n_m - w}{w + 1}\left(\frac{p}{1-p}\right)^2 \le \frac{1 - t_m}{t_m}\left(\frac{p}{1-p}\right)^2 = \frac{p}{1-p}(1 + O(\delta_m)) < 1$, so $T_{2, \mathrm{right}} = O(1) \cdot b(w_0)$.

For a rigorous lower bound on $p_{\mathrm{hit}} = \sum_{j=0}^{w_n} b(w_n - j)$, set $J_m := \left\lfloor \frac{\ln(1/\delta_m)}{1 - r_0} \right\rfloor = O(\delta_m^{-1}\ln m)$. For every $w \in [w_n - J_m, w_0]$, we have $w_0 - w \le K_m + J_m = O(\delta_m^{-1}\ln m)$, so
$$\frac{b(w-1)}{b(w)} \ge \frac{w_n - J_m}{n_m - (w_n - J_m) + 1}\frac{1 - p}{p} = r_0 - O\!\left(\frac{K_m + J_m}{n_m}\right) = r_0 - O\!\left(\frac{\delta_m \ln m}{m}\right) =: r_-.$$
Since $1 - r_0 = \Theta(\delta_m)$, we have $1 - r_- = (1 - r_0)(1 + O(\frac{\ln m}{m}))$, $r_-^{J_m + 1} \le e^{-(1 - r_-)J_m} = O(\delta_m)$, and $b(w_n) / b(w_0) \ge r_-^{K_m} = \exp(-O(\delta_m \log m)) = 1 - o(1)$. Therefore
$$p_{\mathrm{hit}} \ge \sum_{j=0}^{J_m} b(w_n - j) \ge b(w_n)\frac{1 - r_-^{J_m + 1}}{1 - r_-} = \frac{b(w_0)}{1 - r_0}\big(1 - O(\tfrac{\ln m}{m})\big).$$
Dividing the upper bound on $T_2$ by the lower bound on $p_{\mathrm{hit}}$, and using $1 - r_0 = \frac{\delta_m}{c p(1-p)}(1 + O(\delta_m))$ and $\alpha = \frac{1}{2 p(1-p) c^2 \ln 2}$, gives
$$\frac{T_2}{p_{\mathrm{hit}}} \le \frac{c}{1 - r_0}\big(1 + O(\tfrac{\ln m}{m})\big) = \frac{c^2 p(1 - p)}{\delta_m}\big(1 + O(\tfrac{\ln m}{m})\big) = \frac{1}{2 \alpha \delta_m \ln 2}\big(1 + O(\tfrac{\ln m}{m})\big).$$

**Step 4: Asymptotics of $\bar{R}_{0, m}$ and the relative gap.** Since $B \perp (U, Y^{n_m}, \mathcal{C})$ and $H(U \mid Y^{n_m}, \mathcal{C}) \ge n_m \delta_m - 1$, Fano's inequality on $B = 1$ gives
$$n_m \bar{R}_{0, m} = H(J \mid Y^{n_m}, \mathcal{C}) \ge I(U; J \mid Y^{n_m}, \mathcal{C}) \ge p_{\mathrm{hit}} \cdot n_m \delta_m\big(1 - O(\delta_m^2)\big).$$
Conversely, $n_m \bar{R}_{0, m} \le H(J \mid U, \mathcal{C}) + I(U; J \mid Y^{n_m}, \mathcal{C}) \le p_{\mathrm{hit}}\cdot n_m \delta_m (1 + o(1))$. By Stirling's formula on $b(w_n)$ and $p_{\mathrm{hit}} = \Theta(\delta_m^{-1}) b(w_n)$, $\log_2(1/p_{\mathrm{hit}}) = n_m d(t_m \| p) + O(\log n_m) = m + O(\log m)$, and hence $\log_2(1/\bar{R}_{0, m}) = m + O(\log m)$. Dividing the Step 1–3 bound on $n_m(1 - h(p) + \bar{R}_{0, m} - \bar{R}_m)$ by $n_m \bar{R}_{0, m} \ge p_{\mathrm{hit}} n_m \delta_m (1 - O(\delta_m^2))$:
- $\frac{h(p_{\mathrm{hit}})}{p_{\mathrm{hit}} n_m \delta_m} \le \frac{\log_2(1/p_{\mathrm{hit}}) + 1/\ln 2}{n_m \delta_m} = \alpha \delta_m(1 + o(1)) = \frac{\alpha}{m \ln m}(1 + o(1)) = o(\tfrac{1}{m})$,
- $\frac{h(\varepsilon_m p_{\mathrm{hit}}) + \varepsilon_m p_{\mathrm{hit}}(n_m R_c + 1)}{p_{\mathrm{hit}} n_m \delta_m} = O(\varepsilon_m / \delta_m) = O(\delta_m^2) = o(\tfrac{1}{m})$,
- $\frac{T_2}{p_{\mathrm{hit}} n_m \delta_m} \le \frac{1}{2 \alpha n_m \delta_m^2 \ln 2}(1 + O(\tfrac{\ln m}{m})) = \frac{1}{2 \ln 2 \cdot m}(1 + O(\tfrac{\ln m}{m}))$.

Thus $g(R_0) := 1 - h(p) + R_0 - C_{\mathrm{BSC}}(p, p, R_0)$ satisfies $\gamma_m := \frac{g(\bar{R}_{0, m})}{\bar{R}_{0, m}} \le \frac{1}{2 \ln 2 \cdot m}(1 + O(\frac{1}{\ln m}))$.

**Step 5: Convexity interpolation to all continuous $R_0 \to 0^+$.** From $\bar{R}_{0, m} = \delta_m p_{\mathrm{hit}}(1 + o(1))$, $b(w_n) \asymp \frac{1}{\sqrt{n_m}} 2^{-n_m d(t_m \| p)}$, $p_{\mathrm{hit}} \asymp \delta_m^{-1} b(w_n)$, and $n_{m+1} d(t_{m+1} \| p) - n_m d(t_m \| p) = 1 + o(1)$, we have $\bar{R}_{0, m} / \bar{R}_{0, m+1} \to 2$, so the intervals $[\bar{R}_{0, m+1}, \bar{R}_{0, m}]$ ($m \ge m_1$) cover $(0, \bar{R}_{0, m_1}]$. For any $R_0 = \lambda \bar{R}_{0, m+1} + (1 - \lambda)\bar{R}_{0, m} \in [\bar{R}_{0, m+1}, \bar{R}_{0, m}]$, convexity of $g$ gives $g(R_0) \le \lambda \gamma_{m+1}\bar{R}_{0, m+1} + (1 - \lambda)\gamma_m \bar{R}_{0, m} \le \max(\gamma_m, \gamma_{m+1}) R_0$. Since $\log_2(1/R_0) = m + O(\log m)$, we obtain $\frac{g(R_0)}{R_0}\log_2(1/R_0) \le \frac{1}{2\ln 2} + o(1)$ as $R_0 \to 0^+$. $\square$

### Proof of Claim 2

- **(a)** Lower bound: taking $X \sim \mathrm{Bern}(\tfrac12)$ and $U = Y_r \oplus \mathrm{Bern}(\frac{1-\varepsilon}{2})$ gives $I(X; U \mid Y) = \psi(k_2\varepsilon/2) - \psi(k_1 k_2\varepsilon/2)$ and $I(Y_r; U \mid Y) = \psi(\varepsilon/2) - \psi(k_1 k_2\varepsilon/2)$, whose ratio tends to $s_{\mathrm{unif}}(p_1, p_2)$ as $\varepsilon \to 0$.
  For the uniform-input upper bound, with $\theta = \tfrac12 + x$, the coefficient of $\frac{(2x)^{2m}}{2m(2m-1)\ln 2}$ in $k_2^2(1 - k_1^2)(\psi(x) - \psi(k_1 k_2 x)) - (1 - k_1^2 k_2^2)(\psi(k_2 x) - \psi(k_1 k_2 x))$ is $C_1 = 0$ at $m = 1$ and, for $m \ge 2$,
  $$C_m = k_2^2(1 - k_1^2)(1 - k_2^2)\sum_{j=0}^{m-2}\big(k_2^{2j} - k_1^{2j+2} k_2^{2m-2}\big) > 0,$$
  so $I(U; X \mid Y) \le s_{\mathrm{unif}} I(U; Y_r \mid Y)$ for all $U$ at $\pi = \tfrac12$. For general $\pi \in [\tfrac14, \tfrac34]$ with $q_\pi = \pi \star p_2$, $I(U; X_\pi \mid Y) = \sum_u P(u) A_\pi(\theta_u)$ and $I(U; Y_r \mid Y) = \sum_u P(u) B_\pi(\theta_u)$ where $A_\pi(\theta)/B_\pi(\theta) = \frac{\int_0^1 (1-t)(-f_\pi''(q_\pi + t(\theta - q_\pi)))\,dt}{\int_0^1 (1-t)(-g_\pi''(q_\pi + t(\theta - q_\pi)))\,dt}$ is jointly continuous on the compact rectangle $[\tfrac14, \tfrac34] \times [0, 1]$ ($f_\pi(\theta) := H(X_\pi \mid Y, \theta)$, $g_\pi(\theta) := H(Y_r \mid Y, \theta)$ are strictly concave on $[0, 1]$). Hence $\eta(\pi) := \sup_{\theta \in [0, 1]} A_\pi(\theta)/B_\pi(\theta)$ is continuous at $\pi = \tfrac12$, with $\eta(\tfrac12) = s_{\mathrm{unif}}$. For any $\varepsilon > 0$, pick $\delta \in (0, \tfrac14)$ with $\eta(\pi) \le s_{\mathrm{unif}} + \varepsilon$ on $|\pi - \tfrac12| \le \delta$. For $|\pi - \tfrac12| > \delta$, $I(X_\pi; Y) \le 1 - h(p_1) - \frac{2 k_1^2}{\ln 2}\delta^2$ and Dobrushin's SDPI (`2026-11-26`, Claim 2) gives $R_{\mathrm{CF}}(\pi, R_0) \le I(X_\pi; Y) + k_2 R_0 \le 1 - h(p_1) + s_{\mathrm{unif}} R_0$ for all $R_0 \le \frac{2 k_1^2 \delta^2}{\ln 2\,(k_2 - s_{\mathrm{unif}})}$. Taking the supremum over $\pi \in [0, 1]$ gives $R'_{\mathrm{CF}}(p_1, p_2, 0^+) \le s_{\mathrm{unif}} + \varepsilon$; letting $\varepsilon \downarrow 0$ proves (a).

- **(b)** Fix any $\pi \in (0, \tfrac12]$ (by symmetry), set $\delta := \tfrac12 - \pi \ge 0$, $\mu_1 := \pi \star p_1 = \tfrac12 - k_1 \delta$, $\mu_2 := \pi \star p_2 = \tfrac12 - k_2 \delta$, $v(u) := u(1-u) = \tfrac14 - (\tfrac12 - u)^2$, $\alpha := v(\pi)/v(\mu_2) \in (0, 1]$, and $q := 1 - \alpha k_2^2 = \frac{1 - k_2^2}{4 v(\mu_2)} > 0$. For any $\theta \in [0, 1]$, writing $s := \mu_2 - t$, the reverse-channel posteriors are $x(t) = \pi - \alpha k_2 s$ and $y(t) = \mu_1 - \alpha k_1 k_2 s$, obeying the exact identities
  $$v(y(t)) = \frac{1 - k_1^2}{4} + k_1^2 v(x(t)), \qquad v(x(t)) = \alpha\big(v(t) + q s^2\big), \qquad 1 - \alpha = 4 q \delta^2.$$
  Then $(\ln 2)\big[d(x(\theta) \| \pi) - (1 - s_{\mathrm{unif}}) d(y(\theta) \| \mu_1) - s_{\mathrm{unif}} d(\theta \| \mu_2)\big] = \int_{\mu_2}^\theta (\theta - t) I(t)\,dt$, where
  $$I(t) = \frac{\alpha^2 k_2^2}{v(x)} - \frac{(1 - s_{\mathrm{unif}})\alpha^2 k_1^2 k_2^2}{v(y)} - \frac{s_{\mathrm{unif}}}{v(t)} = \frac{k_2^2(1 - k_1^2)}{1 - k_1^2 k_2^2} \cdot \frac{\alpha\,\mathcal{N}(t)}{v(t) v(x) v(y)},$$
  and direct substitution of $v(x) = \alpha(V + q s^2)$ ($V := v(t) \in (0, \tfrac14]$) and $q v(\mu_2) = \frac{1 - k_2^2}{4}$ yields the exact identity
  $$\mathcal{N}(t) = -(1 - k_1^2) q \delta^2 V - \frac{1 - k_1^2}{4} q s^2 + 2 \alpha k_1^2 k_2 q \delta s V - \alpha k_1^2 q^2 V s^2 - \alpha k_1^2 q^2 s^4.$$
  By AM–GM on the first two negative terms and $\sqrt{V} \ge 2 V$ (since $V \le \tfrac14$),
  $$(1 - k_1^2) q \delta^2 V + \frac{1 - k_1^2}{4} q s^2 \ge (1 - k_1^2) q \delta |s| \sqrt{V} \ge 2(1 - k_1^2) q \delta |s| V.$$
  Whenever $k_1^2(1 + k_2) \le 1$, we have $\alpha k_1^2 k_2 \le k_1^2 k_2 \le 1 - k_1^2$, so $\mathcal{N}(t) \le 0$ and $I(t) \le 0$ for all $t \in (0, 1)$. Averaging over $U$ gives $I(U; X \mid Y) \le s_{\mathrm{unif}} I(U; Y_r \mid Y)$ for every $(\pi, U)$, hence $R_{\mathrm{CF}}(\pi, R_0) \le I(X_\pi; Y) + s_{\mathrm{unif}} R_0 \le 1 - h(p_1) + s_{\mathrm{unif}} R_0$ for all $R_0 \ge 0$, and taking the concave envelope yields (2). $\square$

### Proof of Claim 3

Let $X = (X_1, X_2) \in \{-1, +1\}^2$ with $P(X_1=x_1, X_2=x_2) = \frac{1 + \rho x_1 x_2}{4}$, $Y_i = X_i \cdot \xi_{1, i}$ ($\mathbb{E}[\xi_{1,i}] = k_1$), $Z_i = X_i \cdot \xi_{2, i}$ ($\mathbb{E}[\xi_{2,i}] = k_2$), and $P(J = +1 \mid Z_1, Z_2) = \frac{1 + \delta g(Z^2)}{2}$ with $g(Z^2) := \frac{Z_1 + Z_2}{2} \in \{-1, 0, +1\}$.

1. **Exact entropies:**
   - $\mathbb{E}[Y_1 Y_2] = k_1^2 \rho$, so $D(P_{Y^2} \| U_2) = \psi(k_1^2 \rho / 2) = \frac{k_1^4}{2 \ln 2}\rho^2 + O(\rho^4)$.
   - $P(Z_1 = Z_2) = \frac{1 + k_2^2 \rho}{2}$ (where $g = \pm 1$) and $P(Z_1 = -Z_2) = \frac{1 - k_2^2 \rho}{2}$ (where $g = 0$), so $1 - H(J \mid Z^2) = \frac{1 + k_2^2 \rho}{2} \psi(\delta / 2)$.
   - Given $X^2$: $\mathbb{E}[g(Z^2) \mid X^2] = k_2 \frac{X_1 + X_2}{2}$, which equals $\pm k_2$ when $X_1 = X_2$ (prob $\frac{1+\rho}{2}$) and $0$ otherwise, so $1 - H(J \mid X^2) = \frac{1 + \rho}{2} \psi(\delta k_2 / 2)$.
   - Given $Y^2$: when $Y_1 = -Y_2$, spin-flip symmetry gives $\mathbb{E}[g(Z^2) \mid Y^2] = 0$. When $Y_1 = Y_2 = \pm 1$ (prob $\frac{1 + k_1^2 \rho}{2}$),
     $$\mathbb{E}\!\left[\frac{X_1 + X_2}{2} \;\middle|\; Y^2 = (+1, +1)\right] = \frac{(1+\rho)(1+k_1)^2 - (1+\rho)(1-k_1)^2}{4(1 + k_1^2 \rho)} = \frac{k_1(1 + \rho)}{1 + k_1^2 \rho},$$
     so $1 - H(J \mid Y^2) = \frac{1 + k_1^2 \rho}{2} \psi\!\left(\frac{\delta}{2} \cdot \frac{k_1 k_2 (1 + \rho)}{1 + k_1^2 \rho}\right)$.

2. **Proof of (a):** Expanding $\psi(t) = \frac{2 t^2}{\ln 2} + \frac{4 t^4}{3\ln 2} + O(t^6)$ as $\delta \to 0^+$:
   $$\frac{I(X^2; J \mid Y^2)}{\delta^2 / (2 \ln 2)} \to \frac{1 + \rho}{2} k_2^2 - \frac{k_1^2 k_2^2(1 + \rho)^2}{2(1 + k_1^2 \rho)} = \frac{k_2^2(1 - k_1^2)(1 + \rho)}{2(1 + k_1^2 \rho)} =: N(\rho),$$
   $$\frac{I(Z^2; J \mid Y^2)}{\delta^2 / (2 \ln 2)} \to \frac{1 + k_2^2 \rho}{2} - \frac{k_1^2 k_2^2(1 + \rho)^2}{2(1 + k_1^2 \rho)} = \frac{(1 - k_1^2 k_2^2) + (k_1^2 + k_2^2 - 2 k_1^2 k_2^2)\rho}{2(1 + k_1^2 \rho)} =: D(\rho).$$
   Dividing $N(\rho) / D(\rho)$ gives (3), and $N(\rho) - s_{\mathrm{unif}} D(\rho) = \frac{k_2^2(1-k_1^2)^2(1-k_2^2)\rho}{2(1+k_1^2\rho)(1-k_1^2 k_2^2)} > 0$.

3. **Proof of (b):** Expanding $I(X^2; J \mid Y^2) - D(P_{Y^2} \| U_2) - s_{\mathrm{unif}} I(Z^2; J \mid Y^2)$ jointly as $(\rho, \delta) \to (0, 0)$:
   - The $\delta^2 \rho$ coefficient is $\frac{1}{2\ln 2}\left.\frac{\partial}{\partial \rho}\big(N(\rho) - s_{\mathrm{unif}} D(\rho)\big)\right|_{\rho=0} = \frac{k_2^2(1-k_1^2)^2(1-k_2^2)}{4\ln 2\,(1-k_1^2 k_2^2)} = c_1$.
   - The $\rho^2$ coefficient is $-\frac{k_1^4}{2\ln 2} = -c_2$.
   - At $\rho = 0$, the $\delta^4$ coefficient is $\frac{1}{24\ln 2}\big[k_2^4(1 - k_1^4) - s_{\mathrm{unif}}(1 - k_1^4 k_2^4)\big] = -\frac{k_2^2(1 - k_1^2)(1 - k_2^2)}{24\ln 2} = -c_4$.

   Setting $\rho = \frac{c_1}{2 c_2} \delta^2$ gives $\Delta(\rho, \delta) = c_4\big(\Delta_2(k_1, k_2) - 1\big)\delta^4 + O(\delta^6)$, which is strictly positive for all small $\delta > 0$ whenever $\Delta_2(k_1, k_2) > 1$. Finally, if $p_2 \ge p_1$ ($k_2 \le k_1$) and $\Delta_2(k_1, k_2) > 1$, then $1 < \Delta_2(k_1, k_2) < \Delta_\infty(k_1, k_2) \le \frac{k_1^2(1 - k_1^2)^3(1 - k_2^2)}{k_1^4(1 - k_1^4)^2} < \frac{1 - k_1^2}{k_1^2(1 + k_1^2)^2}$, which forces $k_1^2(1 + k_1^2)^2 < 1 - k_1^2 \implies 2 k_1^2 < 1 \implies k_1^2(1 + k_2) < 2 k_1^2 < 1$. Hence Claim 2(b) applies globally, giving $\overline{R}_{\mathrm{CF}}(p_1, p_2, R_0) \le 1 - h(p_1) + s_{\mathrm{unif}} R_0$ for all $R_0 \ge 0$, while $R_{\mathrm{PDF}}(p_1, p_2, R_0) \le 1 - h(p_1)$ for all $p_2 \ge p_1$. Thus $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) > s_{\mathrm{unif}} = \overline{R}'_{\mathrm{CF}}(p_1, p_2, 0^+)$ strictly beats the upper concave envelope of $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$. $\square$

### Proof of Claim 4

For $X_i = U \cdot V_i$ with $\mathbb{E}[V_i] = \sqrt{\rho}$, the Fourier expansion of $P_{X^L}$ is $P(X^L = x) = 2^{-L}\sum_{S \subseteq [L],\, |S|\text{ even}} \rho^{|S|/2} \prod_{i \in S} x_i$, so $P(Y^L = y) = 2^{-L}\big(1 + \rho k_1^2 \sum_{i<j} y_i y_j + O(\rho^2)\big)$. Hence
$$D(P_{Y^L} \| U_L) = \frac{1}{2\ln 2}\chi^2(P_{Y^L} \| U_L) + O(\rho^3) = \binom{L}{2}\frac{k_1^4}{2\ln 2}\rho^2 + O(\rho^3) = c_2^{(L)} \rho^2 + O(\rho^3).$$
Let $g(Z^L) := \frac{1}{L}\sum_{i=1}^L Z_i$. At $\rho = 0$, $Z_1, \dots, Z_L$ are i.i.d. Rademacher, so $\mathbb{E}[g^4] = \frac{3L - 2}{L^3}$, $\mathbb{E}[\mathbb{E}[g|X^L]^4] = k_2^4 \frac{3L-2}{L^3}$, and $\mathbb{E}[\mathbb{E}[g|Y^L]^4] = k_1^4 k_2^4 \frac{3L-2}{L^3}$, yielding $c_4^{(L)} = \frac{3L-2}{L^3}\frac{k_2^2(1-k_1^2)(1-k_2^2)}{12\ln 2}$. For the $\delta^2 \rho$ term:
- $\mathbb{E}[g(Z^L)^2] = \frac{1}{L} + \frac{L - 1}{L} k_2^2 \rho$,
- $\mathbb{E}[\mathbb{E}[g(Z^L) \mid X^L]^2] = \frac{k_2^2}{L} + \frac{L - 1}{L} k_2^2 \rho$,
- From $P(X^L = x, Y^L = y) = 2^{-L}(1 + \rho \sum_{i<j} x_i x_j + O(\rho^2))\prod_i \frac{1 + k_1 x_i y_i}{2}$, we obtain $\mathbb{E}[X_a \mid Y^L = y] = k_1 y_a + \rho k_1(1 - k_1^2)\sum_{b \neq a} y_b - \rho k_1^3 y_a \sum_{i<j,\, i,j \neq a} y_i y_j + O(\rho^2)$. Summing over $a$ and squaring against $P_{Y^L}$ (noting $\mathbb{E}[y_c y_a y_i y_j] = 0$ for distinct $a, i, j$) yields
  $$\mathbb{E}\big[\mathbb{E}[g(Z^L) \mid Y^L]^2\big] = \frac{k_1^2 k_2^2}{L} + \frac{L - 1}{L} k_1^2 k_2^2(2 - k_1^2)\rho + O(\rho^2).$$
Subtracting gives both $\left.\frac{\partial}{\partial\rho} N_L(\rho)\right|_0 = \left.\frac{\partial}{\partial\rho} D_L(\rho)\right|_0 = \frac{L-1}{L} k_2^2(1 - k_1^2)^2$, hence $c_1^{(L)} = \frac{L-1}{L}\frac{k_2^2(1-k_1^2)^2(1-k_2^2)}{2\ln 2\,(1-k_1^2 k_2^2)}$ and $\Delta_L = \frac{(c_1^{(L)})^2}{4 c_2^{(L)} c_4^{(L)}} = \frac{3(L-1)}{3L-2}\frac{k_2^2(1-k_1^2)^3(1-k_2^2)}{k_1^4(1-k_1^2 k_2^2)^2}$. The same 1-line bound as in Claim 3(b) shows $k_1^2(1+k_2) < 1$ whenever $p_2 \ge p_1$ and $\Delta_L(k_1, k_2) > 1$. $\square$

## Novelty check

We checked `problems/primitive-relay-channel-bsc.md` and all eight prior attempts in `attempts/primitive-relay-channel-bsc/` (`2026-11-26`, `2026-11-30`, `2026-12-01`, `2026-12-02-claude-audit`, `2026-12-02-claude-opus-5-5`, `2026-12-02-codex-open-network`, `2026-12-03-codex-attack-primitive-bsc`, `2026-12-03-codex-wave-primitive-bsc`), as well as Cover–El Gamal (1979), Kim (2007), Mondelli–Hassani–Urbanke (2019), Liu–Özgür (2020), and El Gamal–Gohari–Nair (2022).

- **Claim 1:** Upgrades `2026-12-01` Claim 2 (which was downgraded to `[sketch]` by `2026-12-02-claude-audit.md` and only claimed $O(R_0/\sqrt{\log_2(1/R_0)})$) to a complete proof with the exponentially sharper rate $O(R_0/\log_2(1/R_0))$ and the universal $p$-independent constant $\frac{1}{2\ln 2}$.
- **Claims 2–4:** All prior asymmetric disproofs (`2026-11-26`, Mondelli–Hassani–Urbanke 2019) held only in the *stronger-relay* regime $p_2 < p_1$ (by time-sharing DF and CF), and `2026-12-03-codex-wave-primitive-bsc.md` analyzed only the joint high-noise limit $K = k_1^2 + k_2^2 \to 0$. Proving the exact asymmetric AM–GM global ceiling $k_1^2(1+k_2) \le 1$, the exact 2-letter soft-correlated $\chi^2$-SDPI formula (3), and strict suboptimality of time-shared $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ in the strictly degraded-relay regime $p_2 > p_1$ (at fixed crossovers like $(0.30, 0.35)$ where hard repetition and short linear codes all fail) is new.

## Dead ends

1. **Superposition opportunistic decode-and-forward for all $p_2 > p_1$.** We tested $X^n = U(W) \oplus V^n$ with $V^n \sim \mathrm{Bern}(q)^n$ and random codebook $\mathcal{C}_U$ of rate $R_U$ to try to equalize $\tilde{p}_1 = p_1 \star q$ and $\tilde{p}_2 = p_2 \star q$ as $q \uparrow \tfrac12$. While a naive rate $R_U = 1 - h(\theta)$ falsely appeared to beat $s_{\mathrm{unif}}$ everywhere, enforcing the true false-alarm constraint $P(A_{\mathrm{false}}) \ll p_{\mathrm{hit}}$ forces $R_U = 1 - h(\theta) - d(\theta \| \tilde{p}_2)$. With the true rate $R_U$, the random-codebook resolvability exponent $E_{\mathrm{res}}(R_U, \tilde{p}_1)$ never exceeds $d(\theta \| \tilde{p}_2)$ for any $p_2 > p_1$ (in the $q \uparrow \tfrac12$ limit, the quadratic discriminant is $8(k_2^2 - k_1^2) < 0$).
2. **Short hard linear codes (`[3,2]` SPC, `[7,3]` Simplex, `[7,4]` Hamming) and full $n = 2, 3$ optimization outside $\Delta_L > 1$.** At $(p_1, p_2) = (0.30, 0.35)$, `[3,2]` SPC, `[7,3]` Simplex, `[7,4]` Hamming, and hard 2-bit repetition all fail to beat $s_{\mathrm{unif}}(0.30, 0.35)$ (whereas soft-correlated $n = 2$ succeeds!). At $(p_1, p_2) = (0.20, 0.30)$ and $(0.25, 0.35)$ (where $\Delta_\infty < 1$), unconstrained numerical optimization over arbitrary $n = 2$ and symmetric $n = 3$ distributions found zero positive excess over $s_{\mathrm{unif}}$, and replacing binary $J$ with a Gaussian test channel $J = \delta g(Z^2) + \mathcal{N}(0, 1)$ slightly increased $c_4$ by a factor of $3/2$. Whether $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) > s_{\mathrm{unif}}(p_1, p_2)$ holds when $\Delta_\infty(k_1, k_2) \le 1$ (and whether $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) < 1$ when $p_2 > p_1$) remains open.

## Verification

All numerical and identity checks are verified by `attempts/primitive-relay-channel-bsc/code/verify_second_order_and_asymmetric.py`:

```
python3 attempts/primitive-relay-channel-bsc/code/verify_second_order_and_asymmetric.py
```

Observed output (exit code 0):
- Claim 1 exact ratio-recurrence verification at $p \in \{0.10, 0.25, 0.40\}$ confirms convergence of $(g(R_0)/R_0)\log_2(1/R_0)$ toward $\frac{1}{2\ln 2} = 0.72135$ (at $L = 1500$, the $T_2$ piece equals $0.73355, 0.73645, 0.76456$).
- Claim 2 uniform-input asymmetric SDPI constant $s_{\mathrm{unif}}$ and exact 5-line AM–GM identity $\mathcal{N}(t)$ verified across 100 random parameter tuples (max residual $1.73 \times 10^{-17}$).
- Claim 3 exact $r(\rho)$ identity verified to $< 10^{-9}$, and explicit finite-$(\rho, \delta)$ 2-letter witnesses strictly beating $s_{\mathrm{unif}}(p_1, p_2)$ certified at $(0.25, 0.25)$ ($\Delta_2 = 1.080$, slope $0.200012 > 0.200000$), $(0.30, 0.35)$ ($\Delta_2 = 1.464$, slope $0.077114 > 0.076705$), $(0.35, 0.40)$, $(0.40, 0.45)$, and $(0.45, 0.48)$.
- Claim 4 exact full-distribution $L = 2, 3, 4$ checks at $(0.30, 0.35)$ match $(c_1^{(L)}, c_2^{(L)}, c_4^{(L)})$ to relative error $\le 1.62 \times 10^{-4}$.

## References

- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory*, vol. 25, no. 5, pp. 572–584, 1979.
- M. Mondelli, S. H. Hassani, and R. Urbanke, "How to achieve the capacity of asymmetric channels / primitive relay channels," *IEEE Trans. Inf. Theory*, 2019 (arXiv:1801.03153).
- J. Liu and A. Özgür, "Capacity upper bounds for the relay channel via reverse hypercontractivity," *IEEE Trans. Inf. Theory*, vol. 66, no. 9, pp. 5448–5455, 2020.
- A. El Gamal, A. Gohari, and C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," *IEEE Trans. Inf. Theory*, vol. 68, no. 7, pp. 4247–4263, 2022.
- Prior repository attempts: `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md`, `2026-11-30-gemini-4-neon-slope-and-cf-optimality.md`, `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`, `2026-12-02-claude-audit.md`, `2026-12-03-codex-wave-primitive-bsc.md`.
