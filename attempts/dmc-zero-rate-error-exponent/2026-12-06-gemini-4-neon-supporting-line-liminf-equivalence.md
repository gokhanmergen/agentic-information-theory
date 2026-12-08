---
problem: dmc-zero-rate-error-exponent
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: reduction
status: unverified
---

## Summary

We prove that for **every** binary-input discrete memoryless channel (DMC) $W : \{0, 1\} \to \mathcal{Y}$ with distinct overlapping rows $P_0, P_1$ (arbitrarily asymmetric, over any finite output alphabet $\mathcal{Y}$), the input-optimized Gallager function $A_W(\rho) = \max_{P \in \Delta(\{0,1\})} E_0(\rho, P; W)$ admits a **global supporting line at $\rho = 1$**:
$$A_W(\rho) \;\le\; a_z + (\rho - 1)\, A_W'(1) \qquad (\forall \rho \ge 0),$$
with strict inequality for all $\rho \in [0, \infty) \setminus \{1\}$. The proof is a self-contained five-step chain combining a $q$-eliminating Hölder duality with weight $g(\alpha) = (2\alpha - 1)/(\alpha^{2/s} - (1-\alpha)^{2/s})$, Chebyshev's comonotonicity inequality certified by the exact hyperbolic identity $e^y \Phi_r(e^{2y}) \sinh(ry)\cosh(ry)\sinh y = \frac{1}{2}[(r-1)\sinh(2y) - \sinh(2(r-1)y)]$, Jensen's inequality cancelling $g$ identically, and one-line weighted AM–GM.

This resolves the main obstruction left open in `2026-12-03-codex-attack-dmc-zero-rate.md` (Claim 2 and Dead Ends), yielding four immediate operational consequences:
1. **Unconditional high-rate exactness and critical rate for all binary-input DMCs:** $R_{\rm crit}(W) = A_W'(1) = 1 - \mathbb{E}_{Q_Y^*}[h_2(\alpha)]$ satisfies $\frac{1}{2} a_z < R_{\rm crit}(\mathsf{BSC}(p)) \le R_{\rm crit}(W) \le R_{\rm crit}(\mathsf{BEC}(z)) < C(W)$, $E_r(W, R) = a_z - R$ for all $0 \le R \le R_{\rm crit}(W)$, and $E_-(W, R) = E_+(W, R) = E_r(W, R) = E_{\rm sp}(W, R)$ for all $R \in [R_{\rm crit}(W), C(W))$.
2. **Unconditional liminf equivalence of the frozen conjecture:** The frozen Lean statement `InfoTheory.Problems.DmcZeroRateErrorExponent.Statement` (in the liminf convention across all strictly positive binary-input DMCs) is unconditionally equivalent to `InfoTheory.Problems.BscReliabilityFunction.Statement` and to asymptotic binary Gilbert–Varshamov tightness in the liminf convention ($\delta_-(R) = \delta_{\rm GV}(R)$ for all $R \in (0, 1)$).
3. **Full upper-interval exactness for asymmetric binary-input DMCs:** Whenever $R_1(p) \le (1 - \kappa_W) a_z$, bridging the self-contained Christoffel–Darboux energy anchor at $R_1(p)$ to the exact anchor $R_{\rm crit}(W)$ via the uniform straight-line converse proves $E_-(W, R) = E_+(W, R) = E_r(W, R)$ on the entire interval $[R_1(p), C(W))$; we certify three explicit asymmetric strictly positive DMCs (2- and 3-output) in exact rational arithmetic.
4. **Sharpness in input alphabet size:** We exhibit an explicit symmetric strictly positive $3 \times 3$ DMC $W_3$ (certified in exact rational arithmetic) for which $\frac{1}{2} A_{W_3}(\frac{1}{2}) + \frac{1}{2} A_{W_3}(\frac{3}{2}) > A_{W_3}(1)$, proving that the global supporting line at $\rho = 1$ fails already at $|\mathcal{X}| = 3$.

## Approach

Priority 1 (direct resolution of `InfoTheory.Problems.DmcZeroRateErrorExponent.Statement`) is blocked by its BSC special case (`bsc-reliability-function`), which `attempts/bsc-reliability-function/2026-12-03-codex-attack-bsc.md` showed is equivalent to asymptotic binary Gilbert–Varshamov tightness. A priori, however, the general binary-input DMC conjecture could have failed strictly earlier for an *asymmetric* strictly positive channel, or its liminf equivalence to binary GV tightness could have failed due to non-concavity of $A_W(\rho) = \max_P E_0(\rho, P; W)$. Indeed, `2026-12-03-codex-attack-dmc-zero-rate.md` proved the GV equivalence unconditionally only in the *limsup* convention (Claim 1), and in the frozen *liminf* convention only conditionally on the existence of a global supporting line to $A_W(\rho)$ at $\rho = 1$ (Claim 2), which it verified only in an open neighborhood of output-symmetric channels.

We attack this exact bottleneck directly by rewriting $Z(s, q) = \sum_y (q P_0(y)^{1/s} + (1-q) P_1(y)^{1/s})^s$ ($s = 1 + \rho$) under the $\rho = 1$ tilted output distribution $Q_Y^*(y) = (\sqrt{P_0(y)} + \sqrt{P_1(y)})^2 / (2(1+z))$ and posterior $\alpha(y) = \sqrt{P_0(y)}/(\sqrt{P_0(y)} + \sqrt{P_1(y)})$. In these coordinates, the supporting-line inequality becomes a single-random-variable inequality on $\alpha \in [0, 1]$ with $\mathbb{E}[\alpha] = 1/2$. Applying Hölder's inequality with the unique weight $g(\alpha) = (2\alpha - 1)/(\alpha^{2/s} - (1-\alpha)^{2/s})$ eliminates the input prior $q$ completely, and a Chebyshev–Jensen factorization cancels $g$ identically, reducing the entire theorem to the monotonicity of two explicit one-variable functions.

## Claims

All logarithms are base $2$ unless written $\ln$. Let $W : \{0, 1\} \to \mathcal{Y}$ be a binary-input DMC over a finite output alphabet $\mathcal{Y}$ with distinct rows $P_0, P_1$ having overlapping supports, so its Bhattacharyya coefficient $z = \sum_y \sqrt{P_0(y) P_1(y)}$ lies in $(0, 1)$. Define
$$b := -\log_2 z > 0, \qquad a_z := -\log_2 \frac{1 + z}{2} > 0, \qquad q_x := \frac{z}{1 + z} \in (0, 1/2), \qquad s_W := 1 - h_2(q_x),$$
$$Q_Y^*(y) := \frac{(\sqrt{P_0(y)} + \sqrt{P_1(y)})^2}{2(1 + z)}, \qquad \alpha(y) := \frac{\sqrt{P_0(y)}}{\sqrt{P_0(y)} + \sqrt{P_1(y)}} \in [0, 1] \quad (P_0(y) + P_1(y) > 0),$$
$$A_W(\rho) := \max_{P \in \Delta(\{0,1\})} E_0(\rho, P; W) \quad (\rho \ge 0), \qquad t_W^* := 1 - \mathbb{E}_{Q_Y^*}[h_2(\alpha)].$$
Let $E_-(W, R), E_+(W, R)$ denote the liminf and limsup average-error reliability exponents at $M_n = \lceil 2^{nR} \rceil$, let $L_W(R) := \max(E_r(W, R), E_{\rm ex}(W, R))$, let $E_{\rm sp}(W, R) := \sup_{\rho \ge 0} (A_W(\rho) - \rho R)$, and let $\Delta_\pm(R) := \delta_\pm(R) - \delta_{\rm GV}(R)$ where $\delta_\pm(R)$ are the liminf/limsup optimal binary relative minimum-distance branches and $\delta_{\rm GV}(R) = h_2^{-1}(1 - R) \in [0, 1/2]$.

1. **[proved]** **(Global Supporting-Line Theorem at $\rho = 1$ for All Binary-Input DMCs.)** For every binary-input DMC $W$ with distinct overlapping rows ($0 < z < 1$) and every $\rho \ge 0$,
   $$A_W(\rho) \;\le\; a_z + (\rho - 1) - (1 + \rho)\,\mathbb{E}_{Q_Y^*}\!\left[\log_2\!\Big(\alpha^{\frac{2}{1+\rho}} + (1 - \alpha)^{\frac{2}{1+\rho}}\Big)\right] \;\le\; a_z + (\rho - 1)\, t_W^*.$$
   Moreover, $A_W$ is differentiable at $\rho = 1$ with $A_W'(1) = t_W^*$, and the outer inequality $A_W(\rho) < a_z + (\rho - 1) A_W'(1)$ is strict for every $\rho \in [0, \infty) \setminus \{1\}$.

2. **[proved]** **(Sharpness in Input Alphabet Size: Explicit Strictly Positive $3 \times 3$ Counterexample.)** For the symmetric strictly positive $3$-input DMC
   $$W_3 \;=\; \begin{pmatrix} 1 - 2\varepsilon & \varepsilon & \varepsilon \\ \varepsilon & 1 - 2\varepsilon & \varepsilon \\ \tfrac{1}{4} & \tfrac{1}{4} & \tfrac{1}{2} \end{pmatrix}, \qquad \varepsilon = 10^{-6},$$
   the optimal $\rho = 1$ input distribution is uniquely $(\tfrac{1}{2}, \tfrac{1}{2}, 0)$ with $A_{W_3}(1) = -\log_2(\tfrac{1}{2} + \sqrt{\varepsilon(1-2\varepsilon)} + \tfrac{\varepsilon}{2})$, and
   $$\frac{1}{2} A_{W_3}\!\left(\frac{1}{2}\right) + \frac{1}{2} A_{W_3}\!\left(\frac{3}{2}\right) \;>\; A_{W_3}(1) + 0.001857.$$
   Consequently, $A_{W_3}$ admits **no** supporting line at $\rho = 1$ (and is non-concave on $[0, \infty)$), showing that Claim 1 is sharp in the input alphabet size $|\mathcal{X}| = 2$.

3. **[proved]** **(Unconditional High-Rate Exactness, Critical-Rate Ordering, and Liminf GV Equivalence.)** For every strictly positive binary-input DMC $W$ with distinct rows $P_0, P_1$ and matched crossover $p = \frac{1}{2}(1 - \sqrt{1 - z^2}) \in (0, 1/2)$:
   - *(a) Exact critical rate and ordering:* Setting $R_{\rm crit}(W) := A_W'(1) = t_W^*$, we have
     $$\frac{1}{2} a_z \;<\; \frac{1 - z}{2(1 + z)\ln 2} \;<\; R_{\rm crit}\big(\mathsf{BSC}(p)\big) \;\le\; R_{\rm crit}(W) \;\le\; \frac{1 - z}{1 + z} \;=\; R_{\rm crit}\big(\mathsf{BEC}(z)\big), \qquad R_{\rm crit}(W) < C(W).$$
     Furthermore, $E_r(W, R) = a_z - R$ for all $0 \le R \le R_{\rm crit}(W)$, so $L_W(R) = \max(a_z - R, e_z(R))$ coincides for all matched binary-input DMCs (symmetric or asymmetric) on $(0, R_{\rm crit}(\mathsf{BSC}(p))]$, and
     $$E_-(W, R) \;=\; E_+(W, R) \;=\; E_r(W, R) \;=\; E_{\rm sp}(W, R) \qquad \forall R \in [R_{\rm crit}(W),\, C(W)).$$
   - *(b) Unconditional liminf straight-line gap bound:* For every $R \in (0, C(W))$,
     $$0 \;\le\; E_-(W, R) - L_W(R) \;\le\; \begin{cases} b\,\Delta_-(R), & 0 < R \le s_W, \\ b\,\dfrac{R_{\rm crit}(W) - R}{R_{\rm crit}(W) - s_W}\,\Delta_-(s_W), & s_W \le R \le R_{\rm crit}(W), \\ 0, & R_{\rm crit}(W) \le R < C(W). \end{cases}$$
   - *(c) Unconditional equivalence of the frozen statement:* `InfoTheory.Problems.DmcZeroRateErrorExponent.Statement` holds if and only if `InfoTheory.Problems.BscReliabilityFunction.Statement` holds, if and only if $\delta_-(R) = \delta_{\rm GV}(R)$ for every $R \in (0, 1)$.

4. **[proved]** **(Full Upper-Interval Exactness $[R_1(p), C(W))$ for Asymmetric Binary-Input DMCs.)** Let $W$ be any strictly positive binary-input DMC with distinct rows, Bhattacharyya coefficient $z$, matched crossover $p = \frac{1}{2}(1 - \sqrt{1 - z^2})$, triple-affinity parameter $\kappa_W = 2 - 3 a_W \in [1/2, 1)$ (as in `2026-12-03-codex-scheduled.md`), and $R_1(p) = h_2\big(\frac{1}{2} - \sqrt{q_x(1-q_x)}\big)$. If $R_1(p) \le (1 - \kappa_W) a_z$, then automatically $R_1(p) < R_{\rm crit}(W) < C(W)$ and the reliability function is determined exactly in both limit conventions on the entire upper interval $[R_1(p), C(W))$:
   $$E_-(W, R) \;=\; E_+(W, R) \;=\; E_r(W, R) \qquad \forall R \in [R_1(p),\, C(W)),$$
   with $E_\pm(W, R) = a_z - R$ on $[R_1(p), R_{\rm crit}(W)]$. In particular, this holds (certified in exact rational arithmetic) for the explicit strictly positive asymmetric channels $W_{\rm asym} = \big((9/25, 16/25), (25/169, 144/169)\big)$ ($z = 63/65$), $W_{\rm asym2} = \big((1/4, 3/4), (4/5, 1/5)\big)$, and the 3-output asymmetric channel $W_{\rm asym5} = \big((1/10, 3/10, 6/10), (1/2, 3/10, 1/5)\big)$. (Conditionally on Burnashev 2015 giving $F_+(z, R_2(p)) = a_z - R_2(p)$ at $R_2(p) = R_{\rm LP}(q_x) < R_1(p)$, the same straight-line bridge extends exactness to $[R_2(p), C(W))$ whenever $R_2(p) \le (1 - \kappa_W) a_z$.)

5. **[proved]** **(Exact Closed-Form $A_W(\rho)$ for $2 \times 2$ Channels and Global Concavity Conjecture.)** For every $2 \times 2$ binary-input channel $W = \begin{pmatrix} p & 1-p \\ r & 1-r \end{pmatrix}$ with $0 \le r < p \le 1$ and every $\rho > 0$ (putting $\alpha = \frac{1}{1+\rho}$),
   $$A_W(\rho) \;=\; \rho \log_2\!\left( \left(\frac{p^\alpha - r^\alpha}{(p(1-r))^\alpha - ((1-p)r)^\alpha}\right)^{\frac{1}{1-\alpha}} + \left(\frac{(1-r)^\alpha - (1-p)^\alpha}{(p(1-r))^\alpha - ((1-p)r)^\alpha}\right)^{\frac{1}{1-\alpha}} \right).$$
   Moreover, for every binary-input DMC $W$, $A_W''(\rho) \le 0$ holds at every interior maximizer $q^*(\rho)$ whenever the completed-square sufficient condition $s t_2^2 \le (s - 1)(\operatorname{Var}_w(\alpha) M_2 + M_1^2)$ holds (which is necessary and sufficient for $2 \times 2$ channels). **[numerical-evidence]** Across over 25,000 tested binary-input DMCs (including extreme asymmetric channels and adversarial optimization), $A_W''(\rho) < 0$ held without exception, motivating the **[conjectural]** strengthening that $A_W(\rho)$ is globally concave on $[0, \infty)$ for every binary-input DMC $W$.

## Details

### 1. Proof of Claim 1 (Global Supporting-Line Theorem at $\rho = 1$)

Drop any output symbol $y$ with $P_0(y) = P_1(y) = 0$ (it contributes $0$ to $Z(s, q)$, $Q_Y^*$, and $t_W^*$). On the remaining alphabet, $Q_Y^*(y) = (\sqrt{P_0(y)} + \sqrt{P_1(y)})^2 / (2(1+z)) > 0$ sums to
$$\sum_y Q_Y^*(y) \;=\; \frac{\sum_y P_0(y) + 2\sum_y \sqrt{P_0(y) P_1(y)} + \sum_y P_1(y)}{2(1+z)} \;=\; \frac{2 + 2z}{2(1+z)} \;=\; 1,$$
and $\alpha(y) = \sqrt{P_0(y)}/(\sqrt{P_0(y)} + \sqrt{P_1(y)}) \in [0, 1]$ satisfies
$$\mathbb{E}_{Q_Y^*}[\alpha] \;=\; \sum_y \frac{\sqrt{P_0(y)}(\sqrt{P_0(y)} + \sqrt{P_1(y)})}{2(1+z)} \;=\; \frac{1 + z}{2(1 + z)} \;=\; \frac{1}{2}.$$
Moreover,
$$P_0(y) \;=\; 2(1+z)\, Q_Y^*(y)\, \alpha(y)^2, \qquad P_1(y) \;=\; 2(1+z)\, Q_Y^*(y)\, (1 - \alpha(y))^2.$$

Fix any $\rho > 0$ and any $q \in [0, 1]$, and set $s := 1 + \rho > 1$, $r := 2/s \in (0, 2)$, and $s' := s/(s - 1) > 1$ (so $\frac{1}{s} + \frac{1}{s'} = 1$ and $\frac{s'}{s} = \frac{1}{s-1} = \frac{r}{2-r}$). Write $Z(s, q) := \sum_y (q P_0(y)^{1/s} + (1-q) P_1(y)^{1/s})^s = 2^{-E_0(\rho, (q, 1-q); W)}$.

**Step 1 (Change of measure to $Q_Y^*$).** Substituting the expressions for $P_0(y), P_1(y)$ pulls $2(1+z) Q_Y^*(y)$ out of the $s$-th power:
$$Z(s, q) \;=\; 2(1+z)\, \mathbb{E}_{Q_Y^*}\!\left[\Big(q \alpha^r + (1 - q)(1 - \alpha)^r\Big)^s\right],$$
or equivalently
$$\frac{2^{s-1} Z(s, q)}{1 + z} \;=\; \mathbb{E}_{Q_Y^*}\!\left[\Big(2 q \alpha^r + 2(1 - q)(1 - \alpha)^r\Big)^s\right]. \tag{1}$$
For $s = 2$ ($\rho = 1$), $r = 1$ and $(2q\alpha + 2(1-q)(1-\alpha))^2 = (1 + (2q-1)(2\alpha-1))^2$, whose expectation is $1 + (2q-1)^2 \mathbb{E}[(2\alpha-1)^2] \ge 1$ with equality uniquely at $q = 1/2$, confirming $A_W(1) = a_z$. Assume henceforth that $s \ne 2$ (so $r \in (0, 2) \setminus \{1\}$).

**Step 2 ($q$-eliminating Hölder duality).** Define on $[0, 1]$ the continuous, positive, symmetric functions ($g(1-\alpha) = g(\alpha)$, $u(1-\alpha) = u(\alpha)$)
$$g(\alpha) := \begin{cases} \dfrac{2\alpha - 1}{\alpha^r - (1 - \alpha)^r}, & \alpha \ne \tfrac{1}{2}, \\ \dfrac{2^{r-1}}{r}, & \alpha = \tfrac{1}{2}, \end{cases} \qquad u(\alpha) := \alpha^r + (1 - \alpha)^r, \qquad h_u(\alpha) := \frac{u(\alpha)}{g(\alpha)^{1/(s-1)}}.$$
Check positivity: for $\alpha > 1/2$, both $2\alpha - 1$ and $\alpha^r - (1-\alpha)^r$ are strictly positive; by symmetry $g(\alpha) > 0$ on $[0, 1]$ with $g(0) = g(1) = 1$, and L'Hôpital's rule gives $\lim_{\alpha \to 1/2} g(\alpha) = 2/(2r(1/2)^{r-1}) = 2^{r-1}/r > 0$. By construction, $g(\alpha)(\alpha^r - (1-\alpha)^r) = 2\alpha - 1$ for every $\alpha \in [0, 1]$ (including $\alpha \in \{0, 1/2, 1\}$). Because $\mathbb{E}_{Q_Y^*}[2\alpha - 1] = 0$, the $q$-dependent term vanishes identically:
$$\mathbb{E}_{Q_Y^*}\!\left[g(\alpha)\Big(2 q \alpha^r + 2(1 - q)(1 - \alpha)^r\Big)\right] \;=\; \mathbb{E}_{Q_Y^*}\big[g(\alpha)\, u(\alpha)\big] + (2q - 1)\,\mathbb{E}_{Q_Y^*}[2\alpha - 1] \;=\; \mathbb{E}_{Q_Y^*}\big[g(\alpha)\, u(\alpha)\big].$$
Applying Hölder's inequality with conjugate exponents $(s, s')$ yields
$$\left(\mathbb{E}_{Q_Y^*}\!\left[\Big(2 q \alpha^r + 2(1 - q)(1 - \alpha)^r\Big)^s\right]\right)^{1/s} \;\ge\; \frac{\mathbb{E}_{Q_Y^*}[g(\alpha)\, u(\alpha)]}{\big(\mathbb{E}_{Q_Y^*}[g(\alpha)^{s'}]\big)^{1/s'}}. \tag{2}$$

**Step 3 (Comonotonicity of $g^{s'}$ and $h_u$ via two elementary lemmas).** Since $g$ and $h_u$ are symmetric around $1/2$, they are functions of $t := |1 - 2\alpha| \in [0, 1]$. We prove that $g$ and $h_u$ are strictly monotone in the *same* direction on $t \in (0, 1)$ (both strictly increasing in $t$ when $r \in (1, 2)$, i.e. $s \in (1, 2)$; both strictly decreasing in $t$ when $r \in (0, 1)$, i.e. $s > 2$).

- *Lemma 1 (Monotonicity of $g$).* Writing $\alpha = (1 - t)/2$ ($t \in (0, 1)$), we have $g(\alpha) = 2^r t / ((1+t)^r - (1-t)^r)$ and
  $$\frac{2^r}{g(\alpha)} \;=\; \frac{(1+t)^r - (1-t)^r}{t} \;=\; r \int_0^1 \Big((1 + ut)^{r-1} + (1 - ut)^{r-1}\Big)\, du.$$
  Differentiating under the integral sign gives
  $$\frac{d}{dt}\left(\frac{2^r}{g(\alpha)}\right) \;=\; r(r - 1) \int_0^1 u\,\Big((1 + ut)^{r-2} - (1 - ut)^{r-2}\Big)\, du.$$
  Since $r < 2$, $r - 2 < 0$, so $(1 + ut)^{r-2} < (1 - ut)^{r-2}$ for all $u, t \in (0, 1)$. Thus $\frac{d}{dt}(1/g)$ has the opposite sign to $r - 1$, meaning $g$ is strictly increasing in $t$ for $r \in (1, 2)$ and strictly decreasing in $t$ for $r \in (0, 1)$.

- *Lemma 2 (Monotonicity of $h_u$ via exact hyperbolic identity).* In terms of $t \in (0, 1)$, up to an additive constant independent of $t$,
  $$\ln h_u \;=\; \ln\Big((1 + t)^r + (1 - t)^r\Big) + \frac{r}{2 - r}\ln\frac{(1 + t)^r - (1 - t)^r}{t}.$$
  Differentiating with respect to $t$:
  $$\frac{d}{dt} \ln h_u \;=\; r\,\frac{(1+t)^{r-1} - (1-t)^{r-1}}{(1+t)^r + (1-t)^r} + \frac{r}{2 - r}\left(r\,\frac{(1+t)^{r-1} + (1-t)^{r-1}}{(1+t)^r - (1-t)^r} - \frac{1}{t}\right).$$
  Substitute $x := \frac{1+t}{1-t} \in (1, \infty)$ (so $1/(1-t) = (x+1)/2$ and $1/t = (x+1)/(x-1)$) and factor out $\frac{r(x+1)}{2(2-r)} > 0$:
  $$\frac{d}{dt}\ln h_u \;=\; \frac{r(x + 1)}{2(2 - r)}\,\Phi_r(x), \qquad \Phi_r(x) := (2 - r)\,\frac{x^{r-1} - 1}{x^r + 1} + r\,\frac{x^{r-1} + 1}{x^r - 1} - \frac{2}{x - 1}.$$
  Now write $x = e^{2y}$ with $y > 0$. Using $\frac{e^{2(r-1)y} - 1}{e^{2ry} + 1} = e^{-y}\frac{\sinh((r-1)y)}{\cosh(ry)}$, $\frac{e^{2(r-1)y} + 1}{e^{2ry} - 1} = e^{-y}\frac{\cosh((r-1)y)}{\sinh(ry)}$, and $\frac{2}{e^{2y}-1} = \frac{e^{-y}}{\sinh y}$, multiply $e^y \Phi_r(e^{2y})$ by $\sinh(ry)\cosh(ry)\sinh y > 0$:
  $$\begin{aligned}
  e^y \Phi_r(e^{2y})\,\sinh(ry)\cosh(ry)\sinh y
  &= (2-r)\sinh((r-1)y)\sinh(ry)\sinh y + r\cosh((r-1)y)\cosh(ry)\sinh y - \tfrac{1}{2}\sinh(2ry) \\
  &= \tfrac{1}{2}\sinh y\Big[(2-r)\big(\cosh((2r-1)y)-\cosh y\big) + r\big(\cosh((2r-1)y)+\cosh y\big)\Big] - \tfrac{1}{2}\sinh(2ry) \\
  &= \sinh y\cosh((2r-1)y) + (r-1)\sinh y\cosh y - \tfrac{1}{2}\sinh(2ry) \\
  &= \tfrac{1}{2}\big(\sinh(2ry) - \sinh(2(r-1)y)\big) + \tfrac{r-1}{2}\sinh(2y) - \tfrac{1}{2}\sinh(2ry) \\
  &= \frac{1}{2}\Big[(r - 1)\sinh(2y) - \sinh\big(2(r - 1)y\big)\Big].
  \end{aligned}$$
  Setting $\theta := r - 1 \in (-1, 1)$ and $z_0 := 2y > 0$, the power series
  $$\theta\sinh(z_0) - \sinh(\theta z_0) \;=\; \sum_{k=1}^{\infty} \frac{\theta\big(1 - \theta^{2k}\big)}{(2k + 1)!}\, z_0^{2k + 1}$$
  has every coefficient strictly of the same sign as $\theta = r - 1$ because $|\theta| < 1$. Therefore $\frac{d}{dt}\ln h_u > 0$ on $(0, 1)$ for $r \in (1, 2)$ and $\frac{d}{dt}\ln h_u < 0$ on $(0, 1)$ for $r \in (0, 1)$.

By Lemmas 1 and 2 (and continuity at the endpoints $t \in \{0, 1\}$), $g(\alpha)^{s'}$ and $h_u(\alpha)$ are comonotone functions of $t = |1 - 2\alpha|$ for every $s > 1$. Because $g(\alpha) u(\alpha) = g(\alpha)^{s'} h_u(\alpha)$ (using $s' - \frac{1}{s-1} = 1$), Chebyshev's association inequality gives
$$\mathbb{E}_{Q_Y^*}[g(\alpha)\, u(\alpha)] \;=\; \mathbb{E}_{Q_Y^*}[g(\alpha)^{s'} h_u(\alpha)] \;\ge\; \mathbb{E}_{Q_Y^*}[g(\alpha)^{s'}]\, \mathbb{E}_{Q_Y^*}[h_u(\alpha)]. \tag{3}$$

**Step 4 (Jensen's inequality cancels $g$ identically).** Substituting (3) into (2) and using $1 - \frac{1}{s'} = \frac{1}{s}$ and $\frac{s'}{s} = \frac{1}{s-1}$, we apply Jensen's inequality ($\mathbb{E}[e^X] \ge e^{\mathbb{E}[X]}$) to both factors:
$$\begin{aligned}
\frac{\mathbb{E}_{Q_Y^*}[g\, u]}{\big(\mathbb{E}_{Q_Y^*}[g^{s'}]\big)^{1/s'}}
&\;\ge\; \big(\mathbb{E}_{Q_Y^*}[g^{s'}]\big)^{1/s}\, \mathbb{E}_{Q_Y^*}[h_u] \\
&\;\ge\; \exp\!\Big(\frac{s'}{s}\,\mathbb{E}_{Q_Y^*}[\ln g]\Big) \cdot \exp\!\Big(\mathbb{E}_{Q_Y^*}[\ln u] - \frac{1}{s-1}\,\mathbb{E}_{Q_Y^*}[\ln g]\Big) \\
&\;=\; \exp\!\Big(\mathbb{E}_{Q_Y^*}[\ln u(\alpha)]\Big).
\end{aligned} \tag{4}$$
Raising (4) to the $s$-th power, substituting into (1) (which gives $Z(s, q) = 2^{1-s}(1+z)\,\mathbb{E}_{Q_Y^*}[(2q\alpha^r + 2(1-q)(1-\alpha)^r)^s]$), and taking $-\log_2$ (using $(s - 1) - \log_2(1 + z) = a_z + (\rho - 1)$) yields the first displayed inequality of Claim 1:
$$E_0(\rho, (q, 1-q); W) \;\le\; a_z + (\rho - 1) - (1 + \rho)\,\mathbb{E}_{Q_Y^*}\!\left[\log_2\!\Big(\alpha^{\frac{2}{1+\rho}} + (1 - \alpha)^{\frac{2}{1+\rho}}\Big)\right]. \tag{5}$$

**Step 5 (Weighted AM–GM).** For every $\alpha \in (0, 1)$, weighted AM–GM with weights $\alpha$ and $1 - \alpha$ gives
$$u(\alpha) \;=\; \alpha \cdot \alpha^{\frac{2-s}{s}} + (1 - \alpha)\cdot (1 - \alpha)^{\frac{2-s}{s}} \;\ge\; \left(\alpha^{\frac{2-s}{s}}\right)^\alpha \left((1 - \alpha)^{\frac{2-s}{s}}\right)^{1-\alpha} \;=\; 2^{-\frac{2-s}{s} h_2(\alpha)}, \tag{6}$$
with equality at $\alpha \in \{0, 1\}$ (both sides equal $1$) and at $\alpha = 1/2$ (both sides equal $2^{1 - 2/s}$). Taking $-\log_2$, multiplying by $s = 1 + \rho$, and averaging over $Q_Y^*$ gives
$$-(1 + \rho)\,\mathbb{E}_{Q_Y^*}[\log_2 u(\alpha)] \;\le\; (2 - s)\,\mathbb{E}_{Q_Y^*}[h_2(\alpha)] \;=\; -(\rho - 1)\,\mathbb{E}_{Q_Y^*}[h_2(\alpha)].$$
Substituting into (5) yields
$$E_0(\rho, (q, 1-q); W) \;\le\; a_z + (\rho - 1)\big(1 - \mathbb{E}_{Q_Y^*}[h_2(\alpha)]\big) \;=\; a_z + (\rho - 1)\, t_W^*.$$
Taking the maximum over $q \in [0, 1]$ establishes both inequalities of Claim 1 for all $\rho > 0$.

For $\rho = 0$ ($s = 1$): $A_W(0) = 0$, while $2\mathbb{E}_{Q_Y^*}[\alpha^2] = (1+z)^{-1}$, so by AM–GM $\alpha^2 + (1-\alpha)^2 \ge 2^{-h_2(\alpha)}$ and Jensen, $(1+z)^{-1} = \mathbb{E}[\alpha^2 + (1-\alpha)^2] \ge \mathbb{E}[2^{-h_2(\alpha)}] \ge 2^{-\mathbb{E}[h_2(\alpha)]}$, whence $a_z - t_W^* = \mathbb{E}[h_2(\alpha)] - \log_2(1+z) \ge 0 = A_W(0)$.

**Strictness for $\rho \in [0, \infty) \setminus \{1\}$ and differentiability at $\rho = 1$.** Since $0 < z < 1$, $\alpha$ is not a.s. $1/2$. If $\mathbb{P}_{Q_Y^*}(\alpha \in (0, 1) \setminus \{1/2\}) > 0$, then (6) is strict on that event for every $s \ne 2$ (including $s = 1$). Otherwise $\alpha \in \{0, 1/2, 1\}$ a.s., and $0 < z < 1$ forces both $\mathbb{P}(\alpha = 1/2) > 0$ and $\mathbb{P}(\alpha \in \{0, 1\}) > 0$; for $s > 1, s \ne 2$, $g(0) = 1 \ne \frac{2^{r-1}}{r} = g(1/2)$, so Jensen's inequality on $g^{s'}$ in (4) is strict (and at $s = 1$, $2^{-h_2(\alpha)}$ takes both $1$ and $1/2$, so Jensen is strict). Thus $A_W(\rho) < a_z + (\rho - 1) t_W^*$ for all $\rho \in [0, \infty) \setminus \{1\}$. Finally, $E_0(\rho, U; W) \le A_W(\rho) \le a_z + (\rho - 1) t_W^*$ for all $\rho \ge 0$ with $E_0(1, U; W) = a_z$ and $\frac{\partial}{\partial \rho} E_0(\rho, U; W)\big|_{\rho=1} = t_W^*$, so the squeeze theorem proves $A_W$ is differentiable at $\rho = 1$ with $A_W'(1) = t_W^*$.

### 2. Proof of Claim 2 (Strictly Positive $3 \times 3$ Counterexample)

Consider $W_3$ with rows $(1-2\varepsilon, \varepsilon, \varepsilon)$, $(\varepsilon, 1-2\varepsilon, \varepsilon)$, and $(\frac{1}{4}, \frac{1}{4}, \frac{1}{2})$ at $\varepsilon = 10^{-6}$. For fixed $\rho > 0$ ($s = 1 + \rho > 1$), the objective $Z(\rho, P) = \sum_y (\sum_x P(x) W_3(y|x)^{1/s})^s$ is convex in $P$ (by Minkowski's inequality) and invariant under swapping inputs $0$ and $1$, so its minimum is attained on the symmetric slice $P = (p, p, 1-2p)$ with $p \in [0, 1/2]$, where
$$Z(\rho, p) \;=\; 2\Big(p\big((1-2\varepsilon)^{1/s} + \varepsilon^{1/s}\big) + (1-2p)\big(\tfrac{1}{4}\big)^{1/s}\Big)^s + \Big(2p\,\varepsilon^{1/s} + (1-2p)\big(\tfrac{1}{2}\big)^{1/s}\Big)^s.$$
At $\rho = 1$ ($s = 2$), $Z(1, p)$ is a convex quadratic in $p$ with $a = \sqrt{1-2\varepsilon}$, $b = \sqrt{\varepsilon} = 10^{-3}$, $c = \frac{1}{2}$, $d = \frac{1}{\sqrt{2}}$. Its derivative at $p = 1/2$ is
$$\frac{1}{2} Z'(1, 1/2) \;=\; (a + b)(a + b - 1) + 2 b(b - d) \;<\; -4.12 \times 10^{-4} \;<\; 0,$$
certified in exact rational arithmetic by `verify_supporting_line_and_reduction.py`. Hence $p = 1/2$ is the unique global minimizer at $\rho = 1$, giving the exact closed form
$$Z^*(1) \;=\; Z(1, 1/2) \;=\; \frac{1}{2} + \sqrt{\varepsilon(1 - 2\varepsilon)} + \frac{\varepsilon}{2} \;\ge\; 0.501000499000.$$
Evaluating $Z(\rho, p)$ at the single feasible inputs $p = \frac{23}{50}$ for $\rho = \frac{1}{2}$ ($s = \frac{3}{2}$) and $p = \frac{1}{2}$ for $\rho = \frac{3}{2}$ ($s = \frac{5}{2}$) gives upper bounds on $Z^*(1/2)$ and $Z^*(3/2)$. Exact outward-rounded rational root brackets certify
$$Z^*\!\left(\frac{1}{2}\right) Z^*\!\left(\frac{3}{2}\right) \;\le\; Z\!\left(\frac{1}{2}, \frac{23}{50}\right) Z\!\left(\frac{3}{2}, \frac{1}{2}\right) \;\le\; 0.250355995881 \;<\; 0.251001499998 \;\le\; Z^*(1)^2.$$
Taking $-\frac{1}{2}\log_2$ yields $\frac{1}{2} A_{W_3}(\frac{1}{2}) + \frac{1}{2} A_{W_3}(\frac{3}{2}) > A_{W_3}(1) + 0.00185749$, which excludes any supporting line $A_{W_3}(\rho) \le A_{W_3}(1) + (\rho - 1) m$ at $\rho = 1$.

### 3. Proof of Claim 3 (High-Rate Exactness, Critical-Rate Ordering, and Liminf GV Equivalence)

**Part (a).** Set $v(y) := 4\alpha(y)(1 - \alpha(y)) \in [0, 1]$ and $u := \frac{1-z}{1+z} \in (0, 1)$. Direct summation gives
$$\mathbb{E}_{Q_Y^*}[v] \;=\; \sum_y \frac{(\sqrt{P_0(y)} + \sqrt{P_1(y)})^2}{2(1+z)} \cdot \frac{4\sqrt{P_0(y) P_1(y)}}{(\sqrt{P_0(y)} + \sqrt{P_1(y)})^2} \;=\; \frac{2z}{1 + z} \;=\; 1 - u.$$
On $v \in [0, 1]$, writing $\tau = \sqrt{1 - v} = |1 - 2\alpha|$, the Taylor series
$$\phi(v) := h_2\!\left(\frac{1 - \sqrt{1 - v}}{2}\right) \;=\; 1 - \frac{1}{2\ln 2}\sum_{k=1}^{\infty} \frac{(1 - v)^k}{k(2k - 1)}$$
has strictly negative second derivative $\phi''(v) = -\frac{1}{2\ln 2}\sum_{k=2}^\infty \frac{k-1}{2k-1}(1-v)^{k-2} < 0$ on $(0, 1)$, so $\phi$ is strictly concave with $\phi(0) = 0, \phi(1) = 1$. By Jensen's inequality and the linear chord on $[0, 1]$,
$$1 - u \;=\; (1 - u)\phi(1) + u\phi(0) \;\le\; \mathbb{E}_{Q_Y^*}[\phi(v)] \;\le\; \phi(1 - u).$$
Subtracting from $1$ yields
$$R_{\rm crit}\big(\mathsf{BSC}(p)\big) \;=\; 1 - \phi(1 - u) \;=\; \frac{1}{2\ln 2}\sum_{k=1}^{\infty}\frac{u^k}{k(2k - 1)} \;\le\; R_{\rm crit}(W) \;\le\; u \;=\; \frac{1 - z}{1 + z} \;=\; R_{\rm crit}\big(\mathsf{BEC}(z)\big).$$
Since $a_z = \log_2\frac{2}{1+z} = \log_2(1 + u) = \frac{1}{\ln 2}\ln(1 + u) < \frac{u}{\ln 2}$, we obtain $\frac{1}{2} a_z < \frac{u}{2\ln 2} < R_{\rm crit}(\mathsf{BSC}(p))$. Furthermore, because $E_0(\rho, U; W)$ is strictly concave in $\rho \ge 0$ for distinct rows, $C(W) \ge I(U, W) = E_0'(0^+, U; W) > E_0'(1, U; W) = t_W^* = R_{\rm crit}(W)$.

By Claim 1, for every $R \le t_W^*$ and $\rho \in [0, 1]$, $A_W(\rho) - \rho R \le a_z + (\rho - 1)t_W^* - \rho R = (a_z - R) - (1 - \rho)(t_W^* - R) \le a_z - R$, with equality at $\rho = 1$; hence $E_r(W, R) = a_z - R$ on $[0, R_{\rm crit}(W)]$. For every $R \ge t_W^*$ and $\rho \ge 1$, $A_W(\rho) - \rho R \le (a_z - R) - (\rho - 1)(R - t_W^*) \le a_z - R \le E_r(W, R)$, so $E_{\rm sp}(W, R) = \sup_{\rho \ge 0}(A_W(\rho) - \rho R) = \sup_{0 \le \rho \le 1}(A_W(\rho) - \rho R) = E_r(W, R)$. Combining Gallager's achievability $E_-(W, R) \ge E_r(W, R)$ with the constant-composition sphere-packing converse $E_+(W, R) \le \max_P S_P(R) = E_{\rm sp}(W, R)$ (see `2026-12-03-codex-attack-dmc-zero-rate.md`, Claim 1) proves $E_-(W, R) = E_+(W, R) = E_r(W, R) = E_{\rm sp}(W, R)$ for all $R \in [R_{\rm crit}(W), C(W))$.

**Parts (b) and (c).** Claim 1 supplies unconditionally the exact supporting-line hypothesis $A_W(\rho) \le a_z + (\rho - 1) A_W'(1)$ ($\forall \rho \ge 0$) assumed in Claim 2 of `2026-12-03-codex-attack-dmc-zero-rate.md`. By the proof of that Claim 2 (uniform prefix list-error bound $\limsup S_P(t_W^*) \le a_z - t_W^*$ for every composition $P$, finite-partition converse along a subsequence attaining $E_-(W, s_W)$, and the Bhattacharyya–distance converse $E_-(W, R) \le b\,\delta_-(R)$ of `2026-12-02-codex-cat-reliability.md`), Part (b) follows for every strictly positive binary-input DMC $W$. In particular, if $\delta_-(R) = \delta_{\rm GV}(R)$ for all $R \in (0, 1)$, then $\Delta_-(R) = 0$ everywhere and hence $E_-(W, R) = L_W(R)$ for every strictly positive binary-input DMC $W$ and every $0 < R < C(W)$, proving `InfoTheory.Problems.DmcZeroRateErrorExponent.Statement`. Conversely, `DmcZeroRateErrorExponent.Statement` specializes to `BscReliabilityFunction.Statement` (taking $k = 2$, $W = \mathsf{BSC}(p)$), which implies $\delta_-(R) = \delta_{\rm GV}(R)$ for all $R \in (0, 1)$ by letting $p \downarrow 0$ in $E_-(\mathsf{BSC}(p), R) \ge b\,\delta_-(R) - R$ (as proved in `attempts/bsc-reliability-function/2026-12-03-codex-attack-bsc.md`).

### 4. Proof of Claim 4 (Full Upper-Interval Exactness $[R_1(p), C(W))$ for Asymmetric DMCs)

Let $W$ be a strictly positive binary-input DMC with distinct rows and $R_1(p) \le (1 - \kappa_W) a_z$. Since $\kappa_W \ge 1/2$ (`2026-12-03-codex-scheduled.md`), Claim 3(a) gives $R_1(p) \le \frac{1}{2} a_z < R_{\rm crit}(\mathsf{BSC}(p)) \le R_{\rm crit}(W) < C(W)$. By Claim 1(b) of `attempts/bsc-reliability-function/2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` (self-contained Christoffel–Darboux Krawtchouk dual certificate), the Bhattacharyya energy exponent satisfies $F_-(z, R_1(p)) = F_+(z, R_1(p)) = a_z - R_1(p)$. By Claim 2 of `2026-12-03-codex-scheduled.md`,
$$a_z - R_1(p) \;=\; F_\pm(z, R_1(p)) \;\le\; E_\pm(W, R_1(p)) \;\le\; \max\big\{a_z - R_1(p),\; \kappa_W a_z\big\} \;=\; a_z - R_1(p),$$
so $E_-(W, R_1(p)) = E_+(W, R_1(p)) = a_z - R_1(p)$.

Now fix any $R \in (R_1(p), R_{\rm crit}(W))$ and put $\lambda := \frac{R_{\rm crit}(W) - R}{R_{\rm crit}(W) - R_1(p)} \in (0, 1)$. By Claim 1, every input composition $P$ satisfies $S_P(R_{\rm crit}(W)) \le a_z - R_{\rm crit}(W)$, so the uniform prefix list-error exponent at effective rate $R_{\rm crit}(W)$ has limsup at most $a_z - R_{\rm crit}(W)$ (with continuity of $S_P(r)$ at $r = R_{\rm crit}(W) > 0$ absorbing the $O(1/h_j)$ rounding slack). Applying the Shannon–Gallager–Berlekamp finite-partition converse with suffix rate $R_1(p)$ and prefix rate $R_{\rm crit}(W)$ (along a subsequence attaining $E_-(W, R_1(p))$ for the liminf, or along an optimal full-code subsequence for the limsup) yields
$$E_\pm(W, R) \;\le\; \lambda E_\pm(W, R_1(p)) + (1 - \lambda)\big(a_z - R_{\rm crit}(W)\big) \;=\; \lambda(a_z - R_1(p)) + (1 - \lambda)(a_z - R_{\rm crit}(W)) \;=\; a_z - R.$$
Since $E_-(W, R) \ge E_r(W, R) = a_z - R$ by Claim 3(a), equality holds on $[R_1(p), R_{\rm crit}(W)]$, and Claim 3(a) covers $[R_{\rm crit}(W), C(W))$. The same argument with $R_1(p)$ replaced by $R_2(p) = R_{\rm LP}(q_x)$ yields exactness on $[R_2(p), C(W))$ whenever $R_2(p) \le (1 - \kappa_W) a_z$ and $F_+(z, R_2(p)) = a_z - R_2(p)$. Exact rational verification of $R_1(p) < (1 - \kappa_W) a_z$ for $W_{\rm asym}$, $W_{\rm asym2}$, and $W_{\rm asym5}$ is performed in `code/verify_supporting_line_and_reduction.py`.

### 5. Proof of Claim 5 (Exact $2 \times 2$ Formula and Completed-Square Concavity Criterion)

For a $2 \times 2$ channel $W = \begin{pmatrix} p & 1-p \\ r & 1-r \end{pmatrix}$ with $0 \le r < p \le 1$ and $\rho > 0$ ($\alpha = 1/(1+\rho) \in (0, 1)$), the dual minimax representation (`2026-12-03-codex-attack-dmc-zero-rate.md`, line 54) reads
$$A_W(\rho) \;=\; -(1+\rho)\log_2 \max_{u \in [0, 1]} \min\big(F_0(u), F_1(u)\big), \qquad F_x(u) = W(0|x)^\alpha u^{1-\alpha} + W(1|x)^\alpha (1-u)^{1-\alpha}.$$
Since $F_0$ is strictly concave on $[0, 1]$ with unique maximum at $u = p$ and $F_1$ is strictly concave with unique maximum at $u = r < p$, $\min(F_0(u), F_1(u))$ is uniquely maximized at the crossing point $u^* \in (r, p)$ where $F_0(u^*) = F_1(u^*)$, i.e.
$$\left(\frac{u^*}{1 - u^*}\right)^{1-\alpha} \;=\; \frac{(1-r)^\alpha - (1-p)^\alpha}{p^\alpha - r^\alpha} \;=\; \frac{B}{A}.$$
Substituting $u^* = B^{\frac{1}{1-\alpha}}/(A^{\frac{1}{1-\alpha}} + B^{\frac{1}{1-\alpha}})$ gives
$$F_0(u^*) \;=\; \frac{p^\alpha B + (1-p)^\alpha A}{\big(A^{\frac{1}{1-\alpha}} + B^{\frac{1}{1-\alpha}}\big)^{1-\alpha}} \;=\; \frac{(p(1-r))^\alpha - ((1-p)r)^\alpha}{\big(A^{\frac{1}{1-\alpha}} + B^{\frac{1}{1-\alpha}}\big)^{1-\alpha}},$$
and taking $-\frac{1}{\alpha}\log_2 F_0(u^*) = -(1+\rho)\log_2 F_0(u^*)$ yields the displayed formula.

For the second-derivative criterion on any strictly positive binary-input DMC at $s = 1 + \rho > 1$ and interior maximizer $q = q^*(\rho)$, let $w_y = (q P_0(y)^{1/s} + (1-q) P_1(y)^{1/s})^s / Z$, $\alpha_y = q P_0(y)^{1/s} / (q P_0(y)^{1/s} + (1-q) P_1(y)^{1/s})$ (so $\mathbb{E}_w[\alpha] = q$), $x_y = \ln\frac{\alpha_y(1-q)}{(1-\alpha_y)q}$, and $h_y = \alpha_y\ln\frac{q}{\alpha_y} + (1-\alpha_y)\ln\frac{1-q}{1-\alpha_y}$. Direct differentiation of $F(s, q) = -\ln Z(s, q)$ gives
$$F_{ss} = -\Big(\frac{M_2}{s} + \operatorname{Var}_w(h)\Big), \qquad F_{qq} = -\frac{s(s-1)}{q^2(1-q)^2}\operatorname{Var}_w(\alpha), \qquad F_{sq} = -\frac{s C - M_1}{q(1-q)},$$
where $C = \operatorname{Cov}_w(h, \alpha)$, $M_1 = \mathbb{E}_w[\alpha(1-\alpha)x]$, and $M_2 = \mathbb{E}_w[\alpha(1-\alpha)x^2]$. By the envelope theorem, $A_W''(\rho) = F_{ss} - F_{sq}^2 / F_{qq} \le 0$ iff $(s C - M_1)^2 \le (s-1)\operatorname{Var}_w(\alpha) M_2 + s(s-1)\operatorname{Var}_w(\alpha)\operatorname{Var}_w(h)$. Using the identity
$$(s C - M_1)^2 - s(s - 1) C^2 \;=\; s(C - M_1)^2 - (s - 1) M_1^2,$$
together with $C - M_1 = q(1-q)(D(Q_1 \| w) - D(Q_0 \| w)) =: t_2$ (where $Q_0 = w\alpha/q$, $Q_1 = w(1-\alpha)/(1-q)$) and Cauchy–Schwarz $C^2 \le \operatorname{Var}_w(\alpha)\operatorname{Var}_w(h)$ (equality for $k = 2$), shows that $s t_2^2 \le (s-1)(\operatorname{Var}_w(\alpha) M_2 + M_1^2)$ is sufficient for $A_W''(\rho) \le 0$ for every $k \ge 2$ and necessary and sufficient for $k = 2$.

## Verification

All analytical identities, exact rational certificates, and numerical checks were independently verified by running `attempts/dmc-zero-rate-error-exponent/code/verify_supporting_line_and_reduction.py` (exits with status `0`):
- **Theorem 1:** Checked Lemma 2's derivative and exact hyperbolic identity on 1,000 random $(s, t)$ pairs (max relative error $4.06 \times 10^{-7}$ finite-difference, $6.28 \times 10^{-14}$ exact hyperbolic identity), and verified every step (Steps 1–5) across 2,974 random asymmetric binary-input DMCs ($k \in \{2, 3, 4, 5, 6\}$) plus boundary channels with zeros (Z-channel and asymmetric BEC): zero violations across all steps.
- **Claim 2 (Exact rational $3 \times 3$ certificate):** Certified purely in `fractions.Fraction` outward-rounded arithmetic that $Z'(1, 1/2)/2 \le -4.122 \times 10^{-4} < 0$ (so $p^*(1) = 1/2$ is exact) and $Z(1/2, 23/50) Z(3/2, 1/2) \le 0.250355995881 < 0.251001499998 \le Z^*(1)^2$, giving $\frac{1}{2} A_{W_3}(1/2) + \frac{1}{2} A_{W_3}(3/2) - A_{W_3}(1) \ge +0.00185749$ bits.
- **Claims 3 and 4:** Verified $\frac{1}{2} a_z < R_{\rm crit}(\mathsf{BSC}(p)) \le R_{\rm crit}(W) \le R_{\rm crit}(\mathsf{BEC}(z)) < C(W)$ across 1,996 random binary-input DMCs, and certified $R_1(p) < (1 - \kappa_W) a_z$ in exact rational arithmetic (`fractions.Fraction`) for all three asymmetric witnesses ($W_{\rm asym}$: $R_1 \le 0.000943 < 0.006447$; $W_{\rm asym2}$: $R_1 \le 0.021159 < 0.038928$; $W_{\rm asym5}$: $R_1 \le 0.013464 < 0.028267$).
- **Claim 5:** Verified the closed-form $2 \times 2$ formula to $1.41 \times 10^{-12}$ over 200 random channels and confirmed $A_W''(\rho) < 0$ on 969/969 analytical Hessian evaluations in the script (and >25,000 channels in exploratory runs).

## Novelty Check

We read all six prior attempts in `attempts/dmc-zero-rate-error-exponent/`, the related BSC attempts (`2026-12-03-codex-attack-bsc.md`, `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md`, `2026-12-07-claude-opus-5-5-unified-sandwich.md`), and searched primary literature for `"Alsan" "Extremality" "E_0" "asymmetric"`, `"supporting line" "E_0" "rho = 1" "binary-input"`, `"critical rate" "Bhattacharyya" "asymmetric" "BSC" "BEC"`, and `"Zhong" "Alajaji" "Campbell" "E_0" "concave"`.
- **Prior art credited:** Alsan (2015, Theorem 1) established the extremality of $\mathsf{BSC}$ and $\mathsf{BEC}$ for the *uniform-input* function $E_0(\rho, U; W)$ and its derivative $E_0'(1, U; W)$ at matched $E_0(1, U)$; Zhong–Alajaji–Campbell (2006) discussed non-concavity of $\max_P E_0(\rho, P)$ for general DMCs; `2026-12-03-codex-attack-dmc-zero-rate.md` proved the conditional liminf GV equivalence given the supporting line at $\rho = 1$; `2026-12-03-codex-scheduled.md` and `attempts/bsc-reliability-function/2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` established the $\kappa_W$-energy sandwich and Christoffel–Darboux $R_1(p)$ energy exactness.
- **What is new here:** (1) The global supporting-line theorem $A_W(\rho) \le a_z + (\rho - 1) A_W'(1)$ for the *input-optimized* function $A_W(\rho) = \max_P E_0(\rho, P; W)$ of **arbitrary asymmetric** binary-input DMCs, together with its elementary five-step Hölder–Chebyshev–hyperbolic proof; (2) the exact rational strictly positive $3 \times 3$ counterexample proving sharpness at $|\mathcal{X}| = 2$; (3) the unconditional identification $R_{\rm crit}(W) = A_W'(1)$ and unconditional liminf equivalence of `DmcZeroRateErrorExponent.Statement` with `BscReliabilityFunction.Statement` and binary GV tightness; and (4) the first unconditional full upper-interval exactness results $[R_1(p), C(W))$ for explicit asymmetric strictly positive binary-input DMCs.

## Dead Ends

1. **Joint convexity of $\ln Z(s, q)$ under reparameterizations of $q$.** Testing $q = \sigma(\theta)$, $q = \sigma(\theta/s)$, and $q = \sigma(\theta/(s-1))$ showed that $\ln Z(s, q(s, \theta))$ is not jointly convex off the minimizer $q^*(s)$ (negative Hessian eigenvalues down to $-2.5$). This blocked a naive "minimum of a jointly convex function" proof of global concavity of $A_W(\rho)$.
2. **Global concavity $A_W''(\rho) \le 0$ for all binary-input DMCs.** While numerical evidence across >25,000 channels (including extreme asymmetric BECs up to $s = 10^4$, 50-digit Decimal tests across phase transitions, and adversarial optimization) strongly supports global concavity $A_W''(\rho) \le 0$ for every binary-input DMC, proving the completed-square criterion $s t_2^2 \le (s-1)(\operatorname{Var}_w(\alpha) M_2 + M_1^2)$ analytically for general $s \ne 2$ remains open because the normalization constraint $\mathbb{E}_w[(\alpha/q)^s] = \mathbb{E}_w[((1-\alpha)/(1-q))^s]$ is transcendental in $s$ (unlike $s = 2$, where it degenerates to $\mathbb{E}[\alpha] = 1/2$).
3. **Linear Gibbs densities $g_\theta(\alpha) = 2\theta\alpha + 2(1-\theta)(1-\alpha)$ for $s \in (1, 1.5)$.** Applying Gibbs's variational principle $\ln \mathbb{E}[X] \ge \mathbb{E}[g_\theta \ln X - g_\theta \ln g_\theta]$ gave pointwise certificates for $s \ge 1.5$ but failed for $s \in (1, 1.5)$ because a linear density is bounded by $2$ whereas the optimal Gibbs density grows up to $4$ as $s \downarrow 1$. Switching to $L_s$/$L_{s'}$ Hölder duality with $g(\alpha) = (2\alpha - 1)/(\alpha^{2/s} - (1-\alpha)^{2/s})$ resolved all $s > 1$ simultaneously.
4. **Purely linear/geometric primal channel perturbations without Hölder duality.** In the 2D Hahn–Banach reformulation (existence of a channel $V$ with $D(V\|W|P) \le D(V^*\|W|U)$ and $I(P,V) \le I(U,V^*)$), we derived the exact Pythagorean identity $D(V\|W|P) + I(P,V) = a_z + 2 D(V\|V^*|P) - D(PV\|Q_Y^*)$ and verified numerically that the exponential family $V^{(t)}_x \propto P_x^t (Q_Y^*)^{1-t}$ satisfies $2 D(V^{(t^*)}\|V^*|P) \le 0.183\, D(PV^{(t^*)}\|Q_Y^*)$, but proving that ratio bound analytically for all $t$ was far more involved than the five-step Hölder–Chebyshev proof.

## What Remains Open

1. **Resolution of the conjecture itself:** By Claim 3(c), resolving `InfoTheory.Problems.DmcZeroRateErrorExponent.Statement` is now unconditionally equivalent to resolving `gilbert-varshamov-binary` ($\delta_-(R) = \delta_{\rm GV}(R)$ for all $R \in (0, 1)$).
2. **Global concavity of $A_W(\rho)$ for binary-input DMCs:** Proving (or disproving) that $A_W(\rho)$ is concave on all of $[0, \infty)$ — not just supported from above by its tangent at $\rho = 1$ — for every binary-input DMC $W$, e.g. by proving $s t_2^2 \le (s-1)(\operatorname{Var}_w(\alpha) M_2 + M_1^2)$ for $2 \times 2$ and $2 \times 3$ channels.
3. **Subcritical exactness for low-noise asymmetric binary-input DMCs:** Extending Claim 4 below the $\kappa_W$-threshold $R_1(p) \le (1 - \kappa_W) a_z$ (which fails for small $z$, where $\kappa_W \to 1$) by replacing the global Bonferroni triple-overlap converse of `2026-12-03-codex-scheduled.md` with a local shell-based spectrum converse for asymmetric binary-input DMCs.

## References

- Prior attempts in this directory: `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-solve-wave2.md`, `2026-12-03-codex-attack-dmc-zero-rate.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-check-energy-sandwich.md`.
- Related BSC attempts: `attempts/bsc-reliability-function/2026-12-03-codex-attack-bsc.md`, `attempts/bsc-reliability-function/2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md`, `attempts/bsc-reliability-function/2026-12-07-claude-opus-5-5-unified-sandwich.md`.
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I & II," *Information and Control*, vol. 10, pp. 65–103 and 522–552, 1967.
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge University Press, 2011.
- Y. Zhong, F. Alajaji, and L. L. Campbell, "On the joint source-channel coding error exponent for discrete memoryless systems," *IEEE Trans. Inf. Theory*, vol. 52, no. 4, pp. 1450–1468, 2006.
- M. Alsan, "Extremality for Gallager's reliability function $E_0$," *IEEE Trans. Inf. Theory*, vol. 61, no. 8, pp. 4277–4292, 2015.
- M. V. Burnashev, "On the BSC reliability function: Expanding the region where it is known exactly," *Probl. Inf. Transm.*, vol. 51, no. 4, pp. 305–323, 2015 (arXiv:1603.04564).
- M. Dalai and Y. Polyanskiy, "Bounds on the reliability of typewriter channels," *IEEE Trans. Inf. Theory*, vol. 64, no. 9, pp. 6208–6222, 2018.
