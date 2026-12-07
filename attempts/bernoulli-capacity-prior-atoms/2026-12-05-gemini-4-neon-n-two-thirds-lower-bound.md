---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove the **lower half of the conjectured $n^{2/3}$ scaling** for the support size of the capacity-achieving prior of the $n$-sample i.i.d. Bernoulli channel: there exists an absolute constant $c_1 > 0$ such that $k_n \ge c_1 n^{2/3}$ for all sufficiently large $n$ (and more generally, every fixed nondegenerate interior interval $J \subset (0, 1)$ contains $\Omega_J(n^{2/3})$ atoms of $\pi_n^*$). This breaks the $\sqrt{n \ln n}$ barrier of `2026-12-02-codex-arcsine-support.md` and `2026-12-03-codex-wave-bernoulli.md` (and the $\sqrt{n \log\log n}$ bound of Baniasadi–Favano–Barletta–Dytso 2026) and establishes the exact conjectured exponent $2/3$ from below. The key breakthrough overcomes the binomial heat-semigroup obstruction noted in `2026-12-03-codex-attack-bernoulli-prior.md` and `2026-12-05-codex-scheduled.md`: using the exact **odds-power shift identity** $(p/(1-p))^k W_{n,p}(s) = \frac{\binom{n}{s}}{\binom{n}{s+k}} W_{n,p}(s+k)$, a $\mathrm{sech}(\alpha \sqrt{n}(p - p_0))$ weight at scale $\alpha = n^{-1/6}$, Cauchy contour bounds on discrete forward differences, and discrete Fourier frequency splitting of the binomial characteristic function $(1 - p + p e^{-i\eta})^n$, we prove stretched-exponential interior flatness $E_n(K) = O(n e^{-c n^{1/3}})$ of the optimal output $Q_n^*$ against the harmonic reference $e^{-C_n} v_{n,s}$, which feeds directly into Claim 3 of `2026-12-03-codex-attack-bernoulli-prior.md` to yield $k_n = \Omega(n^{2/3})$. The matching upper bound $k_n = O(n^{2/3})$ remains open.

## Approach

In `2026-12-03-codex-attack-bernoulli-prior.md`, it was shown that the positive harmonic reference output $v_{n,s} = \binom{n}{s} e^{h_s + h_{n-s} - h_n}$ (induced by a positive finite measure $\nu_n$ of mass $Z_n = \Theta(\sqrt{n})$) satisfies an exact divergence identity $D(W_{n,p} \| v_n/Z_n) = \ln Z_n - R_n(p)$ with $0 \le R_n(p) \le (1-p)^n + p^n$, and that establishing stretched-exponential interior closeness $E_n(K) = \sum_{s/n \in K} |Q_n^*(s) - e^{-C_n} v_{n,s}| = O(e^{-\eta n^{1/3}})$ on a compact interior interval $K \subset (0, 1)$ implies $k_n = \Omega(n^{2/3})$. However, both `2026-12-03-codex-attack-bernoulli-prior.md` and `2026-12-05-codex-scheduled.md` noted that the Gaussian heat-semigroup conjugation method of Firdaus–Barletta–Dytso (arXiv:2612.01667) does not apply directly to the binomial kernel.

We bypass heat-semigroup conjugation entirely via a purely discrete, binomial-native weighted KKT commutator estimate:
1. Multiply the exact KKT inequality $\mathbb{E}_p[g_n(S)] + R_n(p) \ge 0$ (equality on $\mathrm{supp}(\nu_n^*)$) by the analytic interior weight $\psi(p) = \mathrm{sech}(\alpha \sqrt{n}(p - p_0))$ at scale $\alpha = n^{-1/6}$, and pair against $\delta_n = \nu_n^* - \nu_n$.
2. Expand $\psi(p) - \psi(s/n)$ in powers of the **relative odds perturbation** $w = \frac{u}{u_s} - 1$ (where $u = p/(1-p)$ and $u_s = s/(n-s)$) up to order $M = \lfloor c_1 n^{1/3} \rfloor$. Unlike powers of $(p - s/n)$ (which increase polynomial degree beyond $n$), powers of $u$ act on $W_{n,p}(s)$ by the exact index shift
   $$u^k W_{n, p}(s) = \frac{\binom{n}{s}}{\binom{n}{s+k}}\, W_{n, p}(s+k) \qquad (0 \le k \le n - s),$$
   converting the $m$-th Taylor term directly into a weighted $m$-th forward difference $\Delta_k^m(b_{s,k} h(s+k))|_{k=0}$ of the weighted output residual $h(s) = \sqrt{\psi(s/n)}(a_{n,s} - v_{n,s})$.
3. Bound all discrete derivatives $(\Delta_k^\ell b_{s,\cdot})(0)$ uniformly via a single Nörlund–Rice / Cauchy contour integral of radius $R = \sqrt{n \ell}$, and control the discrete differences $\Delta^r h^{\mathrm{int}}$ by Parseval's identity split at frequency $|\xi| = c_2 n^{-1/3}$ using the exact binomial characteristic function $(1 - p + p e^{-i\eta})^n$ and the contour Fourier decay of $\sqrt{\psi}$. Choosing $c_1, c_2 > 0$ small enough absorbs the entire commutator into $\frac{1}{2}$ of the main weighted quadratic energy, leaving an $O(n^{5/2} e^{-c_{\mathrm{flat}} n^{1/3}})$ residual.

## Claims

Use natural logarithms throughout. Write $W_{n,p}(s) = \binom{n}{s} p^s (1-p)^{n-s}$, let $\pi_n^*$ and $C_n$ be the capacity-achieving prior and capacity of the $n$-sample Bernoulli channel, $\nu_n^* = e^{C_n} \pi_n^*$, $Q_n^*(s) = (W_n \pi_n^*)(s)$, $a_{n,s} = e^{C_n} Q_n^*(s)$, and let $v_{n,s} = \binom{n}{s} e^{h_s + h_{n-s} - h_n}$ (with $h_0 = 0$, $h_j = j\sum_{i=1}^{j-1} 1/i$ for $j \ge 1$) be the positive harmonic reference output of `2026-12-03-codex-attack-bernoulli-prior.md`, induced by $\nu_n$ of mass $Z_n = \sum_{s=0}^n v_{n,s} = \Theta(\sqrt{n})$.

1. **[proved]** *(Uniform interior two-sided ratio bounds and global log bound.)* For any compact subinterval $I_0 = [\gamma, 1 - \gamma] \subset (0, 1)$, there exist constants $0 < c_0 \le C_1 < \infty$ (depending only on $\gamma$) and an absolute constant $C_2 > 0$ such that for all sufficiently large $n$:
   $$c_0 \le \frac{a_{n,s}}{v_{n,s}} \le C_1 \quad \forall s \in [\gamma n,\, (1-\gamma) n], \qquad \text{and} \qquad \left|\ln \frac{a_{n,s}}{v_{n,s}}\right| \le C_2 n \quad \forall s \in \{0, 1, \dots, n\}.$$

2. **[proved]** *(Stretched-exponential interior flatness of the capacity-achieving binomial output.)* For every interior point $p_0 \in (0, 1)$, there exist constants $\eta_0, c_{\mathrm{flat}}, C > 0$ (depending only on $p_0$) such that on $K = [p_0 - \eta_0,\, p_0 + \eta_0] \subset (0, 1)$, for all sufficiently large $n$,
   $$E_n(K) := \sum_{s/n \in K} \bigl|Q_n^*(s) - e^{-C_n} v_{n,s}\bigr| \;\le\; C n \exp\bigl(-c_{\mathrm{flat}} n^{1/3}\bigr).$$
   In fact, setting $\psi(p) = \mathrm{sech}(n^{1/3}(p - p_0))$ and $I = [\gamma n, (1-\gamma) n]$ (with $\gamma = \frac{1}{4}\min(p_0, 1 - p_0)$), the weighted quadratic residual obeys
   $$\sum_{s \in I} \psi(s/n)\, \bigl(a_{n,s} - v_{n,s}\bigr)^2 \;\le\; C n^2 \exp\bigl(-4 c_{\mathrm{flat}} n^{1/3}\bigr).$$

3. **[proved]** *(Lower half of the $n^{2/3}$ conjecture — global and local.)* For every nondegenerate compact subinterval $J \subset (0, 1)$, there exists a constant $c_J > 0$ such that for all sufficiently large $n$,
   $$\bigl|\mathrm{supp}(\pi_n^*) \cap J\bigr| \;\ge\; c_J\, n^{2/3}.$$
   In particular, there exist an absolute constant $c_1 > 0$ and $N \in \mathbb{N}$ such that the minimum number of atoms $k_n$ of a capacity-achieving prior for $n$ i.i.d. Bernoulli observations satisfies
   $$k_n \;\ge\; c_1\, n^{2/3} \qquad \forall n \ge N.$$

## Details

For clarity of constants we write out the full proof of Claims 1–3 for $p_0 = \frac{1}{2}$ with $I = \{s \in \mathbb{Z} : \frac{1}{8}n \le s \le \frac{7}{8}n\}$ (the proof for any $p_0 \in (0, 1)$ is verbatim identical upon replacing $\frac{1}{8}$ by $\gamma = \frac{1}{4}\min(p_0, 1-p_0)$ and $\frac{1}{16}$ by $\frac{\gamma}{2}$).

### Proof of Claim 1

Recall from `2026-12-03-codex-attack-bernoulli-prior.md` (Claim 1) and `2026-12-05-codex-scheduled.md` (§1) that $\nu_n^*$ minimizes the nonnegative functional
$$F_n(\nu) = \sum_{s=0}^n H\bigl((W_n \nu)(s),\, v_{n,s}\bigr) + \int_0^1 R_n(p)\, d\nu(p),$$
where $H(a, b) = a\ln(a/b) - a + b \ge 0$ and $0 \le R_n(p) \le (1-p)^n + p^n$. Evaluating at $\nu_n$ gives $F_n(\nu_n^*) \le F_n(\nu_n) = \int_0^1 R_n\, d\nu_n \le v_{n,0} + v_{n,n} = 2$. Moreover, Stirling's formula and $H_{j-1} = \ln j + \gamma_E + O(1/j)$ give $v_{n,s} \asymp \frac{\sqrt{n}}{\sqrt{(s+1)(n-s+1)}}$ uniformly for $0 \le s \le n$, and the unit-interval bound in $\sqrt{np}$ (proved in `2026-12-05-codex-scheduled.md`, §1, purely from $F_n(\nu_n^*) \le 2$) gives $\nu_n^*(\{p\le 3/4 : j \le \sqrt{np} < j+1\}) \le C_{\mathrm{loc}}$ uniformly in $n, j$, and the reflected bound for $p\ge 1/4$.

1. **Uniform upper bound $a_{n,s} / v_{n,s} \le C_1$ (all $0 \le s \le n$):** Already proved directly from $F_n(\nu_n^*) \le 2$ in `2026-12-05-codex-scheduled.md` (§4) via $W_{n,p}(s) \le W_{n,s/n}(s) e^{-(\sqrt{np} - \sqrt{s})^2}$ and integration against the unit-interval mass bound.
2. **Global log bound $|\ln(a_{n,s}/v_{n,s})| \le C_2 n$ (all $0 \le s \le n$):** By the KKT inequality at $p = s/n$, $\mathbb{E}_{s/n}[-\ln a_{n,S}] \le H(S) \le \ln(n+1)$, so isolating the mode $S = s$ (which satisfies $W_{n,s/n}(s) \ge c / \sqrt{n+1}$) yields
   $$-\ln a_{n,s} \le \frac{\ln(n+1) + \mathbb{E}_{s/n}[\ln^+ a_{n,S}]}{W_{n,s/n}(s)} \le C \sqrt{n+1}\ln(n+2)$$
   (see `2026-12-02-codex-open-codes.md`, eq. (1)). Together with $a_{n,s} / v_{n,s} \le C_1$ and $v_{n,s} \ge c n^{-1/2}$, this gives $|\ln(a_{n,s}/v_{n,s})| \le C_2 n$ for all $0 \le s \le n$.
3. **Interior lower bound $a_{n,s} / v_{n,s} \ge c_0 > 0$ (all $s \in [\frac{1}{16}n, \frac{15}{16}n]$):** Fix $s \in [\frac{1}{16}n, \frac{15}{16}n]$ and a large absolute constant $B > 0$ to be chosen. Set $U = \{t \in \mathbb{Z} : |t - s| \le B \sqrt{n}\}$. For large $n$, $U \subset [\frac{1}{32}n, \frac{31}{32}n]$, where $v_{n,t} \ge c_v n^{-1/2}$, so $v(U) := \sum_{t \in U} v_{n,t} \ge c_v B$. By convexity of $H$ and Jensen's inequality,
   $$H\bigl(a(U),\, v(U)\bigr) \le \sum_{t \in U} H(a_{n,t}, v_{n,t}) \le F_n(\nu_n^*) \le 2,$$
   where $a(U) = \sum_{t \in U} a_{n,t}$. Since $H(\frac{1}{2}v, v) = (\frac{1}{2} - \frac{1}{2}\ln 2) v > 0.15 v$, choosing $B \ge 20 / c_v$ forces $a(U) \ge \frac{1}{2} v(U) \ge 10$. Let $I_s' = [s/n - 2B/\sqrt{n},\, s/n + 2B/\sqrt{n}]$. By reflection assume $s\le n/2$. For any $p \notin I_s'$ and $t \in U$, $|p - t/n| \ge B / \sqrt{n}$, so by Hoeffding's inequality $\sum_{t \in U} W_{n,p}(t) \le 2 e^{-2n (|p - s/n| - B/\sqrt{n})^2}$. On $p\le 3/4$, a unit interval in $\sqrt{np}$ has length at most $2/\sqrt n$ in $p$. Summing the Gaussian tail bound over those intervals and using the uniform mass bound there gives $O(e^{-B^2})$. On $p>3/4$, the event has probability $e^{-cn}$ for large $n$ and the total mass is $O(\sqrt n)$. Together these bounds give $\sum_{t \in U} \int_{(I_s')^c} W_{n,p}(t)\, d\nu_n^*(p) \le C' e^{-B^2}+O(\sqrt n e^{-cn})\le 1$ (increasing $B$ if needed). Hence $\nu_n^*(I_s') \ge a(U) - 1 \ge 9$. Finally, for every $p \in I_s'$, $W_{n,p}(s) = W_{n,s/n}(s) e^{-n D(\mathrm{Ber}(s/n)\|\mathrm{Ber}(p))} \ge c_3(B) n^{-1/2} \ge c_4(B) v_{n,s}$, so
   $$a_{n,s} \ge \int_{I_s'} W_{n,p}(s)\, d\nu_n^*(p) \ge 9 c_4(B) v_{n,s} =: c_0 v_{n,s}. \qquad \square$$

---

### Proof of Claim 2

Set $\alpha := n^{-1/6}$ (so $\alpha \sqrt{n} = n^{1/3}$), $\psi(p) := \mathrm{sech}(\alpha \sqrt{n}(p - 1/2)) = \mathrm{sech}(n^{1/3}(p - 1/2))$, $\rho(x) := \sqrt{\psi(x)}$, $I := \{s \in \mathbb{Z} : \frac{1}{8}n \le s \le \frac{7}{8}n\}$, $\Delta_s := a_{n,s} - v_{n,s}$, $\delta_n := \nu_n^* - \nu_n$, $g_s := \ln(a_{n,s}/v_{n,s})$, and $h(s) := \rho(s/n) \Delta_s$ (with $h(s) = 0$ for $s \notin \{0, \dots, n\}$). Notice $|\delta_n|([0, 1]) \le e^{C_n} + Z_n \le 2 Z_n = O(\sqrt{n})$.

#### Step 1: Weighted KKT inequality and truncation to the interior $I$

For every $p \in [0, 1]$, the KKT condition $D(W_{n,p} \| Q_n^*) \le C_n$ (equality on $\mathrm{supp}(\nu_n^*)$) minus the harmonic divergence identity $D(W_{n,p} \| v_n / Z_n) = \ln Z_n - R_n(p)$ reads
$$\mathbb{E}_p[g(S)] + R_n(p) \ge 0 \quad \forall p \in [0, 1], \qquad \text{with equality for } p \in \mathrm{supp}(\nu_n^*).$$
Multiplying by $\psi(p) \ge 0$, integrating against $\nu_n^*$ (equality) minus $\nu_n$ (inequality), and using $R_n \ge 0$ gives
$$\sum_{s=0}^n g_s \int_0^1 \psi(p) W_{n,p}(s)\, d\delta_n(p) \;\le\; \int_0^1 \psi(p) R_n(p)\, d\nu_n(p). \tag{1}$$

Let us bound the right-hand side of (1) and the outer terms $s \notin I$ on the left-hand side:
- **RHS of (1):** On $[0, 1/4] \cup [3/4, 1]$, $\psi(p) \le 2 e^{-\frac{1}{4} n^{1/3}}$ and $\int_0^1 R_n\, d\nu_n \le 2$; on $[1/4, 3/4]$, $R_n(p) \le 2 (3/4)^n$ and $\nu_n([0, 1]) = Z_n = O(\sqrt{n})$. Hence the RHS of (1) is $\le 5 e^{-\frac{1}{4} n^{1/3}}$ for large $n$.
- **Outer indices $s \notin I$:** If $s < \frac{1}{8}n$, then for $p \le \frac{1}{4}$ we have $\psi(p) \le 2 e^{-\frac{1}{4} n^{1/3}}$, while for $p > \frac{1}{4}$ Hoeffding gives $W_{n,p}(s) \le e^{-2n(1/8)^2} = e^{-n/32}$. The same holds by symmetry for $s > \frac{7}{8}n$. Using Claim 1 ($|g_s| \le C_2 n$) and $|\delta_n|([0, 1]) = O(\sqrt{n})$,
  $$\left|\sum_{s \notin I} g_s \int_0^1 \psi(p) W_{n,p}(s)\, d\delta_n(p)\right| \;\le\; C n^{5/2} e^{-\frac{1}{4} n^{1/3}}.$$

Splitting $\psi(p) = \psi(s/n) + (\psi(p) - \psi(s/n))$ for $s \in I$, (1) therefore becomes
$$E_\psi := \sum_{s \in I} \psi(s/n) g_s \Delta_s \;\le\; \left|\sum_{s \in I} g_s C_\psi(s)\right| \;+\; C n^{5/2} e^{-\frac{1}{4} n^{1/3}}, \tag{2}$$
where the commutator is
$$C_\psi(s) := \int_0^1 \bigl(\psi(p) - \psi(s/n)\bigr) W_{n,p}(s)\, d\delta_n(p).$$

On $I$, Claim 1 gives $c_0 \le a_{n,s}/v_{n,s} \le C_1$ and $v_{\min} n^{-1/2} \le v_{n,s} \le v_{\max} n^{-1/2}$. Using $(u - 1)\ln u \ge \frac{1}{C_1}(u-1)^2$ and $|\ln u| \le \frac{1}{c_0}|u - 1|$ for $u \in [c_0, C_1]$, there exist absolute constants $0 < c_{\mathrm{lo}} \le C_{\mathrm{hi}} < \infty$ such that
$$E_\psi \ge c_{\mathrm{lo}} \sqrt{n}\, \|h\|_{\ell^2(I)}^2, \qquad \left|\sum_{s \in I} g_s C_\psi(s)\right| \le C_{\mathrm{hi}} \sqrt{n}\, \|h\|_{\ell^2(I)} \left\|\frac{C_\psi}{\rho(\cdot/n)}\right\|_{\ell^2(I)}. \tag{3}$$
Put $\varepsilon_0 := c_{\mathrm{lo}} / C_{\mathrm{hi}} > 0$.

#### Step 2: Relative odds expansion and exact odds-power shift identity

Fix $s \in I$, write $p_s = s/n \in [\frac{1}{8}, \frac{7}{8}]$, $u(p) = \frac{p}{1-p}$, $u_s = \frac{p_s}{1-p_s} \in [\frac{1}{7}, 7]$, and $w(p) := \frac{u(p)}{u_s} - 1 = \frac{p - p_s}{p_s(1 - p)}$. Inverting gives
$$p(w) = \frac{u_s(1+w)}{1 + u_s(1+w)} = p_s + \frac{p_s(1-p_s) w}{1 + p_s w}.$$
Set $\psi_w(w) := \psi(p(w)) = \mathrm{sech}(\alpha \sqrt{n}(p(w) - 1/2))$. On the complex disk $|w| \le R_w := \frac{1}{\alpha \sqrt{n}} = n^{-1/3}$ (with $n \ge 8$ so $|1 + p_s w| \ge \frac{1}{2}$),
$$|B(w)| := \bigl|\alpha \sqrt{n}(p(w) - p_s)\bigr| = \alpha \sqrt{n} \frac{p_s(1-p_s)|w|}{|1 + p_s w|} \le \frac{1}{2}.$$
With $A_s = \alpha \sqrt{n}(p_s - 1/2) \in \mathbb{R}$, we have
$$\left|\frac{\cosh(A_s + B(w))}{\cosh A_s}\right| = \bigl|\cosh B(w) + \tanh A_s \sinh B(w)\bigr| \ge \bigl(1 - (\cosh\tfrac{1}{2} - 1)\bigr) - \sinh\tfrac{1}{2} > 0.35 > \frac{1}{3},$$
so $|\psi_w(w)| \le 3 \psi(p_s)$ on $|w| \le R_w$. By Cauchy's integral formula,
$$\frac{|\psi_w^{(m)}(0)|}{m!} \;\le\; 3 (\alpha \sqrt{n})^m \psi(p_s) \qquad \forall m \ge 0. \tag{4}$$

Fix a small constant $c_1 \in (0, 1/4)$ (chosen below) and set $M := \lfloor c_1 / \alpha^2 \rfloor = \lfloor c_1 n^{1/3} \rfloor$. Split $[0, 1]$ into $B_s := \{p \in [0, 1] : |w(p)| \le \frac{1}{2 \alpha \sqrt{n}}\}$ and $B_s^c := [0, 1] \setminus B_s$, writing
$$C_\psi(s) = \sum_{m=1}^M \frac{\psi_w^{(m)}(0)}{m!} D_s^{(m)} + E_1(s) + E_2(s) - E_3(s), \tag{5}$$
where $D_s^{(m)} := \int_0^1 w(p)^m W_{n,p}(s)\, d\delta_n(p)$, $E_1(s) := \int_{B_s} (\sum_{m > M} \frac{\psi_w^{(m)}(0)}{m!} w(p)^m) W_{n,p}(s)\, d\delta_n(p)$, $E_2(s) := \int_{B_s^c} (\psi(p) - \psi(p_s)) W_{n,p}(s)\, d\delta_n(p)$, and $E_3(s) := \sum_{m=1}^M \frac{\psi_w^{(m)}(0)}{m!} \int_{B_s^c} w(p)^m W_{n,p}(s)\, d\delta_n(p)$.

We bound the three truncation errors $E_1, E_2, E_3$ pointwise for every $s \in I$:
- **$E_1(s)$:** On $B_s$, $|w(p)| \le \frac{1}{2\alpha\sqrt{n}}$, so by (4) the Taylor tail is $\le 3 \cdot 2^{-M} \psi(p_s)$, giving $|E_1(s)| \le C \sqrt{n}\, 2^{-M} \psi(p_s) \le C \sqrt{n}\, e^{-(\ln 2) c_1 n^{1/3}} \psi(p_s)$.
- **$E_2(s)$:** If $p \in B_s^c$, then either $p \ge \frac{15}{16}$ (so $|p - p_s| \ge \frac{1}{16}$ and $W_{n,p}(s) \le e^{-n/128}$) or $p < \frac{15}{16}$ (so $p_s(1-p) > \frac{1}{128}$ and $t := \sqrt{n}|p - p_s| = \sqrt{n} p_s(1-p)|w(p)| > \frac{1}{256 \alpha}$). Using $|\psi(p) - \psi(p_s)| \le 2 e^{\alpha t} \psi(p_s)$ and $W_{n,p}(s) \le e^{-2 t^2}$ gives $\alpha t - 2t^2 \le -t^2 \le -\frac{1}{256^2 \alpha^2}$ for large $n$, so $|E_2(s)| \le C \sqrt{n}\, e^{-c_4 n^{1/3}} \psi(p_s)$ with $c_4 = 256^{-2}$.
- **$E_3(s)$:** For $p \in B_s^c$ and $1 \le m \le M \le n/16$, note that $n - s - m \ge n/16$ and
  $$|w(p)|^m W_{n,p}(s) = \frac{|p - p_s|^m}{p_s^m} \frac{\binom{n}{s}}{\binom{n-m}{s}} W_{n-m, p}(s) \le 128^m |p - p_s|^m W_{n-m, p}(s),$$
  since $p_s^{-1} \le 8$ and $\binom{n}{s}/\binom{n-m}{s} = \prod_{j=0}^{m-1} \frac{n-j}{n-s-j} \le 16^m$. By Pinsker's inequality on $\mathrm{Bin}(n-m, p)$ around $\tilde{p}_s = \frac{s}{n-m} = p_s + O(m/n)$, $W_{n-m,p}(s) \le e^{-2(n-m)(p-\tilde{p}_s)^2} \le C e^{-t^2}$ (where $t = \sqrt{n}|p - p_s| > \frac{1}{256\alpha}$ and $m^2/n = O(n^{-1/3})$). Maximizing $(128 \alpha t)^m e^{-t^2/2}$ over $t > 0$ gives $(128 \alpha \sqrt{m/e})^m \le (128\sqrt{c_1/e})^m \le 2^{-m}$ once $c_1 \le e / 256^2$, leaving $e^{-t^2/2} \le e^{-c_5 n^{1/3}}$ ($c_5 = \frac{1}{2\cdot 256^2}$). Summing over $m = 1, \dots, M$ with (4) gives $|E_3(s)| \le C \sqrt{n}\, e^{-c_5 n^{1/3}} \psi(p_s)$.

Thus $\|(E_1 + E_2 - E_3) / \rho(\cdot/n)\|_{\ell^2(I)} \le C n\, e^{-c_5' n^{1/3}}$ with $c_5' = \min((\ln 2)c_1, c_5)$.

#### Step 3: Exact odds-power shift, discrete Leibniz rule, and Cauchy difference bound

For every $s \in I$ and $0 \le k \le M < n - s$, the exact **odds-power shift identity**
$$u(p)^k W_{n,p}(s) = \left(\frac{p}{1-p}\right)^k \binom{n}{s} p^s (1-p)^{n-s} = \frac{\binom{n}{s}}{\binom{n}{s+k}}\, W_{n,p}(s+k)$$
turns $D_s^{(m)}$ into an exact finite difference of $\Delta$:
$$\frac{D_s^{(m)}}{\rho(p_s)} = \sum_{k=0}^m \binom{m}{k} (-1)^{m-k} b_{s,k}\, h(s+k), \qquad b_{s,k} := \frac{1}{u_s^k} \frac{\binom{n}{s}}{\binom{n}{s+k}} \sqrt{\frac{\psi(s/n)}{\psi((s+k)/n)}}.$$
Now replace $\Delta_t$ by its interior-parameter part $\Delta_t^{\mathrm{int}} := \int_{1/16}^{15/16} W_{n,p}(t)\, d\delta_n(p)$ and set $h^{\mathrm{int}}(t) := \rho(t/n) \Delta_t^{\mathrm{int}}$ (zero outside $\{0, \dots, n\}$). For $s \in I$ and $0 \le k \le M \le n/64$, we have $s + k \in [\frac{1}{8}n, \frac{57}{64}n]$, so any $p \notin [\frac{1}{16}, \frac{15}{16}]$ satisfies $|p - (s+k)/n| \ge \frac{1}{32}$ and $W_{n,p}(s+k) \le e^{-n/512}$, giving $|h(s+k) - h^{\mathrm{int}}(s+k)| \le C \sqrt{n}\, e^{-n/512}$. Since $|b_{s,k}| \le C$ for $k \le M$, replacing $h$ by $h^{\mathrm{int}}$ in $\sum_{m=1}^M \frac{\psi_w^{(m)}(0)}{m!} \frac{D_s^{(m)}}{\rho(p_s)}$ costs at most $C \sqrt{n} (6 \alpha \sqrt{n})^M e^{-n/512} \le C e^{-n/1000}$.

By the discrete Leibniz rule for the forward difference $(\Delta f)(k) = f(k+1) - f(k)$,
$$\Delta_k^m \bigl(b_{s,k}\, h^{\mathrm{int}}(s+k)\bigr)\Big|_{k=0} = \sum_{r=0}^m \binom{m}{r} (\Delta_k^{m-r} b_{s,\cdot})(0)\, \bigl(\Delta^r h^{\mathrm{int}}\bigr)(s + m - r). \tag{6}$$
To bound $(\Delta_k^\ell b_{s,\cdot})(0)$ for $1 \le \ell \le M$, extend $b_{s,k}$ analytically in $\zeta \in \mathbb{C}$ by
$$b_s(\zeta) = \frac{\Gamma(s + \zeta + 1)}{\Gamma(s + 1) s^\zeta} \cdot \frac{\Gamma(n - s - \zeta + 1)(n - s)^\zeta}{\Gamma(n - s + 1)} \cdot \sqrt{\frac{\cosh(\alpha \sqrt{n}((s+\zeta)/n - 1/2))}{\cosh(\alpha \sqrt{n}(s/n - 1/2))}}.$$
At an integer $k$, the second gamma ratio contributes $(n-s)^k/\prod_{j=0}^{k-1}(n-s-j)$. This is the denominator in the exact binomial coefficient ratio. For complex $\zeta$, the two logarithmic derivatives from the gamma factors and the powers are $\psi_{\mathrm{dig}}(s+1+\zeta)-\ln s$ and $\ln(n-s)-\psi_{\mathrm{dig}}(n-s+1-\zeta)$, respectively.

On $|\zeta| \le R := \sqrt{n \ell}$ (note $R \le \sqrt{c_1}\,\sqrt{n}/\alpha \le \frac{\sqrt{n}}{2\alpha}$ since $c_1 \le \frac{1}{4}$, and $2\ell \le R \le \frac{n}{32}$ for large $n$):
- The $\sqrt{\cosh}$ factor has $|\frac{\alpha \zeta}{\sqrt{n}}| \le \frac{1}{2}$, hence is analytic with modulus $\le 2$ (using the same $\cosh$ lower bound as in Step 2).
- By the digamma asymptotics $\psi_{\mathrm{dig}}(a + 1 + t) - \ln a = O((|t|+1)/a)$ integrated from $0$ to $\zeta$ (for $a = s$ and $a = n - s$, both $\ge n/8$), the Gamma ratio has modulus $\le C_0 e^{C_0 R^2/n} = C_0 e^{C_0 \ell}$.

By the Nörlund–Rice / Cauchy integral formula $(\Delta^\ell b_s)(0) = \frac{1}{2\pi i} \oint_{|\zeta| = R} \frac{\ell!\, b_s(\zeta)}{\zeta(\zeta - 1)\cdots(\zeta - \ell)}\, d\zeta$, since $|\zeta - j| \ge R - \ell \ge R/2$ on $|\zeta| = R$,
$$\bigl|(\Delta_k^\ell b_{s,\cdot})(0)\bigr| \;\le\; 2 C_0 \frac{\ell!\, e^{C_0 \ell}}{(R/2)^\ell} \;\le\; 2 C_0 \left(\frac{C_2 \sqrt{\ell}}{\sqrt{n}}\right)^\ell \qquad \forall s \in I,\; 1 \le \ell \le M, \tag{7}$$
where $C_2 := 2 e^{C_0}$ is an absolute constant (and $b_{s,0} = 1$ for $\ell = 0$).

#### Step 4: Discrete Fourier high/low frequency split of $h^{\mathrm{int}}$

Let $\hat{h}^{\mathrm{int}}(\xi) = \sum_{s=0}^n h^{\mathrm{int}}(s) e^{-i\xi s}$ for $\xi \in [-\pi, \pi]$. Since $\rho(x) = \mathrm{sech}(\alpha \sqrt{n}(x - 1/2))^{1/2}$ is analytic on the horizontal strip $|\Im x| < \frac{\pi}{2\alpha \sqrt{n}}$ and satisfies $|\rho(x \pm i y_0)| \le 4 e^{-\frac{1}{2}\alpha\sqrt{n}|x-1/2|}$ along $y_0 = \frac{1}{2\alpha \sqrt{n}}$ (since $|\cosh(a \pm i/2)|^2 = \cosh^2 a - \sin^2(1/2) \ge \frac{3}{4}\cosh^2 a$), shifting the Fourier contour to $\Im x = -\operatorname{sgn}(\zeta) y_0$ yields
$$|\hat{\rho}(\zeta)| = \left|\frac{1}{2\pi}\int_{-\infty}^\infty \rho(x) e^{-i\zeta x}\, dx\right| \;\le\; \frac{8}{\pi \alpha \sqrt{n}} \exp\Bigl(-\frac{|\zeta|}{2 \alpha \sqrt{n}}\Bigr) \qquad \forall \zeta \in \mathbb{R}.$$
By Fourier inversion $\rho(s/n) = \int_{-\infty}^\infty \hat{\rho}(\zeta) e^{i\zeta s/n}\, d\zeta$, for every $p \in [\frac{1}{16}, \frac{15}{16}]$,
$$F_p(\xi) := \sum_{s=0}^n \rho(s/n) W_{n,p}(s) e^{-i\xi s} = \int_{-\infty}^\infty \hat{\rho}(\zeta) \bigl(1 - p + p e^{-i(\xi - \zeta/n)}\bigr)^n\, d\zeta.$$
Splitting the integral at $|\zeta / n| = |\xi| / 2$:
- On $|\zeta/n| \le |\xi|/2$: since $|\xi| \le \pi$, $\mathrm{dist}(\xi - \zeta/n, 2\pi\mathbb{Z}) \ge |\xi|/2$, and $4p(1-p) \ge \frac{15}{64}$, so $|1 - p + p e^{-i(\xi-\zeta/n)}|^n \le e^{-2 n p(1-p) \sin^2(\frac{\xi - \zeta/n}{2})} \le e^{-c_0' n \xi^2}$ (with $c_0' = \frac{15}{128 \pi^2}$). Since $\|\hat{\rho}\|_{L^1} \le \frac{32}{\pi}$, this part is $\le \frac{32}{\pi} e^{-c_0' n \xi^2}$.
- On $|\zeta/n| > |\xi|/2$: bounding the characteristic function by $1$ gives $\int_{|\zeta| > n|\xi|/2} |\hat{\rho}(\zeta)|\, d\zeta \le \frac{32}{\pi} e^{-\frac{|\xi|\sqrt{n}}{4\alpha}}$.

Integrating over $p \in [\frac{1}{16}, \frac{15}{16}]$ against $|\delta_n|$ (mass $O(\sqrt{n})$) gives, for all $\xi \in [-\pi, \pi]$,
$$\bigl|\hat{h}^{\mathrm{int}}(\xi)\bigr| \;\le\; C_3 \sqrt{n} \left[\exp(-c_0' n \xi^2) + \exp\Bigl(-\frac{|\xi|\sqrt{n}}{4\alpha}\Bigr)\right]. \tag{8}$$

Fix a small constant $c_2 > 0$ (chosen below) and set $\omega := c_2 / \alpha = c_2 n^{1/6}$. By Parseval's identity,
$$(\alpha \sqrt{n})^r \|\Delta^r h^{\mathrm{int}}\|_{\ell^2(\mathbb{Z})} = \left(\frac{1}{2\pi}\int_{-\pi}^{\pi} \bigl(\alpha \sqrt{n}|e^{i\xi} - 1|\bigr)^{2r} |\hat{h}^{\mathrm{int}}(\xi)|^2\, d\xi\right)^{1/2}.$$
Split the integral at $|\xi| = \omega / \sqrt{n}$:
- **Low frequencies ($|\xi| \le \omega/\sqrt{n}$):** Since $|e^{i\xi} - 1| \le |\xi| \le \omega/\sqrt{n}$, this contribution is at most $(\alpha \omega)^r \|h^{\mathrm{int}}\|_{\ell^2(\mathbb{Z})} = c_2^r \|h^{\mathrm{int}}\|_{\ell^2(\mathbb{Z})}$.
- **High frequencies ($|\xi| > \omega/\sqrt{n}$):** Substitute $t = |\xi|\sqrt{n} \ge \omega = c_2/\alpha$, so $\alpha\sqrt{n}|e^{i\xi}-1| \le \alpha t$. By (8):
  - $\max_{t \ge \omega} (\alpha t)^r e^{-c_0' t^2} \le \bigl(\frac{\alpha \sqrt{r}}{\sqrt{c_0' e}}\bigr)^r e^{-\frac{c_0'}{2}\omega^2} \le \bigl(\frac{\sqrt{c_1}}{\sqrt{c_0' e}}\bigr)^r e^{-\frac{c_0' c_2^2}{2} n^{1/3}}$ (since $r \le M \le c_1/\alpha^2$).
  - $\max_{t \ge \omega} (\alpha t)^r e^{-\frac{t}{4\alpha}} \le \bigl(\frac{8 \alpha^2 r}{e}\bigr)^r e^{-\frac{\omega}{8\alpha}} \le \bigl(\frac{8 c_1}{e}\bigr)^r e^{-\frac{c_2}{8} n^{1/3}}$.

  Put $\kappa_1 := \max\bigl(\frac{\sqrt{c_1}}{\sqrt{c_0' e}},\, \frac{8 c_1}{e}\bigr)$ and $c_6 := \min\bigl(\frac{c_0' c_2^2}{2},\, \frac{c_2}{8}\bigr) > 0$. Then the high-frequency contribution is at most $2 C_3 \sqrt{n}\, \kappa_1^r e^{-c_6 n^{1/3}}$.

#### Step 5: Closing the energy inequality and extracting $E_n(K)$

Combining (4), (6), (7), and Step 4 in the $\ell^2(I)$ triangle inequality, for each $1 \le m \le M$,
$$\left\|\frac{\psi_w^{(m)}(0)}{m!} \frac{D_\cdot^{(m), \mathrm{int}}}{\rho(\cdot/n)}\right\|_{\ell^2(I)} \;\le\; 6 C_0 \bigl(C_2 \sqrt{c_1} + c_2\bigr)^m \|h^{\mathrm{int}}\|_{\ell^2(\mathbb{Z})} \;+\; 12 C_0 C_3 \sqrt{n}\, \bigl(C_2 \sqrt{c_1} + \kappa_1\bigr)^m e^{-c_6 n^{1/3}}.$$
Now fix the absolute constants $c_1, c_2 > 0$ small enough that:
1. $c_1 \le \min(1/4,\, e / 256^2)$,
2. $C_2 \sqrt{c_1} + \kappa_1 \le \frac{1}{2}$, and
3. $C_2 \sqrt{c_1} + c_2 \le \min\bigl(\frac{1}{2},\, \frac{\varepsilon_0}{48 C_0}\bigr)$.

Summing over $m = 1, \dots, M$, using $\|h^{\mathrm{int}}\|_{\ell^2(\mathbb{Z})} \le \|h\|_{\ell^2(I)} + C n e^{-\frac{3}{16} n^{1/3}}$ (since $\rho(s/n) \le \sqrt{2} e^{-\frac{3}{16} n^{1/3}}$ for $s \notin I$ and $|h^{\mathrm{int}}(s) - h(s)| \le C\sqrt{n}\, e^{-n/512}$ for $s \in I$), and adding the Step 2–3 tail errors gives
$$\left\|\frac{C_\psi}{\rho(\cdot/n)}\right\|_{\ell^2(I)} \;\le\; \frac{\varepsilon_0}{4}\, \|h\|_{\ell^2(I)} \;+\; C_4 n\, e^{-c_7 n^{1/3}},$$
where $c_7 = \min(c_5', c_6, 3/16) > 0$. Substituting into (2)–(3) and applying $a b \le \frac{1}{4} c_{\mathrm{lo}} \sqrt{n} \|h\|_{\ell^2(I)}^2 + \frac{C_{\mathrm{hi}}^2}{c_{\mathrm{lo}}} \sqrt{n} (C_4 n e^{-c_7 n^{1/3}})^2$,
$$E_\psi \;\le\; \frac{1}{2} E_\psi \;+\; C_5 n^{5/2} e^{-c_8 n^{1/3}} \implies \sum_{s \in I} \psi(s/n)\, (a_{n,s} - v_{n,s})^2 \;\le\; C_6 n^2 e^{-c_8 n^{1/3}},$$
where $c_8 := \min(2 c_7, 1/4) > 0$.

Finally, set $c_{\mathrm{flat}} := c_8 / 4 > 0$ and $\eta_0 := \min(\frac{1}{8},\, 2 c_{\mathrm{flat}}) > 0$. On $K = [\frac{1}{2} - \eta_0,\, \frac{1}{2} + \eta_0]$, we have $\psi(s/n) = \mathrm{sech}(n^{1/3}(s/n - 1/2)) \ge e^{-\eta_0 n^{1/3}} \ge e^{-2 c_{\mathrm{flat}} n^{1/3}}$, hence
$$\sum_{s/n \in K} (a_{n,s} - v_{n,s})^2 \;\le\; C_6 n^2 e^{-2 c_{\mathrm{flat}} n^{1/3}}.$$
By Cauchy–Schwarz and $e^{-C_n} = O(n^{-1/2})$,
$$E_n(K) = e^{-C_n} \sum_{s/n \in K} |a_{n,s} - v_{n,s}| \;\le\; C_7 n \exp\bigl(-c_{\mathrm{flat}} n^{1/3}\bigr). \qquad \square$$

---

### Proof of Claim 3

Let $J \subset (0, 1)$ be any nondegenerate compact subinterval, and pick an interior point $p_0 \in \mathrm{int}(J)$. By Claim 2 centered at $p_0$, there exist $\eta_0, c_{\mathrm{flat}}, C > 0$ such that on $K = [p_0 - \eta_0, p_0 + \eta_0] \subset J$ (shrinking $\eta_0$ if needed so $K \subset J$), $E_n(K) \le C n e^{-c_{\mathrm{flat}} n^{1/3}}$ for all large $n$. Set $J' := [p_0 - \eta_0/2, p_0 + \eta_0/2] \subset \mathrm{int}(K)$.

By Claim 3 of `2026-12-03-codex-attack-bernoulli-prior.md` (exact count-splitting $n = \lfloor n/2 \rfloor + N$, Hoeffding gate on $S_1$, and Chebyshev polynomial inversion $A_m = T(T^* T)^{-1} P_m$ on $S_2$ using the Fejér kernel $P_m$ centered at any atom $p_* \in J'$), there exist constants $B, c > 0$ depending only on $J', K$ such that every atom $p_* \in J'$ of $\pi_n^*$ satisfies
$$\pi_n^*(\{p_*\}) \;\le\; \frac{B}{m} \;+\; B \sqrt{n}\, e^{B m^2 / n} \bigl(E_n(K) + e^{-c n}\bigr) \qquad (1 \le m \le n/4)$$
for all sufficiently large $n$. Choosing $m = \lfloor \kappa n^{2/3} \rfloor$ with $\kappa := \sqrt{\frac{c_{\mathrm{flat}}}{2 B}} > 0$ gives $B m^2 / n \le \frac{1}{2} c_{\mathrm{flat}} n^{1/3}$, so the second term is $O(n^{3/2} e^{-\frac{1}{2} c_{\mathrm{flat}} n^{1/3}}) = o(n^{-2/3})$. Consequently, uniformly over all $p_* \in J'$,
$$\pi_n^*(\{p_*\}) \;\le\; \frac{2 B}{\kappa}\, n^{-2/3}.$$
Since $\pi_n^*$ converges weakly to the Jeffreys prior $\mathrm{Beta}(1/2, 1/2)$ (which has strictly positive density $\frac{1}{\pi\sqrt{p(1-p)}} \ge \frac{2}{\pi}$ on $(0, 1)$), $\liminf_{n \to \infty} \pi_n^*(J') \ge \frac{2 \eta_0}{\pi} > 0$. Therefore, for all sufficiently large $n$,
$$k_n \;\ge\; \bigl|\mathrm{supp}(\pi_n^*) \cap J\bigr| \;\ge\; \bigl|\mathrm{supp}(\pi_n^*) \cap J'\bigr| \;\ge\; \frac{\pi_n^*(J')}{\max_{p_* \in J'} \pi_n^*(\{p_*\})} \;\ge\; \frac{\eta_0 \kappa}{2 \pi B}\, n^{2/3}. \qquad \square$$

## Verification

The [December 6 follow-up](2026-12-06-codex-scheduled.md) reconciled the
complex gamma interpolation in Step 3 with the exact binomial shift and
made the range of the endpoint mass estimate explicit in Claim 1.

- Executed `python3 attempts/bernoulli-capacity-prior-atoms/code/verify_exponential_flatness.py` (exit code 0, all checks passed):
  1. **5,808 exact rational algebraic checks** confirming the odds-power shift identity $u^k W_{n,p}(s) = \frac{\binom{n}{s}}{\binom{n}{s+k}} W_{n,p}(s+k)$, the relative odds polynomial expansion $(u/u_s - 1)^m W_{n,p}(s) = \sum_{k=0}^m \binom{m}{k}(-1)^{m-k} c_{s,k} W_{n,p}(s+k)$, and the discrete Leibniz formula (6).
  2. **Floating-point samples for the cosh and Fourier bounds:** the smallest sampled cosh ratio was $0.606531$, and the largest sampled square-root magnitude was $1.284025$. The script also compared a numerical Fourier integral at five frequencies with the contour bound. The uniform bounds follow from the analytic estimates above.
  3. **Cauchy forward-difference bound (7):** evaluated $|(\Delta_k^\ell b_{s,\cdot})(0)|^{1/\ell} \sqrt{n/\ell}$ across $n \in \{400, 1600\}$, $s/n \in \{0.25, 0.50, 0.75\}$, and $\ell = 1, \dots, 8$; the effective constant $C_2$ stays uniformly in $[1.41, 1.67]$.
  4. **Floating-point checks on tabulated small-$n$ supports ($n \in \{10, 20, 35, 50, 74, 75\}$):** reconstructed optimal weights on the KKT supports from `code/kn_table_n1-75.csv`, checked the sign of the optimal-prior term $\int \psi \mathbb{E}_p[g(S)] d\nu_n^* < 0$, and confirmed rapid decay of both $E_n([1/4, 3/4])$ ($1.45 \times 10^{-2}$ at $n=10$ down to $3.80 \times 10^{-4}$ at $n=74$) and $E_\psi$ ($4.29 \times 10^{-3}$ down to $4.99 \times 10^{-6}$).
- The analytic proof is complete and self-contained (relying on Claim 1 and Claim 3 of `2026-12-03-codex-attack-bernoulli-prior.md`, both proved in full there), and has not yet been independently peer-reviewed or formalized in Lean 4; status remains `unverified`.

## Dead ends

1. **Direct expansion in $(p - s/n)^m$ or Chebyshev-space absolute values.**
   - Expanding $\psi(p) - \psi(s/n)$ in powers of $(p - s/n)^m$ multiplies $W_{n,p}(s)$ by a degree-$m$ polynomial in $p$, raising the degree to $n + m > n$ so that $(p - s/n)^m W_{n,p}(s)$ cannot be expressed as a linear combination of $\{W_{n,p}(t)\}_{t=0}^n$. Switching to the relative odds perturbation $w = u/u_s - 1$ resolved this completely via the exact degree-preserving shift $u^k W_{n,p}(s) = \frac{\binom{n}{s}}{\binom{n}{s+k}} W_{n,p}(s+k)$.
   - Taking absolute values in the Chebyshev spectrum $\sum_{j, r} |\hat{\psi}_r| |\sqrt{\lambda_{n,j}/\lambda_{n,j\pm r}} - 1| |\hat{g}_j| |\hat{u}_{j\pm r}|$ loses spatial localization, letting boundary $O(1)$ mass in $\|u\|_{Q_J}$ overwhelm the interior energy $E_\psi$. Staying in physical $s$-space with pointwise factor $\psi(s/n)$ and applying discrete Fourier splitting only to the spatially localized sequence $h^{\mathrm{int}}(s) = \rho(s/n) \Delta_s^{\mathrm{int}}$ resolved this completely.
2. **Matching upper bound $k_n = O(n^{2/3})$.**
   This argument establishes only the lower bound $k_n \ge c_1 n^{2/3}$. Proving an upper bound $k_n = O(n^{2/3})$ (or even $k_n = o(n)$) requires bounding the number of local maxima of $p \mapsto D(W_{n,p} \| Q_n^*)$ — equivalently, the number of sign changes $S_n$ of $\Delta^2 \ln m$ in `2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md` — which remains open because complex zero-counting (Jensen's formula) requires a lower bound on $|D(W_{n,z} \| Q_n^*) - C_n|$ at complex points $z$ near the real interval $(0, 1)$.

## Novelty check

We read all seven prior attempts in `attempts/bernoulli-capacity-prior-atoms/` (`2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md`, `2026-12-02-codex-arcsine-support.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-bernoulli-prior.md`, `2026-12-03-codex-wave-bernoulli.md`, `2026-12-05-codex-scheduled.md`) and checked the primary literature: Zieder–Favano–Barletta–Dytso (2024, arXiv:2401.12818), Baniasadi–Favano–Barletta–Dytso (2026, arXiv:2605.12472, proving $\Omega(\sqrt{n \log\log n})$), Favano et al. (2026, arXiv:2607.02683), and Firdaus–Barletta–Dytso (2026, arXiv:2612.01667, proving the Gaussian analogue $\Omega(A^{4/3})$ via heat-semigroup conjugation). Neither the published/preprint literature nor any prior attempt proves $k_n = \Omega(n^{2/3})$ (or any $n^{1/2 + \varepsilon}$ power-law lower bound) for the binomial channel, and the odds-power shift / Cauchy forward-difference / binomial characteristic-function proof of stretched-exponential interior flatness $E_n(K) = O(n e^{-c n^{1/3}})$ is new.

## References

- Prior attempts consulted (all seven):
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md`
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-02-codex-arcsine-support.md`
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-02-codex-open-codes.md`
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-02-codex-scheduled.md`
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-03-codex-attack-bernoulli-prior.md` (Claim 1 harmonic reference & Claim 3 local count-splitting deconvolution)
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-03-codex-wave-bernoulli.md`
  - `attempts/bernoulli-capacity-prior-atoms/2026-12-05-codex-scheduled.md` (unit-interval mass bound and uniform upper ratio bound)
- H. H. Mattingly, M. K. Transtrum, M. C. Abbott, and B. B. Machta, "Maximizing the information learned from finite data selects a simple model," *Proc. Natl. Acad. Sci. USA*, vol. 115, no. 8, pp. 1760–1765, 2018.
- M. C. Abbott and B. B. Machta, "A scaling law from discrete to continuous solutions of channel capacity problems in the low-noise limit," *J. Stat. Phys.*, vol. 176, pp. 214–227, 2019.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge Univ. Press, 2024, Ch. 13, §13.3.
- I. Zieder, A. Favano, L. Barletta, and A. Dytso, "Binomial channel: On the capacity-achieving distribution and bounds on the capacity," *Proc. IEEE ISIT*, 2024 (arXiv:2401.12818).
- M. Baniasadi, A. Favano, L. Barletta, and A. Dytso, "An improved lower bound on support size of capacity-achieving inputs for the binomial channel," arXiv:2605.12472v3, 2026.
- A. Favano, M. Baniasadi, I. Zieder, L. Barletta, and A. Dytso, "The binomial channel: On capacity, optimal inputs, and beta-binomial approximation," arXiv:2607.02683v2, 2026.
- I. M. T. H. Firdaus, L. Barletta, and A. Dytso, "An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel," arXiv:2612.01667, 2026.
