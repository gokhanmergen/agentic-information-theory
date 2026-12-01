---
problem: primitive-relay-channel-bsc
date: 2026-11-30
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Five proved theorems and one numerical finding advancing both the **compress-and-forward (CF) structure** and the **first-order converse problem at $R_0 = 0$** for the primitive BSC relay channel:

1. **Exact BSC test-channel optimality and strict concavity of uniform-input CF for all $(p_1, p_2) \in (0, \tfrac12)^2$** (Claim 1): a 10-line power-series proof resolves Claim 10(ii) of `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md` and generalizes it to arbitrary asymmetric pairs, with exact initial slope $s(p_1, p_2) = k_2^2(1 - k_1^2)/(1 - k_1^2 k_2^2)$ ($k_i = 1 - 2p_i$).
2. **Exact phase transition of the non-uniform conditional SDPI constant $s_\pi$, refuting Claim 10(iii) of `2026-11-26` for $p < p^*$** (Claim 2): while the local ($\chi^2$) ratio is maximized at $\pi = \tfrac12$ for all $p$, the global KL constant $s_\pi = \sup_U I(U; X \mid Y) / I(U; Y_r \mid Y)$ **strictly exceeds** $s_{1/2}$ for every $p \in (0, p^*)$ where $p^* = (1 - \sqrt{z^*})/2 = 0.093760196012\ldots$ ($z^* \in (0,1)$ is the unique root of $z^3 - 3z^2 - 3z + 3 = 0$). Conversely, $s_\pi \le s_{1/2}$ holds for all $p \ge p_0 = (1 - k_0)/2 \approx 0.122561$ ($k_0^3 + k_0^2 = 1$).
3. **Exact first-order slope of single-letter and time-shared CF for ALL $p \in (0, \tfrac12)$** (Claim 3): despite $s_\pi > s_{1/2}$ for $p < p^*$, an exact integral factorization proves $I(X; Y, U) - s_p I(U; Y_r \mid Y) \le 1 - h(p)$ for all $p \in (0, \tfrac12)$, all $\pi \in (0, 1)$, and all $U - Y_r - (X, Y)$. Hence $\overline{R}_{\mathrm{CF}}'(p, 0^+) = R_{\mathrm{CF}}'(p, p, 0^+) = s_p = (1 - 2p)^2/(1 + (1 - 2p)^2)$ for **every** $p \in (0, \tfrac12)$, so the frozen Lean `Statement` rigorously implies $C'(0^+) = s_p$.
4. **Zero-slack `mpmath.iv` certification of exact uniform-input + BSC optimality and vacuous time-sharing at benchmark points** (Claim 4): combining exact analytical cutoff, local 2×2 Hessian positive-definiteness (Taylor–Lagrange), and adaptive interval branch-and-bound certifies exact equality $\overline{R}_{\mathrm{CF}}(p, R_0) = R_{\mathrm{CF}}(p, p, R_0) = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$ with **zero slack** at the canonical benchmark $(0.1, 0.2)$ ($= 0.606432792323408483\ldots$), at $(0.1, R_0)$ for $R_0 \in \{0.05, 0.1, 0.4\}$, and even in the sub-threshold regime $(0.05, 0.1)$ where $s_\pi > s_{1/2}$.
5. **Exact multi-letter characterization of $C'(0^+)$ and the $I(X^n; Y^n)$-Decoupling Obstruction** (Claims 5–6): $C'(0^+) \le \lambda$ is equivalent to $(1 - \lambda) H(f(Y_r^n) \mid Y^n) \le H(f(Y_r^n) \mid X^n) + D(P_{Y^n} \| U_n)$ for all $n, P_{X^n}, f$. Dropping $D(P_{Y^n} \| U_n)$ causes total collapse: $\sup_{n, P_{X^n}, P_{J|Y_r^n}} I(X^n; J \mid Y^n)/I(Y_r^n; J \mid Y^n) = 1$ (proved via biased 2-codeword repetition codes, with certified finite-$k$ witnesses up to $> 0.9202$ at $k = 1000$). Consequently, **even the unrelaxed multi-letter EGN bound** and **every converse relating $H(J \mid Y^n)$ to $H(J \mid X^n)$ alone** (Wu–Özgür–Xie, Barnes–Wu–Özgür, Liu–Özgür) are forced to have slope $1$ at $R_0 = 0$.

## Approach

Notation: $h(x) = -x\log_2 x - (1-x)\log_2(1-x)$ is binary entropy in bits, $d(a\|b)$ is binary KL divergence in bits, $a \star b = a(1-b) + (1-a)b$, $v(t) = t(1-t)$, $k = 1 - 2p$, $w = p(1-p) = (1-k^2)/4$, $s_p = k^2/(1+k^2)$, and $U_n = \mathrm{Unif}(\{0,1\}^n)$.

- **Part I (CF structure):** For uniform input, expand the parametric derivative $da/db$ in $\operatorname{arctanh}$ power series; the coefficient ratio simplifies to $(e^{\alpha t} - 1)/(e^{(\alpha+\beta)t} - 1)$, whose monotonicity follows from $g(z) = z/(1 - e^{-z})$. For general input bias $\pi \in (0, \tfrac12]$, expand $1 - h(p) - [I(X; Y, U) - s_p I(U; Y_r \mid Y)]$ in KL divergences around $\mu = \pi \star p$, express $G_{s_p, \pi}(\theta)$ via the exact integral $(\ln 2) d(a\|b) = \int_b^a (a - t)/v(t)\,dt$, and discover a remarkable cancellation in the numerator $\mathcal{N}(\mu - s)$ that yields both the exact cubic phase transition $z^3 - 3z^2 - 3z + 3 = 0$ for $s_\pi > s_{1/2}$ and an elementary, computer-free proof that $G_{s_p, \pi}(\theta) \le d(\mu \| \tfrac12)$ everywhere. For finite $R_0 > 0$, enclose $(q^*, \lambda^*)$ in 50-digit `mpmath.iv`, prove local non-negativity with zero slack via Sylvester's criterion on the exact 2×2 Hessian at $(0, q^*)$ and $(0, 1 - q^*)$, and certify strict positivity on the compact complement via first-order mean-value interval branch-and-bound.
- **Part II (First-order slope $C'(0^+)$):** Reformulate capacity via the exact multi-letter CF Lagrangian $\mathcal{F}_\lambda(n) = \frac1n \sup [I(X^n; Y^n, J) - \lambda I(Y_r^n; J \mid Y^n)]$, isolate the exact role of $D(P_{Y^n} \| U_n) = n - H(Y^n)$, and construct biased 2-codeword repetition codes showing that decoupling $I(X^n; Y^n) \le n(1-h(p))$ forces slope $1$.

## Claims

1. **[proved]** *(Exact BSC test-channel optimality and strict concavity of uniform-input CF, all $(p_1, p_2)$.)* For all $(p_1, p_2) \in (0, \tfrac12)^2$, let $k_i = 1 - 2p_i$. For uniform input $X \sim \mathrm{Bern}(\tfrac12)$, the curve $\theta \mapsto (b(\theta), a(\theta))$ on $\theta \in [0, \tfrac12]$ with $a(\theta) = h(\theta \star p_2 \star p_1) - h(\theta \star p_2)$ and $b(\theta) = h(\theta \star p_2 \star p_1) - h(\theta)$ defines a **strictly concave** function $\Phi_{p_1, p_2} : [0, h(p_1 \star p_2)] \to [0, h(p_1 \star p_2) - h(p_2)]$. Consequently, for all $R_0 \ge 0$,
   $$R_{\mathrm{CF}}^{\mathrm{unif}}(p_1, p_2, R_0) = 1 - h(p_1) + \Phi_{p_1, p_2}\!\big(\min(R_0, h(p_1 \star p_2))\big),$$
   is achieved by a single symmetric $\mathrm{BSC}(q)$ test channel $U = Y_r \oplus Q$, is strictly concave on $[0, h(p_1 \star p_2)]$, and has exact right-derivative at $R_0 = 0$ equal to
   $$s(p_1, p_2) = \frac{k_2^2(1 - k_1^2)}{1 - k_1^2 k_2^2}.$$
   This proves Claim 10(ii) of `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md` and extends it to all asymmetric pairs (e.g., $s(0.2, 0.1) = 256/481 \approx 0.532225$).

2. **[proved]** *(Exact phase transition of the conditional SDPI constant $s_\pi$, refuting Claim 10(iii) of `2026-11-26` for $p < p^*$.)* For the symmetric channel $p_1 = p_2 = p \in (0, \tfrac12)$ and $X \sim \mathrm{Bern}(\pi)$, define $s_\pi(p) := \sup_{P_{U|Y_r}: I(U; Y_r \mid Y) > 0} I(U; X \mid Y) / I(U; Y_r \mid Y)$.
   - **(a) Local ($\chi^2$) ratio:** $\lim_{\theta \to \mu} [d(x(\theta)\|\pi) - d(y(\theta)\|\mu)] / [d(\theta\|\mu) - d(y(\theta)\|\mu)] = k^2 \alpha(\pi)/(1 + k^2 \alpha(\pi))$, where $\alpha(\pi) = v(\pi)/v(\mu) \in (0, 1]$, which is strictly maximized at $\pi = \tfrac12$ for all $p \in (0, \tfrac12)$.
   - **(b) Strict sub-threshold exceedance:** Let $z^* \in (0, 1)$ be the unique root of $z^3 - 3z^2 - 3z + 3 = 0$, and let $p^* := \frac{1 - \sqrt{z^*}}{2} \in [0.09376019601200529094, 0.09376019601200529095]$. For **every** $p \in (0, p^*)$, there exists $\pi \in (0, \tfrac12)$ and a binary $U$ with $U - Y_r - (X, Y)$ such that $I(U; X \mid Y)/I(U; Y_r \mid Y) > s_p = s_{1/2}(p)$ strictly. Explicit `mpmath.iv`-certified 2-point witnesses give:
     - at $p = 0.05, \pi = 0.25$: $s_{0.25}(0.05) \ge 0.46434954 > 0.44751382 > s_{0.05}$ (gap $> 0.016835$);
     - at $p = 0.09, \pi = 0.43$: $s_{0.43}(0.09) \ge 0.402146908 > 0.402056925 > s_{0.09}$ (gap $> 8.998 \times 10^{-5}$);
     - at $p = 0.01, \pi = 0.115$: $s_{0.115}(0.01) \ge 0.59470674 > 0.48990003 > s_{0.01}$ (gap $> 0.104806$).
   - **(c) Above-threshold domination:** Let $k_0 \in (0, 1)$ be the unique root of $k_0^3 + k_0^2 = 1$, and $p_0 := (1 - k_0)/2 \in [0.1225611668766536, 0.1225611668766537]$. For **every** $p \in [p_0, \tfrac12)$ and every $\pi \in (0, 1)$, $s_\pi(p) \le s_{1/2}(p) = s_p$.

3. **[proved]** *(Exact first-order slope of single-letter and time-shared CF for ALL $p \in (0, \tfrac12)$.)* For **every** $p \in (0, \tfrac12)$, every input distribution $X \sim \mathrm{Bern}(\pi)$, and every finite-alphabet $U$ with $U - Y_r - (X, Y)$,
   $$I(X; Y, U) - s_p\, I(U; Y_r \mid Y) \le 1 - h(p), \qquad s_p = \frac{(1 - 2p)^2}{1 + (1 - 2p)^2}.$$
   Consequently, for all $p \in (0, \tfrac12)$ and all $R_0 \ge 0$,
   $$R_{\mathrm{CF}}(p, p, R_0) \le \overline{R}_{\mathrm{CF}}(p, R_0) \le 1 - h(p) + s_p R_0,$$
   and hence $\overline{R}_{\mathrm{CF}}'(p, 0^+) = R_{\mathrm{CF}}'(p, p, 0^+) = s_p$. In particular, the frozen Lean `Statement` ($C_{\mathrm{BSC}}(p, p, R_0) = \overline{R}_{\mathrm{CF}}(p, R_0)$) **rigorously implies** $C'(0^+) = s_p$ for every $p \in (0, \tfrac12)$ (even in the regime $p \in (0, p^*)$ where Claim 2 shows $s_\pi > s_{1/2}$). The proof is 100% analytical and computer-free.

4. **[proved]** *(Zero-slack exact certification of uniform-input + BSC optimality and vacuous concavification at benchmark points.)* By 50-digit `mpmath.iv` certification combining exact analytical low-$\pi$ cutoff, local 2×2 Hessian Sylvester positivity around $(0, q^*)$ and $(0, 1 - q^*)$, and adaptive first-order mean-value branch-and-bound, the exact supporting hyperplane $I(X; Y, U) - \lambda^* I(U; Y_r \mid Y) \le R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0) - \lambda^* R_0$ holds for all $\pi \in (0, 1)$ and all $U - Y_r - (X, Y)$, certifying **exact equality with zero slack**
   $$\overline{R}_{\mathrm{CF}}(p, R_0) = R_{\mathrm{CF}}(p, p, R_0) = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$$
   at the following five points (including the canonical benchmark $(0.1, 0.2)$ and the sub-threshold point $(0.05, 0.1)$ where $s_\pi > s_{1/2}$):
   - $(0.1, 0.05)$: $= 0.550373297203448353\ldots$ ($q^* = 0.331052361818051389\ldots$, $\lambda^* = 0.384390256501467451\ldots$),
   - $(0.1, 0.1)$: $= 0.569430356402007211\ldots$ ($q^* = 0.264457934494716554\ldots$, $\lambda^* = 0.377751410478545340\ldots$),
   - $(0.1, 0.2)$: $= 0.606432792323408483\ldots$ ($q^* = 0.176609402791834811\ldots$, $\lambda^* = 0.361588730763775469\ldots$),
   - $(0.1, 0.4)$: $= 0.674278811595891763\ldots$ ($q^* = 0.071129500616229563\ldots$, $\lambda^* = 0.312131436601474015\ldots$),
   - $(0.05, 0.1)$: $= 0.757665952494158832\ldots$ ($q^* = 0.200339267155140719\ldots$, $\lambda^* = 0.432375237250002432\ldots$).

5. **[proved]** *(Exact multi-letter characterization of $C'(0^+)$.)* For the symmetric primitive BSC$(p)$ relay channel ($p \in (0, \tfrac12)$) and every $\lambda \in [0, 1]$, the following are equivalent:
   - (i) $C'(0^+) \le \lambda$;
   - (ii) $\forall n \ge 1,\ \forall P_{X^n},\ \forall P_{J | Y_r^n}:\; I(X^n; J \mid Y^n) \le \lambda I(Y_r^n; J \mid Y^n) + D(P_{Y^n} \| U_n)$;
   - (iii) $\forall n \ge 1,\ \forall P_{X^n},\ \forall P_{J | Y_r^n}:\; (1 - \lambda) H(Y^n \mid J) + \lambda H(Y_r^n \mid J) + I(X^n; J) \le n$;
   - (iv) $\forall n \ge 1,\ \forall P_{X^n},\ \forall f : \{0, 1\}^n \to \mathcal{J}:\; (1 - \lambda) H(f(Y_r^n) \mid Y^n) \le H(f(Y_r^n) \mid X^n) + D(P_{Y^n} \| U_n)$.

6. **[proved]** *(The $I(X^n; Y^n)$-Decoupling Obstruction.)* For every $p \in (0, \tfrac12)$,
   $$\sup_{k \ge 1} \sup_{P_{X^k},\, f:\{0,1\}^k \to \{0,1\}} \frac{I(X^k; f(Y_r^k) \mid Y^k)}{I(Y_r^k; f(Y_r^k) \mid Y^k)} = 1.$$
   Explicit biased 2-codeword repetition codes $X^k \in \{0^k, 1^k\}$ with threshold relay $J = \mathbf{1}_{\{\mathrm{wt}(Y_r^k) \ge \lceil k(1-p+\varepsilon)\rceil\}}$ achieve $\ge \frac{\eta \log_2((1-p)/p)}{\eta \log_2((1-p)/p) + D(1-p+\varepsilon \| 1-p)} \to 1$ as $\varepsilon \to 0^+$ with $\eta = \tfrac32 \varepsilon$. At $p = 0.1$, high-precision `mpmath.iv` certifies finite-$k$ ratios rising from $> 0.4419$ ($k = 10$, already exceeding $s_{0.1} = 16/41$) to $> 0.92025$ ($k = 1000$). Consequently:
   - **(a)** Even the **unrelaxed multi-letter form of EGN Theorem 6**,
     $$B_{\mathrm{EGN\text{-}ML}}(R_0) := \inf_{\lambda \in [0, 1]} \Big[ 1 - h(p) + \lambda R_0 + \sup_{k \ge 1} \frac1k \sup_{P_{X^k}, P_{J|Y_r^k}} \big(I(X^k; J \mid Y^k) - \lambda I(Y_r^k; J \mid Y^k)\big) \Big],$$
     has right-derivative $B'_{\mathrm{EGN\text{-}ML}}(0^+) = 1$.
   - **(b)** Any converse of the form $C(R_0) \le 1 - h(p) + R_0 - \phi^{-1}(R_0)$ deduced from a universal bound $\frac1n H(f(Y_r^n) \mid Y^n) \le \phi(\frac1n H(f(Y_r^n) \mid X^n))$ independent of $D(P_{Y^n} \| U_n)$ (including Wu–Özgür–Xie 2017, Barnes–Wu–Özgür 2017, and Liu–Özgür 2020) satisfies $\phi(h)/h \to \infty$ as $h \to 0^+$ and hence has slope **1** at $R_0 = 0$.

7. **[heuristic]** *(2-letter CF Lagrangian numerics.)* Numerical BFGS optimization (40 random restarts per $\lambda$, $|J| = 5$) of the 2-letter CF Lagrangian $\mathcal{F}_\lambda(2) = \frac12 \sup_{P_{X^2}, P_{J|Y_r^2}} [I(X^2; Y^2, J) - \lambda I(Y_r^2; J \mid Y^2)]$ at $p = 0.1$ across $\lambda \in \{0.1, 0.2, 0.3, s_{0.1}, s_{0.1}+0.05, 0.5\}$ always converges to i.i.d. uniform $P_{X^2} = (\frac14, \frac14, \frac14, \frac14)$ with $\mathcal{F}_\lambda(2) = \mathcal{F}_\lambda(1)$ to within $10^{-5}$. This provides additional multi-letter evidence consistent with $C'(0^+) = s_p$.

## Details

### Claim 1 (Exact BSC optimality and strict concavity of uniform-input CF)

Fix $(p_1, p_2) \in (0, \tfrac12)^2$ and $k_i = 1 - 2p_i \in (0, 1)$. For uniform $X \sim \mathrm{Bern}(\tfrac12)$, the reverse channel $Y_r \to X$ is $\mathrm{BSC}(p_2)$ and $X \to Y$ is $\mathrm{BSC}(p_1)$. Given $U = u$ with $\theta_u = P(Y_r = 1 \mid U = u)$, the Markov chain $Y_r - X - Y$ yields
$$H(X \mid Y, U = u) = h(\theta_u \star p_2) + h(p_1) - h(\theta_u \star p_2 \star p_1),$$
$$H(Y_r \mid Y, U = u) = h(\theta_u) + h(p_1 \star p_2) - h(\theta_u \star p_2 \star p_1).$$
Subtracting from $\theta = \tfrac12$ gives $I(U; X \mid Y) = \sum_u P(u) a(\theta_u)$ and $I(U; Y_r \mid Y) = \sum_u P(u) b(\theta_u)$, where
$$a(\theta) = h(\theta \star p_2 \star p_1) - h(\theta \star p_2), \qquad b(\theta) = h(\theta \star p_2 \star p_1) - h(\theta).$$
Both functions are symmetric around $\theta = \tfrac12$ ($a(1-\theta) = a(\theta)$, $b(1-\theta) = b(\theta)$). Substitute $\theta = \tfrac12(1 + u)$ with $u \in (0, 1)$. Then $\theta \star p_2 = \tfrac12(1 + k_2 u)$ and $\theta \star p_2 \star p_1 = \tfrac12(1 + k_1 k_2 u)$. Since $\frac{d}{dt} h(\tfrac12(1 + t)) = -\frac{1}{\ln 2}\operatorname{arctanh}(t) = -\frac{1}{\ln 2} \sum_{n=0}^\infty \frac{t^{2n+1}}{2n+1}$ for $|t| < 1$,
$$a'(u) = \frac{1}{\ln 2}\big(k_2 \operatorname{arctanh}(k_2 u) - k_1 k_2 \operatorname{arctanh}(k_1 k_2 u)\big) = \frac{1}{\ln 2} \sum_{n=0}^\infty a_n u^{2n+1},$$
$$b'(u) = \frac{1}{\ln 2}\big(\operatorname{arctanh}(u) - k_1 k_2 \operatorname{arctanh}(k_1 k_2 u)\big) = \frac{1}{\ln 2} \sum_{n=0}^\infty b_n u^{2n+1},$$
where for every $n \ge 0$,
$$a_n = \frac{k_2^{2n+2}(1 - k_1^{2n+2})}{2n+1} > 0, \qquad b_n = \frac{1 - (k_1 k_2)^{2n+2}}{2n+1} > 0.$$
Hence $a'(u) > 0$ and $b'(u) > 0$ on $(0, 1)$, so $b$ maps $[0, 1]$ bijectively onto $[0, h(p_1 \star p_2)]$ and $\Phi_{p_1, p_2}(b(u)) := a(u)$ has derivative $\Phi'_{p_1, p_2}(b(u)) = \frac{N(u)}{D(u)}$ where $N(u) = \sum_{n \ge 0} a_n u^{2n+1}$ and $D(u) = \sum_{n \ge 0} b_n u^{2n+1}$.

Write $k_1 = e^{-\alpha}$ and $k_2 = e^{-\beta}$ with $\alpha, \beta > 0$, and $t_n = 2n + 2 > 0$. Then
$$\frac{a_n}{b_n} = \frac{k_2^{t_n}(1 - k_1^{t_n})}{1 - (k_1 k_2)^{t_n}} = \frac{e^{\alpha t_n} - 1}{e^{(\alpha+\beta) t_n} - 1} =: f(t_n).$$
For $t > 0$,
$$\frac{d}{dt} \ln f(t) = \frac{\alpha e^{\alpha t}}{e^{\alpha t} - 1} - \frac{(\alpha+\beta) e^{(\alpha+\beta)t}}{e^{(\alpha+\beta)t} - 1} = \frac{1}{t}\Big[g(\alpha t) - g\big((\alpha+\beta)t\big)\Big],$$
where $g(z) := \frac{z}{1 - e^{-z}}$ satisfies $g'(z) = \frac{e^z - 1 - z}{e^z (1 - e^{-z})^2} > 0$ for all $z > 0$ (since $e^z > 1 + z$). Because $0 < \alpha t < (\alpha + \beta) t$, we have $\frac{d}{dt} \ln f(t) < 0$, so $a_n/b_n$ is **strictly decreasing** in $n \ge 0$.

For any $u \in (0, 1)$, termwise differentiation of the absolutely convergent power series gives
$$N'(u) D(u) - N(u) D'(u) = \sum_{n, m \ge 0} (2n - 2m)\, a_n b_m u^{2n+2m} = \sum_{n > m \ge 0} 2(n - m)(a_n b_m - a_m b_n) u^{2n+2m} < 0,$$
because $a_n/b_n < a_m/b_m$ implies $a_n b_m - a_m b_n < 0$ for every $n > m$. Thus $u \mapsto N(u)/D(u)$ is strictly decreasing on $(0, 1)$. Since $u(b)$ is strictly increasing in $b$, $\Phi'_{p_1, p_2}(b)$ is strictly decreasing on $(0, h(p_1 \star p_2))$, so $\Phi_{p_1, p_2}$ is **strictly concave** on $[0, h(p_1 \star p_2)]$.

For any $U$ with $U - Y_r - (X, Y)$, Jensen's inequality gives
$$I(U; X \mid Y) = \sum_u P(u) \Phi_{p_1, p_2}(b(\theta_u)) \le \Phi_{p_1, p_2}\!\left(\sum_u P(u) b(\theta_u)\right) = \Phi_{p_1, p_2}(I(U; Y_r \mid Y)).$$
Since $\Phi'_{p_1, p_2}(b) \le \Phi'_{p_1, p_2}(0^+) = a_0/b_0 = s(p_1, p_2) < 1$, the function $b \mapsto \Phi_{p_1, p_2}(b) - \max(0, b - R_0)$ is maximized at $b = \min(R_0, h(p_1 \star p_2))$, achieved by a symmetric $\mathrm{BSC}(q)$ test channel with $b(q) = \min(R_0, h(p_1 \star p_2))$ (and $U = Y_r$ for $R_0 \ge h(p_1 \star p_2)$). $\blacksquare$

---

### Exact KL and integral setup for Claims 2 and 3

Fix $p_1 = p_2 = p \in (0, \tfrac12)$, $k = 1 - 2p \in (0, 1)$, $w = p(1 - p) = (1 - k^2)/4$, and $s_p = k^2 / (1 + k^2)$. For $X \sim \mathrm{Bern}(\pi)$ with $\pi \in (0, 1)$ and $U$ satisfying $U - Y_r - (X, Y)$, let $\mu = \pi \star p = p + k \pi$, $\theta_u = P(Y_r = 1 \mid U = u)$, and
$$r_0 := P(X = 1 \mid Y_r = 0) = \frac{\pi p}{1 - \mu}, \qquad r_1 := P(X = 1 \mid Y_r = 1) = \frac{\pi(1 - p)}{\mu}.$$
Then $x(\theta) := P(X = 1 \mid U = u) = (1 - \theta) r_0 + \theta r_1$ and $y(\theta) := P(Y = 1 \mid U = u) = x(\theta) \star p = p + k x(\theta)$.
Notice $r_1 - r_0 = \frac{\pi(1 - p - \mu)}{\mu(1 - \mu)} = k \frac{v(\pi)}{v(\mu)} =: k \alpha$, where $\alpha := v(\pi)/v(\mu) \in (0, 1]$ (since $v(\mu) = w + k^2 v(\pi) = v(\pi) + (1 - k^2)(\tfrac14 - v(\pi)) \ge v(\pi)$).

Because $I(U; X) = \mathbb{E}_U[d(x(\theta_U) \| \pi)]$, $I(U; Y) = \mathbb{E}_U[d(y(\theta_U) \| \mu)]$, $I(U; Y_r) = \mathbb{E}_U[d(\theta_U \| \mu)]$, and $I(X; Y) = h(\mu) - h(p) = 1 - h(p) - d(\mu \| \tfrac12)$, we have for every $\lambda \in [0, 1]$:
$$1 - h(p) - \big(I(X; Y, U) - \lambda I(U; Y_r \mid Y)\big) = \mathbb{E}_U\big[d(\mu \| \tfrac12) - G_{\lambda, \pi}(\theta_U)\big],$$
where
$$G_{\lambda, \pi}(\theta) := d(x(\theta) \| \pi) - (1 - \lambda) d(y(\theta) \| \mu) - \lambda d(\theta \| \mu).$$
Moreover, $I(U; X \mid Y) = \mathbb{E}_U[d(x(\theta_U) \| \pi) - d(y(\theta_U) \| \mu)]$ and $I(U; Y_r \mid Y) = \mathbb{E}_U[d(\theta_U \| \mu) - d(y(\theta_U) \| \mu)]$. Hence
$$s_\pi(p) = \sup_{\theta \ne \mu} \frac{d(x(\theta) \| \pi) - d(y(\theta) \| \mu)}{d(\theta \| \mu) - d(y(\theta) \| \mu)},$$
because any single $\theta \ne \mu$ is approached arbitrarily closely by the binary test channel placing mass $\varepsilon \to 0^+$ at $\theta$ and mass $1 - \varepsilon$ at $(\mu - \varepsilon \theta)/(1 - \varepsilon) = \mu + O(\varepsilon)$ (whose second term contributes $O(\varepsilon^2)$ to both numerator and denominator).

Now use the exact integral identity $(\ln 2)\, d(a \| b) = \int_b^a \frac{a - t}{v(t)}\, dt$ (verified by differentiating in $a$ and checking $a = b$). Changing variables linearly to $t \in [\min(\mu, \theta), \max(\mu, \theta)]$ with $x(t) = \pi + k\alpha(t - \mu)$ and $y(t) = \mu + k^2\alpha(t - \mu)$ yields, at $\lambda = s_p = k^2/(1 + k^2)$:
$$(\ln 2)\, G_{s_p, \pi}(\theta) = \int_\mu^\theta (\theta - t)\, I(t)\, dt, \qquad I(t) := \frac{k^2 \alpha^2}{v(x(t))} - \frac{k^4 \alpha^2}{(1 + k^2) v(y(t))} - \frac{k^2}{(1 + k^2) v(t)}.$$

**Key Algebraic Identity.** Put $L(t) := (1 - t) v(r_0) + t v(r_1)$. Because $x(t) = (1 - t) r_0 + t r_1$ is affine with slope $k\alpha$, matching values at $t = 0, 1$ and the second derivative $-2k^2\alpha^2$ gives the exact identity
$$v(x(t)) = L(t) + k^2 \alpha^2 v(t), \qquad v(y(t)) = w + k^2 v(x(t)).$$
Combining the three fractions in $I(t)$ over the common denominator $(1 + k^2) v(t) v(x(t)) v(y(t))$, the $v(t)^2$ term $k^6 \alpha^4 v(t)^2 - k^6 \alpha^4 v(t)^2$ cancels identically, leaving
$$I(t) = \frac{k^2}{1 + k^2} \cdot \frac{\mathcal{N}(t)}{v(t)\, v(x(t))\, v(y(t))}, \qquad \mathcal{N}(t) := \alpha^2 v(t)\big(w - k^4 L(t)\big) - L(t)\big(w + k^2 L(t)\big).$$
Now let $\pi \in (0, \tfrac12]$, $\delta := \tfrac12 - \pi \in [0, \tfrac12)$, so $\mu = \tfrac12 - k\delta$. Directly from $1 - r_0 = (1 - \pi)(1 - p)/(1 - \mu)$ and $1 - r_1 = (1 - \pi)p/\mu$, we obtain
$$v(r_0) = w \frac{v(\pi)}{(1 - \mu)^2}, \qquad v(r_1) = w \frac{v(\pi)}{\mu^2}.$$
Hence $v(r_1) - v(r_0) = w v(\pi) \frac{(1 - 2\mu)}{v(\mu)^2} = \frac{2 k w \alpha \delta}{v(\mu)}$, and at $t = \mu$, $L(\mu) = w v(\pi)\left(\frac{1}{1-\mu} + \frac{1}{\mu}\right) = w \alpha$. Writing $s := \mu - t$ and $q := 1 - \frac{2 k \delta s}{v(\mu)}$, we get
$$L(\mu - s) = w \alpha q, \qquad v(\mu - s) = v(\mu) - 2 k \delta s - s^2 = v(\mu) q - s^2.$$
Substituting $L = w \alpha q$ and $v(t) = v(\mu) q - s^2$ into $\mathcal{N}(\mu - s)/(\alpha w^2)$ and using the exact identities $v(\pi) - w - k^2 \alpha v(\mu) = (1 - k^2)v(\pi) - w = -4 w \delta^2$, $1 - k^2 \alpha = \frac{w}{v(\mu)}$, and $1 - k^4 \alpha = w(4 + \frac{k^2}{v(\mu)})$ yields the **exact identity**:
$$\frac{\mathcal{N}(\mu - s)}{\alpha w^2} = \frac{2 k^3 \alpha \delta s}{w v(\mu)} v(t) - 4 \alpha s^2 - \frac{4 \delta^2}{v(\mu)} v(t) - \frac{4 \delta^2 + \alpha k^2 q}{v(\mu)} s^2. \tag{$\star$}$$
(Verified symbolically above and numerically to $2.5 \times 10^{-52}$ in `cf_exact_slope_and_bifurcation.py`.)

---

### Claim 2 (Exact phase transition of $s_\pi$)

- **(a)** As $\theta \to \mu$, $(\ln 2)\, d(b + u \| b) = \frac{u^2}{2 v(b)} + O(u^3)$. Hence
  $$\lim_{\theta \to \mu} \frac{d(x(\theta) \| \pi) - d(y(\theta) \| \mu)}{d(\theta \| \mu) - d(y(\theta) \| \mu)} = \frac{\frac{k^2 \alpha^2}{v(\pi)} - \frac{k^4 \alpha^2}{v(\mu)}}{\frac{1}{v(\mu)} - \frac{k^4 \alpha^2}{v(\mu)}} = \frac{k^2 \alpha - k^4 \alpha^2}{1 - k^4 \alpha^2} = \frac{k^2 \alpha}{1 + k^2 \alpha},$$
  strictly maximized at $\alpha = 1 \iff \pi = \tfrac12$.

- **(b)** Expand $(\ln 2)\, d(b + u \| b) = \frac{u^2}{2 v(b)} - \frac{(1 - 2b) u^3}{6 v(b)^2} + \frac{1 - 3 v(b)}{12 v(b)^3} u^4 + O(u^5)$. Put $\pi = \tfrac12 - \delta$, $\mu = \tfrac12 - k\delta$, and $t = \theta - \mu$, with $\delta, t \to 0$ at fixed ratio $t/\delta$. Since $\alpha = 1 - 4(1 - k^2)\delta^2 + O(\delta^4)$, $x - \pi = k\alpha t$, and $y - \mu = k^2 \alpha t$, collecting the homogeneous degree-4 terms in $(\delta, t)$ gives
  $$(\ln 2)\, G_{s_p, \frac12 - \delta}(\mu + t) = c_2 \delta^2 t^2 + c_3 \delta t^3 + c_4 t^4 + O\big((|\delta| + |t|)^5\big),$$
  with exact coefficients
  $$c_2 = -\frac{8 k^2 (1 - k^2)^2}{1 + k^2} < 0, \qquad c_3 = -\frac{16 k^5 (1 - k^2)}{3(1 + k^2)} < 0, \qquad c_4 = -\frac{4}{3} k^2 (1 - k^2)^2 < 0.$$
  This quartic $t^2(c_2 \delta^2 + c_3 \delta t + c_4 t^2)$ takes strictly positive values for small $\delta > 0$ (with $t = -\frac{c_3}{2 c_4} \delta < 0$) if and only if its discriminant $c_3^2 - 4 c_2 c_4 > 0$. Setting $z = k^2 \in (0, 1)$,
  $$\frac{c_3^2}{4 c_2 c_4} = \frac{\frac{256}{9} z^5 (1 - z)^2 / (1 + z)^2}{\frac{128}{3} z^2 (1 - z)^4 / (1 + z)} = \frac{2 z^3}{3 (1 + z)(1 - z)^2} > 1 \iff z^3 - 3 z^2 - 3 z + 3 < 0.$$
  Let $P(z) = z^3 - 3z^2 - 3z + 3$. Since $P'(z) = 3(z^2 - 2z - 1) < 0$ on $[0, 1]$, $P(0) = 3 > 0$, and $P(1) = -2 < 0$, $P$ has a unique root $z^* \in (0, 1)$, and $P(z) < 0 \iff z \in (z^*, 1) \iff p \in (0, p^*)$ where $p^* = (1 - \sqrt{z^*})/2$. Thus for every $p \in (0, p^*)$, there exist $\pi \in (0, \tfrac12)$ and $\theta < \mu$ with $G_{s_p, \pi}(\theta) > 0$, i.e., $s_\pi(p) > s_p$. The interval enclosure of $p^*$ and the explicit 2-point binary-$U$ witnesses at $p = 0.05, 0.09, 0.01$ are certified in `code/cf_exact_slope_and_bifurcation.py`.

- **(c)** Assume $k^3 + k^2 \le 1$, i.e., $p \ge p_0 = (1 - k_0)/2$. By symmetry assume $\pi \in (0, \tfrac12]$.
  - For $t \in [\mu, 1]$, we have $s = \mu - t \le 0$ and $q = 1 - \frac{2k\delta s}{v(\mu)} \ge 1 > 0$, so every term on the right-hand side of $(\star)$ is $\le 0$; hence $\mathcal{N}(t) \le 0$ on $[\mu, 1]$.
  - For $t \in (0, \mu]$, we have $s = \mu - t \ge 0$, $q \ge L(0)/(w\alpha) = \mu/(1-\mu) > 0$, and $v(t) \le v(\mu)$ (since $t \le \mu \le \tfrac12$). Dropping the fourth (nonpositive) term in $(\star)$ and applying AM–GM to the second and third terms:
    $$4 \alpha s^2 + \frac{4 \delta^2}{v(\mu)} v(t) \ge 2 \sqrt{\frac{16 \alpha \delta^2 s^2 v(t)}{v(\mu)}} = \frac{8 \sqrt{\alpha}\, \delta s \sqrt{v(t)}}{\sqrt{v(\mu)}} \ge \frac{8 \alpha \delta s v(t)}{v(\mu)} = \frac{2(1 - k^2) \alpha \delta s}{w v(\mu)} v(t) \ge \frac{2 k^3 \alpha \delta s}{w v(\mu)} v(t),$$
    where we used $\sqrt{\alpha} \ge \alpha$, $\sqrt{v(t)/v(\mu)} \ge v(t)/v(\mu)$ (since $v(t) \le v(\mu)$), $4w = 1 - k^2$, and $1 - k^2 \ge k^3$. Thus $\mathcal{N}(t) \le 0$ on $(0, \mu]$ as well.
  Hence $I(t) \le 0$ for all $t \in (0, 1)$, so $G_{s_p, \pi}(\theta) \le 0$ for all $\theta \in [0, 1]$, i.e., $s_\pi(p) \le s_p$. $\blacksquare$

---

### Claim 3 (Exact first-order slope of single-letter and time-shared CF for ALL $p \in (0, \tfrac12)$)

We prove the pointwise inequality $(\ln 2)\, G_{s_p, \pi}(\theta) \le (\ln 2)\, d(\mu \| \tfrac12)$ for all $p \in (0, \tfrac12)$, $\pi \in (0, \tfrac12]$ (symmetry covers $(\tfrac12, 1)$), and $\theta \in [0, 1]$. Taking expectation over $U$ immediately yields $I(X; Y, U) - s_p I(U; Y_r \mid Y) \le 1 - h(p)$, whence every CF pair satisfies $\min(I(X; Y, U), I(X; Y) + R_0 - I(U; Y_r \mid X, Y)) \le 1 - h(p) + s_p R_0$. Since the right-hand side is affine in $R_0$, the same bound holds for $\overline{R}_{\mathrm{CF}}(p, R_0)$, while Claim 1 gives $\overline{R}_{\mathrm{CF}}(p, R_0) \ge R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$ with right-derivative $s_p$ at $0$.

**Proof of $(\ln 2)\, G_{s_p, \pi}(\theta) \le (\ln 2)\, d(\mu \| \tfrac12)$:**
- If $k^3 + k^2 \le 1$, Claim 2(c) gives $G_{s_p, \pi}(\theta) \le 0 \le d(\mu \| \tfrac12)$.
- If $\theta \ge \mu$, the proof of Claim 2(c) shows $\mathcal{N}(t) \le 0$ for all $t \in [\mu, 1]$ (for **all** $k \in (0, 1)$!), so $G_{s_p, \pi}(\theta) \le 0 \le d(\mu \| \tfrac12)$.
- Assume therefore $k^3 + k^2 > 1$ (which implies $k > \tfrac34$ and $p < \tfrac18$, since $(\tfrac34)^3 + (\tfrac34)^2 = \tfrac{63}{64} < 1$) and $\theta < \mu$. Since $\theta - t \le 0$ on $[\theta, \mu]$,
  $$(\ln 2)\, G_{s_p, \pi}(\theta) = \int_\theta^\mu (t - \theta) I(t)\, dt \le \int_0^\mu t\, I_+(t)\, dt.$$
  Dropping the last two nonpositive terms in $(\star)$ gives, for $t = \mu - s \in (0, \mu]$:
  $$\frac{\mathcal{N}(t)}{v(t)} \le \alpha w \left(\frac{2 k^3 \alpha \delta s}{v(\mu)} - \frac{4 \alpha w s^2}{v(t)}\right).$$
  We split into two subcases at $\pi = \tfrac14$:

  - **Subcase 2A ($\pi \in (0, \tfrac14]$):** Drop $-\frac{4\alpha w s^2}{v(t)} \le 0$. For $t \in (0, \mu]$, $x(t) = r_0 + k\alpha t \ge k\alpha t$ and $1 - x(t) \ge 1 - \pi$, so $v(x(t)) \ge k\alpha t(1 - \pi)$; similarly $y(t) = p + k x(t) \ge p$ and $1 - y(t) \ge 1 - \mu$, so $v(y(t)) \ge p(1 - \mu)$. Substituting $w/p = 1 - p$ and $\int_0^\mu (\mu - t)\,dt = \mu^2/2$:
    $$\int_0^\mu t\, I_+(t)\, dt \le \frac{k^2}{1 + k^2} \int_0^\mu t \cdot \frac{2 k^3 \alpha^2 w \delta (\mu - t) / v(\mu)}{k\alpha t (1 - \pi)\, p(1 - \mu)}\, dt = \frac{k^4 (1 - p)}{1 + k^2} \cdot \frac{\alpha \delta \mu^2}{v(\mu)(1 - \pi)(1 - \mu)} = \frac{k^4 (1 - p)}{1 + k^2} \cdot \frac{\delta \pi}{(1 - \mu)^3}.$$
    Using $k^2/(1 + k^2) < \tfrac12$, $1 - p < 1$, $\pi/\delta \le 1$ (since $\pi \le \tfrac14 \le \delta$), and $\mu = \tfrac12 - k\delta \le \tfrac12 - \tfrac34 \cdot \tfrac14 = \tfrac{5}{16}$ (so $1 - \mu \ge \tfrac{11}{16}$):
    $$\int_0^\mu t\, I_+(t)\, dt < \frac12 k^2 \delta^2 \cdot \left(\frac{16}{11}\right)^3 = \frac{2048}{1331} k^2 \delta^2 < 2 k^2 \delta^2 \le (\ln 2)\, d(\mu \| \tfrac12),$$
    where the final inequality is Pinsker's inequality $(\ln 2)\, d(\tfrac12 - x \| \tfrac12) = \sum_{m \ge 1} \frac{(2x)^{2m}}{2m(2m-1)} \ge 2 x^2$.

  - **Subcase 2B ($\pi \in [\tfrac14, \tfrac12)$):** Maximize the quadratic in $s$: $A s - B s^2 \le A^2 / (4 B)$ with $A = 2 k^3 \alpha \delta / v(\mu)$ and $B = 4 \alpha w / v(t)$, obtaining
    $$\frac{\mathcal{N}(t)}{v(t)} \le \alpha w \cdot \frac{4 k^6 \alpha^2 \delta^2 / v(\mu)^2}{16 \alpha w / v(t)} = \frac{k^6 \alpha^2 \delta^2 v(t)}{4 v(\mu)^2}.$$
    From $v(x(t)) = L(t) + k^2 \alpha^2 v(t) \ge k^2 \alpha^2 v(t)$ and $v(y(t)) = w + k^2 v(x(t)) \ge k^4 \alpha^2 v(t)$, together with $\alpha v(\mu) = v(\pi)$ and $t / v(t) = 1/(1 - t)$,
    $$\int_0^\mu t\, I_+(t)\, dt \le \frac{k^2}{1 + k^2} \int_0^\mu \frac{t \cdot k^6 \alpha^2 \delta^2 v(t)}{4 v(\mu)^2 \cdot (k^2 \alpha^2 v(t))(k^4 \alpha^2 v(t))}\, dt = \frac{k^2 \delta^2}{4(1 + k^2) v(\pi)^2} \int_0^\mu \frac{dt}{1 - t} = \frac{k^2 \delta^2}{4(1 + k^2) v(\pi)^2} \ln\frac{1}{1 - \mu}.$$
    Put $u := 2\delta \in (0, \tfrac12]$. Then $v(\pi) = (1 - u^2)/4$, $1 - \mu = (1 + k u)/2$, and using $k > \tfrac34$ we have $\frac{4}{1 + k^2} < \frac{64}{25}$ and $\ln\frac{2}{1 + k u} < \ln 2 - \ln(1 + \frac34 u)$. Using the elementary bounds $\ln 2 < \tfrac{7}{10}$ (since $e^{7/10} > 1 + \frac{7}{10} + \frac{49}{200} + \frac{343}{6000} > 2$) and $\ln(1 + x) \ge x - x^2/2$ for $x \ge 0$, together with $u^4 \ge \tfrac12 u^2 - \tfrac{1}{16}$ (from $(u^2 - \tfrac14)^2 \ge 0$),
    $$2(1 - u^2)^2 - \frac{64}{25}\left(\frac{7}{10} - \frac{3}{4} u + \frac{9}{32} u^2\right) \ge \left(\frac{15}{8} - 3 u^2\right) - \left(\frac{224}{125} - \frac{48}{25} u + \frac{18}{25} u^2\right) = \frac{83}{1000} + \frac{48}{25} u - \frac{93}{25} u^2.$$
    This concave quadratic equals $\frac{83}{1000} > 0$ at $u = 0$ and $\frac{113}{1000} > 0$ at $u = \tfrac12$, hence is strictly positive on $[0, \tfrac12]$. Therefore $\int_0^\mu t\, I_+(t)\, dt < 2 k^2 \delta^2 \le (\ln 2)\, d(\mu \| \tfrac12)$. $\blacksquare$

---

### Claim 4 (Zero-slack `mpmath.iv` certification at benchmark points)

Fix $(p, R_0)$ with $0 < R_0 < h(p \star p)$. By Claim 1, there is a unique $q^* \in (0, \tfrac12)$ with $b(q^*) = h(q^* \star p \star p) - h(q^*) = R_0$; let $\lambda^* := a'(q^*)/b'(q^*) \in (0, s_p)$ and $M_{\lambda^*} := \psi_{\lambda^*, 1/2}(q^*) = (1 - \lambda^*) h(q^* \star p \star p) - h(q^* \star p) + \lambda^* h(q^*)$, so that $R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0) = 1 - h(p) + \lambda^* R_0 + M_{\lambda^*}$.

If for every $\pi \in (0, \tfrac12]$ and every $U$ with $U - Y_r - (X, Y)$ we prove
$$I(X; Y, U) - \lambda^* I(U; Y_r \mid Y) \le 1 - h(p) + M_{\lambda^*}, \tag{$\dagger$}$$
then by $\pi \leftrightarrow 1 - \pi$ symmetry $(\dagger)$ holds for all $\pi \in (0, 1)$. For every $R \ge 0$, since $\max(0, t) \ge \lambda^* t$ for all $t \in \mathbb{R}$, every $(\pi, U)$ gives
$$\min\big(I(X; Y, U),\; I(X; Y) + R - I(U; Y_r \mid X, Y)\big) \le I(X; Y, U) - \lambda^* I(U; Y_r \mid Y) + \lambda^* R \le 1 - h(p) + M_{\lambda^*} + \lambda^* R.$$
Taking the supremum over $(\pi, U)$ and then over convex combinations $\sum w_i R_i \le R_0$ yields $\overline{R}_{\mathrm{CF}}(p, R_0) \le 1 - h(p) + M_{\lambda^*} + \lambda^* R_0 = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$, proving exact equality $\overline{R}_{\mathrm{CF}}(p, R_0) = R_{\mathrm{CF}}(p, p, R_0) = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$.

In `code/cf_uniform_exact_certificate.py`, $(\dagger)$ is certified in 50-digit `mpmath.iv` with zero slack via four steps:
1. **Analytical cutoff:** Pick $\pi_0$ with $h(\pi_0) < 1 - h(p)$ ($\pi_0 = 0.12$ for $p = 0.1$; $\pi_0 = 0.19$ for $p = 0.05$). For all $\pi \in (0, \pi_0]$, $I(X; Y, U) - \lambda^* I(U; Y_r \mid Y) \le H(X) = h(\pi) \le h(\pi_0) < 1 - h(p) \le 1 - h(p) + M_{\lambda^*}$.
2. **Zero-slack local Hessian certificate on $\delta = \tfrac12 - \pi \in [0, \delta_0]$:** Define
   $$D(\delta, \theta) := 1 + M_{\lambda^*} - \big(h(\pi) + (1 - \lambda^*) h(y) - h(x) + \lambda^* h(\theta) - c_1 \delta (\theta - \mu)\big), \qquad c_1 := -\frac{4 w \lambda^* h'(q^*)}{k(\tfrac12 - q^*)}.$$
   By direct differentiation (and exact oddness of $D_\delta(0, \theta)$ around $\theta = \tfrac12$), $D(0, q^*) = D(0, 1 - q^*) = 0$ and $\nabla D(0, q^*) = \nabla D(0, 1 - q^*) = (0, 0)$ **identically**. Adaptive `mpmath.iv` subdivision certifies Sylvester's criterion ($D_{\delta\delta} > 0$ and $D_{\delta\delta} D_{\theta\theta} - D_{\delta\theta}^2 > 0$) throughout the convex boxes $B_1 = [0, \delta_0] \times [q_{\mathrm{mid}} - r, q_{\mathrm{mid}} + r]$ (containing $(0, q^*)$) and $B_2 = [0, \delta_0] \times [1 - q_{\mathrm{mid}} - r, 1 - q_{\mathrm{mid}} + r]$ (containing $(0, 1 - q^*)$). By 2D Taylor's theorem with Lagrange remainder, $D(\delta, \theta) \ge 0$ everywhere on $B_1 \cup B_2$ with **zero slack**.
3. **Near-uniform complement:** Adaptive 2D branch-and-bound using the intersection of the monotonicity-based zero-order enclosure and the exact first-order mean-value form certifies $D(\delta, \theta) > 0$ strictly on $([0, \delta_0] \times [0, 1]) \setminus (B_1 \cup B_2)$.
4. **Outer region $\delta \in [\delta_0, \tfrac12 - \pi_0]$:** Partition $[\delta_0, \tfrac12 - \pi_0]$ into strips $[d_a, d_b]$, assign an explicit rational linear slope factor $s_i$ ($\alpha(\delta) = s_i \delta$) per strip, and certify $D_i(\delta, \theta) > 0$ strictly on $[d_a, d_b] \times [0, 1]$.

Because $\mathbb{E}_U[\theta_U - \mu] = 0$, $D(\delta, \theta) \ge 0$ for all $\theta \in [0, 1]$ implies $(\dagger)$ for all $U - Y_r - (X, Y)$. All five benchmark runs complete cleanly (total $\sim 15$ s) with zero failures; box counts are printed in Verification. $\blacksquare$

---

### Claim 5 (Exact multi-letter characterization of $C'(0^+)$)

For any $n \ge 1$, any $P_{X^n}$, and any $P_{J | Y_r^n}$ (with $J - Y_r^n - (X^n, Y^n)$), using $H(Y^n) = H(Y_r^n)$ (symmetric channel) and the Markov chain $J - Y_r^n - X^n - Y^n$:
- $I(X^n; Y^n) = n(1 - h(p)) - D(P_{Y^n} \| U_n)$;
- $I(Y_r^n; J \mid Y^n) = I(Y_r^n; J) - I(Y^n; J) = H(Y^n \mid J) - H(Y_r^n \mid J)$;
- $I(X^n; J \mid Y^n) = I(X^n; J) - I(Y^n; J) = I(Y_r^n; J \mid Y^n) - I(Y_r^n; J \mid X^n)$.

Hence the single identity
$$n(1 - h(p)) - \Big(I(X^n; Y^n, J) - \lambda I(Y_r^n; J \mid Y^n)\Big) = D(P_{Y^n} \| U_n) + \lambda I(Y_r^n; J \mid Y^n) - I(X^n; J \mid Y^n)$$
$$= n - \Big((1 - \lambda) H(Y^n \mid J) + \lambda H(Y_r^n \mid J) + I(X^n; J)\Big)$$
establishes the exact equivalence of (ii) and (iii). For deterministic $J = f(Y_r^n)$, $I(Y_r^n; J \mid Y^n) = H(J \mid Y^n)$ and $I(Y_r^n; J \mid X^n) = H(J \mid X^n)$, so (ii) specializes to (iv).

- **(ii) $\Rightarrow$ (i):** For any $(n, R, R_0, \varepsilon_n)$ code $(X^n, J = f(Y_r^n))$, Fano's inequality gives $n R - n\delta_n \le I(X^n; Y^n, J) = n(1 - h(p)) - D(P_{Y^n} \| U_n) + I(X^n; J \mid Y^n) \le n(1 - h(p)) + \lambda I(Y_r^n; J \mid Y^n) \le n(1 - h(p)) + \lambda n R_0$ (using $I(Y_r^n; J \mid Y^n) \le H(J) \le n R_0$). Dividing by $n$ and taking $n \to \infty$ gives $C(R_0) \le 1 - h(p) + \lambda R_0$ for all $R_0 \ge 0$, so $C'(0^+) \le \lambda$.
- **(i) $\Rightarrow$ (ii):** If $C'(0^+) \le \lambda$, concavity of $C(\cdot)$ (Claim 1 of `2026-11-26`) implies $C(R_0) \le 1 - h(p) + \lambda R_0$ for all $R_0 \ge 0$. Applying single-letter CF achievability to the $n$-letter super-channel $(X^n \to (Y^n, Y_r^n))$ with input $P_{X^n}$, test channel $P_{J | Y_r^n}$, and pipe rate $R_0 = \frac1n I(Y_r^n; J \mid Y^n)$ shows $R = \frac1n I(X^n; Y^n, J) \le C(R_0) \le 1 - h(p) + \lambda R_0$, which rearranges to (ii).
- **(iv) $\Rightarrow$ (i):** The proof of (ii) $\Rightarrow$ (i) only evaluates the inequality on deterministic relay encoders $J = f(Y_r^n)$, so (iv) $\Rightarrow$ (i) $\Rightarrow$ (ii) $\Rightarrow$ (iv). $\blacksquare$

---

### Claim 6 (The $I(X^n; Y^n)$-Decoupling Obstruction)

Fix $p \in (0, \tfrac12)$ and $c := \log_2 \frac{1 - p}{p} > 0$. Fix $\varepsilon \in (0, p)$ and $\eta \in (0, 2\varepsilon)$, put $\theta := 1 - p + \varepsilon \in (1 - p, 1)$, and for each $k \ge 1$ let $t_k := \lceil k \theta \rceil$ and $q_k := 2^{-k(1 - 2p + \eta) c}$. Consider the biased 2-codeword repetition distribution $X^k \in \{0^k, 1^k\}$ with $P(X^k = 1^k) = q_k$, and the deterministic relay function $J := \mathbf{1}_{\{\mathrm{wt}(Y_r^k) \ge t_k\}}$.

By sufficiency of Hamming weight $W := \mathrm{wt}(Y^k)$, let $p_0(w) = \binom{k}{w} p^w (1-p)^{k-w}$ and $p_1(w) = \binom{k}{w} (1-p)^w p^{k-w}$. Put $\tau_0 := \sum_{w \ge t_k} p_0(w)$ and $\tau_1 := \sum_{w \ge t_k} p_1(w)$. Then $I(Y_r^k; J \mid Y^k) = H(J \mid Y^k)$ and $I(X^k; J \mid Y^k) = H(J \mid Y^k) - H(J \mid X^k)$, where
$$H(J \mid X^k) = (1 - q_k) h(\tau_0) + q_k h(\tau_1), \qquad H(J \mid Y^k) = \sum_{w=0}^k P(W = w)\, h\big((1 - x_w)\tau_0 + x_w \tau_1\big),$$
with $P(W = w) = (1 - q_k) p_0(w) + q_k p_1(w)$ and $x_w := P(X^k = 1^k \mid W = w) = q_k p_1(w) / P(W = w)$.

1. **Binomial tail bounds:** Letting $\theta_k := t_k / k \in [\theta, \theta + 1/k)$, standard type-counting / Chernoff bounds give
   $$\frac{1}{k + 1} 2^{-k d(\theta_k \| 1 - p)} \le \tau_1 \le 2^{-k d(\theta_k \| 1 - p)}, \qquad \tau_0 \le 2^{-k d(\theta_k \| p)} = 2^{-k d(\theta_k \| 1 - p) - k(2\theta_k - 1) c}.$$
   Since $2\theta_k - 1 \ge 1 - 2p + 2\varepsilon$, we have $\tau_0 / (q_k \tau_1) \le (k + 1)\, 2^{-k(2\varepsilon - \eta) c}$, which decays exponentially in $k$.
2. **Upper bound on $H(J \mid X^k)$:** Using $h(u) \le u \log_2(e / u)$ on $(0, 1]$, we get $q_k h(\tau_1) \le q_k \tau_1 [k d(\theta_k \| 1 - p) + \log_2(e(k+1))]$ and $(1 - q_k) h(\tau_0) \le \tau_0 \log_2(e / \tau_0) = o(q_k \tau_1)$. Thus
   $$\limsup_{k \to \infty} \frac{H(J \mid X^k)}{k\, q_k \tau_1} \le d(\theta \| 1 - p).$$
3. **Lower bound on $H(J \mid Y^k)$:** Restrict the sum to $\mathcal{T}_k := \{w : |w - k(1 - p)| \le k^{2/3}\}$. For every $w \in \mathcal{T}_k$,
   $$x_w \le \frac{q_k}{1 - q_k} \frac{p_1(w)}{p_0(w)} = \frac{q_k}{1 - q_k} 2^{(2w - k) c} \le \frac{1}{1 - q_k} 2^{-k \eta c + 2 c k^{2/3}} \to 0.$$
   For large $k$, $(1 - x_w)\tau_0 + x_w \tau_1 \in [x_w \tau_1, \tfrac1e]$ on $\mathcal{T}_k$. Since $h(u) \ge u \log_2(1/u)$ on $(0, 1]$ and $u \mapsto u \log_2(1/u)$ is increasing on $(0, 1/e]$,
   $$h\big((1 - x_w)\tau_0 + x_w \tau_1\big) \ge x_w \tau_1 \log_2 \frac{1}{x_w \tau_1} \ge x_w \tau_1 \Big[k \eta c - 2 c k^{2/3} - \log_2\frac{1}{1 - q_k} + k d(\theta_k \| 1 - p)\Big].$$
   Using the exact identity $P(W = w) x_w = q_k p_1(w)$ and Chebyshev's inequality $\sum_{w \in \mathcal{T}_k} p_1(w) \to 1$,
   $$\liminf_{k \to \infty} \frac{H(J \mid Y^k)}{k\, q_k \tau_1} \ge \eta c + d(\theta \| 1 - p).$$
4. **Conclusion:** Combining (2) and (3),
   $$\liminf_{k \to \infty} \frac{I(X^k; J \mid Y^k)}{I(Y_r^k; J \mid Y^k)} = 1 - \limsup_{k \to \infty} \frac{H(J \mid X^k)}{H(J \mid Y^k)} \ge \frac{\eta c}{\eta c + d(1 - p + \varepsilon \| 1 - p)}.$$
   Setting $\eta = \tfrac32 \varepsilon$ and letting $\varepsilon \to 0^+$ yields $\frac{\frac32 c \varepsilon}{\frac32 c \varepsilon + O(\varepsilon^2)} \to 1$.

**Consequences (a) and (b):**
- **(a)** Recall from Claim 5 that the unrelaxed multi-letter EGN bound is $B_{\mathrm{EGN\text{-}ML}}(R_0) = \inf_{\lambda \in [0,1]} [1 - h(p) + \lambda R_0 + e_{\mathrm{ML}}(\lambda)]$, where $e_{\mathrm{ML}}(\lambda) := \sup_{k \ge 1} \frac1k \sup_{P_{X^k}, P_{J|Y_r^k}} [I(X^k; J \mid Y^k) - \lambda I(Y_r^k; J \mid Y^k)]$. For every $\lambda' < 1$, the construction above yields a finite $k$ with $I(X^k; J \mid Y^k) - \lambda' I(Y_r^k; J \mid Y^k) > 0$, hence $e_{\mathrm{ML}}(\lambda') > 0$. Because $e_{\mathrm{ML}}$ is convex, nonincreasing, and nonnegative with $e_{\mathrm{ML}}(1) = 0$, we have for all $R_0 \le e_{\mathrm{ML}}(\lambda')$ that $B_{\mathrm{EGN\text{-}ML}}(R_0) - (1 - h(p)) \ge \min\{e_{\mathrm{ML}}(\lambda'), \lambda' R_0\} = \lambda' R_0$. Letting $\lambda' \to 1^-$ gives $B'_{\mathrm{EGN\text{-}ML}}(0^+) = 1$.
- **(b)** Suppose a nondecreasing function $\phi : [0, \infty) \to [0, \infty)$ satisfies $\frac1n H(f(Y_r^n) \mid Y^n) \le \phi(\frac1n H(f(Y_r^n) \mid X^n))$ for all $n, P_{X^n}, f$. Applying this to $m$-fold i.i.d. copies of our length-$k$ repetition witness (with $n = m k$) gives $h_k := \frac1k H(J \mid X^k) > 0$ and $\frac1k H(J \mid Y^k) \le \phi(h_k)$. Since $h_k \to 0$ and $H(J \mid Y^k) / H(J \mid X^k) \to \infty$ as $\varepsilon \to 0^+$ and $k \to \infty$, we must have $\limsup_{h \to 0^+} \phi(h)/h = \infty$ (and by taking mixtures with trivial $J$, $\lim_{h \to 0^+} \phi(h)/h = \infty$). Hence $\phi^{-1}(R_0) = o(R_0)$, so $C(R_0) \le 1 - h(p) + R_0 - \phi^{-1}(R_0)$ has slope $1$ at $R_0 = 0$. $\blacksquare$

## Novelty check

Where I looked: all prior repository attempts (`attempts/primitive-relay-channel-bsc/2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md` and the seven BSC relay files in `attempts/relay-channel/`), El Gamal–Gohari–Nair (2022, arXiv:2101.11139v3), Liu–Özgür (2020, arXiv:1811.11303), Wu–Özgür–Xie (2017), Barnes–Wu–Özgür (2017), and web searches on `"primitive relay channel" "binary symmetric" "compress-and-forward" uniform input optimal concave` and `"A strengthened cutset upper bound" "binary symmetric" relay channel 2023..2026`.

- **Claim 1:** While uniform-input BSC test channels are standard in numerical plots of CF, `problems/primitive-relay-channel-bsc.md` (lines 50–53) and `2026-11-26` (Claim 10(ii)) explicitly record that concavity of $R_{\mathrm{CF}}^{\mathrm{unif}}$ and BSC test-channel optimality had not been proved; the arctanh coefficient-ratio proof via $g(z) = z/(1-e^{-z})$ for arbitrary $(p_1, p_2)$ appears new in this setting.
- **Claims 2–3:** The exact cubic bifurcation $z^3 - 3z^2 - 3z + 3 = 0$ ($p^* \approx 0.09376$) refuting Claim 10(iii) of `2026-11-26`, and the computer-free proof that $\overline{R}_{\mathrm{CF}}'(p, 0^+) = s_p$ nonetheless holds for all $p \in (0, \tfrac12)$, are new.
- **Claim 4:** Zero-slack exact certification of $\overline{R}_{\mathrm{CF}}(p, R_0) = R_{\mathrm{CF}}(p, p, R_0) = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$ at the canonical benchmark $(0.1, 0.2)$ (and four other points) via local 2×2 Hessian Sylvester positivity + `mpmath.iv` branch-and-bound is new.
- **Claims 5–6:** The exact multi-letter characterization of $C'(0^+)$ and the $I(X^n; Y^n)$-decoupling obstruction via biased 2-codeword repetition codes — showing that even unrelaxed multi-letter EGN and every $H(J \mid Y^n) \le \phi(H(J \mid X^n))$ converse must have slope 1 — explain and unify Claims 6–8 of `2026-11-26` and were not found in the searched literature.

## Verification

All three scripts in `attempts/primitive-relay-channel-bsc/code/` were executed in `.venv/bin/python` (`mpmath 1.4.1`, outward-rounded `mpmath.iv` interval arithmetic, zero floating-point trust in any certified inequality):

1. `.venv/bin/python attempts/primitive-relay-channel-bsc/code/cf_exact_slope_and_bifurcation.py` (~1 s):
   - Certifies $z^* \in [0.66012311337681744766, 0.66012311337681744767]$, $p^* \in [0.09376019601200529094, 0.09376019601200529095]$, and $p_0 \in [0.12256116687665361997, 0.12256116687665361998]$.
   - Certifies 2-point binary-$U$ witnesses ($\varepsilon = 10^{-6}$) proving $s_\pi > s_{1/2}$ at $p = 0.05, 0.09, 0.01$.
   - Verifies exact algebraic identity $(\star)$ (max error $2.51 \times 10^{-52}$ across 120 test triples) and the integral representation of $G_{s_p, \pi}(\theta)$ (error $1.33 \times 10^{-52}$).
2. `.venv/bin/python attempts/primitive-relay-channel-bsc/code/cf_uniform_exact_certificate.py` (~15 s):
   - Cross-checks analytical 2nd partial derivatives against 40-digit finite differences (error $< 10^{-15}$) before every run.
   - Certifies zero-slack exact equality $\overline{R}_{\mathrm{CF}} = R_{\mathrm{CF}} = R_{\mathrm{CF}}^{\mathrm{unif}}$ at all five points:
     - $(0.1, 0.2)$: Step 2 (`B1`: 89 boxes, `B2`: 145 boxes), Step 3 (373 boxes), Step 4 (2474 boxes across 28 strips).
     - $(0.1, 0.05)$: Step 2 (`B1`: 965, `B2`: 1043), Step 3 (1997), Step 4 (3162 across 28 strips).
     - $(0.1, 0.1)$: Step 2 (`B1`: 307, `B2`: 407), Step 3 (753), Step 4 (2838 across 28 strips).
     - $(0.1, 0.4)$: Step 2 (`B1`: 13, `B2`: 35), Step 3 (217), Step 4 (2236 across 28 strips).
     - $(0.05, 0.1)$: Step 2 (`B1`: 475, `B2`: 811), Step 3 (1273), Step 4 (3952 across 32 strips).
3. `.venv/bin/python attempts/primitive-relay-channel-bsc/code/decoupling_obstruction_witnesses.py` (~7 s):
   - Certifies exact `mpmath.iv` ratios for biased 2-codeword repetition codes at $p = 0.1$:
     - $k = 10, t = 10, q = 2^{-28}$: ratio $\in [0.441909930372, 0.441909930372]$, $I(X^k; Y^k)/k \le 9.09 \times 10^{-9}$;
     - $k = 50, t = 49, q = 2^{-140}$: ratio $\in [0.691953057157, 0.691953057157]$, $I(X^k; Y^k)/k \le 1.81 \times 10^{-42}$;
     - $k = 100, t = 96, q = 2^{-272}$: ratio $\in [0.745005548843, 0.745005548843]$, $I(X^k; Y^k)/k \le 3.33 \times 10^{-82}$;
     - $k = 300, t = 282, q = 2^{-827}$: ratio $\in [0.885998481168, 0.885998481168]$, $I(X^k; Y^k)/k \le 2.84 \times 10^{-249}$;
     - $k = 1000, t = 940, q = 2^{-2758}$: ratio $\in [0.920251242929, 0.920251242929]$, $I(X^k; Y^k)/k \le 1.46 \times 10^{-830}$.

## Dead ends

- **Proving $C'(0^+) < 1$ via Hilbert-space $\chi^2$ Cauchy–Schwarz on $K = W^* W \succeq 0$.** Because $(Y^n, Y_r^n)$ are conditionally i.i.d. given $X^n$, the transition operator $K(y_r \mid y) = P(Y_r^n = y_r \mid Y^n = y)$ satisfies $K = W^* W \succeq 0$ in $L^2(P_{Y^n})$. Cauchy–Schwarz gives $\mathrm{Var}(\mathbb{E}[g(Y_r^n) \mid Y^n]) / \mathrm{Var}(g) \ge (\mathrm{Var}(\mathbb{E}[g(Y_r^n) \mid X^n]) / \mathrm{Var}(g))^2$, yielding the sharp $\chi^2$ bound $I_{\chi^2}(J; X^n) - I_{\chi^2}(J; Y^n) \le \frac14 I_{\chi^2}(J; Y_r^n)$. However, this does not transfer to Shannon mutual information: in Claim 6's biased repetition code (and in the sparse-detection Z-channel), the $\chi^2$ ratio vanishes while the Shannon ratio $I(X^k; J \mid Y^k) / I(Y_r^k; J \mid Y^k) \to 1$.
- **Strengthening EGN Theorem 6 by keeping $H(Y^n \mid J)$ via two auxiliaries $V_i = (J, Y^{i-1})$ and $V'_i = (J, Y_{r, i+1}^n)$.** Keeping $V, V'$ together with $U = (V, V')$ yields the valid single-letter bound $R \le (1-\lambda) H(Y) + \lambda H(Y \mid V) - 2h(p) + \lambda R_0 + (1-\lambda)(H(Y \mid U) - H(Y_r \mid U)) + H(Y_r \mid X, U)$ subject to $H(Y \mid V) - H(Y_r \mid V') = H(Y \mid U) - H(Y_r \mid U)$. However, setting $V = \text{const}$ (so $H(Y \mid V) = 1$) leaves $H(Y_r \mid V') = 1 - (H(Y \mid U) - H(Y_r \mid U)) \in [H(Y_r \mid U), 1]$, which is always realizable by a randomized coarsening $V'$ of EGN's optimal $U$. Hence this two-auxiliary relaxation collapses back to EGN Theorem 6.
- **Dropping $-I(Y^n; J)$ from Claim 5(ii).** Testing the stronger inequality $\varepsilon I(Y_r^n; J) \le I(Y_r^n; J \mid X^n) + D(P_{Y_r^n} \| U_n)$ fails immediately on a capacity-achieving $\mathrm{BSC}(p)$ codebook with $J = \hat{M}(Y_r^n)$ (where $I(Y_r^n; J) \approx n(1 - h(p))$ while both right-hand terms are $o(n)$). Thus all three terms in Claim 5(iv) — $H(J \mid X^n)$, $D(P_{Y^n} \| U_n)$, and the conditioning on $Y^n$ in $H(J \mid Y^n)$ — are simultaneously essential to any proof of $C'(0^+) < 1$.
- **Analytical proof of global uniform-input optimality of CF for all $(p, R_0)$ simultaneously.** For $\lambda = s_p$, $M_{s_p} = 0$ and the explicit KL supporting slope $\alpha_0$ gives a pointwise non-negative residual $\Delta_p(\pi, \theta) \ge 0$ proved completely in Claim 3. For $\lambda \in (0, s_p)$, $\alpha_0$ violates the pointwise inequality near $\theta = 1$, and the optimal uniform test-channel parameter $q^*(\lambda, p)$ is transcendental, obstructing a one-shot analytical proof across all $(p, \lambda)$; our zero-slack `mpmath.iv` Hessian + branch-and-bound method (Claim 4) resolves any given $(p, R_0)$ completely, while an analytical proof covering all $(p, R_0) \in (0, \tfrac12) \times (0, h(p \star p))$ simultaneously remains open.
- **Proving $C'(0^+) < 1$ directly.** By Claims 5–6, proving $C'(0^+) < 1$ requires a genuinely coupled multi-letter inequality relating $H(f(Y_r^n) \mid Y^n)$ to $H(f(Y_r^n) \mid X^n) + D(P_{Y^n} \| U_n)$ that does not factor through single-letter auxiliaries or decoupled reverse hypercontractivity. This remains open.

## References

- Prior repository attempts consulted:
  - `attempts/primitive-relay-channel-bsc/2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md`
  - `attempts/relay-channel/2026-07-18-gpt-5-codex-symmetric-egn-certificate.md`
  - `attempts/relay-channel/2026-07-18-gpt-5-codex-fixed-bias-concavity.md`
- T. M. Cover, "The capacity of the relay channel," in *Open Problems in Communication and Computation*, Springer, 1987, pp. 72–73.
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory* 25(5), 1979.
- X. Wu, A. Özgür, and L.-L. Xie, "Improving on the cut-set bound via geometric analysis of typical sets," *IEEE Trans. Inf. Theory* 63(4), 2017.
- L. P. Barnes, X. Wu, and A. Özgür, "A solution to Cover's problem for the binary symmetric relay channel: Geometry of sets on the Hamming sphere," *55th Allerton Conf.*, 2017.
- J. Liu and A. Özgür, "Capacity upper bounds for the relay channel via reverse hypercontractivity," *IEEE Trans. Inf. Theory* 66(9), 2020; arXiv:1811.11303.
- A. El Gamal, A. Gohari, and C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," *IEEE Trans. Inf. Theory* 68(7), 2022; arXiv:2101.11139v3.
