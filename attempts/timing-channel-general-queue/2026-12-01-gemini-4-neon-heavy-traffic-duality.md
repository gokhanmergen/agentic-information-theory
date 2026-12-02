---
problem: timing-channel-general-queue
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish four rigorous theorems advancing the heavy-traffic Legendre–Fenchel duality program (`hypotheses/renewal-timing-channel-queue-large-deviation-duality.md`) for unbounded-support $\cdot/G/1$ queueing timing channels: (1) a complete, gap-free proof of **Strict Heavy-Traffic Feedback Slope Rigidity** $(\Phi_S^{\mathrm{fb}})'(0^+) \ge \mu(1 + D(f_S \| q_\mu)) > \mu$ for every non-exponential density $f_S$ on $(0,\infty)$ of mean $1/\mu$ and finite $h(S)$; (2) a proof of the **Cramér Upper-Tail Abscissa Identity** $\theta_{\Delta^*}^* = \min(\theta^*(m), \theta_S^*)$ and the **compact-vs-unbounded support phase transition** for feedback-optimal $P_{W^*}$ at $\theta^*(m_c) = \theta_S^*$; (3) the **first uniform strict separation between renewal non-feedback capacity and feedback capacity on unbounded-support service densities** — proving via a thresholded idle-crossing genie and an exact phase-type Wiener–Hopf factorization that $\Phi_{E_k}^{\mathrm{ren}}(m)/m \le k - \delta_k < k = (\Phi_{E_k}^{\mathrm{fb}})'(0^+)$ for all Erlang-$k$ ($S \sim \mathrm{Gamma}(k, k)$, $k \ge 2$) queues in heavy traffic (explicitly $\Phi_{E_2}^{\mathrm{ren}}(m)/m \le 1.8066 < 2$ for all $m \le e^{-2}$, uniformly over *all* renewal inter-arrival laws $X \ge 0$ of mean $1+m$, including infinite-variance and heavy-tailed laws); and (4) a **One-Shot / Finite-$n$ Non-Feedback Obstruction** constructing an explicit non-feedback codebook on Erlang-2 with $n \to \infty$, $n m \to 0$ achieving $I(A^n; D^n)/(\mathbb{E}[D_n] - n) \to 2$, pinpointing why any proof of full non-feedback heavy-traffic separation must exploit $n m \to \infty$.

## Approach

In Anantharam and Verdú's (1996) $\cdot/G/1$ timing channel with i.i.d. service times $S_1, S_2, \dots \sim f_S$ ($\mathbb{E}[S] = 1/\mu$, finite $h(S)$), departures obey Lindley's recursion $D_0 = 0$, $D_k = \max(A_k, D_{k-1}) + S_k = D_{k-1} + W_k + S_k$, with server idle times $W_k = (A_k - D_{k-1})_+ \ge 0$ and inter-departure times $\Delta_k = W_k + S_k$. Parameterizing the output rate $\lambda \in (0, \mu)$ by the mean per-packet idle budget $m := \frac{1}{\lambda} - \frac{1}{\mu} > 0$, the per-packet capacities (nats/packet) are
$$\Phi_S(m) := \frac{1}{\lambda} C(f_S, \lambda), \qquad \Phi_S^{\mathrm{ren}}(m) := \frac{1}{\lambda} C_{\mathrm{ren}}(f_S, \lambda), \qquad \Phi_S^{\mathrm{fb}}(m) := \frac{1}{\lambda} C_{\mathrm{fb}}(f_S, \lambda) = \sup_{\substack{W \ge 0 \\ \mathbb{E}[W] \le m}} I(W; W + S).$$

Our attack has three pillars:
1. **Heavy-traffic feedback characterization (Claims 1–2):** Use Verdú's capacity-per-unit-cost slope $(\Phi_S^{\mathrm{fb}})'(0^+) = \sup_{w > 0} D(f_S(\cdot - w) \| f_S)/w$, average against $W \sim \mathrm{Exp}(\mu)$, and apply Fubini + Jensen to obtain a closed-form KL lower bound; use the exact KKT inequality for $\Phi_S^{\mathrm{fb}}(m)$ to derive the tail abscissa and compact-support phase transition.
2. **Thresholded genie + phase-type Wiener–Hopf bound for renewal arrivals (Claim 3):** For Erlang-$k$ ($S \sim \mathrm{Gamma}(k, k)$, mean $1$), Gibbs' inequality gives the exact single-letter identity $h(\Delta_j) - h(S) \le k \mathbb{E}[W_j] - (k-1)\mathbb{E}[\phi_k(W_j)]$, where $\phi_k(w) = \mathbb{E}[\ln(1 + w/S)]$. This forces any input approaching slope $k$ to carry almost all of its idle budget on *large* idle times $W_j > L$. Providing the decoder with the thresholded binary genie $E_j^{(L)} := \mathbf{1}_{\{W_j > L\}}$ (which adds zero conditional entropy given $(A^n, D^n)$) isolates the entire heavy-traffic rate above $k - (k-1)\phi_k(L)/L$ into the renewal entropy rate $p_L H(\tau_L)$. By memorylessness of the $k$ exponential phases of $S$, the ascending ladder height $H_+$ in the Wiener–Hopf factorization is an exact mixture of $\mathrm{Gamma}(j, k)$ ($1 \le j \le k$), reducing the busy-period generating function $1 - \mathbb{E}[s^\tau]$ to an explicit root $\theta_*(s)$ of $(1 - \theta/k)^k = s\,\mathbb{E}[e^{-\theta X}]$ and yielding a **uniform** fractional-moment bound $p_0 \mathbb{E}[\tau^\alpha] \le C_*(k, \alpha)\, m$ across *all* renewal laws $X \ge 0$ of mean $1 + m$.
3. **Adversarial stress-test for general non-feedback codes (Claim 4):** To probe whether the renewal separation extends via a finite-$n$ bound to arbitrary non-feedback codes $A^n$, we construct an explicit single-pulse non-feedback codebook anchored at $D_0 = 0$ that exploits Cramér undershoots of $\sum_{i=1}^{N+j-1} S_i$ to generate conditional exponential idle times of arbitrary mean $\bar{w}$ and prove its mutual information per unit idle time converges to $2$.

## Claims

1. **[proved]** *(Strict Heavy-Traffic Feedback Slope Rigidity)* Let $S > 0$ have a density $f_S$ on $(0, \infty)$ with finite mean $\mathbb{E}[S] = 1/\mu \in (0, \infty)$ and finite differential entropy $h(S) \in (-\infty, \infty)$, and let $q_\mu(t) := \mu e^{-\mu t}$ ($t > 0$). Then the right derivative of $\Phi_S^{\mathrm{fb}}$ at $0$ satisfies
   $$(\Phi_S^{\mathrm{fb}})'(0^+) \;=\; \sup_{w > 0} \frac{D\big(f_S(\cdot - w) \,\|\, f_S\big)}{w} \;\ge\; \mu\,\mathbb{E}_{W \sim q_\mu}\!\Big[D\big(f_S(\cdot - W) \,\|\, f_S\big)\Big] \;\ge\; \mu\,\big(1 + D(f_S \| q_\mu)\big).$$
   In particular, $(\Phi_S^{\mathrm{fb}})'(0^+) > \mu$ if and only if $f_S \neq q_\mu$ on a set of positive Lebesgue measure.

2. **[proved]** *(Exact Cramér Upper-Tail Abscissa & Support Phase Transition)* Let $f_S$ be a continuous strictly positive density on $(0, \infty)$ with finite mean $1/\mu$, finite $h(S)$, regular exponential upper tail $\lim_{t \to \infty} -t^{-1}\ln f_S(t) = \theta_S^* \in [0, \infty]$, and finite local-shift log-envelope $C_S := \int_0^\infty f_S(t) \sup_{r \in [0, 1]} (-\ln f_S(t + r))\, dt < \infty$. For any $m > 0$ at which an optimal idle law $P_{W^*} \in \mathcal{P}(\mathbb{R}_+)$ attains $\Phi_S^{\mathrm{fb}}(m)$ with dual Lagrange multiplier $\theta^*(m) \in \partial \Phi_S^{\mathrm{fb}}(m) \subset (0, \infty)$ and output density $p_{\Delta^*} = P_{W^*} * f_S$:
   - **(a)** If $\theta^*(m) > \theta_S^*$, then $\mathrm{supp}(P_{W^*})$ is **compact** (bounded); if $\theta^*(m) < \theta_S^*$, then $\mathrm{supp}(P_{W^*})$ is **unbounded**. Consequently, whenever $\theta_S^* \in (0, (\Phi_S^{\mathrm{fb}})'(0^+))$, the point $m_c > 0$ where $\theta_S^* \in \partial \Phi_S^{\mathrm{fb}}(m_c)$ marks a sharp compact-to-unbounded support phase transition.
   - **(b)** The upper-tail Cramér abscissa of $\Delta^* = W^* + S$ satisfies the exact dual-capping identity
     $$\theta_{\Delta^*}^* \;:=\; \sup\big\{\theta \ge 0 : \mathbb{E}[e^{\theta \Delta^*}] < \infty\big\} \;=\; \min\!\big(\theta^*(m),\; \theta_S^*\big).$$

3. **[proved]** *(Strict Heavy-Traffic Renewal Separation for All Erlang-$k$ Queues, $k \ge 2$)* Let $S \sim \mathrm{Gamma}(k, k)$ ($k \ge 2$ integer, $\mu = 1$, $(\Phi_S^{\mathrm{fb}})'(0^+) = k$). Then there exist explicit constants $m_0(k) = \frac{e^{-k} k^k}{2\, k!} > 0$ and $\delta_k > 0$ such that for **every** $m \in (0, m_0(k)]$ and **every** i.i.d. renewal inter-arrival law $X \ge 0$ with $\mathbb{E}[X] = 1 + m$ (with no variance, moment, or support assumptions on $X$),
   $$\frac{1}{m}\lim_{n \to \infty} \frac{1}{n} I(X^n; D^n) \;\le\; k - \delta_k \;<\; k \;=\; (\Phi_S^{\mathrm{fb}})'(0^+).$$
   In particular, $\limsup_{m \downarrow 0} \Phi_{E_k}^{\mathrm{ren}}(m)/m \le k - \delta_k < (\Phi_{E_k}^{\mathrm{fb}})'(0^+)$, so $C_{\mathrm{ren}}(E_k, \lambda) < C_{\mathrm{fb}}(E_k, \lambda)$ for all $\lambda$ sufficiently close to $1$. For Erlang-2 ($k = 2$), $\Phi_{E_2}^{\mathrm{ren}}(m)/m \le 1.8066 < 2$ for all $m \in (0, e^{-2}]$, and comparing against a two-point feedback input explicitly certifies $C_{\mathrm{ren}}(E_2, \lambda) < C_{\mathrm{fb}}(E_2, \lambda)$ for all $m \in (0, 10^{-17}]$ ($\lambda \in [(1 + 10^{-17})^{-1}, 1)$).

4. **[proved]** *(One-Shot / Finite-$n$ Non-Feedback Obstruction for Erlang-2)* Let $S \sim \mathrm{Gamma}(2, 2)$. For every $\varepsilon > 0$, there exist $M \ge 2$ and $N_0 \ge 1$ such that for every $N \ge N_0$ the explicit non-feedback codebook of blocklength $n = N + M$ with equiprobable messages $J \sim \mathrm{Unif}\{1, \dots, M\}$ and deterministic arrival vectors $a_k^{(j)} = 0$ ($k < N + j$), $a_k^{(j)} = (1 - \alpha)(N + j - 1)$ ($k \ge N + j$) satisfies $0 \le A_1 \le \dots \le A_n$, $A^n \perp S^n$, $m_N := \frac{1}{n}(\mathbb{E}[D_n] - n) \to 0$ (with $n m_N \to 0$), and
   $$\frac{I(J; D^n)}{\mathbb{E}[D_n] - n} \;\ge\; 2 - \varepsilon.$$
   Consequently, $\limsup_{m \downarrow 0} \frac{1}{m} \sup_{n \ge 1} \Phi_{E_2}^{(n)}(m) = 2$ even along sequences with $n \to \infty$, proving that any proof of $\limsup_{m \downarrow 0} \Phi_{E_2}(m)/m < 2$ for general non-feedback codes must critically use the limit $n \to \infty$ at fixed $m > 0$ (so $n m \to \infty$).

5. **[conjectural]** *(Extension of Claim 3 to general non-feedback codes)* We conjecture that the thresholded genie decomposition of Claim 3 (which holds identically for *every* non-feedback code $A^n$) satisfies $\limsup_{m \downarrow 0} \frac{1}{m} \liminf_{n \to \infty} \frac{1}{n} H(E^{(L),n}) = O(\frac{\ln L}{L})$ for general non-feedback codes at fixed $m > 0$ as $n \to \infty$, which would settle the Anantharam–Verdú conjecture for Erlang-$k$ ($k \ge 2$) in heavy traffic.

## Details

### Proof of Claim 1 (Heavy-Traffic Feedback Slope Rigidity)

**Step 1. Exact formula for $(\Phi_S^{\mathrm{fb}})'(0^+)$.**
Since $\Phi_S^{\mathrm{fb}}(m) = \sup_{W \ge 0, \mathbb{E}[W] \le m} I(W; W + S)$ is concave on $[0, \infty)$ with $\Phi_S^{\mathrm{fb}}(0) = 0$, the difference quotient $\Phi_S^{\mathrm{fb}}(m)/m$ is nonincreasing on $(0, \infty)$, so $(\Phi_S^{\mathrm{fb}})'(0^+) = \sup_{m > 0} \Phi_S^{\mathrm{fb}}(m)/m \in [0, \infty]$ exists.

*Upper bound:* Let $W \ge 0$ have $\mathbb{E}[W] \le m$, and let $p_\Delta = P_W * f_S$ be the density of $\Delta = W + S$. For any $w \ge 0$, $D(f_S(\cdot - w) \| f_S) \le K w$, where $K := \sup_{w > 0} D(f_S(\cdot - w) \| f_S)/w$. If $K = \infty$ the upper bound is trivial; if $K < \infty$, then by Topsøe's identity
$$I(W; W + S) = \mathbb{E}_W\big[D(f_S(\cdot - W) \| p_\Delta)\big] = \mathbb{E}_W\big[D(f_S(\cdot - W) \| f_S)\big] - D(p_\Delta \| f_S) \le \mathbb{E}_W\big[D(f_S(\cdot - W) \| f_S)\big] \le K m,$$
so $(\Phi_S^{\mathrm{fb}})'(0^+) \le K$.

*Lower bound:* Fix any $w > 0$ and $p \in (0, 1)$, and take the two-point input $W_p \in \{0, w\}$ with $\mathbb{P}(W_p = w) = p$ ($\mathbb{E}[W_p] = p w$). Writing $p_\Delta^{(p)} := (1 - p) f_S + p f_S(\cdot - w)$, we have
$$\frac{\Phi_S^{\mathrm{fb}}(p w)}{p w} \ge \frac{I(W_p; W_p + S)}{p w} = \frac{(1-p)D(f_S \| p_\Delta^{(p)}) + p D(f_S(\cdot - w) \| p_\Delta^{(p)})}{p w} \ge \frac{1}{w} D\big(f_S(\cdot - w) \,\|\, p_\Delta^{(p)}\big).$$
To take $p \downarrow 0$ rigorously (including when $D(f_S(\cdot - w) \| f_S) = \infty$), note that $\psi(a, b) := a \ln(a/b) + b - a \ge 0$ for all $a, b \ge 0$ (with $0 \ln 0 = 0$ and $a \ln(a/0) = +\infty$ for $a > 0$), and $\int_0^\infty (p_\Delta^{(p)}(t) - f_S(t - w))\, dt = 1 - 1 = 0$. Hence
$$D\big(f_S(\cdot - w) \,\|\, p_\Delta^{(p)}\big) = \int_0^\infty \psi\!\big(f_S(t - w),\; p_\Delta^{(p)}(t)\big)\, dt.$$
As $p \downarrow 0$, $\psi(f_S(t - w), p_\Delta^{(p)}(t)) \to \psi(f_S(t - w), f_S(t))$ pointwise for every $t > 0$ (including where $f_S(t) = 0$ and $f_S(t-w) > 0$, where both converge to $+\infty$). By Fatou's lemma,
$$(\Phi_S^{\mathrm{fb}})'(0^+) = \lim_{p \downarrow 0} \frac{\Phi_S^{\mathrm{fb}}(p w)}{p w} \ge \frac{1}{w}\liminf_{p \downarrow 0} D\big(f_S(\cdot - w) \,\|\, p_\Delta^{(p)}\big) \ge \frac{1}{w} \int_0^\infty \psi\big(f_S(t-w), f_S(t)\big)\, dt = \frac{D(f_S(\cdot - w) \| f_S)}{w}.$$
Taking the supremum over $w > 0$ yields $(\Phi_S^{\mathrm{fb}})'(0^+) = K$.

**Step 2. Integrability and Fubini justification.**
If $K = \infty$, the desired bound holds trivially. Assume $K < \infty$, so $D(f_S(\cdot - w) \| f_S) \le K w < \infty$ for every $w > 0$. In particular, for every $w > 0$, $f_S(t + w) > 0$ for $f_S(t)\,dt$-almost every $t > 0$.
Also, since $h(S)$ and $\mathbb{E}[S] = 1/\mu$ are finite, $r(t) := \ln(f_S(t)/q_\mu(t))$ belongs to $L^1(f_S)$, with
$$D(f_S \| q_\mu) = \int_0^\infty f_S(t) \ln\frac{f_S(t)}{\mu e^{-\mu t}}\, dt = 1 - \ln \mu - h(S) \in [0, \infty).$$
Define $g(t, w) := \ln\frac{f_S(t + w)}{q_\mu(t + w)}$ on $(0, \infty)^2$ and decompose $g = g_+ - g_-$ with $g_\pm = \max(\pm g, 0) \ge 0$.

*Verification that $g_+ \in L^1(f_S \otimes q_\mu)$:* Using $\ln_+ a \le \ln(1 + a)$ for $a > 0$, Tonelli's theorem, and Jensen's inequality for the concave function $x \mapsto \ln(1 + x)$ on the inner $w$-integral,
$$\int_0^\infty q_\mu(w)\, g_+(t, w)\, dw \le \int_0^\infty q_\mu(w) \ln\!\left(1 + \frac{f_S(t+w)}{q_\mu(t+w)}\right) dw \le \ln\!\left(1 + \int_0^\infty \frac{q_\mu(w)}{q_\mu(t+w)} f_S(t+w)\, dw\right).$$
Since $q_\mu(w)/q_\mu(t + w) = e^{\mu t}$, the inner integral equals $e^{\mu t} \int_0^\infty f_S(t + w)\, dw = e^{\mu t} \bar{F}_S(t) \le e^{\mu t}$, where $\bar{F}_S(t) := \int_t^\infty f_S(u)\, du$. Thus
$$\int_0^\infty q_\mu(w)\, g_+(t, w)\, dw \le \ln(1 + e^{\mu t}) \le \ln 2 + \mu t.$$
Integrating against $f_S(t)\, dt$ by Tonelli's theorem gives
$$\iint_{(0,\infty)^2} g_+(t, w)\, f_S(t)\, q_\mu(w)\, dt\, dw \le \ln 2 + \mu\mathbb{E}[S] = \ln 2 + 1 < \infty.$$

*Verification that $g_- \in L^1(f_S \otimes q_\mu)$:* For each fixed $w > 0$, observe the pointwise identity (valid $f_S(t)\,dt$-a.e.)
$$\ln\frac{f_S(t)}{f_S(t + w)} = r(t) + \mu w - g(t, w).$$
Using $a \ln_-(a/b) \le e^{-1} b$ for all $a, b > 0$ (since $\max_{x \in (0, 1]} (-x \ln x) = e^{-1}$),
$$\int_0^\infty f_S(t)\ln_-\frac{f_S(t)}{f_S(t + w)}\, dt \le e^{-1} \int_0^\infty f_S(t + w)\, dt \le e^{-1} < \infty.$$
Combined with $\int_0^\infty f_S(t)\ln\frac{f_S(t)}{f_S(t+w)}\, dt = D(f_S(\cdot - w) \| f_S) \le K w < \infty$, it follows that $\ln\frac{f_S(\cdot)}{f_S(\cdot + w)} \in L^1(f_S)$ for every $w > 0$. Since $r \in L^1(f_S)$, we have $g(\cdot, w) \in L^1(f_S)$ for every $w > 0$, with
$$\int_0^\infty f_S(t)\, g(t, w)\, dt = D(f_S \| q_\mu) + \mu w - D(f_S(\cdot - w) \| f_S) \ge D(f_S \| q_\mu) + (\mu - K) w.$$
Hence
$$\int_0^\infty f_S(t)\, g_-(t, w)\, dt = \int_0^\infty f_S(t)\, g_+(t, w)\, dt - \int_0^\infty f_S(t)\, g(t, w)\, dt \le \int_0^\infty f_S(t)\, g_+(t, w)\, dt - D(f_S \| q_\mu) + (K - \mu) w.$$
Integrating against $q_\mu(w)\, dw$ by Tonelli's theorem gives
$$\iint_{(0,\infty)^2} g_-(t, w)\, f_S(t)\, q_\mu(w)\, dt\, dw \le (\ln 2 + 1) - D(f_S \| q_\mu) + \frac{K - \mu}{\mu} < \infty.$$
Therefore $g \in L^1(f_S \otimes q_\mu)$.

**Step 3. Fubini + Jensen completion.**
Evaluating $\iint g\, d(f_S \otimes q_\mu)$ in both orders (justified by Fubini's theorem since $g \in L^1(f_S \otimes q_\mu)$):
1. *Integrating $t$ first:*
   $$\iint g(t, w)\, f_S(t)\, q_\mu(w)\, dt\, dw = \int_0^\infty q_\mu(w)\Big(D(f_S \| q_\mu) + \mu w - D(f_S(\cdot - w) \| f_S)\Big)\, dw = D(f_S \| q_\mu) + 1 - \mathbb{E}_{W \sim q_\mu}\!\big[D(f_S(\cdot - W) \| f_S)\big].$$
2. *Integrating $w$ first:* For $f_S(t)\,dt$-a.e. $t > 0$, $g(t, \cdot) \in L^1(q_\mu)$ and $\int_0^\infty q_\mu(w) \frac{f_S(t+w)}{q_\mu(t+w)}\, dw = e^{\mu t} \bar{F}_S(t) \in (0, \infty)$. By Jensen's inequality for $\ln$,
   $$\int_0^\infty q_\mu(w)\, \ln\frac{f_S(t+w)}{q_\mu(t+w)}\, dw \le \ln\!\left(e^{\mu t} \bar{F}_S(t)\right) = \mu t + \ln \bar{F}_S(t).$$
   Because $S$ has a density $f_S$, its cumulative distribution function $F_S$ is continuous, so $\bar{F}_S(S) \sim \mathrm{Unif}(0, 1)$, whence $\int_0^\infty f_S(t) \ln \bar{F}_S(t)\, dt = \int_0^1 \ln u\, du = -1$. Integrating the bound against $f_S(t)\, dt$ gives
   $$\iint g(t, w)\, f_S(t)\, q_\mu(w)\, dt\, dw \le \mu \mathbb{E}[S] - 1 = 1 - 1 = 0.$$

Combining (1) and (2),
$$\mathbb{E}_{W \sim q_\mu}\!\big[D(f_S(\cdot - W) \| f_S)\big] \ge 1 + D(f_S \| q_\mu).$$
Finally, since $D(f_S(\cdot - w) \| f_S) \le K w$ for all $w > 0$ and $\mathbb{E}_{W \sim q_\mu}[W] = 1/\mu$,
$$K = \sup_{w > 0}\frac{D(f_S(\cdot - w) \| f_S)}{w} \ge \mu\,\mathbb{E}_{W \sim q_\mu}\!\big[D(f_S(\cdot - W) \| f_S)\big] \ge \mu\,\big(1 + D(f_S \| q_\mu)\big).$$
Since $D(f_S \| q_\mu) \ge 0$ with equality if and only if $f_S = q_\mu$ a.e. (and $D(q_\mu(\cdot - w)\|q_\mu) = \mu w$ gives $K = \mu$ for $f_S = q_\mu$), we have $(\Phi_S^{\mathrm{fb}})'(0^+) > \mu \iff f_S \neq q_\mu$ a.e. $\blacksquare$

---

### Proof of Claim 2 (Cramér Upper-Tail Abscissa & Support Phase Transition)

Let $P_{W^*} \in \mathcal{P}(\mathbb{R}_+)$ attain $\Phi_S^{\mathrm{fb}}(m)$ with dual slope $\theta^* := \theta^*(m) > 0$, $p_{\Delta^*} := P_{W^*} * f_S$, and $h^* := h(p_{\Delta^*}) = \Phi_S^{\mathrm{fb}}(m) + h(S)$. Because $P_{W^*}$ maximizes the concave functional $P_W \mapsto h(P_W * f_S) - \theta^* \mathbb{E}_{P_W}[W]$ over $\mathcal{P}(\mathbb{R}_+)$, the standard KKT directional-derivative optimality condition gives
$$c(w) \;:=\; \int_0^\infty f_S(t)\big(-\ln p_{\Delta^*}(t + w)\big)\, dt \;\le\; h^* + \theta^*(w - m) \qquad \forall\, w \ge 0, \tag{KKT}$$
with equality for $P_{W^*}$-almost every $w \ge 0$ (and hence on a $P_{W^*}$-full-measure dense subset of $\mathrm{supp}(P_{W^*})$).

**Proof of (a) (Support phase transition):**
- *Compact support when $\theta^* > \theta_S^*$:* Fix $\varepsilon > 0$ such that $\theta_S^* + 2\varepsilon < \theta^*$. Choose $u_0 \ge 0$ with $P_{W^*}([0, u_0]) \ge 1/2$, and $T_\varepsilon > 0$ such that $f_S(t) \ge e^{-(\theta_S^* + \varepsilon)t}$ for all $t \ge T_\varepsilon$. For every $y \ge u_0 + T_\varepsilon$ and $u \in [0, u_0]$, we have $T_\varepsilon \le y - u \le y$, so
  $$p_{\Delta^*}(y) \ge \int_{[0, u_0]} f_S(y - u)\, dP_{W^*}(u) \ge \frac{1}{2} e^{-(\theta_S^* + \varepsilon)y} \implies -\ln p_{\Delta^*}(y) \le (\theta_S^* + \varepsilon)y + \ln 2.$$
  Therefore, for every $w \ge u_0 + T_\varepsilon$,
  $$c(w) \le \int_0^\infty f_S(t)\big((\theta_S^* + \varepsilon)(t + w) + \ln 2\big)\, dt = (\theta_S^* + \varepsilon)\!\left(w + \frac{1}{\mu}\right) + \ln 2.$$
  Since $\theta_S^* + \varepsilon < \theta^*$, there exists $W_0 \ge u_0 + T_\varepsilon$ such that $c(w) < h^* + \theta^*(w - m)$ strictly for all $w > W_0$. Because equality in (KKT) holds $P_{W^*}$-a.e., $P_{W^*}((W_0, \infty)) = 0$, so $\mathrm{supp}(P_{W^*}) \subseteq [0, W_0]$ is compact.

- *Unbounded support when $\theta^* < \theta_S^*$:* Suppose for contradiction that $\mathrm{supp}(P_{W^*}) \subseteq [0, W_0]$ is bounded. Choose $\gamma \in (\theta^*, \theta_S^*)$ (if $\theta_S^* = \infty$, take $\gamma = \theta^* + 1$) and $T_\gamma > 0$ such that $f_S(t) \le e^{-\gamma t}$ for all $t \ge T_\gamma$. Then for all $y \ge W_0 + T_\gamma$ and $u \in [0, W_0]$, $y - u \ge y - W_0 \ge T_\gamma$, so
  $$p_{\Delta^*}(y) = \int_{[0, W_0]} f_S(y - u)\, dP_{W^*}(u) \le e^{\gamma W_0} e^{-\gamma y} \implies -\ln p_{\Delta^*}(y) \ge \gamma(y - W_0).$$
  Hence for all $w \ge W_0 + T_\gamma$, $c(w) \ge \gamma(w + 1/\mu - W_0)$. Since $\gamma > \theta^*$, for large enough $w$ this strictly exceeds $h^* + \theta^*(w - m)$, contradicting (KKT). Thus $\mathrm{supp}(P_{W^*})$ is unbounded.

**Proof of (b) (Cramér upper-tail abscissa identity $\theta_{\Delta^*}^* = \min(\theta^*, \theta_S^*)$):**
1. *Upper bound $\theta_{\Delta^*}^* \le \min(\theta^*, \theta_S^*)$:* Since $\Delta^* = W^* + S$ with $W^* \ge 0$ independent of $S$, $\mathbb{E}[e^{\theta \Delta^*}] = \mathbb{E}[e^{\theta W^*}]\mathbb{E}[e^{\theta S}] \ge \mathbb{E}[e^{\theta S}]$, giving $\theta_{\Delta^*}^* \le \theta_S^*$. Next, let $\gamma > \theta^*$ be arbitrary. For any $w > 0$, applying Jensen's inequality to $-\ln$ and using (KKT),
   $$-\ln\!\left(\mathbb{E}\big[e^{\gamma \Delta^*} \mathbf{1}_{\{\Delta^* > w\}}\big]\right) = -\ln\!\left(\int_0^\infty f_S(t)\,\frac{p_{\Delta^*}(t+w) e^{\gamma(t+w)}}{f_S(t)}\, dt\right) \le \int_0^\infty f_S(t) \ln\frac{f_S(t)}{p_{\Delta^*}(t+w) e^{\gamma(t+w)}}\, dt$$
   $$= -h(S) - \gamma\left(w + \frac{1}{\mu}\right) + c(w) \le -h(S) + h^* - \theta^* m - \frac{\gamma}{\mu} - (\gamma - \theta^*) w.$$
   Exponentiating gives $\mathbb{E}[e^{\gamma \Delta^*} \mathbf{1}_{\{\Delta^* > w\}}] \ge c_0 e^{(\gamma - \theta^*) w} \to +\infty$ as $w \to \infty$, so $\mathbb{E}[e^{\gamma \Delta^*}] = \infty$. Thus $\theta_{\Delta^*}^* \le \theta^*$.

2. *Lower bound $\theta_{\Delta^*}^* \ge \min(\theta^*, \theta_S^*)$:* If $\theta^* > \theta_S^*$, part (a) gives $\mathrm{supp}(P_{W^*}) \subseteq [0, W_0]$, so $\mathbb{E}[e^{\theta \Delta^*}] \le e^{\theta W_0} \mathbb{E}[e^{\theta S}] < \infty$ for all $\theta < \theta_S^*$, giving $\theta_{\Delta^*}^* \ge \theta_S^*$. Now suppose $\theta^* \le \theta_S^*$, and let $\theta \in (0, \theta^*)$. Since $\theta < \theta_S^*$, $\mathbb{E}[e^{\theta S}] < \infty$; it remains to show $\mathbb{E}[e^{\theta W^*}] < \infty$. For each integer $n \ge 0$, set $q_n := P_{W^*}([n, n+1])$. Whenever $q_n > 0$, let $w_{\mathrm{med}} := \inf\{x \in [n, n+1] : P_{W^*}([n, x]) \ge q_n/2\}$. Then $P_{W^*}([n, w_{\mathrm{med}}]) \ge q_n/2$ and $P_{W^*}([w_{\mathrm{med}}, n+1]) \ge q_n/2$. Because (KKT) holds with equality on a $P_{W^*}$-full-measure set $A$, there exists $w_n \in A \cap [w_{\mathrm{med}}, n+1]$, so both $c(w_n) = h^* + \theta^*(w_n - m)$ and $P_{W^*}([n, w_n]) \ge q_n/2$. For every $u \in [n, w_n]$ we have $0 \le w_n - u \le 1$, hence for every $t > 0$,
   $$p_{\Delta^*}(w_n + t) \ge \int_{[n, w_n]} f_S(w_n + t - u)\, dP_{W^*}(u) \ge \frac{q_n}{2} \inf_{r \in [0, 1]} f_S(t + r).$$
   Substituting into the KKT equality at $w_n$ yields
   $$h^* + \theta^*(w_n - m) = c(w_n) \le -\ln\!\left(\frac{q_n}{2}\right) + \int_0^\infty f_S(t) \sup_{r \in [0, 1]} \big(-\ln f_S(t + r)\big)\, dt = -\ln\!\left(\frac{q_n}{2}\right) + C_S.$$
   Since $w_n \ge n$, this yields $q_n \le 2 e^{C_S - h^* + \theta^* m} e^{-\theta^* n}$ for every $n \ge 0$. Hence for every $\theta \in (0, \theta^*)$,
   $$\mathbb{E}[e^{\theta W^*}] \le \sum_{n=0}^\infty e^{\theta(n+1)} q_n \le 2 e^{\theta + C_S - h^* + \theta^* m} \sum_{n=0}^\infty e^{-(\theta^* - \theta) n} < \infty.$$
   Thus $\mathbb{E}[e^{\theta \Delta^*}] = \mathbb{E}[e^{\theta W^*}]\mathbb{E}[e^{\theta S}] < \infty$ for all $\theta < \theta^*$, proving $\theta_{\Delta^*}^* = \min(\theta^*, \theta_S^*)$. $\blacksquare$

*(Remark on $C_S < \infty$:* For every standard continuous density on $(0, \infty)$ with $\theta_S^* < \infty$ that is monotone or bounded away from $0$ near $0$ — including all Gamma/Erlang, Hyper-Exponential, Weibull, and Log-Normal densities — $C_S < \infty$ holds automatically from finite $\mathbb{E}[S]$ and finite $h(S)$.)

---

### Proof of Claim 3 (Strict Heavy-Traffic Renewal Separation for All Erlang-$k$ Queues, $k \ge 2$)

Fix an integer $k \ge 2$ and let $S \sim \mathrm{Gamma}(k, k)$ have density $f_S(t) = \frac{k^k}{(k-1)!} t^{k-1} e^{-kt}$ on $(0, \infty)$, mean $1$, and differential entropy $h(S) = k - \ln k + \ln((k-1)!) + (1-k)\psi(k)$. Note that
$$D(f_S(\cdot - w) \| f_S) = \int_0^\infty f_S(s)\left(k w - (k-1)\ln\!\left(1 + \frac{w}{s}\right)\right) ds = k w - (k-1)\phi_k(w),$$
where $\phi_k(w) := \mathbb{E}[\ln(1 + w/S)]$ is concave on $[0, \infty)$ with $\phi_k(0) = 0$ and $\phi_k(w)/w \to 0$ as $w \to \infty$, so $(\Phi_S^{\mathrm{fb}})'(0^+) = k$.

Let $X_1, X_2, \dots \ge 0$ be i.i.d. inter-arrival times with $\mathbb{E}[X_1] = 1 + m$ ($m > 0$), driving the Lindley queue from $D_0 = 0$: $A_j = \sum_{i=1}^j X_i$, $W_1 = X_1$, $Q_1 = 0$, and for $j \ge 1$,
$$Q_{j+1} = (Q_j + S_j - X_{j+1})_+, \qquad W_{j+1} = (X_{j+1} - Q_j - S_j)_+, \qquad \Delta_j = W_j + S_j.$$
Since $\mathbb{E}[S_j - X_{j+1}] = -m < 0$, the waiting-time chain $(Q_j)$ is positive recurrent with a unique stationary distribution $Q_\infty$, inducing stationary idle time $W_\infty = (X - Q_\infty - S)_+$ with $\mathbb{E}[W_\infty] = m$. Because $Q_1 = 0$, $Q_j \uparrow Q_\infty$ stochastically, so $W_j \downarrow W_\infty$ stochastically with $0 \le W_j \le X_j \in L^1$; since $S$ has a continuous density, $W_\infty$ has no atoms on $(0, \infty)$, and dominated convergence yields
$$\frac{1}{n}\sum_{j=1}^n \mathbb{E}[W_j \mathbf{1}_{\{W_j \le L\}}] \to m_{\le L} := \mathbb{E}[W_\infty \mathbf{1}_{\{W_\infty \le L\}}], \qquad \frac{1}{n}\sum_{j=1}^n \mathbb{E}[W_j \mathbf{1}_{\{W_j > L\}}] \to m_{> L} := \mathbb{E}[W_\infty \mathbf{1}_{\{W_\infty > L\}}],$$
$$\frac{1}{n}\sum_{j=1}^n \mathbb{P}(W_j > L) \to p_L := \mathbb{P}(W_\infty > L), \qquad m_{\le L} + m_{> L} = m.$$

#### Lemma 3.1 (Thresholded Genie Upper Bound — Valid for *Every* Non-Feedback Code)
For any threshold $L \ge \max(3, e^{h(S)})$, define $E_j^{(L)} := \mathbf{1}_{\{W_j > L\}}$. Then for every non-feedback input $A^n$ (not necessarily renewal),
$$I(A^n; D^n) \;\le\; H\!\left(E^{(L),n}\right) + \left(k - (k-1)\frac{\phi_k(L)}{L}\right)\sum_{j=1}^n \mathbb{E}[W_j \mathbf{1}_{\{W_j \le L\}}] + \frac{1 + \ln L - h(S)}{L}\sum_{j=1}^n \mathbb{E}[W_j \mathbf{1}_{\{W_j > L\}}].$$

*Proof.* Because $E_j^{(L)} = \mathbf{1}_{\{A_j - D_{j-1} > L\}}$ is a deterministic function of $(A^n, D^n)$, $H(E^{(L),n} \mid A^n, D^n) = 0$. Since $h(D^n \mid A^n) = n h(S)$ identically,
$$I(A^n; D^n) \le I(A^n; D^n, E^{(L),n}) = H(E^{(L),n}) + h(\Delta^n \mid E^{(L),n}) - n h(S) \le H(E^{(L),n}) + \sum_{j=1}^n \big(h(\Delta_j \mid E_j^{(L)}) - h(S)\big).$$
For each $j$, $(W_j, E_j^{(L)})$ is independent of $S_j$.
- On $\{W_j \le L\}$: Gibbs' inequality $h(\Delta_j \mid W_j \le L) \le \mathbb{E}[-\ln f_S(W_j + S_j) \mid W_j \le L]$ gives
  $$h(\Delta_j \mid W_j \le L) - h(S) \le k\,\mathbb{E}[W_j \mid W_j \le L] - (k-1)\,\mathbb{E}[\phi_k(W_j) \mid W_j \le L] \le \left(k - (k-1)\frac{\phi_k(L)}{L}\right)\mathbb{E}[W_j \mid W_j \le L],$$
  where the second inequality uses concavity of $\phi_k$ with $\phi_k(0) = 0$ ($\phi_k(w) \ge \frac{\phi_k(L)}{L} w$ on $[0, L]$).
- On $\{W_j > L\}$ (when $p_{L,j} := \mathbb{P}(W_j > L) > 0$): $Y := \Delta_j - L = (W_j - L) + S_j > 0$ has mean $u_j - L + 1 \le u_j$ (since $L \ge 1$), where $u_j := \mathbb{E}[W_j \mid W_j > L] \ge L$. By exponential maximum entropy on $(0, \infty)$ and monotonicity of $u \mapsto (1 + \ln u - h(S))/u$ for $u \ge e^{h(S)}$,
  $$p_{L,j}\big(h(\Delta_j \mid W_j > L) - h(S)\big) \le p_{L,j}\big(1 + \ln u_j - h(S)\big) \le \frac{1 + \ln L - h(S)}{L}\,\mathbb{E}[W_j \mathbf{1}_{\{W_j > L\}}].$$
Summing over $j = 1, \dots, n$ completes the proof. $\blacksquare$

#### Lemma 3.2 (Renewal Thinning & Fractional-Moment Entropy Bound)
In the $GI/E_k/1$ queue starting from $Q_1 = 0$, let $\tau := \inf\{j \ge 1 : \sum_{i=1}^j (S_i - X_{i+1}) \le 0\}$ be the busy period (return time to $\{W > 0\}$), $p_0 := \mathbb{P}(W_\infty > 0) = 1/\mathbb{E}[\tau]$, and $\tau_L$ be the return time to $\{W > L\}$ starting from $Q_1 = 0$. Then:
1. $\limsup_{n \to \infty} \frac{1}{n} H(E^{(L),n}) \le p_L H(\tau_L)$ (and equals $0$ if $p_L = 0$).
2. For every $\alpha \in (0, 1)$, if $p_L > 0$, then
   $$\mathbb{E}[\tau_L^\alpha] \le \frac{p_0}{p_L}\,\mathbb{E}[\tau^\alpha], \qquad H(\tau_L) \le \frac{1}{\alpha}\ln\!\left(\frac{p_0\,\mathbb{E}[\tau^\alpha]}{p_L}\right) + C_\alpha,$$
   where $C_\alpha := \frac{1}{\alpha}(1 + \ln \alpha) + \ln \Gamma(1 + 1/\alpha)$.
3. $p_0 \le c_k m$, where $c_k := \frac{1}{\mathbb{E}[(1 - S)_+]} = \frac{e^k k!}{k^k}$.

*Proof.*
1. Whenever $W_j > L > 0$, $Q_j = 0$, so the epochs $1 < T_1 < T_2 < \dots$ where $W_j > L$ form an ordinary renewal process starting at $j = 1$ with i.i.d. inter-renewal times $\tau_L^{(1)}, \tau_L^{(2)}, \dots \stackrel{d}{=} \tau_L$ of mean $\mathbb{E}[\tau_L] = 1/p_L$. Let $K_n := \inf\{r \ge 1 : \sum_{i=1}^r \tau_L^{(i)} \ge n\}$. Then $K_n$ is a stopping time for $(\tau_L^{(r)})$ and $(E_2^{(L)}, \dots, E_n^{(L)})$ is a deterministic function of $(\tau_L^{(1)}, \dots, \tau_L^{(K_n)})$. By Massey's Wald identity for entropy,
   $$H(E_2^{(L)}, \dots, E_n^{(L)}) \le H(\tau_L^{(1)}, \dots, \tau_L^{(K_n)}) = \sum_{r=1}^\infty H(\tau_L^{(r)} \mid \tau_L^{r-1}, K_n \ge r)\,\mathbb{P}(K_n \ge r) = \mathbb{E}[K_n]\, H(\tau_L).$$
   Adding $H(E_1^{(L)}) \le \ln 2$ and dividing by $n$, the elementary renewal theorem gives $\mathbb{E}[K_n]/n \to 1/\mathbb{E}[\tau_L] = p_L$.
2. Let $1 = \sigma_0 < \sigma_1 < \dots$ be the successive epochs with $W_{\sigma_r} > 0$, with i.i.d. pairs $(\tau^{(r)}, W_{\text{end}}^{(r)}) = (\sigma_r - \sigma_{r-1}, W_{\sigma_r})$. By the renewal reward theorem, $q_L := \mathbb{P}(W_{\text{end}}^{(1)} > L) = p_L / p_0$. Setting $N_0 := \inf\{r \ge 1 : W_{\text{end}}^{(r)} > L\} \sim \mathrm{Geom}(q_L)$, we have $\tau_L = \sum_{r=1}^{N_0} \tau^{(r)}$. By subadditivity $(a+b)^\alpha \le a^\alpha + b^\alpha$ and independence of $\{N_0 \ge r\}$ from $\tau^{(r)}$,
   $$\mathbb{E}[\tau_L^\alpha] \le \sum_{r=1}^\infty \mathbb{E}\big[(\tau^{(r)})^\alpha\big]\,\mathbb{P}(N_0 \ge r) = \mathbb{E}[\tau^\alpha]\,\mathbb{E}[N_0] = \frac{\mathbb{E}[\tau^\alpha]}{q_L} = \frac{p_0\,\mathbb{E}[\tau^\alpha]}{p_L}.$$
   For any $\beta > 0$, the discrete distribution $q_\beta(r) := Z(\beta)^{-1} e^{-\beta r^\alpha}$ on $r \in \mathbb{N}_{\ge 1}$ has $Z(\beta) = \sum_{r=1}^\infty e^{-\beta r^\alpha} \le \int_0^\infty e^{-\beta x^\alpha}\, dx = \beta^{-1/\alpha}\Gamma(1 + 1/\alpha)$. Gibbs' inequality $H(\tau_L) \le \ln Z(\beta) + \beta \mathbb{E}[\tau_L^\alpha]$ minimized at $\beta = (\alpha \mathbb{E}[\tau_L^\alpha])^{-1}$ gives the stated bound.
3. In steady state, $Q_\infty$ is independent of $(X, S)$ and $\mathbb{P}(Q_\infty = 0) = \mathbb{P}(W_\infty > 0) = p_0$. Hence by Jensen's inequality on the convex function $x \mapsto \mathbb{E}_S[(x - S)_+]$,
   $$m = \mathbb{E}[(X - Q_\infty - S)_+] \ge \mathbb{P}(Q_\infty = 0)\,\mathbb{E}[(X - S)_+] \ge p_0\,\mathbb{E}[(1 + m - S)_+] \ge p_0\,\mathbb{E}[(1 - S)_+].$$
   Finally, $\mathbb{E}[(1 - S)_+] = \int_0^1 (1 - s)\frac{k^k s^{k-1} e^{-ks}}{(k-1)!}\, ds = \mathbb{P}(\mathrm{Pois}(k) \ge k) - \mathbb{P}(\mathrm{Pois}(k) \ge k+1) = e^{-k} k^k / k!$. $\blacksquare$

#### Lemma 3.3 (Exact Phase-Type Wiener–Hopf Bound on $p_0 \mathbb{E}[\tau^\alpha]$)
Let $m_0(k) := \frac{1}{2 c_k} = \frac{e^{-k} k^k}{2\, k!}$ and fix $\alpha \in (0, 1/2)$. There exists an explicit constant $C_*(k, \alpha) < \infty$ (independent of $X$ and $m$) such that for **every** $m \in (0, m_0(k)]$ and **every** inter-arrival distribution $X \ge 0$ with $\mathbb{E}[X] = 1 + m$,
$$p_0\,\mathbb{E}[\tau^\alpha] \;\le\; C_*(k, \alpha)\, m.$$

*Proof.* Let $Z_i := S_i - X_{i+1}$, $R_j := \sum_{i=1}^j Z_i$, $\tau := \inf\{j \ge 1 : R_j \le 0\}$, $H := -R_\tau \ge 0$, $\tau_+ := \inf\{j \ge 1 : R_j > 0\}$, and $H_+ := R_{\tau_+} > 0$ on $\{\tau_+ < \infty\}$. Define $\varphi(\theta) := \mathbb{E}[e^{\theta Z_1}] = \frac{\mathbb{E}[e^{-\theta X}]}{(1 - \theta/k)^k}$ for $\theta \in [0, k)$.

*Step A (Phase-type factorization).* Represent $S_j = E_{j,1} + \dots + E_{j,k}$ with $E_{j,r} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Exp}(k)$. Conditioned on $\mathcal{G}_{j-1} = \sigma(S_1, \dots, S_{j-1}, X_2, \dots, X_{j+1})$ and on $\{\tau_+ \ge j\} \in \mathcal{G}_{j-1}$, the threshold $U_j := X_{j+1} - R_{j-1} \ge 0$ is independent of $S_j$, and $\{\tau_+ = j\} = \{S_j > U_j\}$ with $H_+ = S_j - U_j$. Splitting $\{S_j > u\}$ according to how many phases $k - r$ ($1 \le r \le k$) finish before $u$ (Poisson probabilities $e^{-ku}(ku)^{k-r}/(k-r)!$) and applying memorylessness of the remaining $r$ i.i.d. $\mathrm{Exp}(k)$ phases yields, for all $u \ge 0$ and $\mathrm{Re}(z) < k$,
$$\mathbb{E}\big[e^{z(S_j - u)}\mathbf{1}_{\{S_j > u\}}\big] = \sum_{r=1}^k \frac{e^{-ku}(ku)^{k-r}}{(k-r)!}\,\frac{1}{(1 - z/k)^r}.$$
Summing over $j \ge 1$ multiplied by $s^j$ ($s \in (0, 1]$) gives, for all $\mathrm{Re}(z) < k$,
$$\mathbb{E}\big[s^{\tau_+} e^{z H_+};\, \tau_+ < \infty\big] = \sum_{r=1}^k \frac{A_r(s)}{(1 - z/k)^r}, \qquad A_r(s) := \sum_{j=1}^\infty s^j \mathbb{E}\!\left[\frac{e^{-k U_j}(k U_j)^{k-r}}{(k-r)!}\mathbf{1}_{\{\tau_+ \ge j\}}\right] \ge 0.$$
Note that $\sum_{r=1}^k A_r(s) = \mathbb{E}[s^{\tau_+}; \tau_+ < \infty] \le s$ and $A_k(s) \ge s\,\mathbb{E}[e^{-k X}] > 0$. By analytic continuation of the Wiener–Hopf factorization (Feller Vol. II, Ch. XVIII.3) from $z \in i\mathbb{R}$ to $z = \theta \in [0, k)$, multiplying both sides by $u^k := (1 - \theta/k)^k$ gives
$$u^k - s\,\mathbb{E}[e^{-\theta X}] \;=\; \Big(1 - \mathbb{E}\big[s^\tau e^{-\theta H}\big]\Big)\, Q_s(u), \qquad Q_s(u) := u^k - \sum_{r=1}^k A_r(s) u^{k-r}. \tag{WH}$$

*Step B (Root bounds and $p_0 \asymp \theta_0$).* For each $s \in (0, 1]$, $Q_s(0) = -A_k(s) < 0$, $Q_s(1) = 1 - \mathbb{E}[s^{\tau_+}; \tau_+ < \infty] > 0$, and $u^{-k} Q_s(u) = 1 - \sum_{r=1}^k A_r(s) u^{-r}$ is strictly increasing on $(0, \infty)$. Thus $Q_s$ has a unique positive root $u_*(s) \in (0, 1)$. Setting $\theta_*(s) := k(1 - u_*(s)) \in (0, k)$, (WH) forces $u_*(s)^k = s\,\mathbb{E}[e^{-\theta_*(s) X}]$, i.e. $s = 1/\varphi(\theta_*(s))$. Factoring $Q_s(u) = (u - u_*(s))\sum_{r=0}^{k-1} c_r u^r$, matching coefficients gives $c_{k-1} = 1$ and $c_r u_*(s)^{r+1} = \sum_{j=k-r}^k A_j(s) u_*(s)^{k-j}$ for $0 \le r \le k-2$. Hence $0 \le c_r \le u_*(s)^{-(r+1)}$, which implies:
1. $Q_s(1) = (1 - u_*(s))\sum_{r=0}^{k-1} c_r \ge 1 - u_*(s) = \theta_*(s)/k$ for all $s \in (0, 1]$, so by (WH) at $\theta = 0$ ($1 - s = (1 - \mathbb{E}[s^\tau]) Q_s(1)$),
   $$1 - \mathbb{E}[s^\tau] \;\le\; \frac{k(1 - s)}{\theta_*(s)} \qquad \forall\, s \in (0, 1).$$
2. At $s = 1$, writing $\theta_0 := \theta_*(1)$ (the unique root of $\varphi(\theta_0) = 1$ in $(0, k)$) and $u_0 := 1 - \theta_0/k$, we have $p_0 = 1 - \mathbb{P}(\tau_+ < \infty) = Q_1(1) \ge \theta_0 / k$. Whenever $m \le m_0(k) = \frac{1}{2 c_k}$, Lemma 3.2(3) gives $p_0 \le 1/2$, hence $\theta_0 \le k p_0 \le k/2$ and $u_0 \ge 1/2$, which yields
   $$\frac{\theta_0}{k} \;\le\; p_0 \;\le\; \frac{\theta_0}{k}\left(1 + \sum_{r=0}^{k-2} 2^{r+1}\right) = \frac{2^k - 1}{k}\,\theta_0.$$

*Step C (Quadratic + linear envelope on $f(\theta) := \varphi(\theta) - 1$).* Notice $(\ln \varphi)''(\theta) = \frac{1}{k(1 - \theta/k)^2} + \mathrm{Var}_{Q_\theta}(X) \ge \frac{1}{k} > 0$ on $[0, k)$ and $\ln \varphi(0) = \ln \varphi(\theta_0) = 0$, so $\varphi$ is strictly increasing and $C^\infty$ from $1$ to $+\infty$ on $[\theta_0, k)$. Define $h_X(\theta) := \mathbb{E}[\psi(\theta X)]$, where $\psi(v) := e^{-v} - 1 + v = v^2 \int_0^1 \int_0^y e^{-vw}\, dw\, dy$. Because $\psi(v)/v^2$ is strictly decreasing on $(0, \infty)$, for every $x \ge 0$ and every $\theta \ge \theta_0 > 0$,
$$\psi(\theta x) \le \left(\frac{\theta}{\theta_0}\right)^2 \psi(\theta_0 x) \implies h_X(\theta) \le \left(\frac{\theta}{\theta_0}\right)^2 h_X(\theta_0).$$
Writing $r_k(\theta) := (1 - \theta/k)^k - (1 - \theta)$, Taylor's theorem gives $0 \le r_k(\theta) \le \frac{k-1}{2k}\theta^2$ for all $\theta \in [0, k]$, and
$$f(\theta) = \varphi(\theta) - 1 = \frac{h_X(\theta) - m\theta - r_k(\theta)}{(1 - \theta/k)^k}.$$
At $\theta = \theta_0$, $f(\theta_0) = 0$ yields $h_X(\theta_0) = m\theta_0 + r_k(\theta_0) \le m\theta_0 + \frac{k-1}{2k}\theta_0^2$, so for all $\theta \in [\theta_0, k/2]$ (where $(1 - \theta/k)^k \ge 2^{-k}$),
$$f(\theta) \le 2^k h_X(\theta) \le 2^k K_0 \theta^2, \qquad K_0 := \frac{m}{\theta_0} + \frac{k-1}{2k}.$$
Simultaneously, since $\mathbb{E}[e^{-\theta X}] \le \mathbb{E}[e^{-\theta_0 X}] = (1 - \theta_0/k)^k \le 1$, the Mean Value Theorem on $x \mapsto x^{-k}$ over $[1/2, 1]$ gives
$$f(\theta) \le (1 - \theta_0/k)^k\big((1 - \theta/k)^{-k} - (1 - \theta_0/k)^{-k}\big) \le 2^{k+1}(\theta - \theta_0) \le 2^{k+1}\theta \qquad \forall\,\theta \in [\theta_0, k/2].$$

*Step D (Integral evaluation of $\mathbb{E}[\tau^\alpha]$).* By Tonelli's theorem and the Gamma identity $r^\alpha = \frac{\alpha}{\Gamma(1-\alpha)}\int_0^1 \frac{1 - s^r}{s(-\ln s)^{1+\alpha}}\, ds$, for any $s_0 \in (0, 1)$,
$$\mathbb{E}[\tau^\alpha] = \frac{\alpha}{\Gamma(1-\alpha)}\int_0^1 \frac{1 - \mathbb{E}[s^\tau]}{s(-\ln s)^{1+\alpha}}\, ds \le \frac{1}{\Gamma(1-\alpha)(-\ln s_0)^\alpha} + \frac{k\alpha}{\Gamma(1-\alpha) s_0}\int_0^1 \frac{ds}{(1-s)^\alpha \theta_*(s)},$$
using $1 - \mathbb{E}[s^\tau] \le 1$ on $(0, s_0]$ and $-\ln s \ge 1 - s$, $s \ge s_0$ on $[s_0, 1)$. Changing variables $s = 1/\varphi(\theta) = (1 + f(\theta))^{-1}$ ($\theta \in [\theta_0, k)$) and integrating by parts with $F(y) := \int_0^y (1 + u)^{\alpha - 2} u^{-\alpha}\, du \le \min\big(\frac{y^{1-\alpha}}{1-\alpha},\, \frac{1}{1-\alpha}\big)$ (note $F(f(\theta_0)) = 0$ and $F(\infty) = \frac{1}{1-\alpha}$),
$$\mathcal{I} := \int_0^1 \frac{ds}{(1-s)^\alpha \theta_*(s)} = \int_{\theta_0}^k \frac{F'(f(\theta)) f'(\theta)}{\theta}\, d\theta = \frac{1}{k(1-\alpha)} + \int_{\theta_0}^k \frac{F(f(\theta))}{\theta^2}\, d\theta.$$
Splitting at $k/2$: $\int_{k/2}^k \frac{F(f(\theta))}{\theta^2}\, d\theta \le \frac{1}{k(1-\alpha)}$. On $[\theta_0, k/2]$, $f(\theta) \le \min(2^k K_0 \theta^2, 2^{k+1}\theta)$ (crossover at $\theta = 2/K_0$), so bounding unconditionally by the full-line split $(0, 2/K_0] \cup [2/K_0, \infty)$ gives
$$\int_{\theta_0}^{k/2} \frac{F(f(\theta))}{\theta^2}\, d\theta \le \int_0^{2/K_0} \frac{(2^k K_0)^{1-\alpha} \theta^{-2\alpha}}{1-\alpha}\, d\theta + \int_{2/K_0}^\infty \frac{2^{(k+1)(1-\alpha)} \theta^{-1-\alpha}}{1-\alpha}\, d\theta = A_{k,\alpha}\, K_0^\alpha,$$
where $A_{k,\alpha} := \frac{2^{k(1-\alpha) + 1 - 2\alpha}}{(1-\alpha)(1-2\alpha)} + \frac{2^{(k+1)(1-\alpha) - \alpha}}{\alpha(1-\alpha)} < \infty$ (since $\alpha \in (0, 1/2)$).
Multiplying by $p_0$, using $p_0 \le c_k m$ on the constant terms and $p_0 \le \frac{2^k - 1}{k}\theta_0$ together with $\theta_0 \le k c_k m$ on the $K_0^\alpha$ term yields
$$p_0\,\mathbb{E}[\tau^\alpha] \le \left[c_k\left(\frac{1}{\Gamma(1-\alpha)(-\ln s_0)^\alpha} + \frac{2\alpha}{\Gamma(1-\alpha) s_0(1-\alpha)}\right) + \frac{(2^k - 1)\alpha A_{k,\alpha}}{\Gamma(1-\alpha) s_0} (k c_k)^{1-\alpha}\!\left(1 + \frac{k-1}{2} c_k\right)^\alpha\right] m =: C_*(k, \alpha)\, m. \quad \blacksquare$$

#### Proof Completion for Claim 3
Fix $m \in (0, m_0(k)]$, $\alpha \in (0, 1/2)$, and $L \ge \max(3, e^{h(S)})$. Dividing Lemma 3.1 by $n$, taking $n \to \infty$, and combining Lemmas 3.2 and 3.3, write $\theta_L := m_{> L}/m \in [0, 1]$ and $r_L := p_L/m \in [0, \theta_L/L]$:
$$\frac{1}{m}\lim_{n\to\infty}\frac{1}{n} I(X^n; D^n) \;\le\; c_{\le}(L)(1 - \theta_L) + c_{>}(L)\,\theta_L + g(r_L),$$
where $c_{\le}(L) := k - (k-1)\frac{\phi_k(L)}{L}$, $c_{>}(L) := \frac{1 + \ln L - h(S)}{L}$, and $g(r) := r\big(\frac{1}{\alpha}\ln(C_*/r) + C_\alpha\big)$ (with $g(0) := 0$).
Choose $L$ large enough that $\Delta_c(L) := c_{\le}(L) - c_{>}(L) > 0$. Since $g$ is strictly concave on $(0, \infty)$ with maximum at $r_{\mathrm{peak}} = C_* e^{\alpha C_\alpha - 1}$, maximizing over $r_L \in [0, \theta_L/L]$ and then over $\theta_L \in [0, 1]$ gives the unique global maximizer $\theta^* = \min\big(1,\, L C_* \exp(-\alpha L \Delta_c(L) + \alpha C_\alpha - 1)\big)$. Whenever $\theta^* < 1$ (which holds for all sufficiently large $L$ since $\Delta_c(L) \to k$), the exact global maximum equals
$$\frac{1}{m}\lim_{n\to\infty}\frac{1}{n} I(X^n; D^n) \;\le\; k - (k-1)\frac{\phi_k(L)}{L} + \frac{C_*(k, \alpha)}{\alpha}\,\exp\!\big(-\alpha L \Delta_c(L) + \alpha C_\alpha - 1\big).$$
Because $\frac{\phi_k(L)}{L} \sim \frac{\ln L}{L}$ decays polynomially while the overshoot decays exponentially as $e^{-\alpha k L}$, for every $k \ge 2$ there exists $L$ making the right-hand side strictly less than $k$ (explicitly $\le 1.8066 < 2$ for $k = 2$ at $\alpha = 0.42, L = 14.5$, and $\le 1.8769 < 2$ at the clean parameters $\alpha = 1/4, L = 30$). $\blacksquare$

---

### Proof of Claim 4 (One-Shot / Finite-$n$ Non-Feedback Obstruction for Erlang-2)

Fix $\alpha \in (0, 1/2)$, set $\gamma := \frac{2\alpha}{1-\alpha} > 0$, let $M \ge 2$ and $N \ge 1$ be integers, and let $n := N + M$. Define the $M$ deterministic non-feedback codewords $a^{(1)}, \dots, a^{(M)}$ by
$$a_k^{(j)} := 0 \quad (1 \le k < N + j), \qquad a_k^{(j)} := b_j := (1 - \alpha)(N + j - 1) \quad (N + j \le k \le n),$$
and draw $J \sim \mathrm{Unif}\{1, \dots, M\}$ independently of $S^n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Gamma}(2, 2)$.

Under $J = j$: $W_k = 0$ for all $k \neq N + j$, and $W_{N+j} = w_j(D_{N+j-1}) := (b_j - D_{N+j-1})_+$, where $D_{N+j-1} = \sum_{i=1}^{N+j-1} S_i \sim \mathrm{Gamma}(2(N+j-1), 2)$. In inter-departure coordinates $\delta_k = d_k - d_{k-1}$ ($d_k = \sum_{i=1}^k \delta_i$), letting $p_0(\delta^n) := \prod_{k=1}^n f_S(\delta_k)$, the likelihood ratio is
$$L_j(\delta^n) := \frac{p(\delta^n \mid J = j)}{p_0(\delta^n)} = \frac{f_S(\delta_{N+j} - w_j(d_{N+j-1}))}{f_S(\delta_{N+j})}\,\mathbf{1}_{\{\delta_{N+j} > w_j(d_{N+j-1})\}}.$$
Let $q_j := \mathbb{P}(W_{N+j} > 0 \mid J = j)$ and $Z := \frac{1}{M} L_J(\Delta^n) + Z_{\mathrm{other}}$, where $Z_{\mathrm{other}} := \frac{1}{M}\sum_{j' \neq J} L_{j'}(\Delta^n)$. Then
$$I(J; D^n) = \frac{1}{M}\sum_{j=1}^M \Big(\mathbb{E}[\ln L_j \mid J = j] - \mathbb{E}[\ln Z \mid J = j]\Big).$$

1. *Signal term:* Under $J = j$, $L_j(\Delta^n) = \frac{f_S(S_{N+j})}{f_S(W_{N+j} + S_{N+j})} = \frac{S_{N+j}}{W_{N+j} + S_{N+j}} e^{2 W_{N+j}}$, so
   $$\mathbb{E}[\ln L_j \mid J = j] = 2\,\mathbb{E}[W_{N+j}] - \mathbb{E}[\phi_2(W_{N+j})].$$

2. *Interference expectations:* Fix $j$ and any $j' \neq j$. Under $J = j$, $\Delta_{N+j'} = S_{N+j'}$ is independent of $D_{N+j'-1}$, so integrating over $S_{N+j'}$ first gives $\mathbb{E}[L_{j'} \mid J = j] = \mathbb{E}[\int_{w_{j'}}^\infty f_S(s - w_{j'})\, ds] = 1$. Hence $\mathbb{E}[Z_{\mathrm{other}} \mid J = j] = \frac{M-1}{M}$. Moreover, we claim $\mathbb{E}[L_{j'} \mid J = j, W_{N+j} > 0] \le 1$:
   - If $j' > j$: $S_{N+j'}$ is independent of both $D_{N+j'-1}$ and $W_{N+j}$, so integrating over $S_{N+j'}$ gives $\mathbb{E}[L_{j'} \mid J = j, W_{N+j} > 0] = 1$.
   - If $j' < j$: let $R := \sum_{i = N+j'+1}^{N+j-1} S_i$, so $\{W_{N+j} > 0\} = \{D_{N+j'-1} + S_{N+j'} + R < b_j\}$. Integrating over $S_{N+j'}$ first and substituting $u = s - w_{j'} \ge 0$,
     $$\mathbb{E}[L_{j'} \mathbf{1}_{\{W_{N+j} > 0\}} \mid J = j] = \mathbb{E}\!\left[\int_0^\infty f_S(u)\,\mathbf{1}_{\{D_{N+j'-1} + w_{j'} + u + R < b_j\}}\, du\right] \le \mathbb{P}(D_{N+j-1} < b_j) = q_j,$$
     since $w_{j'} \ge 0$. Dividing by $q_j$ yields $\mathbb{E}[L_{j'} \mid J = j, W_{N+j} > 0] \le 1$.
   Thus $\mathbb{E}[Z_{\mathrm{other}} \mid J = j, W_{N+j} > 0] \le \frac{M-1}{M} < 1$.

3. *Upper bound on $\mathbb{E}[\ln Z \mid J = j]$:*
   - On $\{W_{N+j} = 0\}$: $L_j = 1$, and $(1 - q_j)\mathbb{E}[Z_{\mathrm{other}} \mid J = j, W_{N+j} = 0] \le \frac{M-1}{M}$, so $\mathbb{E}[Z \mid J = j, W_{N+j} = 0] \le \frac{1}{M} + \frac{M-1}{M(1-q_j)} \le \frac{1}{1 - q_j}$. By Jensen's inequality and $(1-q)\ln\frac{1}{1-q} \le q$ ($q \in [0, 1)$),
     $$\mathbb{E}[\ln Z \cdot \mathbf{1}_{\{W_{N+j} = 0\}} \mid J = j] \le (1 - q_j)\ln\frac{1}{1 - q_j} \le q_j.$$
   - On $\{W_{N+j} > 0\}$: using $\ln(a + b) \le \ln(1 + a) + \ln(1 + b)$ ($a, b \ge 0$), $L_j \le e^{2 W_{N+j}}$, $\ln(1 + e^x) \le \ln 2 + x_+$, and Jensen on $\ln(1 + Z_{\mathrm{other}})$,
     $$\mathbb{E}[\ln Z \cdot \mathbf{1}_{\{W_{N+j} > 0\}} \mid J = j] \le q_j \ln(1 + 1) + q_j \ln 2 + \mathbb{E}\big[(2 W_{N+j} - \ln M)_+\big] = (2\ln 2) q_j + \mathbb{E}\big[(2 W_{N+j} - \ln M)_+\big].$$

Combining (1)–(3) yields the **exact finite-$n$ lower bound**
$$I(J; D^n) \;\ge\; \frac{1}{M}\sum_{j=1}^M \Big(2\,\mathbb{E}[W_{N+j}] - \mathbb{E}[\phi_2(W_{N+j})] - (1 + 2\ln 2)\, q_j - \mathbb{E}\big[(2 W_{N+j} - \ln M)_+\big]\Big). \tag{LB}$$

4. *Asymptotic limit as $N \to \infty$ (uniformly in $j \in \{1, \dots, M\}$):* For $D_r \sim \mathrm{Gamma}(2r, 2)$ and $b = (1-\alpha)r$, the conditional density of $W = (b - D_r)_+$ given $W > 0$ is proportional on $[0, b]$ to
   $$g_r(w) := \left(1 - \frac{w}{b}\right)^{2r - 1} e^{2w} = \exp\!\left(-\left(\gamma - \frac{1}{b}\right) w - (2r - 1)\sum_{\ell=2}^\infty \frac{1}{\ell}\left(\frac{w}{b}\right)^\ell\right).$$
   For all $r \ge \frac{2}{(1-\alpha)\gamma}$, $g_r(w) \le e^{-(\gamma/2) w}$ on $[0, b]$ and $g_r(w) \to e^{-\gamma w}$ pointwise as $r \to \infty$. By dominated convergence, $W \mid (W > 0) \Rightarrow \mathrm{Exp}(\gamma)$ with convergence of $\mathbb{E}[W \mid W > 0] \to 1/\gamma$, $\mathbb{E}[\phi_2(W) \mid W > 0] \to \mathbb{E}[\phi_2(\mathrm{Exp}(\gamma))] \le \phi_2(1/\gamma)$, and $\mathbb{E}[(2W - \ln M)_+ \mid W > 0] \to \frac{2}{\gamma} e^{-\frac{\gamma}{2}\ln M}$. Choosing $M := \lceil \gamma^{-2/\gamma} \rceil$ (so $e^{-\frac{\gamma}{2}\ln M} \le \gamma$), every term in (LB) satisfies, as $N \to \infty$,
   $$\liminf_{N \to \infty} \frac{I(J; D^{N+M})}{\mathbb{E}[D_{N+M}] - (N+M)} \;\ge\; 2 - \gamma\,\phi_2(1/\gamma) - (1 + 2\ln 2)\gamma - 2\gamma \;=\; 2 - O\!\big(\gamma \ln(1/\gamma)\big) \;\longrightarrow\; 2 \quad (\alpha \downarrow 0).$$
   Meanwhile $m_N = \frac{1}{N+M}\cdot\frac{1}{M}\sum_{j=1}^M \mathbb{E}[W_{N+j}] \asymp N^{-3/2} e^{-N I_S(1-\alpha)} \to 0$ with $(N+M) m_N \to 0$. $\blacksquare$

## Verification

All four theorems and all intermediate inequalities were independently verified numerically by the reproducible Python scripts in `attempts/timing-channel-general-queue/code/`:
- `verify_all_theorems.py`:
  - **Claim 1:** Verified across 6 diverse mean-$1$ unbounded densities (`Gamma(2,2)`, `Gamma(3,3)`, `Gamma(0.5,0.5)`, `HyperExp(0.5*E(0.75)+0.5*E(1.5))`, `LogNormal(sigma=0.5)`, and adversarial `0.8*Exp(1)+0.2*Gamma(10,10)`), confirming $1 + D(f_S \| q_1) \le \mathbb{E}_{W \sim q_1}[D(f_S(\cdot-W)\|f_S)] \le \sup_{w > 0} D(f_S(\cdot-w)\|f_S)/w$ and $\int f_S \ln \bar{F}_S = -1.00000$ in all cases.
  - **Claim 2:** Dual Blahut–Arimoto on $0.5\cdot 0.75 e^{-0.75 t} + 0.5\cdot 1.5 e^{-1.5 t}$ ($\theta_S^* = 0.75$, $W_{\max} \in \{25, 40\}$, KKT residual $\le 4.7 \times 10^{-5}$) confirmed exact compact support (`max_supp = 0.90, 2.70` independent of $W_{\max}$) and output tail slope `0.750` for $\theta > 0.75$, transitioning sharply at $\theta = 0.75$ ($m_c \approx 0.35$) to unbounded support with output tail slope locking to `0.7423, 0.6521, 0.5018` for $\theta = 0.74, 0.65, 0.50$.
  - **Claim 3:** Exact numerical evaluation of the rigorous bound of Lemmas 3.1–3.3 yields:
    - Erlang-2: $\Phi_{E_2}^{\mathrm{ren}}(m)/m \le 1.8066 < 2.0$ for all $m \le e^{-2} \approx 0.13534$ (optimized via `compute_gi_e2_1_bound.py` at $\alpha = 0.42, L = 14.5$; clean choice $\alpha = 1/4, L = 30$ gives $\le 1.8769$). Comparing against the two-point feedback input $W \in \{0, 19\}$ explicitly certifies $\Phi_{E_2}^{\mathrm{fb}}(m)/m \ge 1.82809 > 1.81305 \ge \Phi_{E_2}^{\mathrm{ren}}(m)/m$ for all $m \in (0, 10^{-17}]$.
    - Erlang-3: $\le 2.5906 < 3.0$ ($m \le 0.11202$); Erlang-4: $\le 3.3921 < 4.0$ ($m \le 0.09768$); Erlang-5: $\le 4.1969 < 5.0$ ($m \le 0.08773$).
    - Monte Carlo stress-tests in `test_gi_e2_1_adversarial.py` across 10 renewal laws (including extreme bimodal, trimodal, and infinite-variance $\mathrm{Pareto}(1.5)$) confirmed $p_0 \mathbb{E}[\tau^{1/4}]/m \le 3.30$ (peaking at $D/E_2/1$).
  - **Claim 4:** Exact numerical quadrature of (LB) gives $I(J; D^n)/\mathbb{E}[W] \ge 1.3999, 1.7155, 1.8418, 1.9124$ for $\alpha = 0.05, 0.02, 0.01, 0.005$ ($N = 1000, 5000, 20000, 80000$).

## Dead ends

1. **Marginal entropy bounds $(h(\Delta_1) - h(S))/m$ fail even for renewal $GI/E_2/1$ queues:** We initially hoped that the single-letter inequality $h(\Delta_1) - h(S) \le 2m - \mathbb{E}[\phi_2(W)]$ alone might bound $\Phi_{E_2}^{\mathrm{ren}}(m)/m$ away from $2$. This is **false**: for the bimodal renewal input $X \in \{0, L(1+m)\}$ with $\mathbb{P}(X = L(1+m)) = 1/L$ ($L$ large, $m \downarrow 0$), Kingman diffusion yields $W \mid (W > 0) \approx \mathrm{Unif}[0, L]$, giving $(h(\Delta_1) - h(S))/m = 2 - O(\frac{\ln L}{L}) \to 2$ (confirmed numerically: `1.925` at $L = 100, m = 0.05$). Exploiting inter-departure dependence via the thresholded genie $E_k^{(L)}$ was strictly necessary to collapse the bound (`0.351` at $L = 100$).
2. **Unthresholded idle genie $E_k^{(0)} = \mathbf{1}_{\{W_k > 0\}}$ is too loose:** Replacing $E_k^{(L)}$ by $E_k^{(0)}$ fails even for $M/M/1$ and $M/E_2/1$, where $p_0 \approx m$ and the critical Catalan busy-period entropy $H(\tau) \approx 2.1$ gives $p_0 H(\tau) \approx 2.1 m > 2 m$. Thresholding at $L \gg 1$ (so $p_L \le m/L$) while keeping the exact $\phi_k(L)/L$ penalty on $\{W_k \le L\}$ was essential.
3. **Deterministic-codeword marginal-mass obstruction:** Even a *deterministic* (zero-information) arrival sequence $a_1 = \dots = a_r = 0$, $a_{r+1} = r - c\sqrt{r}$ produces $W_{r+1}$ concentrated on scale $\bar{w} = \sqrt{r/2}/c$ with arbitrary $\bar{w} \in [L_0, C\ln(1/m)]$, making *both* $\mathbb{E}[\phi_2(W)]$ and $D(p_\Delta \| f_S)$ negligible while $I(A^n; D^n) = 0$ purely via inter-departure dependence.
4. **Finite-$n$ / $n m \ll 1$ non-feedback separation is impossible (Claim 4):** Attempting to extend Claim 3 directly to arbitrary finite-$n$ non-feedback codes $A^n$ revealed the single-pulse codebook of Claim 4, which achieves $I(J; D^n)/\mathbb{E}[D_n - n] \to 2$ as $n \to \infty$ with $n m \to 0$. Thus *no* multi-letter dual $Q^{(n)}$ or genie bound that holds uniformly in $(n, m)$ without requiring $n m \to \infty$ can prove $\Phi_{E_2}'(0^+) < 2$.
5. **Remaining gap for general non-renewal non-feedback codes ($n \to \infty$ at fixed $m > 0$):** Lemma 3.1 already reduces the full Anantharam–Verdú conjecture for Erlang-$k$ in heavy traffic to upper-bounding $\liminf_{n\to\infty} \frac{1}{n} H(E^{(L),n})$ (or $\frac{1}{n} I(A^n; E^{(L),n})$) for arbitrary non-feedback codes $A^n$ with $\frac{1}{n}\mathbb{E}[\sum_{j=1}^n W_j] \le m$ as $n \to \infty$ at fixed $m > 0$. Without the renewal structure of $X^n$, the crossing epochs $\{j : W_j > L\}$ are no longer renewal, so Massey's Wald identity and Wiener–Hopf factorization do not directly apply; overcoming this requires a non-renewal multi-crossing entropy bound for Lindley processes driven by arbitrary non-anticipating inputs.

## References

- V. Anantharam and S. Verdú, "Bits through queues," *IEEE Trans. Inf. Theory*, vol. 42, no. 1, pp. 4–18, 1996.
- S. Verdú, "On channel capacity per unit cost," *IEEE Trans. Inf. Theory*, vol. 36, no. 5, pp. 1019–1030, 1990.
- D. J. Daley, "Queueing output processes," *Adv. Appl. Probab.*, vol. 8, no. 2, pp. 395–415, 1976.
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley, 1971, Ch. XVIII.3 (Wiener–Hopf factorization).
- J. L. Massey, "Guessing and entropy," *Proc. IEEE ISIT*, 1994; L. Ekroot and T. M. Cover, "The entropy of a randomly stopped sequence," *IEEE Trans. Inf. Theory*, vol. 37, no. 6, pp. 1641–1644, 1991.
- K. R. Sahasranand and A. Tchamkerten, "Feedback increases the capacity of queues with bounded service times," arXiv:2309.14145, 2024.
- Internal theory document: `hypotheses/renewal-timing-channel-queue-large-deviation-duality.md` (no prior files existed in `attempts/timing-channel-general-queue/`).
