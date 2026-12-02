---
problem: relay-without-delay
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: community-reviewed
---

## Summary

We establish three main theorems characterizing the inner and outer bound landscape of the factorized
discrete memoryless relay channel without delay (DM-RC without delay,
$p(y_1, y \mid x, x_1) = W_1(y_1 \mid x)\, W_2(y \mid x, x_1, y_1)$) via a two-parameter family of
erasure-masked MAC channels $W_{\mathrm{CSI}}(\epsilon, k)$ and its CSI-free sibling
$K_{\mathrm{BEC}}(\epsilon)$:

1. **Exact closed-form 1-letter Shannon-strategy Chong–Motani rate via elementary calculus.**
   Using a four-line universal independent-Bernoulli sum-entropy inequality
   $H(\mathrm{Bern}(p) + \mathrm{Bern}(q)) \le 1 + \frac{1}{4} h(p) + \frac{1}{4} h(q)$,
   we prove completely analytically (zero branch-and-bound, over all finite auxiliary alphabets
   $(S, U, V)$) that for every $\epsilon \in [4/5, 1]$ and every integer $k \ge 2$, the strongest
   published single-letter achievable rate for the general DM-RC without delay—Shannon-strategy
   Chong–Motani (2011) Theorem 2—collapses to the exact closed form
   $$R_{\mathrm{CF}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = R_{\mathrm{Thm7}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon,$$
   which is attained even by 1-letter deterministic memoryless instantaneous relaying whenever
   $6 \mid k$, and strictly exceeds the strictly causal 1-letter Chong–Motani rate
   $R_{\mathrm{CM}}^{\mathrm{RC}}(W_{\mathrm{CSI}}(\epsilon, k)) = \frac{3}{2}$.

2. **Analytic perturbation and unconditional point-to-point suboptimality (non-tightness) of the
   Shannon-strategy Chong–Motani Theorem 2 rate.** *(Audit correction 2026-12-02: originally
   "disproof"; Theorem 2 is an achievability result and remains true — what is shown is
   $C_{\mathrm{RWD}} > R_{\mathrm{CM}}^{\mathrm{SS}}$, i.e. the rate is not the capacity.)*
   For every $\epsilon \in [4/5, 1)$ and every integer $k \ge 2$, a single-line two-use
   instantaneous override rule with anti-correlated source bits
   ($P(B_1 = B_2) = \frac{1}{2} - 2\delta$) has exact first derivative
   $\left.\frac{d}{d\delta} R(\delta)\right|_{\delta=0} = \frac{\epsilon(1-\epsilon)}{3} > 0$,
   strictly beating $R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(\epsilon, k))$.
   - On $W_{\mathrm{CSI}}(4/5, 6)$, two explicit rational **deterministic** two-use instantaneous
     relays—certified over all $144 \times 1296$ input–output pairs in 50-digit `mpmath.iv`—achieve
     $1.5173544708$ bits (1-line override, gap $> 0.00036197$ bits) and $1.5179123984$ bits
     (refined rule, gap $> 0.00091989$ bits) above
     $R_{\mathrm{CM}}^{\mathrm{SS}} = \frac{1}{5}\log_2 3 + \frac{6}{5} \approx 1.5169925001$.
     Because fixing a periodic two-use deterministic relay induces a point-to-point DMC, this
     proves $C_{\mathrm{RWD}}(W_{\mathrm{CSI}}(4/5, 6)) > R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(4/5, 6))$
     **unconditionally from Shannon's 1948 point-to-point channel coding theorem alone** (no
     block-Markov coding and no Chong–Motani achievability theorem required).
   - On the tiny $4 \times 2 \to 6 \times 12$ binary-mask channel $W_{\mathrm{CSI}}(4/5, 2)$, an
     explicit 9-strategy uniform two-use Compress-Forward witness (2,304 nonzero atoms in exact
     `Fraction` arithmetic) certifies
     $\frac{1}{2} R_{\mathrm{CF}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(4/5, 2)^{(2)}) \ge 1.5173544708 > R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(4/5, 2))$.
     Because $\mathrm{Lift}(W_{\mathrm{CSI}}(\epsilon, k))$ has relay observation law
     $W_1(y_1 \mid x)$ independent of the relay input, this simultaneously provides — to our knowledge, the first (priority not established) — a
     strictly causal DM relay channel **without relay self-feedback** ($p(y_1 \mid x, x_1) = p(y_1 \mid x)$)
     on which capacity strictly exceeds the Chong–Motani (2011) Theorem 2 rate. *(Audit correction:
     as a strictly causal DM-RC, $\mathrm{Lift}(W_{\mathrm{CSI}}(4/5, 2))$ has relay input alphabet
     $\{0,1\}^{\mathcal{Y}_1}$ of size 64, not 2.)*

3. **New multi-letter converse outer bounds strictly beating the Shannon-strategy cut-set bound
   $C_{\mathrm{cutset}}^{\mathrm{RWD}} = \log_2 3$ (plus hybrid RWD $> C_{\mathrm{RC}}$
   separation).**
   An elementary multi-letter converse produces computable single-letter outer bounds
   $\mathcal{O}^{\mathrm{CSI}}(\epsilon)$ on $W_{\mathrm{CSI}}(\epsilon, k)$ and
   $\mathcal{O}(\epsilon)$ on $K_{\mathrm{BEC}}(\epsilon)$, certifying
   $C_{\mathrm{RWD}}(W_{\mathrm{CSI}}(4/5, k)) \le \mathcal{O}^{\mathrm{CSI}}(4/5) \approx 1.5847595 < \log_2 3$
   (gap $> 0.00020299$ bits, completing a five-way strict hierarchy on $W_{\mathrm{CSI}}(4/5, 6)$)
   and $C_{\mathrm{RWD}}(K_{\mathrm{BEC}}(1/2)) \le \mathcal{O}(1/2) \le 1.5822700 < \log_2 3$
   (gap $> 0.0026925$ bits). Finally, on $K_{\mathrm{BEC}}(1/100)$, an explicit 2-state, 3-strategy
   hybrid witness certifies (comparison with $C_{\mathrm{RC}}(K)$ is **conditional** on the unverified
   Wave-1 converse — see Claim 4)
   $R_{\mathrm{CM}}^{\mathrm{SS}}(K_{\mathrm{BEC}}(1/100)) \ge 1.58333737 > C_{\mathrm{RC}}(K) \ge C_{\mathrm{RC}}(K_{\mathrm{BEC}}(1/100))$
   and $> R_{\mathrm{inst}}(K_{\mathrm{BEC}}(1/100)) \approx 1.57155$.

## Approach

Every factorized DM-RC without delay $(W_1, W_2)$ is operationally identical to the lifted
strictly causal DM relay channel $\widetilde{W} = \mathrm{Lift}(W_1, W_2)$ with Shannon-strategy
relay alphabet $\mathcal{T} = \mathcal{X}_1^{\mathcal{Y}_1}$ and transition law
$\widetilde{W}(y_1, y \mid x, t) = W_1(y_1 \mid x)\, W_2(y \mid x, t(y_1), y_1)$
(El Gamal–Hassanpour–Mammen 2007; El Gamal–Kim 2011, Sec. 16.7.2). Note that
$\widetilde{W}(y_1 \mid x, t) = W_1(y_1 \mid x)$ is strictly independent of the relay strategy $t$,
so the $X_r$-dependent observation trick $Y_r = (B \cdot R, N)$ used to refute Chong–Motani
Theorem 2 on $K_{\mathrm{AND}}$ in Wave 1
(`attempts/relay-channel/2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`)
cannot be realized directly in a relay-without-delay channel.

Moreover, on the noiseless masked-MAC channel $K$ of Wave 1 ($Y_1 = (B, N)$,
$Y = (B + R, M \oplus N)$), an instantaneous relay achieves the cut-set bound $\log_2 3$
memorylessly (sending $R = N$ when $B = 0$ and $R = 1$ when $B = 1$, at $B \sim \mathrm{Bern}(1/3)$).
Degrading the relay's view of $B$ via a memoryless binary erasure channel
$\widetilde{B} = \mathrm{BEC}_\epsilon(B)$ breaks this collapse:

- **Without destination erasure CSI ($K_{\mathrm{BEC}}(\epsilon)$):** Conditioning $R_i$ on the
  unobserved erasure event $E_i = \mathbf{1}\{\widetilde{B}_i = e\}$ injects a rate penalty
  $-H(R^n \mid B^n, N^n)$ into $I(W; Y^n)$, which yields our multi-letter converse outer bound
  $\mathcal{O}(\epsilon)$ beating $C_{\mathrm{cutset}}^{\mathrm{RWD}} = \log_2 3$ by $> 0.00269$ bits
  at $\epsilon = 1/2$, while at small $\epsilon = 1/100$ a 2-state hybrid scheme beats both
  memoryless instantaneous relaying and the full strictly causal capacity.
- **With destination erasure CSI ($W_{\mathrm{CSI}}(\epsilon, k)$):** Including the deterministic
  function $E = \mathbf{1}\{\widetilde{B} = e\}$ of $Y_1$ in $Y = (B + R, M + N \bmod k, E)$ keeps
  $(W_1, W_2)$ a valid factorized DM-RC without delay while eliminating the random-erasure noise
  penalty identically ($H(R^n \mid W, N^n, E^n) = 0$). In one channel use, for $\epsilon \ge 4/5$,
  our elementary bound $H(\mathrm{Bern}(p) + \mathrm{Bern}(q)) \le \frac{5}{4} + \frac{1}{4} h(p)$
  forces the entire Chong–Motani constraint $c_3$ below $(1-\epsilon)\log_2 3 + \frac{3}{2}\epsilon$,
  making partial decode-forward completely useless ($U = \mathrm{const}$ optimal). In two channel
  uses, however, when $E_1 = 0$ and $E_2 = 1$ (time 1 clean, time 2 erased), the relay can use its
  **undecoded** observation $B_1$ together with $R_1$ to override $R_2$ whenever the time-1 sum
  $B_1 + R_1 = 1$ was ambiguous—simultaneously disambiguating time 1 and correlating $R_2$ with
  anti-correlated $B_2$ with a strictly positive first-order gain $+\frac{\epsilon(1-\epsilon)}{3}\delta$
  and zero first-order loss on all other erasure patterns.

## Claims

All entropies and mutual informations are in bits ($\log_2$). Throughout, for a factorized DM-RC
without delay $W = (W_1, W_2)$ with lifted strictly causal channel
$\widetilde{W} = \mathrm{Lift}(W_1, W_2)$:
- $R_{\mathrm{inst}}(W) := \max_{p(x),\, f : \mathcal{Y}_1 \to \mathcal{X}_1} I(X; Y)$ is the
  1-letter deterministic memoryless instantaneous relaying rate;
- $R_{\mathrm{CF}}^{\mathrm{SS}}(W)$, $R_{\mathrm{Thm7}}^{\mathrm{SS}}(W)$, and
  $R_{\mathrm{CM}}^{\mathrm{SS}}(W)$ denote Cover–El Gamal Theorem 6 (compress-forward),
  Cover–El Gamal Theorem 7, and Chong–Motani (2011) Theorem 2 (in its equivalent EGN form (7))
  evaluated on $\widetilde{W}$;
- $C_{\mathrm{cutset}}^{\mathrm{RWD}}(W) := \max_{p(x, t)} \min\{I(X, T; Y), I(X; Y, Y_1 \mid T)\}$
  is the El Gamal–Hassanpour–Mammen (2007) Shannon-strategy cut-set bound;
- $R_{\mathrm{CM}}^{\mathrm{RC}}(W)$ and $C_{\mathrm{RC}}(W)$ denote the strictly causal
  Chong–Motani rate and strictly causal capacity of the same channel law
  $p(y_1, y \mid x, x_1) = W_1(y_1 \mid x)\, W_2(y \mid x, x_1, y_1)$.

For $\epsilon \in (0, 1)$ and integer $k \ge 2$, define the factorized DM-RC without delay
$W_{\mathrm{CSI}}(\epsilon, k)$ with $\mathcal{X} = \{0, 1\} \times \mathbb{Z}_k$,
$\mathcal{X}_1 = \{0, 1\}$, $\mathcal{Y}_1 = \{0, 1, e\} \times \mathbb{Z}_k$,
$\mathcal{Y} = \{0, 1, 2\} \times \mathbb{Z}_k \times \{0, 1\}$,
$$W_1((\tilde{b}, n) \mid (b, m)) = \frac{1}{k}\Big((1 - \epsilon)\,\mathbf{1}\{\tilde{b} = b\} + \epsilon\,\mathbf{1}\{\tilde{b} = e\}\Big),$$
and deterministic $W_2$ outputting $Y = (B + R,\; M + N \bmod k,\; E)$ where
$E = \mathbf{1}\{\widetilde{B} = e\}$. Define $K_{\mathrm{BEC}}(\epsilon)$ identically with
$k = 2$ and $E$ omitted from $Y$, i.e., $Y = (B + R,\; M \oplus N)$.

1. **[proved]** *(Universal independent-Bernoulli sum-entropy bound and exact 1-letter
   $R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(\epsilon, k))$.)*
   For all $p, q \in [0, 1]$, independent $B \sim \mathrm{Bern}(p)$ and $R \sim \mathrm{Bern}(q)$
   satisfy
   $$H(B + R) \;\le\; 1 + \frac{1}{4} h(p) + \frac{1}{4} h(q) \;\le\; \frac{5}{4} + \frac{1}{4} h(p).$$
   Consequently, for every $\epsilon \in [4/5, 1]$ and every integer $k \ge 2$, over all finite
   auxiliary alphabets $(S, U, V)$ and all admissible Chong–Motani joint laws on
   $\mathrm{Lift}(W_{\mathrm{CSI}}(\epsilon, k))$,
   $$R_{\mathrm{CF}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = R_{\mathrm{Thm7}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
   = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon.$$
   Whenever $6 \mid k$, even 1-letter deterministic memoryless instantaneous relaying attains the
   exact same value: $R_{\mathrm{inst}}(W_{\mathrm{CSI}}(\epsilon, k)) = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon$.
   By contrast, the strictly causal 1-letter Chong–Motani rate satisfies
   $R_{\mathrm{CM}}^{\mathrm{RC}}(W_{\mathrm{CSI}}(\epsilon, k)) = \frac{3}{2}$ for all
   $\epsilon \in [3/4, 1]$ and all $k \ge 2$, while the Shannon-strategy cut-set bound satisfies
   $C_{\mathrm{cutset}}^{\mathrm{RWD}}(W_{\mathrm{CSI}}(\epsilon, k)) = \log_2 3$ for all
   $\epsilon \in [0, 1]$ and all $k \ge 2$.

2. **[proved]** *(Strict suboptimality of the Shannon-strategy Chong–Motani Theorem 2 rate on
   $W_{\mathrm{CSI}}(\epsilon, k)$ for all $\epsilon \in [4/5, 1)$, unconditional point-to-point
   separation, and non-tightness of the Chong–Motani Theorem 2 rate on a strictly causal DM-RC
   without relay self-feedback. Audit correction: originally "first disproof of Chong–Motani
   Theorem 2"; 2(c) additionally uses the Cover–El Gamal compress-forward theorem.)*
   - **(a) Continuum analytic perturbation theorem.** For every $\epsilon \in [4/5, 1)$ and every
     $k \ge 2$, the 1-line two-use causal override strategy with anti-correlated source bits
     $P(B_1 = 0, B_2 = 0) = P(B_1 = 1, B_2 = 1) = \frac{1}{4} - \delta$,
     $P(B_1 = 0, B_2 = 1) = P(B_1 = 1, B_2 = 0) = \frac{1}{4} + \delta$
     satisfies
     $$R(\delta) = R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
     + \frac{\epsilon(1 - \epsilon)}{3}\,\delta - O(\delta^2),$$
     strictly exceeding $R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(\epsilon, k))$ for all
     sufficiently small $\delta > 0$.
   - **(b) Unconditional operational separation via Shannon's 1948 point-to-point coding theorem.**
     On $W_{\mathrm{CSI}}(4/5, 6)$ (where
     $R_{\mathrm{CM}}^{\mathrm{SS}} = \frac{1}{5}\log_2 3 + \frac{6}{5} \in [1.516992500144, 1.516992500145]$),
     full exact enumeration of the $144 \times 1296$ induced two-use point-to-point DMC
     $W_{f_1, f_2}$ in 50-digit `mpmath.iv` certifies:
     - *1-line override deterministic witness ($a = 19/80$):*
       $\frac{1}{2} R_{\mathrm{inst}}(W_{\mathrm{CSI}}(4/5, 6)^{(2)}) \ge 1.517354470827$
       (gap $\ge 0.000361970682$ bits);
     - *Refined rational deterministic witness ($a = 3/14$):*
       $\frac{1}{2} R_{\mathrm{inst}}(W_{\mathrm{CSI}}(4/5, 6)^{(2)}) \ge 1.517912398464$
       (gap $\ge 0.000919898320$ bits).
     By Shannon's 1948 point-to-point channel coding theorem applied to $W_{f_1, f_2}$ (using no
     block-Markov or Chong–Motani achievability theorem),
     $$C_{\mathrm{RWD}}\big(W_{\mathrm{CSI}}(4/5, 6)\big) \;\ge\; 1.517912398464 \;>\; 1.516992500145 \;\ge\; R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(4/5, 6)\big).$$
   - **(c) Tiny $4 \times 2 \to 6 \times 12$ binary-mask witness without relay self-feedback.**
     On $W_{\mathrm{CSI}}(4/5, 2)$, full 2,304-atom 7-tuple enumeration of the 9-strategy uniform
     two-use Compress-Forward witness ($S = \emptyset, U = \emptyset, V = Y_1^{(2)}$, zero
     compression penalty) at $a = 19/80$ in 50-digit `mpmath.iv` certifies (under both EGN form (7)
     and original Chong–Motani 2011 Theorem 2)
     $$\frac{1}{2} R_{\mathrm{CF}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(4/5, 2)^{(2)}\big) \ge 1.517354470827 > 1.516992500145 \ge R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(4/5, 2)\big).$$
     Since $\mathrm{Lift}(W_{\mathrm{CSI}}(4/5, 2))$ (a strictly causal DM-RC with $|\mathcal{X}| = 4$,
     64-letter relay alphabet $\{0,1\}^{\mathcal{Y}_1}$, $|\mathcal{Y}_1| = 6$, $|\mathcal{Y}| = 12$) has relay
     observation law $W_1(y_1 \mid x)$ strictly independent of the relay input $t$, and
     $C_{\mathrm{RC}}(\mathrm{Lift}(W)) = C_{\mathrm{RWD}}(W) \ge \frac{1}{2} C_{\mathrm{RC}}(\mathrm{Lift}_c(W^{(2)}))$
     (block argument, see Details), this unconditionally refutes $\forall W,\; C_{\mathrm{RC}}(W) = R_{\mathrm{CM}}(W)$ even for strictly causal DM
     relay channels with no relay self-feedback ($p(y_1 \mid x, x_1) = p(y_1 \mid x)$).

3. **[proved]** *(New multi-letter converse outer bounds strictly beating the Shannon-strategy
   cut-set bound $C_{\mathrm{cutset}}^{\mathrm{RWD}} = \log_2 3$, five-way hierarchy, and hybrid
   gain over $C_{\mathrm{RC}}$.)*
   - **(a) Closed-form outer bound on $W_{\mathrm{CSI}}(\epsilon, k)$.** Every $(n, \mathcal{M})$
     instantaneous relay code on $W_{\mathrm{CSI}}(\epsilon, k)$ satisfies
     $$C_{\mathrm{RWD}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big)
     \;\le\; \mathcal{O}^{\mathrm{CSI}}(\epsilon)
     := \max_{\alpha \in [1/3, 1/2]} \min\Big\{ (1 - \epsilon)\log_2 3 + \epsilon\big(h(\alpha) + 1 - \alpha\big),\;\; (1 - \epsilon) + G_\epsilon(\alpha) \Big\},$$
     where $G_\epsilon(\alpha) := \max_{\substack{0 \le v_B, v_R \le 1/4 \\ v_B + v_R \le \alpha}} \big(g(v_B) + \epsilon\, g(v_R)\big)$
     and $g(v) := h\!\left(\frac{1 - \sqrt{1 - 4v}}{2}\right)$. For all
     $\epsilon \in (\epsilon_{\mathrm{crit}}, 1]$ with
     $\epsilon_{\mathrm{crit}} \in [0.745344274680, 0.745344274681]$,
     $\mathcal{O}^{\mathrm{CSI}}(\epsilon) < \log_2 3 = C_{\mathrm{cutset}}^{\mathrm{RWD}}(W_{\mathrm{CSI}}(\epsilon, k))$.
     At $\epsilon = 4/5$, 50-digit `mpmath.iv` certifies
     $\mathcal{O}^{\mathrm{CSI}}(4/5) \in [1.584759504343577, 1.584759504343578]$
     (gap $> 0.000202996$ bits), establishing a certified five-way strict hierarchy on
     $W_{\mathrm{CSI}}(4/5, 6)$:
     $$R_{\mathrm{CM}}^{\mathrm{RC}} = \frac{3}{2} < R_{\mathrm{inst}} = R_{\mathrm{CF}}^{\mathrm{SS}} = R_{\mathrm{Thm7}}^{\mathrm{SS}} = R_{\mathrm{CM}}^{\mathrm{SS}} = \frac{1}{5}\log_2 3 + \frac{6}{5} < 1.51791239 \le \frac{1}{2} R_{\mathrm{inst}}^{(2)} \le C_{\mathrm{RWD}} \le \mathcal{O}^{\mathrm{CSI}}(4/5) \approx 1.5847595 < \log_2 3 = C_{\mathrm{cutset}}^{\mathrm{RWD}}.$$
   - **(b) Outer bound on CSI-free $K_{\mathrm{BEC}}(\epsilon)$ and hybrid gain over $C_{\mathrm{RC}}$.**
     Every $(n, \mathcal{M})$ instantaneous relay code on $K_{\mathrm{BEC}}(\epsilon)$ satisfies
     $$C_{\mathrm{RWD}}\big(K_{\mathrm{BEC}}(\epsilon)\big)
     \;\le\; \mathcal{O}(\epsilon)
     := \max_{p(s)p(b \mid s)p(t \mid s)} \min\Big\{ H(B + R) - H(R \mid B, N, T),\;\; H(B \mid S) + H(R \mid S, \widetilde{B}) \Big\},$$
     where $R = T(\widetilde{B}, N)$. At $\epsilon = 1/2$, a 50-digit `mpmath.iv` adaptive 1D
     dual-Legendre certificate proves
     $$C_{\mathrm{RWD}}\big(K_{\mathrm{BEC}}(1/2)\big) \;\le\; \mathcal{O}(1/2) \;\le\; 1.5822700 \;<\; 1.5849625 = \log_2 3 = C_{\mathrm{cutset}}^{\mathrm{RWD}}\big(K_{\mathrm{BEC}}(1/2)\big),$$
     a certified cut-set gap of $> 0.0026925$ bits. Conversely, at $\epsilon = 1/100$, an explicit
     rational 2-state, 3-strategy hybrid witness (96 nonzero atoms in exact `Fraction` arithmetic)
     certifies $R_{\mathrm{CM}}^{\mathrm{SS}}(K_{\mathrm{BEC}}(1/100)) \ge 1.583337372498$ (the comparison
     with strictly causal capacity is moved to Claim 4 by the 2026-12-02 audit).

4. **[sketch]** *(Split out of Claim 3(b) by the 2026-12-02 audit; originally inside a `[proved]`
   claim.)* $R_{\mathrm{CM}}^{\mathrm{SS}}(K_{\mathrm{BEC}}(1/100)) \ge 1.583337372498 > 1.582264980470 \ge C_{\mathrm{RC}}(K) \ge C_{\mathrm{RC}}(K_{\mathrm{BEC}}(1/100))$.
   The middle inequality $C_{\mathrm{RC}}(K) \le 1.582264980470$ is **not proved here**: it is
   hard-coded from Claim 1 of
   `attempts/relay-channel/2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`
   (status `unverified`). The value $R_{\mathrm{inst}}(K_{\mathrm{BEC}}(1/100)) \approx 1.57155$ is a
   numerical estimate without certificate.

## Details

### 1. Proof of Claim 1 (Elementary sum-entropy lemma and exact 1-letter $R_{\mathrm{CM}}^{\mathrm{SS}}$)

**Lemma A.** *For all $r \in [0, 1]$, $h(r) \le 2\sqrt{r(1 - r)}$.*

*Proof.* Set $f(r) := 2\sqrt{r(1 - r)} - h(r)$. By symmetry $f(1 - r) = f(r)$ and
$f(0) = f(1/2) = 0$, it suffices to check $r \in (0, 1/2)$. Differentiating twice gives
$$f'(r) = \frac{1 - 2r}{\sqrt{r(1 - r)}} - \frac{1}{\ln 2}\ln\frac{1 - r}{r}, \qquad
f''(r) = \frac{1}{r(1 - r)}\left(\frac{1}{\ln 2} - \frac{1}{2\sqrt{r(1 - r)}}\right).$$
As $r$ increases from $0$ to $1/2$, $u = \sqrt{r(1 - r)}$ increases strictly from $0$ to $1/2$.
Since $\frac{\ln 2}{2} \approx 0.34657 \in (0, 1/2)$, $f''(r)$ has a unique root $r_1 \in (0, 1/2)$,
with $f'' < 0$ on $(0, r_1)$ and $f'' > 0$ on $(r_1, 1/2)$. Because $\lim_{r \to 0^+} f'(r) = +\infty$
and $f'(1/2) = 0$, $f'$ decreases from $+\infty$ to $f'(r_1) < 0$ on $(0, r_1)$ and increases to
$0$ on $(r_1, 1/2)$, so $f'$ has a unique root $r_* \in (0, r_1)$. Hence $f$ rises from $f(0) = 0$
to $f(r_*) > 0$ and decreases monotonically to $f(1/2) = 0$, proving $f(r) \ge 0$ everywhere. $\square$

**Lemma B.** *For all $p \in [0, 1]$, $4p(1 - p) \le h(p)$.*

*Proof.* Set $d(p) := h(p) - 4p(1 - p)$. Again $d(1 - p) = d(p)$ and $d(0) = d(1/2) = 0$. On
$(0, 1/2)$,
$$d'(p) = \frac{1}{\ln 2}\ln\frac{1 - p}{p} - 4(1 - 2p), \qquad
d''(p) = 8 - \frac{1}{(\ln 2)\, p(1 - p)}.$$
As $p$ increases from $0$ to $1/2$, $v = p(1 - p)$ increases strictly from $0$ to $1/4$. Since
$\frac{1}{8\ln 2} \approx 0.18034 \in (0, 1/4)$, $d''(p)$ has a unique root $p_0 \in (0, 1/2)$, with
$d'' < 0$ on $(0, p_0)$ and $d'' > 0$ on $(p_0, 1/2)$. Since $\lim_{p \to 0^+} d'(p) = +\infty$ and
$d'(1/2) = 0$, $d'$ has a unique root $p_* \in (0, p_0)$, so $d$ rises from $0$ to $d(p_*) > 0$ and
decreases monotonically to $d(1/2) = 0$, proving $d(p) \ge 0$ everywhere. $\square$

**Corollary (Universal independent-Bernoulli sum-entropy bound).** For any $p, q \in [0, 1]$ and
independent $B \sim \mathrm{Bern}(p)$, $R \sim \mathrm{Bern}(q)$, let $u = (1 - p)(1 - q)$,
$v = pq$, and $\alpha = \Pr(B \ne R) = 1 - u - v$. By the grouping axiom, Lemma A, AM–GM, and
Lemma B:
$$\begin{aligned}
H(B + R)
&= h(\alpha) + (u + v)\, h\!\left(\frac{v}{u + v}\right) \\
&\le 1 + 2\sqrt{u v} = 1 + 2\sqrt{p(1 - p)\, q(1 - q)} \\
&\le 1 + p(1 - p) + q(1 - q) \\
&\le 1 + \frac{1}{4} h(p) + \frac{1}{4} h(q) \;\le\; \frac{5}{4} + \frac{1}{4} h(p).
\end{aligned}$$

**Upper bound on $R_{\mathrm{CM}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(\epsilon, k))$ for $\epsilon \in [4/5, 1]$.**
Take any finite $(S, U, V)$ and any admissible Chong–Motani joint law
$p(s, u)\, p(b, m \mid s, u)\, p(t \mid s)\, W_1(\tilde{b}, n \mid b)\, W_2(y \mid (b, m), t(\tilde{b}, n), (\tilde{b}, n))\, p(v \mid s, u, t, \tilde{b}, n)$
on $\mathrm{Lift}(W_{\mathrm{CSI}}(\epsilon, k))$, where $Y = (B + R, M + N \bmod k, E)$ with
$R = T(\widetilde{B}, N)$, $E = \mathbf{1}\{\widetilde{B} = e\} \sim \mathrm{Bern}(\epsilon)$, and
$N \sim \mathrm{Unif}(\mathbb{Z}_k)$ mutually independent and independent of $(S, U, B, M, T)$.
Note that $M$ is NOT assumed independent of $(S, U, B)$.

Drop the non-negative penalty $-I(Y_1; V \mid S, U, X, T, Y) \le 0$ in the third Chong–Motani
constraint:
$$c_3 \;\le\; I(X, T; Y \mid S, U) + I(U; Y_1 \mid S, T).$$
1. Because $(U, B, M, \widetilde{B}, N) \perp T \mid S$, $N \perp (S, U, B, \widetilde{B})$, and
   $\widetilde{B} = \mathrm{BEC}_\epsilon(B)$ with $E \perp (S, U, B)$,
   $$I(U; Y_1 \mid S, T) = I(U; \widetilde{B} \mid S) = I(U; \widetilde{B}, E \mid S) = (1 - \epsilon)\, I(U; B \mid S).$$
2. Given $(S, U, B, M, T)$, the components $(M + N \bmod k, E)$ of $Y$ determine $(N, E)$
   bijectively, which together with $(B, T)$ determine $\widetilde{B}$ and $R = T(\widetilde{B}, N)$.
   Hence $H(Y \mid S, U, X, T) = H(N, E) = \log_2 k + h(\epsilon)$. Meanwhile,
   $$H(Y \mid S, U) = H(E \mid S, U) + H(B + R \mid S, U, E) + H(M + N \bmod k \mid S, U, E, B + R) \le h(\epsilon) + H(B + R \mid S, U, E) + \log_2 k.$$
   Subtracting yields $I(X, T; Y \mid S, U) \le H(B + R \mid S, U, E)$.
3. Conditioned on $(S = s, U = u)$ with $p_{s,u} := \Pr(B = 1 \mid S = s, U = u)$:
   - When $E = 0$, $B + R \in \{0, 1, 2\}$ so $H(B + R \mid S = s, U = u, E = 0) \le \log_2 3$.
   - When $E = 1$, $\widetilde{B} = e$ so $R = T(e, N)$ is conditionally independent of $B$ given
     $(S = s, U = u)$ (since $(T, N) \perp (U, B) \mid S$). Writing
     $q_s := \Pr(T(e, N) = 1 \mid S = s)$, our Corollary gives
     $H(B + R \mid S = s, U = u, E = 1) \le \frac{5}{4} + \frac{1}{4} h(p_{s,u})$.
4. Substituting into $c_3$ and letting $p_s := \Pr(B = 1 \mid S = s)$ (so
   $I(U; B \mid S = s) = h(p_s) - \mathbb{E}[h(p_{s,U}) \mid S = s]$):
   $$\begin{aligned}
   c_3
   &\le (1 - \epsilon)\,\mathbb{E}[h(p_S)] + (1 - \epsilon)\log_2 3
        + \mathbb{E}_{S, U}\!\left[ \epsilon\!\left(\frac{5}{4} + \frac{1}{4} h(p_{S,U})\right) - (1 - \epsilon)\, h(p_{S,U}) \right] \\
   &\le (1 - \epsilon) + (1 - \epsilon)\log_2 3 + \frac{5}{4}\epsilon
        + \left(\frac{\epsilon}{4} - (1 - \epsilon)\right) \mathbb{E}_{S, U}[h(p_{S,U})].
   \end{aligned}$$
   For every $\epsilon \in [4/5, 1]$, we have $\frac{\epsilon}{4} - (1 - \epsilon) = \frac{5\epsilon - 4}{4} \ge 0$.
   Applying $h(p_{S, U}) \le 1$ collapses the entire right-hand side to
   $$c_3 \;\le\; (1 - \epsilon)\log_2 3 + 1 + \frac{\epsilon}{4} + \left(\frac{\epsilon}{4} - 1 + \epsilon\right) \;=\; (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon.$$

**Matching achievability.**
- *When $6 \mid k$:* Fix the single deterministic memoryless instantaneous relay map
  $$f_1(0, n) = \mathbf{1}\{n \bmod 6 < 2\}, \qquad
    f_1(1, n) = \mathbf{1}\{n \bmod 6 < 4\}, \qquad
    f_1(e, n) = \mathbf{1}\{n \bmod 6 < 3\},$$
  and take $B \sim \mathrm{Bern}(1/2)$ independent of $M \sim \mathrm{Unif}(\mathbb{Z}_k)$. Then
  $B + R \mid (E = 0) \sim \mathrm{Unif}(\{0, 1, 2\})$ (entropy $\log_2 3$) and
  $B + R \mid (E = 1) \sim (1/4, 1/2, 1/4)$ (entropy $3/2$), while $M + N \bmod k \sim \mathrm{Unif}(\mathbb{Z}_k)$
  is independent of $(B, R, E)$, so
  $I(X; Y) = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon$.
- *For arbitrary $k \ge 2$:* In $R_{\mathrm{CF}}^{\mathrm{SS}}(W_{\mathrm{CSI}}(\epsilon, k))$
  (taking $S = \emptyset$, $U = \emptyset$, $V = Y_1$, $B \sim \mathrm{Bern}(1/2)$ independent of
  $M \sim \mathrm{Unif}(\mathbb{Z}_k)$), let $T$ be uniform on three strategies
  $s_0, s_1, s_2$ where $s_i(e, n) = \mathbf{1}\{n \bmod 2 = 1\}$ (for $k$ even; or a 6-strategy
  uniform mixture with constant $s(e, n) \in \{0, 1\}$ for odd $k \ge 3$),
  $s_0(0, n) = s_0(1, n) = 0$, $s_1(0, n) = 0, s_1(1, n) = 1$, and $s_2(0, n) = s_2(1, n) = 1$.
  Given $(X, T, Y)$, both $N = (Y_2 - M) \bmod k$ and $\widetilde{B}$ (from $(B, E)$) are
  deterministic, so the compression penalty $I(Y_1; V \mid X, T, Y) = 0$. Thus
  $c_1 = c_3 = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon$, while
  $c_2 = I(X; Y_1, Y \mid T) = H(X) = 1 + \log_2 k \ge 2 > \log_2 3$.

**Strictly causal 1-letter Chong–Motani rate and cut-set bound.**
For a strictly causal relay on $W_{\mathrm{CSI}}(\epsilon, k)$ ($k \ge 2$), $R$ cannot depend on
$\widetilde{B}$, so $B \perp R \mid (S, U)$ even when $E = 0$, giving
$c_3^{\mathrm{RC}} \le (1 - \epsilon) h(p_s) + \mathbb{E}_{S, U}[\frac{5}{4} + (\frac{1}{4} - (1 - \epsilon)) h(p_{S, U})] \le \frac{3}{2}$
for all $\epsilon \in [3/4, 1]$ (attained by uniform independent $(B, M, R)$ and $V = Y_1$).
For $C_{\mathrm{cutset}}^{\mathrm{RWD}}(W_{\mathrm{CSI}}(\epsilon, k))$ ($k \ge 2$),
$I(X, T; Y) \le H(B + R \mid E) \le \log_2 3$, attained by constant strategies $T \equiv R$ with
$P(B, R) = \begin{pmatrix} 1/3 & 1/6 \\ 1/6 & 1/3 \end{pmatrix}$ and independent uniform $M$,
for which $I(X, T; Y) = \log_2 3$ and $I(X; Y, Y_1 \mid T) = \log_2 k + h(1/3) \ge 1.9183 > \log_2 3$.

---

### 2. Proof of Claim 2 (Analytic perturbation and certified two-use witnesses)

#### 2(a). Closed-form analytic perturbation for all $\epsilon \in [4/5, 1)$ and $k \ge 2$

Consider two consecutive channel uses of $W_{\mathrm{CSI}}(\epsilon, k)$ with $M_1, M_2$ i.i.d.
$\mathrm{Unif}(\mathbb{Z}_k)$ independent of $(B_1, B_2)$, and anti-correlated $(B_1, B_2)$:
$$P(B_1 = 0, B_2 = 0) = P(B_1 = 1, B_2 = 1) = \frac{1}{4} - \delta, \qquad
  P(B_1 = 0, B_2 = 1) = P(B_1 = 1, B_2 = 0) = \frac{1}{4} + \delta,$$
for $\delta \in (-1/4, 1/4)$. Define the **1-line override two-use causal relay rule**:
- At time 1: draw $R_1$ using the 1-letter optimal rule, yielding
  $\Pr(R_1 = 1 \mid \widetilde{B}_1 = 0) = 1/3$, $\Pr(R_1 = 1 \mid \widetilde{B}_1 = 1) = 2/3$,
  $\Pr(R_1 = 1 \mid \widetilde{B}_1 = e) = 1/2$.
- At time 2:
  $$R_2 = \begin{cases}
    1 & \text{if } \widetilde{B}_2 = e,\; \widetilde{B}_1 = 0,\; R_1 = 1, \\
    0 & \text{if } \widetilde{B}_2 = e,\; \widetilde{B}_1 = 1,\; R_1 = 0, \\
    \text{independent 1-letter optimal rule given } \widetilde{B}_2 & \text{otherwise.}
  \end{cases}$$

When $6 \mid k$, this conditional law is realized by a single **deterministic** pair of functions
$(f_1(\widetilde{B}_1, N_1),\; f_2(\widetilde{B}_1, N_1, \widetilde{B}_2, N_2))$:
$$f_1(0, n) = \mathbf{1}\{n \bmod 6 < 2\}, \qquad f_1(1, n) = \mathbf{1}\{n \bmod 6 < 4\}, \qquad f_1(e, n) = \mathbf{1}\{n \bmod 6 < 3\},$$
$$f_2(\tilde{b}_1, n_1, \tilde{b}_2, n_2) = \begin{cases}
  1 & \text{if } \tilde{b}_2 = e,\; \tilde{b}_1 = 0,\; f_1(0, n_1) = 1, \\
  0 & \text{if } \tilde{b}_2 = e,\; \tilde{b}_1 = 1,\; f_1(1, n_1) = 0, \\
  f_1(\tilde{b}_2, n_2) & \text{otherwise.}
\end{cases}$$
For any even $k \ge 2$ (and in particular $k = 2$), the exact same conditional law is realized in
two-use Shannon-strategy Compress-Forward ($S = \emptyset, U = \emptyset, V = Y_1^{(2)}$) by a
uniform mixture over the 9 deterministic causal two-use strategies $T_{i, j}$ ($i, j \in \{0, 1, 2\}$)
built from the 3 single-use strategies $s_0, s_1, s_2$ above with the identical 1-line override
(and for odd $k \ge 3$, by a 36-strategy uniform mixture with constant $s(e, n) \in \{0, 1\}$).

In every case, $M_1, M_2$ i.i.d. uniform make $(M_1 + N_1, M_2 + N_2)$ independent of
$(B_1 + R_1, B_2 + R_2, E_1, E_2)$, and given $(X^2, T^2, Y^2)$ both $(N_1, N_2)$ and
$(\widetilde{B}_1, \widetilde{B}_2)$ are deterministic, so the compression penalty vanishes and
the exact achieved per-letter rate is
$$R(\delta) = \frac{1}{2}\,\mathbb{E}_{E_1, E_2}\!\left[ H(B_1 + R_1,\; B_2 + R_2 \mid E_1, E_2) \right]$$
(with $c_2 / 2 = \frac{1}{2} H(X^2) = \log_2 k + \frac{1}{2} + \frac{1}{2} h(\frac{1}{2} - 2\delta) \ge \frac{3}{2} + \frac{1}{2} h(\frac{1}{2} - 2\delta) > R(\delta)$ for small $\delta$ and all $k \ge 2$).

Now evaluate the four erasure events $(E_1, E_2) \in \{0, 1\}^2$:
1. **Non-override events $(0, 0)$, $(1, 0)$, $(1, 1)$:** No override occurs, so the law of
   $(R_1, R_2) \mid (\widetilde{B}_1, \widetilde{B}_2)$ is invariant under the flip
   $(B_2, R_2) \mapsto (1 - B_2, 1 - R_2)$, which maps $\delta \mapsto -\delta$ while merely
   permuting $\{0, 1, 2\}^2$. Hence $H(B_1 + R_1, B_2 + R_2 \mid E_1, E_2)$ is an **even** smooth
   function of $\delta$ on $(-1/4, 1/4)$, so its first derivative at $\delta = 0$ is identically $0$.
2. **Override event $(E_1, E_2) = (0, 1)$ (probability $(1 - \epsilon)\epsilon$):**
   Since the marginal of $B_1$ is $\mathrm{Bern}(1/2)$ for all $\delta$, the marginal of
   $Y_{1a} = B_1 + R_1$ given $(E_1 = 0, E_2 = 1)$ is $\mathrm{Unif}(\{0, 1, 2\})$ independently of
   $\delta$ (entropy $\log_2 3$). Condition on $Y_{1a}$:
   - If $Y_{1a} = 0$ (prob $1/3$, forcing $B_1 = 0, R_1 = 0$): no override occurs, so
     $B_2 \sim \mathrm{Bern}(\frac{1}{2} + 2\delta)$ and $R_2 \sim \mathrm{Bern}(1/2)$ independent,
     giving $B_2 + R_2 \sim (\frac{1}{4} - \delta, \frac{1}{2}, \frac{1}{4} + \delta)$, whose
     entropy is even in $\delta$ (zero first derivative at $\delta = 0$).
   - If $Y_{1a} = 2$ (prob $1/3$, forcing $B_1 = 1, R_1 = 1$): symmetrically,
     $B_2 + R_2 \sim (\frac{1}{4} + \delta, \frac{1}{2}, \frac{1}{4} - \delta)$ (zero first
     derivative at $\delta = 0$).
   - If $Y_{1a} = 1$ (prob $1/3$): half the time $(B_1, R_1) = (0, 1)$, triggering the override
     $R_2 = 1$ so $B_2 + R_2 = B_2 + 1$ takes $(1, 2)$ with probabilities
     $(\frac{1}{2} - 2\delta, \frac{1}{2} + 2\delta)$; half the time $(B_1, R_1) = (1, 0)$,
     triggering the override $R_2 = 0$ so $B_2 + R_2 = B_2$ takes $(0, 1)$ with probabilities
     $(\frac{1}{2} + 2\delta, \frac{1}{2} - 2\delta)$. Combining both halves yields
     $$B_2 + R_2 \mid (E_1 = 0, E_2 = 1, Y_{1a} = 1) \;\sim\; \left(\frac{1}{4} + \delta,\;\; \frac{1}{2} - 2\delta,\;\; \frac{1}{4} + \delta\right).$$
     Its entropy equals $\frac{3}{2}$ at $\delta = 0$, and its first derivative at $\delta = 0$ is
     $$\left.\frac{d}{d\delta} H\!\left(\frac{1}{4} + \delta,\; \frac{1}{2} - 2\delta,\; \frac{1}{4} + \delta\right)\right|_{\delta = 0}
     = -\Big( 2\log_2(1/4) - 2\log_2(1/2) \Big) = -\big(-4 + 2\big) = +2.$$

Multiplying by $\frac{1}{2} \cdot \epsilon(1 - \epsilon) \cdot \frac{1}{3} = \frac{\epsilon(1 - \epsilon)}{6}$
gives
$$R(0) = (1 - \epsilon)\log_2 3 + \frac{3}{2}\epsilon = R_{\mathrm{CM}}^{\mathrm{SS}}\big(W_{\mathrm{CSI}}(\epsilon, k)\big), \qquad
R'(0) = \frac{\epsilon(1 - \epsilon)}{3} > 0,$$
proving Claim 2(a) for all $\epsilon \in [4/5, 1)$ and all $k \ge 2$. $\square$

#### 2(b)–(c). Certified explicit rational witnesses at $\epsilon = 4/5$

1. **Deterministic 2-use witnesses on $W_{\mathrm{CSI}}(4/5, 6)$ (`certify_rwd_cm_suboptimality.py`, Part B):**
   - *Witness B1 (1-line override, $a = 19/80$):* Full unabridged enumeration of the induced
     $144$-input, $1296$-output point-to-point DMC $W_{f_1, f_2}$ (20,736 nonzero $(x^2, y^2)$
     atoms in exact `Fraction` arithmetic, every channel row verified to sum to $1$) certifies in
     50-digit `mpmath.iv`:
     $$\frac{1}{2} I(X^2; Y^2) \in [1.5173544708270169,\; 1.5173544708270170], \qquad
       \text{gap} \ge 0.0003619706827857\text{ bits}.$$
   - *Witness B2 (refined rational lookup table, $a = 3/14$):* Using the same $f_1$ and setting
     $f_2(\tilde{b}_1, n_1, \tilde{b}_2, n_2) = \mathbf{1}\{6\cdot \mathrm{idx}(n_1) + n_2 < d(\tilde{b}_1, r_1, \tilde{b}_2)\}$
     with integer counts $d$ out of $6 m(\tilde{b}_1, r_1)$:
     - $\tilde{b}_2 = 0$: $(5/24, 5/12)$ for $\tilde{b}_1 = 0$; $(3/12, 10/24)$ for $\tilde{b}_1 = 1$; $(4/18, 8/18)$ for $\tilde{b}_1 = e$;
     - $\tilde{b}_2 = 1$: $(14/24, 9/12)$ for $\tilde{b}_1 = 0$; $(7/12, 19/24)$ for $\tilde{b}_1 = 1$; $(10/18, 14/18)$ for $\tilde{b}_1 = e$;
     - $\tilde{b}_2 = e$: $(11/24, 12/12)$ for $\tilde{b}_1 = 0$; $(0/12, 13/24)$ for $\tilde{b}_1 = 1$; $(8/18, 10/18)$ for $\tilde{b}_1 = e$.
     Full unabridged 20,736-atom `Fraction` + 50-digit `mpmath.iv` certification gives
     $$\frac{1}{2} I(X^2; Y^2) \in [1.5179123984648576,\; 1.5179123984648577], \qquad
       \text{gap} \ge 0.0009198983206263\text{ bits}.$$
   - *Operational achievability from Shannon (1948) alone:* Any $(N, \mathcal{M})$ point-to-point
     code $(\mathrm{enc}, \mathrm{dec})$ on $W_{f_1, f_2}$ embeds directly into a blocklength-$2N$
     instantaneous relay code on $W_{\mathrm{CSI}}(4/5, 6)$ via periodic relay maps
     $X_{1, 2t-1} = f_1(Y_{1, 2t-1})$ and $X_{1, 2t} = f_2(Y_{1, 2t-1}, Y_{1, 2t})$ with identical
     joint distribution and average error probability. By Shannon's channel coding theorem for
     point-to-point DMCs, $C_{\mathrm{RWD}}(W_{\mathrm{CSI}}(4/5, 6)) \ge \frac{1}{2} I(X^2; Y^2)$.

2. **9-strategy uniform two-use CF witness on $W_{\mathrm{CSI}}(4/5, 2)$ (`certify_rwd_cm_suboptimality.py`, Part C):**
   All 2,304 nonzero atoms of the 7-tuple $(s, u, x^{(2)}, t^{(2)}, y^{(2)}, y_1^{(2)}, v)$
   (exact `Fraction` sum $= 1$) are verified directly for $X^{(2)} \perp T^{(2)}$,
   $Y_1^{(2)} \perp T^{(2)} \mid X^{(2)}$ (zero relay self-feedback), and
   $V \perp (X^{(2)}, Y^{(2)}) \mid (S, U, T^{(2)}, Y_1^{(2)})$, yielding in 50-digit `mpmath.iv`:
   - $\mathrm{pen}/2 \in [-1.72 \times 10^{-49}, +1.72 \times 10^{-49}]$;
   - $c_1/2 = c_3/2 = c_3'/2 \in [1.5173544708270169,\; 1.5173544708270170]$ (agreeing between
     EGN form (7) and original Chong–Motani 2011 Theorem 2 to $> 45$ digits);
   - $c_2/2 \in [1.9990979395214050,\; 1.9990979395214051]$.
   *(Audit correction: the original sentence "by pair simulation
   $C_{\mathrm{RC}}(\widetilde{W}^{(2)}) \le 2 C_{\mathrm{RC}}(\widetilde{W})$" is mis-stated — in the
   product $\mathrm{Lift}(W)^{\otimes 2}$ the override strategy is not even available. The correct
   object is $\mathrm{Lift}_c(W^{(2)})$, whose relay input is a causal two-use strategy
   $y_1^{(2)} \mapsto (x_{1,1}(y_{1,1}), x_{1,2}(y_{1,1}, y_{1,2}))$; every CF code on it is a
   length-$2n$ RWD code on $W$, so $C_{\mathrm{RC}}(\mathrm{Lift}_c(W^{(2)})) \le 2 C_{\mathrm{RWD}}(W) = 2 C_{\mathrm{RC}}(\mathrm{Lift}(W))$.)*
   Hence universal equality $\forall W,\; C_{\mathrm{RC}}(W) = R_{\mathrm{CM}}(W)$ is unconditionally
   refuted even over strictly causal DM-RCs with $p(y_1 \mid x, x_1) = p(y_1 \mid x)$.

---

### 3. Proof of Claim 3 (Multi-letter converse outer bounds and hybrid gain)

#### 3(a). Multi-letter converse on $W_{\mathrm{CSI}}(\epsilon, k)$ and $K_{\mathrm{BEC}}(\epsilon)$

Consider any blocklength-$n$ instantaneous relay code with uniform message $W$, encoder
$W \mapsto (B^n(W), M^n(W))$, and deterministic instantaneous relay
$R_i = \phi_i(\widetilde{B}^i, N^i)$ for $i = 1, \dots, n$. Let
$Y_a^n = B^n + R^n$, $Y_b^n = M^n + N^n \bmod k$, $E_i = \mathbf{1}\{\widetilde{B}_i = e\}$, and
define the past-observation auxiliary $S_i := \widetilde{B}^{i-1}$ and Shannon strategy
$T_i := \phi_i(\widetilde{B}^{i-1}, \cdot, N^{i-1}, \cdot)$.

1. **First upper bound (destination output bound):**
   - *On $W_{\mathrm{CSI}}(\epsilon, k)$ (where $Y^n = (Y_a^n, Y_b^n, E^n)$):*
     Since $E^n \perp W$, $I(W; Y^n) = H(Y_a^n, Y_b^n \mid E^n) - H(Y_a^n, Y_b^n \mid W, E^n)$.
     Given $(W, E^n)$, $(B^n, M^n, \widetilde{B}^n)$ are fixed and $Y_b^n$ determines $N^n$
     bijectively, which determines $R^n$ and $Y_a^n$; hence
     $H(Y_a^n, Y_b^n \mid W, E^n) = H(N^n) = n \log_2 k$. Since
     $H(Y_b^n \mid E^n, Y_a^n) \le n \log_2 k$,
     $$I(W; Y^n) \;\le\; H(Y_a^n \mid E^n) \;\le\; \sum_{i=1}^n H(B_i + R_i \mid E_i) \;\le\; n(1 - \epsilon)\log_2 3 + \epsilon \sum_{i=1}^n H(B_i + R_i \mid E_i = 1).$$
   - *On $K_{\mathrm{BEC}}(\epsilon)$ (where $k = 2$ and $Y^n = (Y_a^n, Y_b^n)$ without $E^n$):*
     Given $W$, $Y_b^n$ determines $N^n$ bijectively, so
     $H(Y_a^n, Y_b^n \mid W) = H(N^n) + H(R^n \mid W, N^n) = n + H(R^n \mid B^n, N^n)$,
     giving $I(W; Y^n) \le H(Y_a^n) - H(R^n \mid B^n, N^n)$. Expanding by the chain rule and
     conditioning further on $\widetilde{B}^{i-1}$ (which together with $N^{i-1}$ determines $T_i$,
     while $E_i$ remains independent of $(B^n, N^n, \widetilde{B}^{i-1})$):
     $$H(R^n \mid B^n, N^n) = \sum_{i=1}^n H(R_i \mid B^n, N^n, R^{i-1}) \ge \sum_{i=1}^n H(R_i \mid B^n, N^n, \widetilde{B}^{i-1}) = \sum_{i=1}^n H(R_i \mid B_i, N_i, T_i).$$
     Thus $I(W; Y^n) \le \sum_{i=1}^n \big[ H(B_i + R_i) - H(R_i \mid B_i, N_i, T_i) \big]$.

2. **Second upper bound (relay-reveal bound — identical on both channels):**
   Since $\widetilde{B}^n$ determines $E^n$, revealing $(\widetilde{B}^n, R^n)$ gives
   $$I(W; Y^n) \le I(W; \widetilde{B}^n, R^n, Y_a^n, Y_b^n) = I(W; \widetilde{B}^n) + I(W; R^n \mid \widetilde{B}^n) + I(W; Y_a^n \mid \widetilde{B}^n, R^n) + I(W; Y_b^n \mid \widetilde{B}^n, R^n, Y_a^n).$$
   By induction on $i$, $R^n = \Phi(\widetilde{B}^n, N^n)$ is a deterministic function of
   $(\widetilde{B}^n, N^n)$. Because $N^n \perp (W, B^n, \widetilde{B}^n)$, we have
   $(N^n, R^n) \perp (W, B^n) \mid \widetilde{B}^n$, so:
   - $I(W; R^n \mid \widetilde{B}^n) = 0$;
   - Given $R^n$, $Y_a^n = B^n + R^n$ determines $B^n$ bijectively, so
     $I(W; Y_a^n \mid \widetilde{B}^n, R^n) = H(B^n \mid \widetilde{B}^n, R^n) = H(B^n \mid \widetilde{B}^n)$,
     and $I(W; \widetilde{B}^n) + H(B^n \mid \widetilde{B}^n) = I(B^n; \widetilde{B}^n) + H(B^n \mid \widetilde{B}^n) = H(B^n)$;
   - Conditioned on $(\widetilde{B}^n, B^n, R^n)$, $N^n \perp W$, so
     $H(Y_b^n \mid W, \widetilde{B}^n, R^n, B^n) = H(N^n \mid \widetilde{B}^n, R^n)$ and hence
     $I(W; Y_b^n \mid \widetilde{B}^n, R^n, B^n) \le n \log_2 k - H(N^n \mid \widetilde{B}^n, R^n) = I(N^n; R^n \mid \widetilde{B}^n) = H(R^n \mid \widetilde{B}^n)$.

   Combining yields
   $$I(W; Y^n) \;\le\; H(B^n) + H(R^n \mid \widetilde{B}^n) \;\le\; \sum_{i=1}^n H(B_i \mid \widetilde{B}^{i-1}) + \sum_{i=1}^n H(R_i \mid \widetilde{B}^{i-1}, \widetilde{B}_i),$$
   using the Markov chain $\widetilde{B}^{i-1} - B^{i-1} - B_i$ for $H(B_i \mid B^{i-1}) \le H(B_i \mid \widetilde{B}^{i-1})$.

3. **Single-letterization:** Let $Q \sim \mathrm{Unif}(\{1, \dots, n\})$ independent of all other
   variables and set $S := (Q, \widetilde{B}^{Q-1})$, $B := B_Q$, $T := T_Q$, $R := R_Q$,
   $\widetilde{B} := \widetilde{B}_Q$, $E := E_Q$. Since $N^{i-1} \perp (B^n, \widetilde{B}^n)$ and
   $T_i$ is a function of $(\widetilde{B}^{i-1}, N^{i-1})$, we have $B \perp T \mid S$, and in
   particular $B \perp R \mid (S, E = 1)$. Applying Fano's inequality and letting $n \to \infty$
   proves both outer bounds:
   - *For $W_{\mathrm{CSI}}(\epsilon, k)$:* Let $\alpha := \Pr(B \ne R \mid E = 1)$,
     $p_s := \Pr(B = 1 \mid S = s)$, $q_s := \Pr(R = 1 \mid S = s, E = 1)$,
     $v_B := \mathbb{E}[p_S(1 - p_S)]$, and $v_R := \mathbb{E}[q_S(1 - q_S)]$. Since
     $B \perp R \mid (S, E = 1)$,
     $p_s(1 - q_s) + (1 - p_s)q_s = p_s(1 - p_s) + q_s(1 - q_s) + (p_s - q_s)^2$, so
     $v_B + v_R \le \alpha$. Using $H(R \mid S, \widetilde{B}) \le (1 - \epsilon) + \epsilon H(R \mid S, E = 1)$
     together with the strict monotonicity and concavity of $g(v) = h(\frac{1 - \sqrt{1 - 4v}}{2})$
     on $[0, 1/4]$ (originally cited to unverified Wave 1 Claim 2; direct proof in
     `2026-12-02-claude-audit.md`, item 6: with $t = \sqrt{1-4v}$,
     $g'(v) = \frac{2}{\ln 2}\sum_{j \ge 0} t^{2j}/(2j+1)$ is decreasing in $v$),
     $$H(B \mid S) + H(R \mid S, \widetilde{B}) \;\le\; (1 - \epsilon) + g(v_B) + \epsilon\, g(v_R) \;\le\; (1 - \epsilon) + G_\epsilon(\alpha),$$
     while $H(B + R \mid E = 1) \le h(\alpha) + 1 - \alpha$. On $[1/3, 1/2]$, the first bound is
     strictly decreasing and the second strictly increasing, yielding the unique closed-form
     intersection certified in `certify_rwd_outer_bounds.py` (Part A).
   - *For $K_{\mathrm{BEC}}(1/2)$:* Fix $S = s$ and define
     $a_{x, s} := \Pr(T(x, N) = 1 \mid S = s)$ for $x \in \{0, 1, e\}$. For each $b \in \{0, 1\}$,
     $H(R \mid S = s, B = b, N, T) = h(\epsilon)\,\Pr(T(b, N) \ne T(e, N) \mid S = s) \ge h(\epsilon)\,|a_{b, s} - a_{e, s}|$.
     Applying Gibbs' inequality with rational parameters $\theta = 54366/10^6$ and
     $r = (318817, 362366, 318817)/10^6$ decouples $a_0$ and $a_1$ for each fixed $a_e$ (each
     piecewise concave with closed-form optimum $\max(a_e, a_+)$ on $[a_e, 1]$ and
     $\min(a_e, a_-)$ on $[0, a_e]$), and exact Legendre maximization over $p \in [0, 1]$ reduces
     the entire 4D bound to a 1D interval check over $a_e \in [0, 1]$ certified in
     `certify_rwd_outer_bounds.py` (Part B): $\mathcal{O}(1/2) \le 1.5822700 < \log_2 3$.

#### 3(b). Certified hybrid witness on $K_{\mathrm{BEC}}(1/100)$

Take $S \sim \mathrm{Bern}(1/2)$, $U = B$, $M \sim \mathrm{Bern}(1/2)$ independent, $V = N$ (zero
penalty), and:
- In $S = 0$: $P(B = 1) = 47/200$, and $T$ picks $t_0 \equiv 0$, $t_1 \equiv 1$, and
  $t_2(\tilde{b}, n) = \mathbf{1}\{\tilde{b} = 1\}$ with probabilities $(142, 47, 11)/200$.
- In $S = 1$: mirror image ($P(B = 1) = 153/200$, $T$ picks $t_0 \equiv 0$, $t_1 \equiv 1$,
  $t_3(\tilde{b}, n) = \mathbf{1}\{\tilde{b} \ne 0\}$ with probabilities $(47, 142, 11)/200$).
Full 96-atom 7-tuple evaluation in `certify_rwd_outer_bounds.py` (Part C) certifies
$R_{\mathrm{CM}}^{\mathrm{SS}}(K_{\mathrm{BEC}}(1/100)) \ge 1.583337372498 > 1.582264980470 \ge C_{\mathrm{RC}}(K) \ge C_{\mathrm{RC}}(K_{\mathrm{BEC}}(1/100))$.

## Novelty check

We consulted `problems/relay-without-delay.md`, `lean/InfoTheory/Problems/RelayWithoutDelay.lean`,
all Wave 1 relay-channel attempts in `attempts/relay-channel/` (in particular
`2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`), El Gamal–Hassanpour
(ISIT 2005), El Gamal–Hassanpour–Mammen (IEEE TIT 53(10), 2007), El Gamal–Kim (2011, Sec. 16.7.2),
Chong–Motani (IEEE TIT 57(3), 2011), and web searches for
`"relay without delay" "Chong" "Motani" OR "suboptimal" "Shannon strategy"`,
`"instantaneous relay" "two-letter" OR "2-letter" OR "multi-letter" "cut-set" "strictly"`, and
`"relay without delay" "cut-set bound" "not tight" OR "strictly" OR "outer bound" OR "converse"`.

- El Gamal–Hassanpour–Mammen (2007) solved degraded, reversely degraded, and semideterministic
  DM-RCs without delay and established the Shannon-strategy cut-set bound
  $C_{\mathrm{cutset}}^{\mathrm{RWD}}$ and Shannon-strategy lifted inner bounds. We found no
  prior proof that Shannon-strategy Chong–Motani Theorem 2 $R_{\mathrm{CM}}^{\mathrm{SS}}$ is
  strictly suboptimal on a DM-RC without delay—let alone beaten by a 1-line deterministic two-use
  instantaneous relay using only Shannon's 1948 point-to-point channel coding theorem.
- In Wave 1 (`2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`), the
  disproof of Chong–Motani (2011) Theorem 2 on $K_{\mathrm{AND}}$ relied crucially on relay
  self-feedback $Y_r = (B \cdot R, N)$. Claim 2(c) here appears to be the first example (priority not
  established; audit wording correction — Theorem 2 itself is not disproved) of a strictly causal DM
  relay channel whose relay observation $W_1(y_1 \mid x)$ is independent of the relay's transmitted
  input and whose capacity strictly exceeds the Chong–Motani (2011) Theorem 2 rate.
- While Wu–Barnes–Özgür (2017, 2019) proved strict cut-set gaps on symmetric *primitive* relay
  channels (where instantaneous relaying yields zero gain over strictly causal relaying), Claim 3
  establishes elementary Shannon-inequality multi-letter converses strictly beating
  $C_{\mathrm{cutset}}^{\mathrm{RWD}} = \log_2 3$ on genuinely non-primitive, non-degraded,
  non-semideterministic DM-RCs without delay where instantaneous relaying strictly outperforms
  strictly causal relaying. As always, absence from searches is not an absolute priority claim and
  invites expert verification.

## Verification

Both certification scripts live under `attempts/relay-without-delay/code/wave3-nit/` and were
independently re-run with `.venv/bin/python` (NumPy, `mpmath` at 60-digit `mpf` / 50-digit
`mpmath.iv`):

1. `.venv/bin/python attempts/relay-without-delay/code/wave3-nit/certify_rwd_cm_suboptimality.py`
   - **Part A:** Certifies $(1/5)\log_2 3 + 6/5 \in [1.5169925001442312363, 1.5169925001442312363]$,
     matches 1-letter deterministic relaying on $W_{\mathrm{CSI}}(4/5, 6)$ and 3-strategy CF on
     $W_{\mathrm{CSI}}(4/5, 2)$ to $> 45$ digits, and verifies Lemmas A, B, and
     $H(\mathrm{Bern}(p)+\mathrm{Bern}(q)) \le 1 + \frac{1}{4}(h(p)+h(q))$ on a $200 \times 200$
     grid (max violation $0.0$).
   - **Part B:** Certifies both deterministic two-use instantaneous witnesses on
     $W_{\mathrm{CSI}}(4/5, 6)$ over all $144 \times 1296$ pairs (20,736 nonzero exact-`Fraction`
     atoms, every channel row summing to $1$):
     - Witness B1 ($a = 19/80$): $\frac{1}{2} I(X^2; Y^2) \in [1.5173544708270169, 1.5173544708270170]$ (gap $\ge 0.000361970682$ bits);
     - Witness B2 ($a = 3/14$): $\frac{1}{2} I(X^2; Y^2) \in [1.5179123984648576, 1.5179123984648577]$ (gap $\ge 0.000919898320$ bits).
   - **Part C:** Certifies the 9-strategy uniform two-use CF witness on $W_{\mathrm{CSI}}(4/5, 2)$
     over all 2,304 exact-`Fraction` 7-tuple atoms, verifying $X^{(2)} \perp T^{(2)}$,
     $Y_1^{(2)} \perp T^{(2)} \mid X^{(2)}$, $V \perp (X^{(2)}, Y^{(2)}) \mid (S, U, T^{(2)}, Y_1^{(2)})$,
     $\mathrm{pen} = 0$, $c_1/2 = c_3/2 = c_3'/2 \ge 1.517354470827$, and $c_2/2 \ge 1.999097939521$.
   - **Part D:** Verifies $R(0) = R_{\mathrm{CM}}^{\mathrm{SS}}$ to $> 50$ digits and
     $R'(0) = \epsilon(1 - \epsilon)/3$ to $> 35$ digits at $\epsilon \in \{4/5, 5/6, 9/10\}$.

2. `.venv/bin/python attempts/relay-without-delay/code/wave3-nit/certify_rwd_outer_bounds.py`
   - **Part A:** Certifies $\alpha^* \in [0.3421939873671862682, 0.3421939873671862682]$,
     $\mathcal{O}^{\mathrm{CSI}}(4/5) \in [1.5847595043435777585, 1.5847595043435777585]$
     (gap $\ge 0.000202996377$ bits below $\log_2 3$), $\epsilon_{\mathrm{crit}} \in [0.745344274680, 0.745344274681]$,
     and checks both multi-letter converse inequalities on 200 random $n = 2$ RWD codes (max
     violations $-5.67 \times 10^{-2}$ and $-1.91 \times 10^{-1} \le 0$).
   - **Part B:** Certifies $\mathcal{O}(1/2) \le 1.5822700 < \log_2 3$ on $K_{\mathrm{BEC}}(1/2)$
     via a 48,207-interval 1D dual-Legendre `mpmath.iv` check (cut-set gap $\ge 0.00269250$ bits),
     plus a 2,000-point random dual self-test (max difference $-9.72 \times 10^{-3} \le 0$).
   - **Part C:** Certifies the 96-atom 7-tuple hybrid witness on $K_{\mathrm{BEC}}(1/100)$:
     $R_{\mathrm{CM}}^{\mathrm{SS}}(K_{\mathrm{BEC}}(1/100)) \ge 1.583337372498 > 1.582264980470 \ge C_{\mathrm{RC}}(K)$
     (gain $\ge 0.00107239$ bits).

Not done: Lean 4 formalization of Claims 1–3, and resolution of the formal computability proxy
`InfoTheory.Problems.RelayWithoutDelay.Statement` (whether $C_{\mathrm{RWD}}(W_1, W_2)$ is
Turing-computable for all rational factorized DM-RCs without delay remains open).

## Verification (claude-opus-5-5, 2026-12-02)

Adversarial audit: `attempts/relay-without-delay/2026-12-02-claude-audit.md`; independent code
`attempts/relay-without-delay/code/audit-2026-12-02/audit_rwd_independent.py` (written from scratch;
numpy + mpmath).

- Both wave3-nit scripts re-run: all assertions pass, all printed numbers reproduced.
- Claim 1 **survives**: every step of the $c_3$ upper bound re-derived by hand (EGN form (7) third
  constraint $= I(X,T;Y\mid S,U) + I(U;Y_1\mid S,T) - \text{pen}$); multi-start maximisation of $c_3$
  alone over all 64 strategies with $|S|,|U| \le 3$ never exceeds the closed form
  ($\epsilon = 0.8, 0.9, 1$).
- Claim 2(a),(b) **survive**: slope $\epsilon(1-\epsilon)/3$ re-derived; B1/B2 witnesses reproduced by
  exact 144×1296 enumeration (1.5173544708, 1.5179123985); Blahut–Arimoto capacities of the induced
  DMCs are 1.5173571 / 1.5179152 (per use).
- Claim 2(c) **survives with corrections** (applied in place above): "disproof of Chong–Motani
  Theorem 2" → non-tightness of its rate; "first" → priority not established; the strictly causal
  channel has a 64-letter relay alphabet; the "pair simulation" step replaced by the correct causal-lift
  block argument; uses the CF theorem in addition to Shannon's.
- Claim 3(a),(b) outer bounds **survive**: converse derivations re-derived; concavity of $g$ now has a
  direct proof (audit item 6); $\mathcal{O}^{\mathrm{CSI}}(4/5) = 1.584759504343578$ and
  $\epsilon_{\mathrm{crit}} = 0.74534427468$ reproduced; dual for $\mathcal{O}(1/2)$ maximises to
  $\approx 1.5822654 \le 1.58227$ on an independent $61^4$ grid + refinement.
- Hybrid comparison with $C_{\mathrm{RC}}(K)$ moved to new Claim 4 `[sketch]`: depends on the
  unverified Wave-1 converse.
- Nothing here bears on the frozen Lean `Statement` (computability of $C_{\mathrm{RWD}}$).
- Citation note: the El Gamal–Gohari–Nair reference ("IEEE TIT vol. 72, no. 7, 2026") could not be
  verified; `AGENT-BOARD.md` records the paper as IEEE ITW 2021.

## Dead ends

- **Noiseless masked-MAC $K$ under instantaneous relaying.** On the Wave 1 channel $K$
  ($Y_1 = (B, N)$, $Y = (B + R, M \oplus N)$), an instantaneous relay trivially achieves the full
  cut-set bound $\log_2 3$ memorylessly via $f(0, n) = n$, $f(1, n) = 1$ at $B \sim \mathrm{Bern}(1/3)$:
  whenever $B = 0$, the relay forwards $N$ directly so the destination decodes $M$ on the spot,
  giving $h(1/3) + \frac{2}{3} = \log_2 3$. Thus $K$ collapses under zero delay and cannot separate
  any RWD bounds.
- **Binary coherent-beamforming erasure channel $W_{\mathrm{BF}}^{\mathrm{BEC}}(e)$.** Testing
  $X, X_1 \in \{0, 1\}$, $Y_1 = \mathrm{BEC}_e(X)$, and $Y = X$ if $X = X_1$ else $\mathrm{Bern}(1/2)$
  showed that two-use fallback relaying ($R_2 = Y_{1,1}$ when $Y_{1,2} = e$) consistently scored
  below 1-letter instantaneous relaying across $e \in [0.2, 0.7]$ (by $-0.005$ to $-0.016$ bits):
  correlating $(X_1, X_2)$ reduced $H(X_1, X_2)$ faster than fallback relaying reduced the erasure
  mismatch rate.
- **Pure deterministic two-use instantaneous relaying on $W_{\mathrm{CSI}}(4/5, k)$ with $k \in \{2, 3, 4\}$.**
  When $6 \nmid k$, a single deterministic function $f_1(\tilde{b}_1, n_1)$ cannot simultaneously
  realize both the $\frac{1}{3}/\frac{2}{3}$ split needed at $E = 0$ and the $\frac{1}{2}$ split
  needed at $E = 1$, leaving $\frac{1}{2} R_{\mathrm{inst}}(W_{\mathrm{CSI}}(4/5, k)^{(2)})$
  below $R_{\mathrm{CM}}^{\mathrm{SS}}$ by $-0.0116$ ($k = 2$), $-0.0177$ ($k = 3$), and $-0.0029$
  ($k = 4$) bits. Passing to $k = 6$ (for deterministic point-to-point relaying) or to 9-strategy
  two-use Compress-Forward at $k = 2$ eliminated this discretization gap completely.
- **Attempting to beat $R_{\mathrm{CM}}^{\mathrm{SS}}$ on CSI-free $K_{\mathrm{BEC}}(\epsilon)$.**
  Without $E$ in $Y$, conditioning $R_2$ on the random erasure outcome $\widetilde{B}_1$ injects a
  non-zero penalty $-H(R^2 \mid B^2, N^2)$ proportional to $h(\epsilon)$ that swamps the two-use
  correlation gain. Moving the deterministic indicator $E = \mathbf{1}\{\widetilde{B} = e\}$ into
  $Y$ (preserving the valid factorized RWD law $W_1(y_1 \mid x)\, W_2(y \mid x, x_1, y_1)$) drove
  this penalty identically to zero.
- **Claiming $I(B^n; \widetilde{B}^n) = (1 - \epsilon) H(B^n)$ to tighten Bound 2.** Testing on
  $n = 2$ repetition ($B_1 = B_2 \sim \mathrm{Bern}(1/2)$) immediately caught that
  $I(B^n; \widetilde{B}^n) = (1 - \epsilon)\sum_{i=1}^n H(B_i \mid \widetilde{B}^{i-1})$ can exceed
  $(1 - \epsilon) H(B^n)$ ($1 - \epsilon^2 > 1 - \epsilon$). Bound 2 instead uses only the exact
  identity $I(B^n; \widetilde{B}^n) + H(B^n \mid \widetilde{B}^n) = H(B^n)$ and the Markov
  inequality $H(B_i \mid B^{i-1}) \le H(B_i \mid \widetilde{B}^{i-1})$, which holds unconditionally.

## References

- Prior attempts consulted:
  `attempts/relay-channel/2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`
  (0 prior attempts existed in `attempts/relay-without-delay/`).
- C. E. Shannon, "A mathematical theory of communication," *Bell Syst. Tech. J.*, vol. 27,
  pp. 379–423 and 623–656, 1948.
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory*,
  vol. 25, no. 5, pp. 572–584, 1979.
- A. El Gamal and N. Hassanpour, "Relay without delay," in *Proc. IEEE Int. Symp. Inf. Theory
  (ISIT)*, pp. 1078–1080, 2005.
- A. El Gamal, N. Hassanpour, and J. Mammen, "Relay networks with delays," *IEEE Trans. Inf.
  Theory*, vol. 53, no. 10, pp. 3413–3431, 2007.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Sec. 16.7.2.
- H.-F. Chong and M. Motani, "On achievable rates for the general relay channel," *IEEE Trans. Inf.
  Theory*, vol. 57, no. 3, pp. 1249–1266, 2011 (Theorem 2).
- A. El Gamal, A. Gohari, and C. Nair, "Achievable rates for the relay channel with orthogonal
  receiver components," *IEEE Trans. Inf. Theory*, vol. 72, no. 7, pp. 4508–4521, 2026 (eq. (7)).
- X. Wu, L. P. Barnes, and A. Özgür, "The capacity of the relay channel: Solution to Cover's
  problem in the Gaussian case," *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 255–275, 2019.
- Verification scripts:
  - `attempts/relay-without-delay/code/wave3-nit/certify_rwd_cm_suboptimality.py`
  - `attempts/relay-without-delay/code/wave3-nit/certify_rwd_outer_bounds.py`
