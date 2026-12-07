---
problem: reed-muller-capacity-general-dmc
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove an **Asymmetric More-Capable Sandwich Theorem** for arbitrary finite binary-input DMCs $W$: fixing both the uniform-input mutual information $I = I_{\mathrm{unif}}(W)$ and the fair-prior divergence skew $\Delta = \frac{1}{2}(D(W_0 \| \bar{W}) - D(W_1 \| \bar{W}))$, every $W$ is sandwiched in the more-capable order between a unique 2-output binary asymmetric channel and a unique 3-output binary asymmetric erasure channel,
$$\mathrm{BAC}_{I, \Delta} \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I, \Delta}.$$
This generalizes the symmetric/uniform-optimal $\mathrm{BSC}(I) \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BEC}(I)$ sandwich (`2026-12-03-codex-attack-reed-muller-dmc.md`) to all asymmetric channels and reduces the vanishing-unnormalized-entropy version of Problem #31 to 2-output channels $\mathrm{BAC}(\alpha, \beta)$. Combining this sandwich with an exact closed-form characterization of the largest more-capable BSC below any $\mathrm{BAC}(\alpha, \beta)$ and a sharp divergence–mutual-information inequality, we prove that plain Reed–Muller codes unconditionally achieve strictly more than $\frac{1}{2 \ln 2} \approx 72.13\%$ of $I_{\mathrm{unif}}(W)$ under average block-MAP decoding on **every** informative binary-input DMC $W$ (with the constant $\frac{1}{2 \ln 2}$ sharp in the noisy Z-channel limit, whereas all prior bounds collapsed to $0\%$ of $I_{\mathrm{unif}}$ as $d \to 1^-$). Finally, we introduce a generalized **mismatched aligned-score KL-contraction bound** coupled with a **more-capable BMS mixture**, strictly improving all prior achievable-rate thresholds on $Z(d)$ and general $\mathrm{BAC}(\alpha, \beta)$ (for instance reaching $99.57\%$ of $I_{\mathrm{unif}}(Z(0.05))$, $93.50\%$ at $d=0.2$, $81.70\%$ at $d=0.5$, and $99.98\%$ on $\mathrm{BAC}(0.10, 0.11)$ where exact-LLR contraction fails with $\eta = 1$).

## Approach

We first examined whether the full open problem (achieving $I_{\mathrm{unif}}(W)$ on every binary-input DMC, including $Z(d)$) can be resolved directly via existing BMS proof architectures (Reeves–Pfister 2024, Abbe–Sandon 2023, Pfister–Reeves 2025/2026) or via a linearly tilted more-capable comparison for balanced-coordinate linear codes. Both routes encounter sharp obstructions (documented in Dead Ends): (i) every known RM capacity proof relies on coset invariance $H(X^N \mid Y^N, X^N \in v + C) = H(X^N \mid Y^N, X^N \in C)$, which fails on asymmetric channels even at $N = 8$ (where the plain code $\mathrm{RM}(3,1)$ is strictly the *worst* coset on $Z(d)$); and (ii) because $I_p(W) - I_p(B)$ vanishes at both $p = 0$ and $p = 1$, no nonzero linear tilt $\alpha(p - 1/2)$ can lie below $I_p(W) - I_p(B)$ on $[0, 1]$.

These obstructions motivated three positive lines of attack:
1. **Asymmetric extremal channels in the more-capable order:** Drop the $\Delta = 0$ restriction in the Rolle-theorem interpolation proof of `2026-12-03-codex-attack-reed-muller-dmc.md` and solve for the 4-parameter contact polynomial with two distinct contacts $\{-b, +a\}$ (for the lower bound) or $\{-1, t_0, +1\}$ (for the upper bound). A connectedness argument on $(0, 1)^3$ (resp. $(-1, 1) \times (0, 1)$) establishes the sign of the quadratic numerator of the second derivative globally, yielding the full asymmetric sandwich $\mathrm{BAC}_{I,\Delta} \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I,\Delta}$.
2. **Exact more-capable symmetric capacity $C_{\mathrm{mc\text{-}BMS}}(W)$:** Rather than degrading $W$ to a BMS channel (`2026-12-02-codex-open-codes.md`), compare $W$ in the weaker *more-capable* order against $\mathrm{BSC}(q)$ and transfer Abbe–Sandon's $2^{-2^{\Omega(\sqrt{m})}}$ block-error rate via tensorization of conditional entropy. On any $\mathrm{BAC}(\alpha, \beta)$, the $p^2$ terms in the numerator of $\frac{d^2}{dp^2}[I_p(\mathrm{BAC}) - I_p(\mathrm{BSC})]$ cancel identically, reducing $\mathrm{BSC}(q) \preceq_{\mathrm{mc}} \mathrm{BAC}(\alpha, \beta)$ to the single endpoint-divergence condition $(1-2q)\ln\frac{1-q}{q} \le \min(D(W_0\|W_1), D(W_1\|W_0))$. A 6-line Rolle proof shows $Z(d)$ minimizes $D(W_0\|W_1)$ for fixed $I_{\mathrm{unif}}$, yielding the sharp universal ratio $\frac{1}{2 \ln 2}$.
3. **Mismatched aligned-score contraction + more-capable mixture:** On any $\mathrm{BAC}(\alpha, \beta)$ with $\alpha \ne \beta$ (and on $Z(d)$), the exact aligned-LLR rows have disjoint supports ($\eta(V_{\mathrm{MAP}}) = 1$), rendering the exact-LLR criterion of `2026-12-03-codex-attack-reed-muller-dmc.md` vacuous. Replacing exact MAP by a *mismatched* (possibly randomized) signed score kernel $K : \mathcal{Y} \to \mathcal{S}$ calibrated to a BMS comparison channel $B_K$ collapses $\eta(V_K)$ while retaining nearly all of $I_{\mathrm{unif}}$, and mixing $W$ with a *more-capable* BMS channel $B \preceq_{\mathrm{mc}} W$ (rather than a degraded one) strictly upgrades the mixture formula everywhere.

## Claims

1. **[proved]** **(Asymmetric More-Capable Sandwich Theorem.)** Let $W : \{0, 1\} \to \mathcal{Y}$ be a finite binary-input DMC with $I_{\mathrm{n}} := I_{\mathrm{unif}}(W)\ln 2 \in (0, \ln 2)$ and fair-prior divergence skew $\Delta := \frac{1}{2}(D(W_0 \| \bar{W}) - D(W_1 \| \bar{W}))$, where $\bar{W} = \frac{1}{2}(W_0 + W_1)$.
   - *(Feasible region)* $|\Delta| \le \Delta_{\max}(I_{\mathrm{n}})$, where $\Delta_{\max}(I_{\mathrm{n}}) = \Delta(Z(d))$ for the unique $d \in (0, 1)$ with $I_{\mathrm{unif}}(Z(d)) = I_{\mathrm{n}} / \ln 2$; equality holds if and only if $W$ has the posterior-bias law of $Z(d)$ or $\widetilde{Z}(d)$.
   - *(Unique extremal channels)* There exist a unique 2-output binary asymmetric channel $\mathrm{BAC}_{I_{\mathrm{n}}, \Delta}$ (posterior biases $\{-b, +a\}$, $a, b \in (0, 1]$) and a unique 3-output binary asymmetric erasure channel $\mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$ (posterior biases $\{-1, t_0, +1\}$, $t_0 \in (-1, 1)$) matching both $I_{\mathrm{n}}$ and $\Delta$.
   - *(Sandwich)* For every input distribution $p \in [0, 1]$,
     $$I_p(\mathrm{BAC}_{I_{\mathrm{n}}, \Delta}) \le I_p(W) \le I_p(\mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}), \qquad \text{i.e.,} \quad \mathrm{BAC}_{I_{\mathrm{n}}, \Delta} \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}.$$
     Strict inequality holds at every $p \in (0, 1) \setminus \{1/2\}$ unless $W$ has the same posterior-bias law as the respective extremal channel.

2. **[proved]** **(Reduction to 2-Output BACs.)** For every finite binary-input DMC $W$, every binary code $C \subseteq \mathbb{F}_2^N$, and uniform codeword $X^N \sim \mathrm{Unif}(C)$,
   $$H(X^N \mid Y_W^N) \le H(X^N \mid Y_{\mathrm{BAC}_W}^N).$$
   Consequently, if plain Reed–Muller codes achieve vanishing unnormalized conditional entropy $H(X^N \mid Y_{\mathrm{BAC}}^N) \to 0$ (equivalently, block-MAP error $o(2^{-m})$, such as Abbe–Sandon's $2^{-2^{\Omega(\sqrt{m})}}$ rate) at every rate $R < I_{\mathrm{unif}}(\mathrm{BAC})$ on every 2-output binary asymmetric channel $\mathrm{BAC}(\alpha, \beta)$, then plain Reed–Muller codes achieve $I_{\mathrm{unif}}(W)$ under average block-MAP decoding on **every** finite binary-input DMC $W$ (resolving the frozen statement).

3. **[proved]** **(Exact More-Capable BSC Threshold on BACs, Sharp Divergence–MI Inequality, and Universal $\frac{1}{2 \ln 2}$ Guarantee.)** Define the more-capable symmetric capacity $C_{\mathrm{mc\text{-}BMS}}(W) := \sup \{ C(B) : B \text{ is BMS},\, B \preceq_{\mathrm{mc}} W \} = \sup \{ 1 - h_2(q) : q \in [0, 1/2],\, \mathrm{BSC}(q) \preceq_{\mathrm{mc}} W \}$.
   - *(Achievability)* Plain Reed–Muller codes achieve every rate $R < C_{\mathrm{mc\text{-}BMS}}(W)$ under average block-MAP decoding on $W$, with $H(X^N \mid Y_W^N) \le 2^{-2^{\Omega(\sqrt{m})}} \to 0$.
   - *(Exact formula for all 2-output BACs)* For any $\mathrm{BAC}(\alpha, \beta)$ with $\alpha, \beta \ge 0$, $\alpha + \beta < 1$, and $q \in (0, 1/2)$,
     $$\mathrm{BSC}(q) \preceq_{\mathrm{mc}} \mathrm{BAC}(\alpha, \beta) \iff (1 - 2q)\ln\frac{1 - q}{q} \le \min\big(D(W_0 \| W_1),\, D(W_1 \| W_0)\big).$$
     In particular, for the Z-channel $Z(d)$ ($0 < d < 1$), $C_{\mathrm{mc\text{-}BMS}}(Z(d)) = 1 - h_2(q^*(d))$, where $q^*(d) \in (0, 1/2)$ uniquely solves $(1 - 2q^*)\ln\frac{1 - q^*}{q^*} = \ln\frac{1}{d}$.
   - *(Sharp divergence–MI inequality)* For every binary-input DMC $W$ with $I_{\mathrm{unif}}(W) = I_{\mathrm{unif}}(Z(d)) \in (0, 1)$,
     $$\min\big(D(W_0 \| W_1),\, D(W_1 \| W_0)\big) \ge \ln\frac{1}{d},$$
     with equality if and only if $W$ has the posterior-bias law of $Z(d)$ or $\widetilde{Z}(d)$.
   - *(Universal constant-fraction guarantee)* For **every** informative finite binary-input DMC $W$,
     $$C_{\mathrm{mc\text{-}BMS}}(W) > \frac{1}{2 \ln 2}\, I_{\mathrm{unif}}(W) \approx 0.721348\, I_{\mathrm{unif}}(W).$$
     Hence plain Reed–Muller codes unconditionally achieve more than $\frac{1}{2 \ln 2} I_{\mathrm{unif}}(W)$ under block-MAP on every binary-input DMC. The constant $\frac{1}{2 \ln 2}$ is sharp, achieved by $Z(d)$ as $d \to 1^-$.

4. **[proved]** **(Mismatched Aligned-Score KL-Contraction Bound and More-Capable Mixture.)** Let $W : \{0, 1\} \to \mathcal{Y}$ be a finite binary-input DMC, let $\mathcal{S}$ be a finite alphabet equipped with an involution $s \mapsto -s$, and let $K : \mathcal{Y} \to \mathcal{S}$ be any stochastic kernel. Define the degraded channel $\widetilde{W} = K \circ W$, the aligned channel $V_K(s \mid x) = \widetilde{W}((-1)^x s \mid x)$ (where $(-1)^0 s = s$, $(-1)^1 s = -s$), its average $Q_K = \frac{1}{2}(V_{K,0} + V_{K,1})$, its uniform-reference KL contraction $\eta_K := \sup_{p \ne U} \frac{D(p V_K \| U V_K)}{D(p \| U)}$, and the BMS comparison channel $B_K(s \mid 0) = Q_K(s)$, $B_K(s \mid 1) = Q_K(-s)$ of capacity $C_K := C(B_K)$.
   - *(Finite-length bound)* For every binary linear code $C \subseteq \mathbb{F}_2^N$,
     $$P_e(C, W) \le P_e(C, B_K) + d_{\mathrm{TV}}(P_{V_K, C}, Q_K^{\otimes N}) \le P_e(C, B_K) + \sqrt{\frac{\ln 2}{2}\, H\big(X_{C^\perp} \mid Y_{\mathrm{BEC}(\eta_K)}\big)},$$
     where $H$ is in bits.
   - *(Asymptotic more-capable mixture)* Putting $s_{\mathrm{mc}} := C_{\mathrm{mc\text{-}BMS}}(W)$, plain Reed–Muller codes achieve every rate $R < T_{\mathrm{mc}}(W; K)$ under average block-MAP decoding on $W$, where
     $$T_{\mathrm{mc}}(W; K) := \begin{cases} \max(s_{\mathrm{mc}}, C_K), & \text{if } \eta_K \le C_K \text{ or } C_K \le s_{\mathrm{mc}}, \\[4pt] s_{\mathrm{mc}} + \dfrac{s_{\mathrm{mc}}(C_K - s_{\mathrm{mc}})}{\eta_K - (C_K - s_{\mathrm{mc}})}, & \text{if } \eta_K > C_K > s_{\mathrm{mc}}. \end{cases}$$
     Optimizing over $K$ strictly improves all prior bounds in the repository on $Z(d)$ for every $d \in (0, 1)$ (reaching e.g. $0.85134/0.85500 = 99.57\%$ at $d=0.05$, $0.57031/0.60999 = 93.50\%$ at $d=0.2$, $0.25433/0.31128 = 81.70\%$ at $d=0.5$, and $0.03821/0.05190 = 73.62\%$ at $d=0.9$) and on $\mathrm{BAC}(\alpha, \beta)$ (reaching e.g. $0.51535/0.51547 = 99.98\%$ on $\mathrm{BAC}(0.10, 0.11)$ where exact-LLR contraction gives $\eta = 1$).

## Details

### 1. Proof of Claim 1 (Asymmetric More-Capable Sandwich Theorem)

Work in nats throughout this section. Discard outputs with $\bar{W}(y) = 0$. Under $Y \sim \bar{W} = \frac{1}{2}(W_0 + W_1)$, define the posterior bias
$$B := \frac{W_0(Y) - W_1(Y)}{W_0(Y) + W_1(Y)} \in [-1, 1],$$
so that $\mathbb{E}[B] = 0$, $W_0(y) = (1 + B(y))\bar{W}(y)$, and $W_1(y) = (1 - B(y))\bar{W}(y)$. Recall the continuous functions on $[-1, 1]$ from `2026-12-03-codex-attack-reed-muller-dmc.md`:
$$\psi(t) := (1+t)\ln(1+t) - t, \qquad g(t) := \frac{\psi(t) + \psi(-t)}{2}, \qquad k(t) := \frac{\psi(t) - \psi(-t)}{2},$$
with the conventions $0 \ln 0 = 0$, $g(\pm 1) = \ln 2$, $k(1) = \ln 2 - 1 = -k(-1)$. On $(-1, 1)$ they satisfy
$$g'(t) = \frac{1}{2}\ln\frac{1+t}{1-t}, \qquad k'(t) = \frac{1}{2}\ln(1 - t^2), \qquad g''(t) = \frac{1}{1 - t^2}, \qquad k''(t) = \frac{-t}{1 - t^2}.$$
Under prior $P_u(X = 0) = (1+u)/2$, $P_u(X = 1) = (1-u)/2$ ($u \in [-1, 1]$), the output distribution has density $1 + u B$ with respect to $\bar{W}$, giving the identity
$$J_W(u) := I(X; Y) = \frac{1+u}{2} D(W_0 \| \bar{W}) + \frac{1-u}{2} D(W_1 \| \bar{W}) - D(P_u W \| \bar{W}) = I_{\mathrm{n}} + u \Delta - \mathbb{E}[\psi(u B)], \tag{1}$$
where $I_{\mathrm{n}} = \mathbb{E}[g(B)]$ and $\Delta = \mathbb{E}[k(B)]$.

#### Step 1a: Exact feasible region $|\Delta| \le \Delta_{\max}(I_{\mathrm{n}})$
For $a \in [0, 1]$, the Z-channel with posterior-bias atoms $\{-1, +a\}$ (i.e. $Z(d)$ with $d = \frac{1-a}{1+a}$) has weights $w_a = \frac{1}{1+a}$, $w_{-1} = \frac{a}{1+a}$, uniform-input mutual information $h_Z(a) := \frac{g(a) + a \ln 2}{1+a}$, and skew $\Delta_Z(a) := \frac{k(a) - a k(1)}{1+a}$. Since $h_Z'(a) = \frac{(1+a)g'(a) - g(a) + \ln 2}{(1+a)^2} > 0$ (by convexity of $g$, $a g'(a) \ge g(a)$), $h_Z$ is a strictly increasing bijection from $[0, 1]$ to $[0, \ln 2]$. Fix $I_{\mathrm{n}} \in (0, \ln 2)$ and let $a_Z \in (0, 1)$ satisfy $h_Z(a_Z) = I_{\mathrm{n}}$.

Choose $(c_0, \beta, \alpha) \in \mathbb{R}^3$ so that $L(t) := c_0 + \beta t + \alpha g(t) - k(t)$ satisfies $L(-1) = L(a_Z) = L'(a_Z) = 0$. (The $3 \times 3$ linear system is nonsingular: if $c_0 + \beta t + \alpha g(t)$ vanishes at $-1, a_Z$ with zero derivative at $a_Z$, Rolle's theorem gives a zero of its second derivative $\frac{\alpha}{1-t^2}$ in $(-1, a_Z)$, forcing $\alpha = 0$, hence $c_0 = \beta = 0$.) Applying Rolle's theorem to $L$ on $[-1, a_Z]$ produces a zero of $L'$ in $(-1, a_Z)$; since $L'(a_Z) = 0$, a second application of Rolle's theorem gives a zero $r \in (-1, a_Z)$ of
$$L''(t) = \frac{\alpha + t}{1 - t^2}.$$
Hence $\alpha = -r$ and $L''(t) = \frac{t - r}{1 - t^2}$ is strictly negative on $(-1, r)$ and strictly positive on $(r, 1)$. Thus $L$ is strictly convex on $[r, 1]$ with $L(a_Z) = L'(a_Z) = 0$, giving $L(t) \ge 0$ on $[r, 1]$ (strictly for $t \ne a_Z$, in particular $L(r) > 0$), and $L$ is strictly concave on $[-1, r]$ with $L(-1) = 0$ and $L(r) > 0$, giving $L(t) > 0$ on $(-1, r]$. Therefore $L(t) \ge 0$ for all $t \in [-1, 1]$ with equality only at $t \in \{-1, a_Z\}$. Taking expectations over any posterior bias $B$ with $\mathbb{E}[B] = 0$ and $\mathbb{E}[g(B)] = I_{\mathrm{n}}$ gives
$$\Delta = \mathbb{E}[k(B)] \le c_0 + \alpha I_{\mathrm{n}} = \mathbb{E}[k(B_Z)] = \Delta_Z(a_Z) =: \Delta_{\max}(I_{\mathrm{n}}),$$
with equality if and only if $\mathrm{supp}(B) \subseteq \{-1, a_Z\}$ (which uniquely determines the law of $B$ from $\mathbb{E}[B] = 0$). Reflecting $B \mapsto -B$ gives $\Delta \ge -\Delta_{\max}(I_{\mathrm{n}})$, with equality if and only if $W$ has the posterior-bias law of $\widetilde{Z}(d)$.

#### Step 1b: Lower bound $\mathrm{BAC}_{I_{\mathrm{n}}, \Delta} \preceq_{\mathrm{mc}} W$ and existence/uniqueness of $\mathrm{BAC}_{I_{\mathrm{n}}, \Delta}$
First consider any interior pair $(a, b) \in (0, 1)^2$ and any $u \in (0, 1)$. Define the 4-parameter family
$$F(t) := c_0 + \beta t + \lambda g(t) + \gamma k(t) - \psi(u t), \qquad t \in [-1, 1],$$
and impose the four Hermite interpolation conditions $F(-b) = F'(-b) = F(a) = F'(a) = 0$.
- **Non-singularity:** If $H(t) = c_0 + \beta t + \lambda g(t) + \gamma k(t)$ satisfies $H(-b) = H'(-b) = H(a) = H'(a) = 0$, Rolle's theorem gives a zero $c \in (-b, a)$ of $H'$, hence $H'$ has at least $3$ distinct zeros $-b < c < a$, so $H''(t) = \frac{\lambda - \gamma t}{1 - t^2}$ has at least $2$ distinct zeros in $(-b, a)$. Since $\lambda - \gamma t$ is affine, $\lambda = \gamma = 0$, and then $c_0 + \beta t$ vanishes at $-b < a$, so $c_0 = \beta = 0$. Thus $(c_0, \beta, \lambda, \gamma)$ exists uniquely and varies continuously on $(a, b, u) \in (0, 1)^3$.
- **Sign of the quadratic leading coefficient:** Differentiating twice gives
  $$F''(t) = \frac{\lambda - \gamma t}{1 - t^2} - \frac{u^2}{1 + u t} = \frac{Q(t)}{(1 - t^2)(1 + u t)},$$
  where $Q(t) := (\lambda - \gamma t)(1 + u t) - u^2(1 - t^2) = u(u - \gamma) t^2 + (\lambda u - \gamma) t + (\lambda - u^2)$. By Rolle's theorem applied to $F$ on $[-b, a]$ and then to $F'$ on $[-b, c]$ and $[c, a]$, $F''$ (and hence $Q$) has at least two distinct roots $r_1 < r_2$ in $(-b, a)$. If $\gamma = u$, then $Q$ has degree at most $1$ with two distinct roots, forcing $Q \equiv 0$, hence $\lambda = u^2$ and $\lambda u - \gamma = u(u^2 - 1) = 0$, impossible for $u \in (0, 1)$. Therefore $\gamma(a, b, u) \ne u$ everywhere on the connected set $(0, 1)^3$. On the diagonal $a = b \in (0, 1)$, symmetry gives $\gamma(a, a, u) = \frac{u a k'(ua) - k(ua)}{a k'(a) - k(a)}$; using the power series $k(t) = -\sum_{\ell \ge 1} \frac{t^{2\ell+1}}{2\ell(2\ell+1)}$, we have $k(t) - t k'(t) = \sum_{\ell \ge 1} \frac{t^{2\ell+1}}{2\ell+1}$, so $0 < \gamma(a, a, u) \le u^3 < u$. By continuity on the connected domain $(0, 1)^3$, we conclude $\gamma(a, b, u) < u$ for **all** $(a, b, u) \in (0, 1)^3$.
- **Global non-negativity of $F$:** Since $u(u - \gamma) > 0$, $Q$ is a strictly convex quadratic with its two roots $r_1 < r_2$ inside $(-b, a)$. Thus $F'' > 0$ on $(-1, r_1)$ (where $F(-b) = F'(-b) = 0$), $F'' < 0$ on $(r_1, r_2)$, and $F'' > 0$ on $(r_2, 1)$ (where $F(a) = F'(a) = 0$). Strict convexity gives $F(t) \ge 0$ on $[-1, r_1]$ and $[r_2, 1]$ (with strict inequality away from $-b$ and $a$, in particular $F(r_1) > 0$ and $F(r_2) > 0$), and concavity on $[r_1, r_2]$ gives $F(t) > 0$ on $[r_1, r_2]$. Hence $F(t) \ge 0$ for all $t \in [-1, 1]$, with equality if and only if $t \in \{-b, a\}$.

Taking expectations over any posterior bias $B$ matching $(I_{\mathrm{n}}, \Delta)$ of the 2-atom law $B_{\mathrm{BAC}}$ on $\{-b, a\}$ (with weights $w_a = \frac{b}{a+b}$, $w_{-b} = \frac{a}{a+b}$) yields $\mathbb{E}[\psi(u B)] \le c_0 + \lambda I_{\mathrm{n}} + \gamma \Delta = \mathbb{E}[\psi(u B_{\mathrm{BAC}})]$, with strict inequality unless $\mathrm{supp}(B) \subseteq \{-b, a\}$. By (1), $J_W(u) \ge J_{\mathrm{BAC}}(u)$ for all $u \in (0, 1)$. For $u \in (-1, 0)$, reflect $B \mapsto -B$ (swapping $a$ and $b$); $u \in \{-1, 0, 1\}$ follows by continuity.

- **Existence and uniqueness of $\mathrm{BAC}_{I_{\mathrm{n}}, \Delta}$:** By reflection symmetry assume $\Delta \in [0, \Delta_{\max}(I_{\mathrm{n}})]$. If $\Delta = \Delta_{\max}(I_{\mathrm{n}})$, Step 1a shows $W$ itself has the posterior-bias law of $Z(d)$ ($a = a_Z, b = 1$), which is a unique BAC. Now suppose $0 \le \Delta < \Delta_{\max}(I_{\mathrm{n}})$. For a 2-atom law on $\{-b, a\}$ with $0 < a \le b \le 1$, set $I_{\mathrm{n}}(a, b) = \frac{b g(a) + a g(b)}{a+b}$ and $\Delta(a, b) = \frac{b k(a) - a k(b)}{a+b}$. Since $\frac{\partial I_{\mathrm{n}}}{\partial a} = \frac{b[(a+b)g'(a) - g(a) + g(b)]}{(a+b)^2} > 0$, for every $b \in [a_{\mathrm{sym}}, 1]$ (where $g(a_{\mathrm{sym}}) = I_{\mathrm{n}}$) there is a unique $a(b) \in (0, b]$ solving $I_{\mathrm{n}}(a(b), b) = I_{\mathrm{n}}$, varying continuously with $b$. Because $\Delta(a(a_{\mathrm{sym}}), a_{\mathrm{sym}}) = 0$ and $\Delta(a(1), 1) = \Delta_{\max}(I_{\mathrm{n}})$, the Intermediate Value Theorem gives some $b \in [a_{\mathrm{sym}}, 1)$ with $\Delta(a(b), b) = \Delta$. For uniqueness: if two distinct pairs $(a_1, b_1) \ne (a_2, b_2)$ in $(0, 1)^2$ had the same $(I_{\mathrm{n}}, \Delta)$, the strict inequality proved above would give both $J_{\mathrm{BAC}(a_1,b_1)}(1/2) < J_{\mathrm{BAC}(a_2,b_2)}(1/2)$ and $J_{\mathrm{BAC}(a_2,b_2)}(1/2) < J_{\mathrm{BAC}(a_1,b_1)}(1/2)$, a contradiction.

#### Step 1c: Upper bound $W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$ and existence/uniqueness of $\mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$
A 3-atom posterior-bias law on $\{-1, t_0, +1\}$ ($t_0 \in (-1, 1)$) with weights $(w_{-1}, w_0, w_{+1})$ corresponds to a binary asymmetric erasure channel with erasure probabilities $\epsilon_0 = (1+t_0) w_0$ and $\epsilon_1 = (1-t_0) w_0$. The moment equations $\sum w = 1$, $\mathbb{E}[B] = 0$, $\mathbb{E}[g(B)] = I_{\mathrm{n}}$, $\mathbb{E}[k(B)] = \Delta$ solve uniquely to
$$w_0 = \frac{\ln 2 - I_{\mathrm{n}}}{\ln 2 - g(t_0)}, \qquad w_{\pm 1} = \frac{1 - w_0(1 \pm t_0)}{2}, \qquad \frac{\Delta}{\ln 2 - I_{\mathrm{n}}} = \phi(t_0) := \frac{k(t_0) - t_0 k(1)}{\ln 2 - g(t_0)}.$$
Positivity $w_{\pm 1} \ge 0$ is equivalent to $w_0(1 + |t_0|) \le 1 \iff h_Z(|t_0|) \le I_{\mathrm{n}} \iff |t_0| \le a_Z$, with $t_0 = \pm a_Z$ recovering $Z(d)$ and $\widetilde{Z}(d)$. To prove $\phi$ is strictly increasing on $(-1, 1)$: $\phi$ is odd, and for $t \in [0, 1)$ the numerator of $\phi'(t)$ is
$$N_\phi(t) := \big(k'(t) - k(1)\big)\big(\ln 2 - g(t)\big) + g'(t)\big(k(t) - t k(1)\big).$$
Differentiating cancels the cross-terms identically:
$$N_\phi'(t) = k''(t)(\ln 2 - g(t)) + g''(t)(k(t) - t k(1)) = \frac{M(t)}{1 - t^2}, \quad M(t) := k(t) + t g(t) - t(2\ln 2 - 1).$$
Now $M(0) = 0$, $M(1) = k(1) + \ln 2 - (2\ln 2 - 1) = 0$, and $M''(t) = k''(t) + 2 g'(t) + t g''(t) = 2 g'(t) > 0$ on $(0, 1)$. By strict convexity, $M(t) < 0$ on $(0, 1)$, so $N_\phi'(t) < 0$ on $(0, 1)$. As $t \to 1^-$, $k'(t)(\ln 2 - g(t)) = O((1-t)\ln^2(1-t)) \to 0$ and $g'(t)(k(t) - t k(1)) = O((1-t)\ln^2(1-t)) \to 0$, so $N_\phi(1^-) = 0$. Hence $N_\phi(t) > 0$ on $[0, 1)$, proving $\phi'(t) > 0$ on $(-1, 1)$. Thus $\mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$ exists uniquely for every feasible $(I_{\mathrm{n}}, \Delta)$.

For the inequality $W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$: if $|\Delta| = \Delta_{\max}(I_{\mathrm{n}})$, $W$ and $\mathrm{BAEC}_{I_{\mathrm{n}}, \Delta}$ have the same posterior-bias law. Otherwise $t_0 \in (-a_Z, a_Z) \subset (-1, 1)$. For any $u \in (0, 1)$, define
$$G(t) := \psi(u t) - \big(c_0 + \beta t + \lambda g(t) + \gamma k(t)\big)$$
subject to $G(-1) = G(1) = G(t_0) = G'(t_0) = 0$.
- **Non-singularity:** If $H(t) = c_0 + \beta t + \lambda g(t) + \gamma k(t)$ satisfies $H(-1) = H(1) = H(t_0) = H'(t_0) = 0$, Rolle's theorem on $[-1, t_0]$ and $[t_0, 1]$ yields zeros $c_1 \in (-1, t_0)$ and $c_2 \in (t_0, 1)$ of $H'$, which together with $H'(t_0) = 0$ give two distinct zeros of $H''(t) = \frac{\lambda - \gamma t}{1-t^2}$ in $(-1, 1)$, forcing $\lambda = \gamma = 0$ and hence $c_0 = \beta = 0$.
- **Sign of $u - \gamma$:** Applying Rolle's theorem identically to $G$ yields two distinct roots $r_1 \in (-1, t_0)$ and $r_2 \in (t_0, 1)$ of $G''(t) = \frac{-Q(t)}{(1-t^2)(1+ut)}$. As in Step 1b, $\gamma(t_0, u) = u$ is impossible for $u \in (0, 1)$. At $t_0 = 0$, symmetry gives $\gamma(0, u) = k(u)/k(1) \le u^3 < u$. By connectedness of $(-1, 1) \times (0, 1)$, $\gamma(t_0, u) < u$ everywhere on $(-1, 1) \times (0, 1)$.
- **Global non-negativity of $G$:** Since $-u(u - \gamma) < 0$, $G'' > 0$ on $(r_1, r_2)$ (where $G(t_0) = G'(t_0) = 0$) and $G'' < 0$ on $(-1, r_1)$ and $(r_2, 1)$ (where $G(-1) = G(1) = 0$). Convexity on $[r_1, r_2]$ gives $G(t) \ge 0$ (strictly for $t \ne t_0$, so $G(r_1), G(r_2) > 0$), and concavity on $[-1, r_1]$ and $[r_2, 1]$ gives $G(t) > 0$ on $(-1, r_1] \cup [r_2, 1)$. Thus $G(t) \ge 0$ on $[-1, 1]$ with equality only at $\{-1, t_0, 1\}$.

Taking expectations gives $\mathbb{E}[\psi(u B)] \ge \mathbb{E}[\psi(u B_{\mathrm{BAEC}})]$, hence $J_W(u) \le J_{\mathrm{BAEC}}(u)$ for all $u \in (0, 1)$ (and for all $u \in [-1, 1]$ by reflection and continuity), strictly unless $\mathrm{supp}(B) \subseteq \{-1, t_0, 1\}$.

---

### 2. Proof of Claim 2 (Reduction to 2-Output BACs)

By tensorization of the more-capable order (El Gamal 1979; reviewed in `2026-12-06-claude-opus-5-5-review-uniform-optimal.md`), if $U \preceq_{\mathrm{mc}} W$, then for any joint law of $X^N$ on $\{0, 1\}^N$, replacing coordinates one by one via the hybrid observations $R_i = (Y_{W,1}, \dots, Y_{W,i-1}, Y_{U,i+1}, \dots, Y_{U,N})$ gives
$$H(X^N \mid Y_U^N) - H(X^N \mid Y_W^N) = \sum_{i=1}^N \Big(I(X_i; Y_{W,i} \mid R_i) - I(X_i; Y_{U,i} \mid R_i)\Big) = \sum_{i=1}^N \mathbb{E}_{R_i}\big[I_{P(X_i \mid R_i)}(W) - I_{P(X_i \mid R_i)}(U)\big] \ge 0.$$
Taking $U = \mathrm{BAC}_W$ from Claim 1 gives $H(X^N \mid Y_W^N) \le H(X^N \mid Y_{\mathrm{BAC}_W}^N)$ (with $I_{\mathrm{unif}}(\mathrm{BAC}_W) = I_{\mathrm{unif}}(W)$). If $C_m = \mathrm{RM}(m, r_m)$ has block-MAP error $P_e = o(2^{-m})$ on $\mathrm{BAC}_W$, Fano's inequality gives $H(X^N \mid Y_{\mathrm{BAC}_W}^N) \le h_2(P_e) + P_e \cdot \dim(C_m) \le h_2(P_e) + P_e \cdot 2^m \to 0$. Hence $H(X^N \mid Y_W^N) \to 0$, and for any posterior vector $q$, $1 - \max q \le -\ln(\max q) \le H_{\mathrm{n}}(q)$, so deterministic block-MAP on $W$ satisfies $P_e(C_m, W) \le (\ln 2) H(X^N \mid Y_W^N) \to 0$.

---

### 3. Proof of Claim 3 (Exact BAC Threshold, Sharp Divergence–MI Inequality, and Universal $\frac{1}{2 \ln 2}$ Guarantee)

#### Step 3a: Achievability of $C_{\mathrm{mc\text{-}BMS}}(W)$
By Claim 1 at $\Delta = 0$ (Geng–Nair–Shamai–Wang 2013), every BMS channel $B$ of capacity $C$ satisfies $\mathrm{BSC}(C) \preceq_{\mathrm{mc}} B$, so $C_{\mathrm{mc\text{-}BMS}}(W) = \sup \{1 - h_2(q) : \mathrm{BSC}(q) \preceq_{\mathrm{mc}} W\}$. For any target rate $R < C_{\mathrm{mc\text{-}BMS}}(W)$, pick $q \in [0, 1/2)$ with $\mathrm{BSC}(q) \preceq_{\mathrm{mc}} W$ and $R < 1 - h_2(q)$. Choose RM orders $r_m$ with $R \le \dim(\mathrm{RM}(m, r_m)) / 2^m \to \rho \in (R, 1 - h_2(q))$ (possible for all large $m$ since RM rates have maximum jump $O(m^{-1/2})$). By Abbe–Sandon (FOCS 2023, Theorem 1), $P_e(\mathrm{RM}(m, r_m), \mathrm{BSC}(q)) \le 2^{-2^{\Omega(\sqrt{m})}}$. Fano's inequality gives $H(X^N \mid Y_{\mathrm{BSC}(q)}^N) \le 2^{-2^{\Omega(\sqrt{m})}} \to 0$; tensorization of $\mathrm{BSC}(q) \preceq_{\mathrm{mc}} W$ transfers this to $H(X^N \mid Y_W^N) \le 2^{-2^{\Omega(\sqrt{m})}} \to 0$, giving $P_e(\mathrm{RM}(m, r_m), W) \le (\ln 2) H(X^N \mid Y_W^N) \to 0$.

#### Step 3b: Exact characterization of $\mathrm{BSC}(q) \preceq_{\mathrm{mc}} \mathrm{BAC}(\alpha, \beta)$
Let $W = \mathrm{BAC}(\alpha, \beta)$ with $W(1 \mid 0) = \alpha$, $W(0 \mid 1) = \beta$, $\alpha, \beta \ge 0$, $\alpha + \beta < 1$. For input prior $P(X = 1) = p \in [0, 1]$, put $s(p) := \alpha + (1 - \alpha - \beta) p$ and $r(p) := q + (1 - 2q) p$ for $q \in (0, 1/2)$, and define
$$f(p) := I_p(\mathrm{BAC}(\alpha, \beta)) - I_p(\mathrm{BSC}(q)) = \big[h_2(s(p)) - (1-p) h_2(\alpha) - p h_2(\beta)\big] - \big[h_2(r(p)) - h_2(q)\big].$$
A direct computation gives $f(0) = f(1) = 0$, and the one-sided endpoint derivatives (in nats) are
$$(\ln 2) f'(0^+) = D(W_1 \| W_0) - (1 - 2q)\ln\frac{1 - q}{q}, \qquad -(\ln 2) f'(1^-) = D(W_0 \| W_1) - (1 - 2q)\ln\frac{1 - q}{q}.$$
Thus necessity of $(1 - 2q)\ln\frac{1-q}{q} \le \min(D(W_0 \| W_1), D(W_1 \| W_0))$ is immediate from $f \ge 0$ and $f(0) = f(1) = 0$.

For sufficiency, assume without loss of generality $D(W_0 \| W_1) \le D(W_1 \| W_0)$, and set $q = q^*$ solving $(1 - 2q^*)\ln\frac{1-q^*}{q^*} = D(W_0 \| W_1)$ (larger $q$ are degraded from $\mathrm{BSC}(q^*)$). Then $f(0) = f(1) = 0$, $f'(0^+) \ge 0$, and $f'(1^-) = 0$. Differentiating twice on $(0, 1)$ yields
$$(\ln 2) f''(p) = \frac{(1 - 2q^*)^2}{r(p)(1 - r(p))} - \frac{(1 - \alpha - \beta)^2}{s(p)(1 - s(p))} = \frac{N(p)}{r(p)(1 - r(p))\, s(p)(1 - s(p))},$$
where $N(p) := (1 - 2q^*)^2 s(p)(1 - s(p)) - (1 - \alpha - \beta)^2 r(p)(1 - r(p))$. Expanding the $p^2$ terms:
- in $(1 - 2q^*)^2 s(p)(1 - s(p))$: $-(1 - 2q^*)^2 (1 - \alpha - \beta)^2 p^2$,
- in $-(1 - \alpha - \beta)^2 r(p)(1 - r(p))$: $+(1 - \alpha - \beta)^2 (1 - 2q^*)^2 p^2$.

The $p^2$ terms **cancel identically**, so $N(p)$ is an **affine** function of $p$! Hence $f''(p)$ changes sign at most once on $(0, 1)$:
- If $f'' \le 0$ on $(0, 1)$, concavity and $f(0) = f(1) = 0$ give $f \ge 0$.
- If $f'' \ge 0$ on $(0, 1)$, convexity with $f(0) = f(1) = f'(1^-) = 0$ forces $f \equiv 0$.
- If $f'' < 0$ on $(0, p_0)$ and $f'' > 0$ on $(p_0, 1)$, convexity on $[p_0, 1]$ with $f(1) = f'(1^-) = 0$ gives $f \ge 0$ on $[p_0, 1]$ (so $f(p_0) \ge 0$), and concavity on $[0, p_0]$ with $f(0) = 0, f(p_0) \ge 0$ gives $f \ge 0$ on $[0, p_0]$.
- If $f'' > 0$ on $(0, p_0)$ and $f'' < 0$ on $(p_0, 1)$, convexity on $[0, p_0]$ with $f(0) = 0, f'(0^+) \ge 0$ gives $f \ge 0$ on $[0, p_0]$ (so $f(p_0) \ge 0$), and concavity on $[p_0, 1]$ with $f(p_0) \ge 0, f(1) = 0$ gives $f \ge 0$ on $[p_0, 1]$.

In every case $f(p) \ge 0$ for all $p \in [0, 1]$, proving $\mathrm{BSC}(q^*) \preceq_{\mathrm{mc}} \mathrm{BAC}(\alpha, \beta)$. For $Z(d) = \mathrm{BAC}(0, d)$, $D(W_0 \| W_1) = \ln(1/d)$ and $D(W_1 \| W_0) = +\infty$.

#### Step 3c: Sharp divergence–MI inequality $\min(D(W_0 \| W_1), D(W_1 \| W_0)) \ge \ln(1/d)$
For any $W$ with $I_{\mathrm{n}} = I_{\mathrm{n}}(Z(d)) \in (0, \ln 2)$, let $a = \frac{1-d}{1+d} \in (0, 1)$. In terms of the posterior bias $B$,
$$D(W_0 \| W_1) = \mathbb{E}[\phi_0(B)], \qquad \phi_0(t) := (1 + t)\ln\frac{1 + t}{1 - t} \quad (t \in [-1, 1)), \quad \phi_0(-1) = 0,\; \phi_0(1) = +\infty.$$
On $(-1, 1)$, $\phi_0'(t) = \ln\frac{1+t}{1-t} + \frac{2}{1-t}$ and $\phi_0''(t) = \frac{4}{(1-t^2)(1-t)}$. Choose $(c_0, \beta, \alpha)$ so that $H(t) := \phi_0(t) - c_0 - \beta t - \alpha g(t)$ satisfies $H(-1) = H(a) = H'(a) = 0$. (Non-singularity holds exactly as in Step 1a.) By Rolle's theorem on $[-1, a]$ and then on $H'$, there is a zero $r \in (-1, a)$ of
$$H''(t) = \frac{4 - \alpha(1 - t)}{(1 - t^2)(1 - t)}.$$
Thus $\alpha = \frac{4}{1-r} > 0$, so $H''(t) = \frac{\alpha(t - r)}{(1-t^2)(1-t)}$ is strictly negative on $(-1, r)$ and strictly positive on $(r, 1)$. Convexity on $[r, 1)$ with $H(a) = H'(a) = 0$ gives $H \ge 0$ on $[r, 1)$ (with $H(r) > 0$), and concavity on $[-1, r]$ with $H(-1) = 0, H(r) > 0$ gives $H > 0$ on $(-1, r]$. Hence $H(t) \ge 0$ on $[-1, 1]$ with equality only at $\{-1, a\}$. Taking expectations yields
$$D(W_0 \| W_1) \ge c_0 + \alpha I_{\mathrm{n}} = \mathbb{E}[\phi_0(B_{Z(d)})] = \ln\frac{1}{d},$$
with equality iff $W$ has the posterior-bias law of $Z(d)$. Reflecting $B \mapsto -B$ proves $D(W_1 \| W_0) \ge \ln(1/d)$ with equality iff $W$ has the law of $\widetilde{Z}(d)$.

#### Step 3d: Proof of the universal constant $\frac{1}{2 \ln 2}$
Let $W$ be any informative finite binary-input DMC. If $I_{\mathrm{unif}}(W) = 1$, then $W$ is noiseless and $C_{\mathrm{mc\text{-}BMS}}(W) = 1 > \frac{1}{2\ln 2}$. Otherwise $I_{\mathrm{n}} \in (0, \ln 2)$, and let $d \in (0, 1)$ satisfy $I_{\mathrm{n}}(Z(d)) = I_{\mathrm{n}}$. By Claim 1, $\mathrm{BAC}_W \preceq_{\mathrm{mc}} W$ with $I_{\mathrm{n}}(\mathrm{BAC}_W) = I_{\mathrm{n}}$; by Step 3c applied to $\mathrm{BAC}_W$, $\min(D(\mathrm{BAC}_{W,0}\|\mathrm{BAC}_{W,1}), D(\mathrm{BAC}_{W,1}\|\mathrm{BAC}_{W,0})) \ge \ln(1/d)$; and by Step 3b, $C_{\mathrm{mc\text{-}BMS}}(W) \ge C_{\mathrm{mc\text{-}BMS}}(\mathrm{BAC}_W) \ge C_{\mathrm{mc\text{-}BMS}}(Z(d))$.

It therefore remains only to prove that for every $u \in (0, 1)$, putting $d(u) := \exp\!\big(-u \ln\frac{1+u}{1-u}\big)$ (so $q^* = \frac{1-u}{2}$ solves $(1-2q^*)\ln\frac{1-q^*}{q^*} = \ln\frac{1}{d}$),
$$g(u) > \frac{1}{2 \ln 2}\, I_{\mathrm{n}}(Z(d(u))). \tag{2}$$
Observe that $I_{\mathrm{n}}(Z(d)) = h_e\!\big(\frac{1-d}{2}\big) - \frac{1}{2} h_e(d) = \ln 2 - \frac{1}{2}\big[(1+d)\ln(1+d) - d\ln d\big]$, so $\frac{d}{dd} I_{\mathrm{n}}(Z(d)) = -\frac{1}{2}\ln(1 + 1/d)$. Let $\Psi(u) := g(u) - \frac{1}{2\ln 2} I_{\mathrm{n}}(Z(d(u)))$. Since $\Psi(0^+) = 0$, to prove $\Psi(u) > 0$ on $(0, 1)$ it suffices to show $\Psi'(u) > 0$ on $(0, 1)$. Using $g'(u) = \frac{1}{2}\ln\frac{1+u}{1-u}$ and $-\frac{d'(u)}{d(u)} = \ln\frac{1+u}{1-u} + \frac{2u}{1-u^2}$, the condition $\Psi'(u) > 0$ simplifies to
$$d(u)\ln\!\left(1 + \frac{1}{d(u)}\right) \cdot \left(1 + \frac{2u}{(1 - u^2)\ln\frac{1+u}{1-u}}\right) < 2\ln 2. \tag{3}$$
Substitute $u = \tanh t$ ($t \in (0, \infty)$), so $\ln\frac{1+u}{1-u} = 2t$, $1 - u^2 = \operatorname{sech}^2 t$, $x := \ln\frac{1}{d} = 2t\tanh t$, and (3) becomes
$$e^{-x}\ln(1 + e^x)\left(1 + \frac{\sinh(2t)}{2t}\right) < 2\ln 2 \qquad \forall t > 0. \tag{4}$$
We verify (4) in two elementary regimes:
- **Regime $t \in (0, 1.2]$:**
  1. Using $\cosh y = \sum_{n=0}^\infty \frac{y^{2n}}{(2n)!} \le \sum_{n=0}^\infty \frac{(y^2/2)^n}{n!} = e^{y^2/2}$ and $\ln 2 < 1$, we have for all $x > 0$:
     $$\frac{\ln(1 + e^x)}{\ln 2} = 1 + \frac{x}{2\ln 2} + \frac{\ln\cosh(x/2)}{\ln 2} \le 1 + \frac{x}{2\ln 2} + \frac{x^2}{8\ln 2} < 1 + \frac{x}{2\ln 2} + \frac{1}{2}\left(\frac{x}{2\ln 2}\right)^2 < \exp\!\left(\frac{x}{2\ln 2}\right).$$
  2. Comparing Taylor coefficients of $\frac{1 + \sinh(2t)/(2t)}{2} = 1 + \sum_{n=1}^\infty \frac{2^{2n-1}}{(2n+1)!} t^{2n}$ and $e^{3 t^2 / 8} = 1 + \sum_{n=1}^\infty \frac{(3/8)^n}{n!} t^{2n}$: the ratios $r_n := \frac{2^{5n-1} n!}{3^n (2n+1)!}$ satisfy $r_1 = \frac{8}{9} < 1$, $r_2 = \frac{128}{135} < 1$, and $\frac{r_{n+1}}{r_n} = \frac{16}{3(2n+3)} \le \frac{16}{21} < 1$ for all $n \ge 2$. Hence $\frac{1 + \sinh(2t)/(2t)}{2} < e^{3 t^2 / 8}$ for all $t > 0$.
  3. Because $\frac{d}{dt}\big(\frac{\tanh t}{t}\big) = \frac{2t - \sinh(2t)}{2 t^2 \cosh^2 t} < 0$, for every $t \in (0, 1.2]$ we have
     $$\frac{\tanh t}{t} \ge \frac{\tanh(1.2)}{1.2} > 0.6947 > 0.6729 > \frac{3/16}{1 - 1/(2\ln 2)},$$
     so $\frac{3}{8} t^2 < \big(1 - \frac{1}{2\ln 2}\big) 2 t \tanh t = \big(1 - \frac{1}{2\ln 2}\big) x$. Multiplying (1) and (2) gives (4) on $(0, 1.2]$.
- **Regime $t \ge 1.2$:** Use $\ln(1 + e^x) = x + \ln(1 + e^{-x}) < x + \ln 2$, $1 - e^{-4t} < 1$, and $2t - x = 2t(1 - \tanh t) = \frac{4t}{e^{2t}+1}$ to bound the left side of (4) by
  $$e^{-x}(x + \ln 2) + \frac{x + \ln 2}{4t}\, e^{2t - x} < e^{-x}(x + \ln 2) + \left(\frac{1}{2} + \frac{\ln 2}{4t}\right) \exp\!\left(\frac{4t}{e^{2t} + 1}\right).$$
  For $t \ge 1.2$, $x(t) \ge x(1.2) > 2.00 > 1 - \ln 2$, so $e^{-x}(x + \ln 2)$ is strictly decreasing in $t$; $\frac{1}{2} + \frac{\ln 2}{4t}$ is strictly decreasing in $t$; and $\frac{d}{dt}\big(\frac{4t}{e^{2t}+1}\big) = \frac{4(1 - (2t-1)e^{2t})}{(e^{2t}+1)^2} < 0$ (since $(2t-1)e^{2t} \ge 1.4 e^{2.4} > 1$). Evaluating at $t = 1.2$ gives at most $1.325 < 1.386 < 2\ln 2$, establishing (4) for all $t \ge 1.2$.

Finally, as $d = 1 - \varepsilon \to 1^-$ on $Z(d)$, $x = \ln(1/d) = \varepsilon + O(\varepsilon^2)$, $u = \sqrt{\varepsilon / 2} + O(\varepsilon^{3/2})$, $g(u) = \frac{u^2}{2} + O(u^4) = \frac{\varepsilon}{4} + O(\varepsilon^2)$, and $I_{\mathrm{n}}(Z(d)) = \frac{\ln 2}{2}\varepsilon + O(\varepsilon^2)$, so $\lim_{d \to 1^-} \frac{C_{\mathrm{mc\text{-}BMS}}(Z(d))}{I_{\mathrm{unif}}(Z(d))} = \frac{1}{2\ln 2}$.

---

### 4. Proof of Claim 4 (Mismatched Aligned-Score Contraction and More-Capable Mixture)

#### Step 4a: Finite-length mismatched aligned-score inequality
Consider the randomized decoder $\mathrm{dec}_K$ on $W^{\otimes N}$ that applies $K^{\otimes N}$ to $Y^N$ to produce $\widetilde{Y}^N \in \mathcal{S}^N$ (whose marginal channel from $X^N$ is $\widetilde{W}^{\otimes N}$), and then runs the uniform-tie MAP decoder of the BMS channel $B_K^{\otimes N}$ on $\widetilde{Y}^N$. Clearly $P_e(C, W) \le P_e(\mathrm{dec}_K, C, W)$.

Suppose codeword $c \in C$ is transmitted and $\widetilde{Y}^N = \tilde{y}^N$ is realized with positive probability under $\widetilde{W}^{\otimes N}(\cdot \mid c)$. Put $s_i := (-1)^{c_i} \tilde{y}_i \in \mathcal{S}$. For every $i$, $\widetilde{W}(\tilde{y}_i \mid c_i) = V_K(s_i \mid c_i) > 0$, which automatically implies $Q_K(s_i) = \frac{1}{2}(V_K(s_i \mid 0) + V_K(s_i \mid 1)) > 0$, hence $B_K(\tilde{y}_i \mid c_i) = Q_K(s_i) > 0$. For any competing codeword $c \oplus a$ ($a \in C$), the score ratio in $\mathrm{dec}_K$ is
$$\frac{\prod_{i=1}^N B_K(\tilde{y}_i \mid c_i \oplus a_i)}{\prod_{i=1}^N B_K(\tilde{y}_i \mid c_i)} = \prod_{i : a_i = 1} \frac{B_K(\tilde{y}_i \mid 1 - c_i)}{B_K(\tilde{y}_i \mid c_i)} = \prod_{i : a_i = 1} \frac{Q_K(-s_i)}{Q_K(s_i)},$$
which depends solely on $s^N$. Thus the conditional error probability of $\mathrm{dec}_K$ given $s^N$ is a function $f_{C, B_K}(s^N) \in [0, 1]$ identical to the conditional error of uniform-tie MAP on $B_K^{\otimes N}$ given aligned output $s^N \sim Q_K^{\otimes N}$. Under $c \sim \mathrm{Unif}(C)$ over $W^{\otimes N}$, $S^N$ has law $P_{V_K, C}$. Hence
$$P_e(C, W) \le \mathbb{E}_{P_{V_K, C}}[f_{C, B_K}(S^N)] \le \mathbb{E}_{Q_K^{\otimes N}}[f_{C, B_K}(S^N)] + d_{\mathrm{TV}}(P_{V_K, C}, Q_K^{\otimes N}) = P_e(C, B_K) + d_{\mathrm{TV}}(P_{V_K, C}, Q_K^{\otimes N}).$$
Applying Pinsker's inequality and the tensorized uniform-reference KL contraction inequality for $V_K$ (identical to `2026-12-03-codex-attack-reed-muller-dmc.md`, Section 2, which holds for every binary-input channel $V_K$):
$$d_{\mathrm{TV}}(P_{V_K, C}, Q_K^{\otimes N}) \le \sqrt{\frac{\ln 2}{2} D(P_{V_K, C} \| Q_K^{\otimes N})} \le \sqrt{\frac{\ln 2}{2} D\big(P_{\mathrm{BEC}(1-\eta_K), C} \| P_{\mathrm{BEC}(1-\eta_K), U^{\otimes N}}\big)} = \sqrt{\frac{\ln 2}{2} H\big(X_{C^\perp} \mid Y_{\mathrm{BEC}(\eta_K)}\big)}.$$

#### Step 4b: Asymptotic more-capable mixture $T_{\mathrm{mc}}(W; K)$
If $C_K \le s_{\mathrm{mc}}$, Claim 3 already achieves all $R < s_{\mathrm{mc}}$. Suppose $C_K > s_{\mathrm{mc}}$, and fix any target rate $R < T_{\mathrm{mc}}(W; K)$. Choose a BMS channel $B \preceq_{\mathrm{mc}} W$ with $s := C(B) \le s_{\mathrm{mc}}$ sufficiently close to $s_{\mathrm{mc}}$, and choose $\theta \in (0, 1]$ such that
$$\theta \eta_K < s + \theta(C_K - s) \qquad \text{and} \qquad R < s + \theta(C_K - s).$$
(If $\eta_K \le C_K$, taking $\theta < 1$ close to $1$ works; if $\eta_K > C_K$, taking $\theta < \frac{s}{\eta_K - (C_K - s)}$ close to that threshold makes $s + \theta(C_K - s)$ arbitrarily close to $s + \frac{s(C_K - s)}{\eta_K - (C_K - s)}$.)

Form the flagged mixture channel $W_\theta := \theta W \oplus (1 - \theta) B$. For every prior $p \in [0, 1]$, $I_p(W_\theta) = \theta I_p(W) + (1-\theta) I_p(B) \le I_p(W)$, so $W_\theta \preceq_{\mathrm{mc}} W$. Define the composite kernel $K_\theta$ on $W_\theta$ that applies $K$ on the $W$-branch (retaining the branch flag) and outputs the symmetric letter on the $B$-branch (retaining the branch flag). Then:
- $B_{K_\theta} = \theta B_K \oplus (1 - \theta) B$ is a BMS channel of capacity $C(B_{K_\theta}) = s + \theta(C_K - s)$;
- On the $B$-branch, the aligned output law is input-independent, so for every prior $p$, $D(p V_{K_\theta} \| U V_{K_\theta}) = \theta D(p V_K \| U V_K) \le \theta \eta_K D(p \| U)$, giving $\eta(V_{K_\theta}) \le \theta \eta_K$.

Pick a limiting RM rate $\rho \in \big(\max(R, \theta \eta_K),\, s + \theta(C_K - s)\big)$, and for all sufficiently large $m$ pick $r_m \le m$ with $R \le \dim(\mathrm{RM}(m, r_m))/2^m \to \rho$. Put $C_m = \mathrm{RM}(m, r_m)$; its dual is $C_m^\perp = \mathrm{RM}(m, m - r_m - 1)$ of limiting rate $1 - \rho < 1 - \theta \eta_K$. By Abbe–Sandon (FOCS 2023, Theorem 1) applied both to $C_m$ over the BMS channel $B_{K_\theta}$ and to $C_m^\perp$ over $\mathrm{BEC}(\theta \eta_K)$,
$$P_e(C_m, B_{K_\theta}) \le 2^{-2^{c_1 \sqrt{m}}}, \qquad P_e\big(C_m^\perp, \mathrm{BEC}(\theta \eta_K)\big) \le 2^{-2^{c_2 \sqrt{m}}}$$
for constants $c_1, c_2 > 0$. By Fano's inequality on $C_m^\perp$, $H(X_{C_m^\perp} \mid Y_{\mathrm{BEC}(\theta \eta_K)}) \le h_2(2^{-2^{c_2\sqrt{m}}}) + 2^m \cdot 2^{-2^{c_2\sqrt{m}}} = 2^{-2^{\Omega(\sqrt{m})}}$ (if $\theta\eta_K = 0$, the divergence is identically $0$). Step 4a therefore gives $P_e(C_m, W_\theta) \le 2^{-2^{\Omega(\sqrt{m})}}$. Applying Fano's inequality once more to $C_m$ over $W_\theta$ yields
$$H(X^N \mid Y_{W_\theta}^N) \le h_2\big(P_e(C_m, W_\theta)\big) + P_e(C_m, W_\theta) \cdot 2^m \le 2^{-2^{\Omega(\sqrt{m})}} \to 0.$$
By tensorization of $W_\theta \preceq_{\mathrm{mc}} W$, $H(X^N \mid Y_W^N) \le H(X^N \mid Y_{W_\theta}^N) \to 0$, and deterministic block-MAP on $W$ satisfies $P_e(C_m, W) \le (\ln 2) H(X^N \mid Y_W^N) \to 0$.

#### Step 4c: Application to $Z(d)$ and $\mathrm{BAC}(\alpha, \beta)$
- **Partial-splitting kernel $K_\alpha$ on $Z(d)$ ($\alpha \in [0, 1]$):** Map $y = 0 \mapsto +1$ w.p. $1$, and $y = 1 \mapsto -1$ w.p. $\alpha$ and $-\infty$ w.p. $1 - \alpha$ (on $\mathcal{S} = \{\pm 1, \pm\infty\}$). Then $V_{K_\alpha, 0} = (1, 0, 0, 0)$ and $V_{K_\alpha, 1} = (\alpha(1-d), d, (1-\alpha)(1-d), 0)$ on $(+1, -1, +\infty, -\infty)$, so $V_{K_\alpha}$ is a Z-channel with overlap $\alpha(1-d)$, and $B_{K_\alpha}$ is a mixture of a noiseless bit (prob $\frac{(1-\alpha)(1-d)}{2}$) and a $\mathrm{BSC}\!\big(\frac{d}{1+d+\alpha(1-d)}\big)$ (prob $\frac{1+d+\alpha(1-d)}{2}$). At $\alpha = 0$ this recovers exact MAP ($C_{K_0} = I_{\mathrm{unif}}(Z(d))$, $\eta_{K_0} = 1$); at $\alpha = 1$ it recovers minimum Hamming distance ($C_{K_1} = 1 - h_2(d/2)$, $\eta_{K_1} < d$). Optimizing over $\alpha \in [0, 1]$ strictly beats both endpoints and all prior bounds (table in Verification).
- **Hard-decision kernel $K_{\mathrm{HD}}$ on $\mathrm{BAC}(\alpha, \beta)$:** Map $y \in \{0, 1\} \mapsto \pm 1$. Then $V_{K_{\mathrm{HD}}, 0} = (1-\alpha, \alpha)$ and $V_{K_{\mathrm{HD}}, 1} = (1-\beta, \beta)$, so $\eta_{K_{\mathrm{HD}}} = O((\alpha - \beta)^2) \ll C_{K_{\mathrm{HD}}} = 1 - h_2((\alpha + \beta)/2)$ whenever $\alpha \approx \beta$, whereas exact-LLR contraction gives $\eta(V_{\mathrm{MAP}}) = 1$ for every $\alpha \ne \beta$.

## Verification

All mathematical claims and quantitative tables were independently verified by the reproducible Python script `attempts/reed-muller-capacity-general-dmc/code/asymmetric_mc_sandwich_verify.py` (using `numpy` and `scipy`), which exited with status `0`:

1. **Claim 1 (Asymmetric More-Capable Sandwich):** Tested on $999$ random finite asymmetric DMCs (3–8 outputs, varying Dirichlet concentrations): $\min(\Delta_{\max} - |\Delta|) = +5.12 \times 10^{-6}$, $\min(J_W - J_{\mathrm{BAC}}) = -8.88 \times 10^{-16}$, and $\min(J_{\mathrm{BAEC}} - J_W) = -3.33 \times 10^{-16}$ (floating-point rounding at $u = 0$). Also verified $u - \gamma > 0$ on $2{,}000$ random $(a, b, u)$ for the lower Hermite system ($\min = +3.75 \times 10^{-4}$) and $2{,}000$ random $(t_0, u)$ for the upper Hermite system ($\min = +2.22 \times 10^{-4}$).
2. **Claims 2 & 3 (Exact BAC Threshold, Divergence–MI Lemma, $\frac{1}{2\ln 2}$ Constant):** Tested on $1{,}000$ random $\mathrm{BAC}(\alpha, \beta)$ covering the full triangle $\alpha + \beta < 1$: $\min(I_{\mathrm{BAC}} - I_{\mathrm{BSC}(q^*)}) = -3.82 \times 10^{-16}$ and $\min(C_{\mathrm{mc\text{-}BMS}} / I_{\mathrm{unif}}) = 0.729641 > \frac{1}{2\ln 2} = 0.721348$. Tested the sharp divergence–MI inequality on $1{,}000$ random multi-output DMCs: $\min(D_{\min}(W) - \ln(1/d_Z)) = +2.46 \times 10^{-5}$. Independently confirmed every analytic constant in the proof of (4): $\tanh(1.2)/1.2 = 0.694712 > 0.672881 = \frac{3/16}{1 - 1/(2\ln 2)}$, the $t \ge 1.2$ bound equals $1.324901 < 1.386294 = 2\ln 2$, and at $d = 1 - 10^{-6}$ the Z-channel ratio is $0.72134756$.
3. **Claim 4 (Finite-Length Mismatched Bound & Comparison Tables):** Verified the exact finite-length inequalities $P_e(C, W) \le P_e(\mathrm{dec}_K, C, W) \le P_e(C, B_K) + \sqrt{\frac{\ln 2}{2} H(X_{C^\perp} \mid Y_{\mathrm{BEC}(\eta_K)})}$ on all $104$ combinations of $4$ asymmetric (channel, kernel) pairs and all $26$ binary linear codes of length $n \le 3$ plus the three length-$4$ RM codes.

Selected achievable block-MAP rate thresholds for plain RM codes on $Z(d)$ (comparing `2026-12-02-codex-open-codes.md` $s_{\mathrm{deg}}$, `2026-12-03-codex-attack-reed-muller-dmc.md` $T_{\mathrm{prev}}$, `2026-12-03-codex-scheduled.md` $\mathrm{HD}_Z$, and our new bounds $s_{\mathrm{mc}}$, $T_{\mathrm{mc}}(\mathrm{MAP})$, pure $K_\alpha$, and combined $T_{\mathrm{best}} = \sup_\alpha T_{\mathrm{mc}}(Z(d); K_\alpha)$):

| $d$ | $I_{\mathrm{unif}}$ | $s_{\mathrm{deg}}$ | $T_{\mathrm{prev}}$ | $\mathrm{HD}_Z$ | $s_{\mathrm{mc}}$ (Claim 3) | $T_{\mathrm{mc}}(\mathrm{MAP})$ | Pure $K_\alpha$ | $T_{\mathrm{best}}$ (Claim 4) | $T_{\mathrm{best}} / I_{\mathrm{unif}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.05 | 0.85500 | 0.72380 | 0.83310 | 0.83134 | 0.76840 | 0.84125 | 0.85134 | **0.85134** | 99.57% |
| 0.10 | 0.75828 | 0.56050 | 0.69868 | 0.71360 | 0.64968 | 0.72883 | 0.74607 | **0.74607** | 98.39% |
| 0.20 | 0.60999 | 0.34998 | 0.47295 | 0.53100 | 0.49477 | 0.55920 | 0.57025 | **0.57031** | 93.50% |
| 0.30 | 0.49342 | 0.22065 | 0.30341 | 0.39016 | 0.38729 | 0.43328 | 0.41491 | **0.43328** | 87.81% |
| 0.40 | 0.39582 | 0.13688 | 0.18471 | — | 0.30374 | 0.33454 | — | **0.33454** | 84.52% |
| 0.50 | 0.31128 | 0.08170 | 0.10605 | — | 0.23490 | 0.25433 | — | **0.25433** | 81.70% |
| 0.70 | 0.16919 | 0.02258 | 0.02646 | — | 0.12473 | 0.13053 | — | **0.13053** | 77.15% |
| 0.90 | 0.05190 | 0.00200 | 0.00210 | — | 0.03766 | 0.03821 | — | **0.03821** | 73.62% |

Representative $\mathrm{BAC}(\alpha, \beta)$ examples (where exact-LLR contraction has $\eta = 1$ for every $\alpha \ne \beta$):

| $(\alpha, \beta)$ | $I_{\mathrm{unif}}$ | $s_{\mathrm{deg}}$ | $T_{\mathrm{prev}}$ | $s_{\mathrm{mc}}$ (Claim 3) | $T_{\mathrm{mc}}(\mathrm{MAP})$ | $K_{\mathrm{HD}}$ (Claim 4) | Best / $I_{\mathrm{unif}}$ |
|:---|---:|---:|---:|---:|---:|---:|---:|
| $(0.10, 0.11)$ | 0.51547 | 0.50338 | 0.50954 | 0.51053 | 0.51306 | **0.51535** | 99.98% |
| $(0.10, 0.15)$ | 0.45878 | 0.40833 | 0.43002 | 0.44040 | 0.44865 | **0.45644** | 99.49% |
| $(0.05, 0.20)$ | 0.47955 | 0.33342 | 0.39048 | 0.42515 | 0.44960 | **0.45644** | 95.18% |
| $(0.01, 0.20)$ | 0.57244 | 0.34674 | 0.44781 | 0.47713 | **0.52739** | 0.51535 | 92.13% |
| $(0.10, 0.40)$ | 0.21409 | 0.10951 | 0.12230 | 0.18916 | **0.19400** | 0.18872 | 90.61% |

Note: No Lean 4 formalization of the frozen `Statement` is claimed; all claims above are mathematical proofs verified numerically via the script, matching the exact blocklength, code, and deterministic block-MAP error conventions of `lean/InfoTheory/Problems/ReedMullerCapacityGeneralDmc.lean`.

## Novelty Check

We searched the primary literature and recent arXiv preprints (2024–2026) via web searches for `"more capable" "binary asymmetric" "erasure" OR "BAC" extremal`, `"binary asymmetric erasure channel" "more capable" OR "less noisy"`, `"more capable" "asymmetric" "BSC" "BEC" "Geng" OR "Nair" OR "Hirche" OR "Makur"`, `"2504.16726" "more capable" "asymmetric" OR "BAC" OR "Z-channel"`, `"Reed-Muller" asymmetric channel capacity Z-channel 2024 OR 2025 OR 2026`, and `"2604.15295" "Reed-Muller"`.
- Classical BISO extremality $\mathrm{BSC}(C) \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BEC}(C)$ is due to Geng–Nair–Shamai–Wang (2013) and was extended to uniform-optimal asymmetric channels ($\Delta = 0$) in `2026-12-03-codex-attack-reed-muller-dmc.md`. Kougang-Yombi & Hązła (arXiv:2401.14214) study additive "more capable with advantage" comparisons, and Hirche & Shaya (arXiv:2504.16726) study BISO partial orders and note the incomparability of capacity-matched Z-channels and BSCs.
- We found **no** prior statement of the 2-parameter asymmetric more-capable sandwich $\mathrm{BAC}_{I,\Delta} \preceq_{\mathrm{mc}} W \preceq_{\mathrm{mc}} \mathrm{BAEC}_{I,\Delta}$ (Claim 1), the exact affine-cancellation slope criterion for $\mathrm{BSC}(q) \preceq_{\mathrm{mc}} \mathrm{BAC}(\alpha, \beta)$ or the universal $\frac{1}{2 \ln 2} I_{\mathrm{unif}}(W)$ capacity-fraction guarantee for plain Reed–Muller codes on general asymmetric DMCs (Claim 3), or the mismatched aligned-score KL-contraction + more-capable mixture framework (Claim 4).

## Dead Ends

1. **Direct adaptation of BMS polarization / nested-code proofs (coset non-invariance obstruction):** For any binary linear code $C$, the syndrome-averaged conditional entropy $H(X^N \mid Y_W^N, H X^N)$ equals $H(X^N \mid Y_{W^{\mathrm{sym}}}^N)$ and already vanishes as $2^{-2^{\Omega(\sqrt{m})}}$ below $I_{\mathrm{unif}}(W)$ by Abbe–Sandon applied to $W^{\mathrm{sym}}$. Every existing BMS capacity proof (Reeves–Pfister 2024, Abbe–Sandon 2023, Abbe–Sandon–Shashkov–Viazovska 2024/2026, Pfister–Reeves 2025/2026) equates this coset average to the $0$-coset $H(X^N \mid Y_W^N, X^N \in C)$ via BMS coset invariance. On asymmetric channels, coset invariance fails sharply: exact enumeration of all $16$ cosets of $\mathrm{RM}(3,1)$ (Test 4 of `asymmetric_mc_sandwich_verify.py`) shows that on $Z(d)$, the plain code ($0$-coset) is strictly the **worst** coset ($P_e = 0.111424$ vs. average $0.086309$ at $d = 0.2$; $0.487061$ vs. $0.446823$ at $d = 0.5$; $0.814756$ vs. $0.807769$ at $d = 0.8$). Naive union/Fourier bounds comparing the $0$-coset to the coset average lose a factor $|C^\perp| = 2^{(1-R)2^m}$, vastly exceeding Abbe–Sandon's $2^{-2^{\Omega(\sqrt{m})}}$ decay.
2. **Linearly tilted more-capable comparison for balanced codes:** In the hybrid tensorization sum $\sum_{i=1}^N \mathbb{E}[I_{P_i}(W) - I_{P_i}(B)]$, each posterior $P_i = P(X_i = 1 \mid R_i)$ has mean $1/2$ because $\mathbf{1} \in \mathrm{RM}(m, r)$. One might hope to require only $I_p(B) \le I_p(W) + \alpha(p - 1/2)$ on $[0, 1]$ (cancelling the fair-prior slope $\Delta$ at $p = 1/2$). However, $I_0(W) - I_0(B) = I_1(W) - I_1(B) = 0$, so any affine minorant $\alpha(p - 1/2) \le I_p(W) - I_p(B)$ on $[0, 1]$ is forced to have $\alpha = 0$.
3. **Finding a uniform-optimal degradation of $Z(d)$ better than the Blackwell meet:** Solving the linear program maximizing $\mathbb{E}[g(B')]$ over posterior biases $B' \preceq_{\mathrm{cx}} B_{Z(d)}$ subject to $\mathbb{E}[B'] = 0$ and $\mathbb{E}[k(B')] = 0$ recovers only the symmetric Blackwell-meet $\mathrm{BSC}(d/(1+d))$, because $-k(t)/t$ is strictly increasing in $|t|$, preventing any mass at $-1$ from being balanced by mass in $[-1, (1-d)/(1+d)]$.
4. **Full-vector TV/KL comparison against $W^{\mathrm{sym}}$ on $Z(d)$ without mismatch:** As already noted in `2026-12-03-codex-scheduled.md` and `2026-12-03-codex-attack-reed-muller-dmc.md`, for exact MAP on $Z(d)$ (and in fact on every $\mathrm{BAC}(\alpha, \beta)$ with $\alpha \ne \beta$), the aligned-LLR rows have disjoint supports, giving $\eta(V_{\mathrm{MAP}}) = 1$. Any mismatched kernel $K$ with $\eta(V_K) < 1$ on $Z(d)$ must merge a positive fraction of $Y = 1$ outputs into a finite-score symbol, strictly lowering $C(B_K)$ below $I_{\mathrm{unif}}(Z(d))$.
5. **Single-step Plotkin two-stage decoding:** In $\mathrm{RM}(m, r) = \{(u + v, v) : u \in \mathrm{RM}(m-1, r-1),\, v \in \mathrm{RM}(m-1, r)\}$, both component codes have limiting rate $R$, so decoding $u$ first cannot exceed $I(W^-) < I_{\mathrm{unif}}(W)$.

## What Remains Open

1. **Closing the gap from $\frac{1}{2\ln 2} I_{\mathrm{unif}}$ (and $T_{\mathrm{best}}$) to full $I_{\mathrm{unif}}$ on $\mathrm{BAC}(\alpha, \beta)$ and $Z(d)$:** By Claim 2, proving $H(X^N \mid Y_{\mathrm{BAC}}^N) \to 0$ (or block-MAP error $o(2^{-m})$) below $I_{\mathrm{unif}}(\mathrm{BAC})$ for the 2-parameter family $\mathrm{BAC}(\alpha, \beta)$ would completely settle the frozen Lean statement for all finite-output binary-input DMCs.
2. **Even for $Z(d)$ alone**, determining whether plain RM codes achieve $I_{\mathrm{unif}}(Z(d))$ under block-MAP (or even bit-MAP) remains open; any full proof must bypass both coset invariance and full-vector aligned-score TV comparison.
3. **Lean 4 formalization:** Claims 1–3 (particularly the Asymmetric More-Capable Sandwich Theorem and the universal $\frac{1}{2\ln 2}$ constant) are clean, self-contained analytic theorems suitable for future formalization under `InfoTheory.PaperProofs`.

## References

- Prior attempts consulted: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-reed-muller-dmc.md`, `2026-12-06-claude-opus-5-5-review-uniform-optimal.md`.
- E. Abbe and C. Sandon, "A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels," *Proc. 64th IEEE FOCS*, pp. 177–193, 2023 (arXiv:2304.02509).
- A. El Gamal, "The capacity of a class of broadcast channels," *IEEE Trans. Inf. Theory*, 25(2):166–169, 1979.
- Y. Geng, C. Nair, S. Shamai (Shitz), and Z. V. Wang, "On broadcast channels with binary inputs and symmetric outputs," *IEEE Trans. Inf. Theory*, 59(11):6980–6989, 2013.
- C. Hirche and O. Shaya, "Partial orders and contraction for BISO channels," arXiv:2504.16726v2, 2026.
- D. Kougang-Yombi and J. Hązła, "A quantitative version of more capable channel comparison," arXiv:2401.14214, 2024.
- H. D. Pfister, N. Kashyap, J.-F. Chamberland, and G. Reeves, "Reed–Muller codes achieve the symmetric capacity on finite-state channels," arXiv:2604.15295, 2026.
- G. Reeves and H. D. Pfister, "Reed–Muller codes on BMS channels achieve vanishing bit-error probability for all rates below capacity," *IEEE Trans. Inf. Theory*, 70(2):920–949, 2024.
