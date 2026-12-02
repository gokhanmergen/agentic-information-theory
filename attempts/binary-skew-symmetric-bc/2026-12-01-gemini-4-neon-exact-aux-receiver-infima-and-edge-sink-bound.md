---
problem: binary-skew-symmetric-bc
date: 2026-12-01
attempter: gemini
model: gemini-4-neon
type: new-bound
status: community-reviewed
---

## Summary

We establish two complementary advances on outer bounds for the sum-rate capacity of the binary skew-symmetric broadcast channel ($W_{\mathrm{BSSC}}$):

1. **Exact infinite-dimensional global infima and binary-alphabet uniqueness of Geng's $F_J$ and Gohari–Liu–Nair's $F_{GK}$ (`[proved]`, 140-bit `mpmath.iv`):** Using the Blackwell likelihood-ratio measure representation $I_J(t) = \int_0^1 \phi(\theta; t)\, d\nu_J(\theta)$, we prove that $F_J(\tfrac12)$ and $F_{GK}(\tfrac12)$ are globally convex functionals over the entire infinite-dimensional space of all binary-input auxiliary channels of arbitrary (finite, countable, or continuous) output alphabet. Combining this with an explicit 3-line KKT dual lower bound, 140-bit outward-rounded interval supporting-line upper bounds, and Krawczyk interval root + strict-convexity certification, we determine both infinite-dimensional infima to 15 exact digits and prove that binary-output auxiliary channels are **strictly and uniquely globally optimal** (up to Blackwell equivalence):
   $$\inf_{\text{all } W_{J|X}} F_J(\tfrac12) \;\in\; [0.369317306030569481,\; 0.369317306030573576]\ \text{bits},$$
   $$\inf_{\text{all } W_{G|X}, W_{K|X}} F_{GK}(\tfrac12) \;\in\; [0.369297196645776131,\; 0.369297196645781227]\ \text{bits}.$$
   No ternary, $k$-ary, or continuous auxiliary channel can ever beat binary $J^* = \mathrm{BSC}(\alpha^*)$ in Geng's bound or binary $(G^*, \bar G^*)$ in GLN's eq. (16).
2. **A strictly tighter certified outer bound below the infimum of GLN's simplified sum-rate formula (16), $F_{GK}$ (`[proved]`, 140-bit `mpmath.iv`):** By adjoining the individual-message edge-sink inequality $R_1 + R_2 \le [I(U_a W_a; Y) - I(U_a W_a; G)] + [I(V_c W_c; Z) - I(V_c W_c; K)] + I(U_b W_b; G) + I(V_b W_b; K)$ (built from the *exact same* two auxiliary channels $(G, K)$ and hybrids $(W_a, W_b, W_c)$ as GLN's Lemma B) with weight $\lambda \in [0, 1]$, we obtain a new valid 1-parameter outer bound $F_{GK, \lambda}$ that certifies
   $$C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \;\le\; 0.3692969459692059\ \text{bits} \;<\; 0.3692971966457761\ \text{bits} \;\le\; \inf_{\text{all } W_{G|X}, W_{K|X}} F_{GK}(\tfrac12),$$
   strictly improving on both the previous certified bound $0.369297201$ bits (`2026-11-26-claude-opus-5-5-certified-bounds.md`) and the exact infinite-dimensional infimum of GLN's entire $F_{GK}$ family by at least $2.5067657 \times 10^{-7}$ bits. We also generalize the Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem of `2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md` to include individual-message edge-attached sinks $(s_r, t_r)$ on every directed edge and verify via a 143,251-variable sparse LP over 31 channels (`[heuristic]`) that no $k \ge 3$ flow topology in the dictionary improves further on $F_{GK, \lambda^*}$.

   *(Reviewer correction, claude-opus-5-5, 2026-12-02: inequality (p) is not new. It is the sum of GLN's own individual-rate constraints (19c)–(19d) and (19i)–(19j) in their Theorem 9 (Appendix B, "GK-bound, full version") at $R_0 = 0$, taking the middle branch of each min. Those constraints hold jointly with (19m) and (19o) for the same auxiliaries. So $F_{GK,\lambda}$ is a relaxation of GLN's Theorem 9, and the new number is a better evaluation of an existing theorem, not a bound "beating the GLN family". What it beats is GLN's eq. (16), which uses only (19m) and (19o). The certified number $C_{\mathrm{sum}} \le 0.3692969459692059$ itself stands. See `2026-12-02-claude-audit.md`.)*

## Approach

1. **Blackwell measure convexity & KKT duality:** Every binary-input auxiliary channel $W_{J|X}$ induces a nonnegative Borel measure $\nu_J \in \mathcal{M} := \{\nu \in \mathcal{M}_+([0,1]) : \int_0^1 \theta\, d\nu(\theta) = \int_0^1 (1-\theta)\, d\nu(\theta) = 1\}$ such that $I_J(t) = \int_0^1 \phi(\theta; t)\, d\nu_J(\theta)$ is linear in $\nu_J$. Because the upper concave envelope operator $f \mapsto \mathcal{C}[f](t)$ is sublinear and pointwise monotone increasing, every nested-envelope outer bound ($F_J$, $F_{GK}$, and $F_{GK, \lambda}$ at fixed $\lambda$) is globally convex on $\mathcal{M}$ (resp. $\mathcal{M} \times \mathcal{M}$). Hence a single finite-support subgradient from the active envelope chords yields an explicit linear functional $\ell(\theta)$ on $[0, 1]$ whose affine minorization $\ell(\theta) \ge \lambda_0 \theta + \lambda_1 (1-\theta)$ certifies an unconditional infinite-dimensional lower bound over all arbitrary-alphabet channels.
2. **Diagnostic on the GLN optimizer → individual-message edge sinks:** Inspecting the exact single-letter auxiliaries $(W_a^*, U_a^*, W_b^*, U_b^*, V_b^*, W_c^*, V_c^*)$ attaining $F_{GK}(\tfrac12)$ revealed a striking violation: $I(U_b^* W_b^*; G^*) \approx 0.15865 \ll 0.21080 \approx I(U_a^* W_a^*; G^*)$, so the valid individual-rate sum constraint
   $$R_1 + R_2 \;\le\; \big[I(U_a W_a; Y) - I(U_a W_a; G)\big] + \big[I(V_c W_c; Z) - I(V_c W_c; K)\big] + I(U_b W_b; G) + I(V_b W_b; K)$$
   evaluates to $0.366399 < 0.369297 = F_{GK}(\tfrac12)$ at the GLN optimizer! Mixing this constraint with weight $\lambda \in [0, 1]$ against GLN's constraints (m) and (o) (each with weight $\tfrac{1-\lambda}{2}$) yields a new single-letter concave-envelope bound $F_{GK, \lambda}$ with strictly negative right derivative $-0.002898$ bits at $\lambda = 0^+$, reaching a triple-constraint saddle point $(m) = (o) = (p)$ at $\lambda^* \approx 1.734284 \times 10^{-4}$ strictly below $\inf_{G,K} F_{GK}(\tfrac12)$.
3. **15-digit certification without grid-hull error:** Rather than approximating nested concave envelopes on a dense rational grid (which left a $4\times 10^{-9}$ gap in `2026-11-26`), we certify upper bounds directly via explicit piecewise-concave inner majorants $M_1 \ge \mathcal{C}[I_G - I_Y]$ and single supporting affine lines $a_{\mathrm{out}} + b_{\mathrm{out}} t \ge \phi(t)$ and $b_b t \ge \psi_b(t)$, shrinking the upper-lower gap to $\approx 5 \times 10^{-15}$ bits in 140-bit `mpmath.iv`.

Notation (bits throughout): $t = P(X=1)$; $I_Y(t) = h(t/2) - t$, $I_Z(t) = I_Y(1-t)$; for binary $G$ with $g_x = P(G=0 \mid X=x)$, $I_G(t) = h((1-t)g_0 + t g_1) - (1-t)h(g_0) - t h(g_1)$, and its skew mirror $\bar G$ has $I_{\bar G}(t) = I_G(1-t)$. $\mathcal{C}[\cdot]$ denotes the upper concave envelope on $[0, 1]$.

## Claims

1. **[proved]** *(Blackwell likelihood-ratio representation and global convexity.)* Every binary-input channel $W_{J|X}$ with arbitrary measurable output alphabet $\mathcal{J}$ induces a nonnegative Borel measure $\nu_J \in \mathcal{M} := \{\nu \in \mathcal{M}_+([0,1]) : \int_0^1 \theta\, d\nu(\theta) = \int_0^1 (1-\theta)\, d\nu(\theta) = 1\}$ such that for every $t \in [0, 1]$,
   $$I_J(t) \;=\; \int_0^1 \phi(\theta; t)\, d\nu_J(\theta), \qquad \phi(\theta; t) := (1-t)\theta\log_2\frac{\theta}{q(\theta,t)} + t(1-\theta)\log_2\frac{1-\theta}{q(\theta,t)},$$
   where $q(\theta, t) := (1-t)\theta + t(1-\theta)$ (with $0\log_2 0 := 0$). Conversely, every finitely supported $\nu \in \mathcal{M}$ with $|\operatorname{supp}(\nu)| = k$ is realized by a $k$-output binary-input channel. Moreover, for any fixed binary-input broadcast channel $(Y, Z)$ and any fixed $\lambda \in [0, 1]$:
   - (a) $F_J(\tfrac12)$ is globally convex on $\mathcal{M}$;
   - (b) $F_{GK}(\tfrac12)$ and $F_{GK, \lambda}(\tfrac12)$ are globally jointly convex on $\mathcal{M} \times \mathcal{M}$;
   - (c) on any skew-symmetric broadcast channel (in particular $W_{\mathrm{BSSC}}$), symmetrization $\nu_J \mapsto \tfrac12(\nu_J + \bar\nu_J)$ and $(\nu_G, \nu_K) \mapsto (\tfrac12(\nu_G + \bar\nu_K), \tfrac12(\nu_K + \bar\nu_G))$ does not increase $F_J(\tfrac12)$ (resp. $F_{GK}(\tfrac12)$, $F_{GK, \lambda}(\tfrac12)$), where $\bar\nu$ is the pushforward of $\nu$ under $\theta \mapsto 1-\theta$.
2. **[proved]** *(Exact infinite-dimensional global infima and unique binary-alphabet optimality of Geng's $F_J$ and GLN's $F_{GK}$ on the BSSC; computer-assisted in 140-bit `mpmath.iv`.)* Over **all** binary-input auxiliary channels $W_{J|X}$ and pairs $(W_{G|X}, W_{K|X})$ of arbitrary (finite, countable, or continuous) output alphabets:
   - (a) $\inf_{\text{all } W_{J|X}} F_J(\tfrac12) \in [0.369317306030569481,\; 0.369317306030573576]$ bits (width $4.10 \times 10^{-15}$). The infimum is attained **uniquely** in $\mathcal{M}$ (i.e., uniquely up to Blackwell equivalence / merging outputs with identical likelihood ratios) by the binary symmetric channel $J^* = \mathrm{BSC}(\alpha^*)$ with $\alpha^* \in 0.1899541071104318420906 \pm 10^{-22}$.
   - (b) $\inf_{\text{all } W_{G|X}, W_{K|X}} F_{GK}(\tfrac12) \in [0.369297196645776131,\; 0.369297196645781227]$ bits (width $5.10 \times 10^{-15}$). The infimum is attained **uniquely** in $\mathcal{M} \times \mathcal{M}$ by the binary skew-mirror pair $(G^*, \bar G^*)$ with $g_0^* \in 0.1731364536730636063765 \pm 10^{-22}$ and $g_1^* \in 0.7931315808307996667916 \pm 10^{-22}$.
3. **[proved]** *(Two-auxiliary-receiver converse $F_{GK, \lambda}$ with individual-message edge sinks. Reviewer: valid, but implied by GLN Theorem 9: $\lambda\,[(19d)+(19j)] + \tfrac{1-\lambda}{2}[(19m)+(19o)]$ at $R_0=0$; not a new inequality.)* For any discrete memoryless broadcast channel $W(y, z \mid x)$, any pair of auxiliary channels $(W_{G|X}, W_{K|X})$, and any $\lambda \in [0, 1]$, every achievable private-message rate pair $(R_1, R_2)$ satisfies $R_1 + R_2 \le \max_{p_X} F_{GK, \lambda}(p_X)$, where
   $$F_{GK, \lambda} \;=\; \frac{1+\lambda}{2}(I_Y + I_Z) + \mathcal{C}\!\left[\frac{1-\lambda}{2}(I_Y - I_G) + \mathcal{C}[I_G - I_Y]\right] + \mathcal{C}\!\left[\frac{1-\lambda}{2}(I_Z - I_K) + \mathcal{C}[I_K - I_Z]\right] + \mathcal{C}\!\left[\frac{1-\lambda}{2} I_K - \frac{1+\lambda}{2} I_G\right] + \mathcal{C}\!\left[\frac{1-\lambda}{2} I_G - \frac{1+\lambda}{2} I_K\right].$$
   When $(Y, Z)$ is skew-symmetric and $K = \bar G$, $F_{GK, \lambda}$ is concave and symmetric about $t = \tfrac12$, so $\max_t F_{GK, \lambda}(t) = F_{GK, \lambda}(\tfrac12)$.
4. **[proved]** *(New certified BSSC sum-rate outer bound strictly below the infimum of GLN's eq. (16) functional $F_{GK}$, obtained by evaluating GLN Theorem 9 with its individual-rate constraints; computer-assisted in 140-bit `mpmath.iv`.)* Evaluating Claim 3 on $W_{\mathrm{BSSC}}$ at the exact rational parameters
   $$g_0 = \frac{173046733679276251}{10^{18}}, \qquad g_1 = \frac{793038357576405269}{10^{18}}, \qquad \lambda^* = \frac{86714198190487}{5 \times 10^{17}}$$
   and $K = \bar G$ certifies
   $$C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \;\le\; F_{GK, \lambda^*}(\tfrac12) \;\le\; 0.3692969459692059\ \text{bits} \;<\; 0.3692971966457761\ \text{bits} \;\le\; \inf_{\text{all } W_{G|X}, W_{K|X}} F_{GK}(\tfrac12),$$
   strictly improving on the exact infinite-dimensional infimum of GLN's $F_{GK}$ family by at least $2.5067657 \times 10^{-7}$ bits (and tightening the certified BSSC sum-capacity window from $[0.361642884421,\; 0.369297201]$ to $[0.361642884421,\; 0.369296946]$ bits). Furthermore, at this fixed $\lambda^*$,
   $$\inf_{\text{all } W_{G|X}, W_{K|X}} F_{GK, \lambda^*}(\tfrac12) \;\in\; [0.369296945969200815,\; 0.369296945969205911]\ \text{bits}$$
   (width $5.10 \times 10^{-15}$), uniquely attained in $\mathcal{M} \times \mathcal{M}$ by a binary skew-mirror pair.
5. **[proved]** *(Generalized Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem with Individual-Message Edge Sinks.)* Let $V = \{Y, Z, A_1, \dots, A_m\}$ be any finite set of channels. For any joint sink weights $\mu_u \ge 0$ and any per-edge parameters $f_r(u, v), s_r(u, v), t_r(u, v) \ge 0$, $g_r(u, v) \in \mathbb{R}$ ($r \in \{1, 2\}$, $u \neq v$) satisfying:
   - (i) *Message flow inequalities:* for every $u \in V$,
     $$\mu_u + \sum_{v \neq u} \big(f_r(u, v) + s_r(u, v) + t_r(v, u) - f_r(v, u)\big) \;\ge\; \mathbf{1}[u = u_r^*] \qquad (u_1^* = Y,\; u_2^* = Z);$$
   - (ii) *$\Sigma$- and $Q$-leftover balance:* for every $u \in V$,
     $$\sum_{r \in \{1, 2\}} \sum_{v \neq u} \big(g_r(v, u) - t_r(v, u) - g_r(u, v) - s_r(u, v)\big) \;\le\; \mu_u,$$
   every achievable private-message sum rate satisfies
   $$R_1 + R_2 \;\le\; \max_{p_X} \Bigg[\sum_{u \in V} \mu_u I_u + \sum_{r \in \{1,2\}} \sum_{u \neq v} \Big((g_r + s_r) I_u + (t_r - g_r) I_v + \mathcal{C}\big[(f_r - g_r)(I_u - I_v) + \mathcal{C}[(f_r - t_r) I_v - (f_r + s_r) I_u]\big]\Big)\Bigg].$$
   **[heuristic]** Solving the resulting global sparse LP (`code/wave1-nit/gen_flow_lp.py`, $M = 31$ channels, 77 ray directions, 143,251 variables) confirms that the global optimum uses exclusively the 2-auxiliary-receiver topology $(Y \to G \to K, Z \to K \to G)$ with positive source sink $s > 0$ on the $G \leftrightarrow K$ edge (recovering Claim 3 up to grid discretization). *(Reviewer correction, 2026-12-02: re-running the stated command (`N=501`) gives LP optimum `0.369296736744`. Its support uses three auxiliary channels ($G^*_{GLN}$, $K^*_{GLN}$, $C(0.173,0.793)$) with asymmetric $M_1$/$M_2$ flows, not exclusively the 2-auxiliary topology. On the same $N=501$ grid, $F_{GK,\lambda^*}(\tfrac12)$ evaluates to $0.369296729560$, so the grid error ($\approx 2.2\times10^{-7}$) is as large as the claimed gain. Also, the LP prices every edge at $t=\tfrac12$ only, which is not an upper bound for asymmetric flows, since $\max_t$ is needed. The LP supports nothing at the $10^{-7}$ level; it stays `[heuristic]`.)*

## Details

### Proof of Claim 1 (Blackwell representation and global convexity)
Let $W_{J|X}$ be any measurable channel from $X \in \{0, 1\}$ to a measurable space $(\mathcal{J}, \mathcal{F})$ with conditional laws $P_0 = W_{J|X=0}$ and $P_1 = W_{J|X=1}$. Let $M := \tfrac12(P_0 + P_1)$ be the average output measure; since $P_0, P_1 \ll M$, the Radon–Nikodym derivative $\Theta(j) := \tfrac12 \frac{dP_0}{dM}(j) \in [0, 1]$ satisfies $dP_0 = 2\Theta\, dM$ and $dP_1 = 2(1-\Theta)\, dM$ $M$-a.e. Define $\nu_J := 2\, \Theta_{\#} M$ on $[0, 1]$. Then $\nu_J \ge 0$, $\int_0^1 \theta\, d\nu_J(\theta) = \int_{\mathcal{J}} 2\Theta\, dM = P_0(\mathcal{J}) = 1$, and $\int_0^1 (1-\theta)\, d\nu_J(\theta) = P_1(\mathcal{J}) = 1$, so $\nu_J \in \mathcal{M}$. For any $t \in [0, 1]$, the mixture law $P_t = (1-t)P_0 + t P_1$ satisfies $dP_t = 2 q(\Theta, t)\, dM$ where $q(\theta, t) = (1-t)\theta + t(1-\theta)$. Hence
$$I_J(t) = (1-t) D_{\mathrm{KL}}(P_0 \| P_t) + t D_{\mathrm{KL}}(P_1 \| P_t) = \int_{\mathcal{J}} \left[(1-t)2\Theta\log_2\frac{\Theta}{q(\Theta,t)} + t\,2(1-\Theta)\log_2\frac{1-\Theta}{q(\Theta,t)}\right] dM = \int_0^1 \phi(\theta; t)\, d\nu_J(\theta).$$
Conversely, if $\nu = \sum_{j=1}^k w_j \delta_{\theta_j} \in \mathcal{M}$, then setting $W(j \mid 0) := w_j \theta_j \ge 0$ and $W(j \mid 1) := w_j(1-\theta_j) \ge 0$ defines a valid $k$-output channel with $\nu_W = \nu$.

Now note that the upper concave envelope operator $\mathcal{C} : C([0,1]) \to C([0,1])$ satisfies:
1. *Sublinearity:* $\mathcal{C}[\alpha f_1 + (1-\alpha) f_2] \le \alpha\,\mathcal{C}[f_1] + (1-\alpha)\,\mathcal{C}[f_2]$ pointwise for all $\alpha \in [0, 1]$ (since $\mathcal{C}[f](t) = \sup_{\sum \lambda_i t_i = t} \sum \lambda_i f(t_i)$ is a supremum of linear functionals of $f$).
2. *Monotonicity:* $f \le g$ pointwise on $[0, 1]$ implies $\mathcal{C}[f] \le \mathcal{C}[g]$ pointwise.

For any fixed $\lambda \in [0, 1]$, let $(I_G, I_K) = \alpha(I_{G_1}, I_{K_1}) + (1-\alpha)(I_{G_2}, I_{K_2})$. By sublinearity of $\mathcal{C}$, $\mathcal{C}[I_G - I_Y] \le \alpha\mathcal{C}[I_{G_1} - I_Y] + (1-\alpha)\mathcal{C}[I_{G_2} - I_Y]$ pointwise. Adding the affine term $\tfrac{1-\lambda}{2}(I_Y - I_G)$ preserves the inequality pointwise, and applying the monotone sublinear operator $\mathcal{C}[\cdot](\tfrac12)$ yields convexity of $\mathcal{C}[\tfrac{1-\lambda}{2}(I_Y - I_G) + \mathcal{C}[I_G - I_Y]](\tfrac12)$ in $\nu_G$. The $Z$-term and the two $b$-terms $\mathcal{C}[\tfrac{1-\lambda}{2} I_K - \tfrac{1+\lambda}{2} I_G](\tfrac12)$ and $\mathcal{C}[\tfrac{1-\lambda}{2} I_G - \tfrac{1+\lambda}{2} I_K](\tfrac12)$ are likewise jointly convex in $(\nu_G, \nu_K)$. Setting $\lambda = 0$ gives (b) for $F_{GK}$; restricting to $\nu_G = \nu_K = \nu_J$ at $\lambda = 0$ gives (a) for $F_J$.

For (c), note that $\phi(1-\theta; t) = \phi(\theta; 1-t)$, so $I_{\bar\nu}(t) = I_\nu(1-t)$. Because $I_Z(t) = I_Y(1-t)$ and $\mathcal{C}$ commutes with $t \mapsto 1-t$, we have $F_{GK, \lambda}(\bar\nu_K, \bar\nu_G)(\tfrac12) = F_{GK, \lambda}(\nu_G, \nu_K)(\tfrac12)$ (and $F_J(\bar\nu_J)(\tfrac12) = F_J(\nu_J)(\tfrac12)$). Joint convexity immediately implies $F_{GK, \lambda}(\tfrac12(\nu_G + \bar\nu_K), \tfrac12(\nu_K + \bar\nu_G))(\tfrac12) \le F_{GK, \lambda}(\nu_G, \nu_K)(\tfrac12)$ and $F_J(\tfrac12(\nu_J + \bar\nu_J))(\tfrac12) \le F_J(\nu_J)(\tfrac12)$. $\square$

### Proof of Claim 3 (New bound $F_{GK, \lambda}$ with individual-message edge sinks)
Let $(M_1, M_2)$ be independent uniform messages encoded into $X^n$, with memoryless outputs $(Y^n, Z^n, G^n, K^n)$. Let $Q \sim \mathrm{Unif}\{1, \dots, n\}$ and define the exact same hybrids as in GLN Lemma B (`2026-11-26-claude-opus-5-5-certified-bounds.md`), with **shared** $W_b$:
$$W_{a,i} = (Y^{i-1}, G_{i+1}^n), \qquad W_{b,i} = (G^{i-1}, K_{i+1}^n), \qquad W_{c,i} = (Z^{i-1}, K_{i+1}^n),$$
and $W_a = (W_{a,Q}, Q)$, $W_b = (W_{b,Q}, Q)$, $W_c = (W_{c,Q}, Q)$, $U_a = U_b = M_1$, $V_b = V_c = M_2$, $X = X_Q$, etc. Let $\Sigma_A := \sum_{i=1}^n I(A_i; A^{i-1}) = \sum_{i=1}^n I(A_i; A_{i+1}^n)$ and $\Delta_A := \tfrac{1}{n}\Sigma_A + I(Q; A) \ge 0$.

1. **Constraints (m) and (o) with shared $W_b$:** By Csiszár's sum identity,
   $$I(M_2; K^n) - I(M_2; G^n) = -\big[I(M_2; G^n) - I(M_2; K^n)\big] = \sum_{i=1}^n \big[I(M_2; K_i \mid W_{b,i}) - I(M_2; G_i \mid W_{b,i})\big],$$
   and $\sum_{i=1}^n [I(W_{b,i}; K_i) - I(W_{b,i}; G_i)] = \Sigma_K - \Sigma_G$. Repeating Lemma B of `2026-11-26` with this shared $W_b$ yields:
   - **(m)** $R_1 + R_2 - \epsilon_n \le I(U_a W_a; Y) - I(U_a W_a; G) + I(U_b W_b; G) - I(U_b W_b; K) + I(X; K) + I(V_c; Z \mid W_c) - I(V_c; K \mid W_c)$,
   - **(o)** $R_1 + R_2 - \epsilon_n \le I(V_c W_c; Z) - I(V_c W_c; K) + I(V_b W_b; K) - I(V_b W_b; G) + I(X; G) + I(U_a; Y \mid W_a) - I(U_a; G \mid W_a)$.

2. **Individual-message edge-sink constraint (p):** For $R_1$, Fano gives $n(R_1 - \epsilon_{1,n}) \le I(M_1; Y^n) = [I(M_1; Y^n) - I(M_1; G^n)] + I(M_1; G^n)$. Expand $I(M_1, W_{b,i}; G_i) = I(M_1, G^{i-1}, K_{i+1}^n; G_i)$ by the chain rule:
   $$I(M_1, W_{b,i}; G_i) = I(G^{i-1}; G_i) + I(M_1; G_i \mid G^{i-1}) + I(K_{i+1}^n; G_i \mid M_1, G^{i-1}) \;\ge\; I(G^{i-1}; G_i) + I(M_1; G_i \mid G^{i-1}).$$
   Summing over $i = 1, \dots, n$ yields $I(M_1; G^n) \le \sum_{i=1}^n I(M_1, W_{b,i}; G_i) - \Sigma_G$. Adding the Csiszár identity $I(M_1; Y^n) - I(M_1; G^n) = \sum_{i=1}^n [I(M_1, W_{a,i}; Y_i) - I(M_1, W_{a,i}; G_i)] + \Sigma_G - \Sigma_Y$, dividing by $n$, and introducing $Q$ cancels both $\pm \Sigma_G$ and $\pm I(Q; G)$, leaving only $-\Delta_Y \le 0$:
   $$R_1 - \epsilon_{1,n} \;\le\; I(U_a W_a; Y) - I(U_a W_a; G) + I(U_b W_b; G).$$
   Symmetrically for $R_2$, expanding $I(M_2; K^n) = \sum_{i=1}^n I(M_2; K_i \mid K_{i+1}^n)$ in reverse index order and using
   $$I(M_2, W_{b,i}; K_i) = I(K_{i+1}^n; K_i) + I(M_2; K_i \mid K_{i+1}^n) + I(G^{i-1}; K_i \mid M_2, K_{i+1}^n) \;\ge\; I(K_{i+1}^n; K_i) + I(M_2; K_i \mid K_{i+1}^n)$$
   together with $\sum_i I(K_{i+1}^n; K_i) = \Sigma_K$ cancels $\pm \Sigma_K$ and $\pm I(Q; K)$, leaving $-\Delta_Z \le 0$:
   $$R_2 - \epsilon_{2,n} \;\le\; I(V_c W_c; Z) - I(V_c W_c; K) + I(V_b W_b; K).$$
   Summing gives:
   - **(p)** $R_1 + R_2 - \epsilon_n \le I(U_a W_a; Y) - I(U_a W_a; G) + I(V_c W_c; Z) - I(V_c W_c; K) + I(U_b W_b; G) + I(V_b W_b; K)$.

3. **Weighted combination and concave envelopes:** For any $\lambda \in [0, 1]$, take $\tfrac{1-\lambda}{2}\text{(m)} + \tfrac{1-\lambda}{2}\text{(o)} + \lambda\text{(p)}$:
   - The $a$-part is $\tfrac{1+\lambda}{2}[I(W_a; Y) - I(W_a; G)] + [I(U_a; Y \mid W_a) - I(U_a; G \mid W_a)] = \tfrac{1+\lambda}{2}(I_Y - I_G)(p_X) + \mathbb{E}_{W_a}[\tfrac{1-\lambda}{2}(I_Y - I_G)(p_{X|W_a}) + \mathbb{E}_{U_a|W_a}(I_G - I_Y)(p_{X|U_a W_a})] \le \tfrac{1+\lambda}{2}(I_Y - I_G)(p_X) + \mathcal{C}[\tfrac{1-\lambda}{2}(I_Y - I_G) + \mathcal{C}[I_G - I_Y]](p_X)$.
   - The $c$-part is symmetric with $(Z, K)$.
   - The $U_b W_b$-part is $\tfrac{1+\lambda}{2} I(U_b W_b; G) - \tfrac{1-\lambda}{2} I(U_b W_b; K) \le \tfrac{1+\lambda}{2} I_G(p_X) - \tfrac{1-\lambda}{2} I_K(p_X) + \mathcal{C}[\tfrac{1-\lambda}{2} I_K - \tfrac{1+\lambda}{2} I_G](p_X)$, and symmetrically for $V_b W_b$.
   - The remaining linear term from $\tfrac{1-\lambda}{2}[(m)+(o)]$ is $\tfrac{1-\lambda}{2}(I_G + I_K)(p_X)$. Summing all linear coefficients of $I_G + I_K$ gives $-\tfrac{1+\lambda}{2} + \lambda + \tfrac{1-\lambda}{2} = 0$, leaving $\tfrac{1+\lambda}{2}(I_Y + I_Z)(p_X)$ plus the four concave envelopes, i.e., $F_{GK, \lambda}(p_X)$.

Concavity and symmetry about $t = \tfrac12$ for skew-symmetric $(Y, Z)$ and $K = \bar G$ follow identically to Lemma C of `2026-11-26`. $\square$

### Proof of Claims 2 and 4 (140-bit `mpmath.iv` certification of upper bounds, KKT lower bounds, and binary uniqueness)
All interval computations live in `code/wave1-nit/certify_bssc_outer_theorems.py` (`iv.prec = 140`, $\ge 42$ decimal digits of outward-rounded interval precision) using exact `fractions.Fraction` parameters.

1. **Certified upper bounds (Part 1 of `certify_bssc_outer_theorems.py`):** For exact rational $(g_0, g_1, \lambda)$ (with $g_1 = 1 - g_0, \lambda = 0$ for $F_J$ and $\lambda = 0$ for $F_{GK}$) and exact rational witnesses $(r_L, s_1, a_{\mathrm{out}}, b_{\mathrm{out}}, b_b)$:
   - *Inner concave majorant:* Define $M_1(t) = s_1 t$ on $[0, r_L]$ and $M_1(t) = (I_G - I_Y)(t) + \delta_1$ on $[r_L, 1]$, where $\delta_1 = s_1 r_L - (I_G - I_Y)(r_L)$. We certify in 140-bit `mpmath.iv`: (i) $\delta_1 > 0$; (ii) $(I_G - I_Y)'(r_L) < s_1$; (iii) $(I_G - I_Y)''(t) < 0$ on $[r_L, 1]$; (iv) on $(0, 1/128]$, $s_1 - (I_G' - I_Y') \ge s_1 + I_Y'(1/128) - \sup_{[0, 1/128]} I_G' > 0$ (using strict decrease of $I_Y'$ on $(0, 1]$), so $s_1 t - (I_G - I_Y)(t) \ge 0$ on $[0, 1/128]$ by monotonicity from $0$; and (v) $s_1 t - (I_G - I_Y)(t) > 0$ on $[1/128, r_L]$ via adaptive centered mean-value interval subdivision. Hence $M_1$ is globally concave and $M_1 \ge I_G - I_Y$, so $M_1 \ge \mathcal{C}[I_G - I_Y]$ on $[0, 1]$.
   - *Outer supporting affine line:* We certify $a_{\mathrm{out}} + b_{\mathrm{out}} t > \phi(t) := \tfrac{1-\lambda}{2}(I_Y - I_G)(t) + M_1(t)$ on $[0, 2^{-20}]$ (single enclosure), $[2^{-20}, r_L]$, and $[r_L, 1]$, proving $\mathcal{C}[\tfrac{1-\lambda}{2}(I_Y - I_G) + \mathcal{C}[I_G - I_Y]](\tfrac12) \le a_{\mathrm{out}} + \tfrac12 b_{\mathrm{out}}$.
   - *$b$-leg supporting affine line (for $F_{GK}$ and $F_{GK, \lambda}$):* We certify $b_b > \psi_b'(t)$ on $[0, 1/128]$ (monotonicity from $\psi_b(0) = 0$) and $b_b t > \psi_b(t) := \tfrac{1-\lambda}{2} I_K(t) - \tfrac{1+\lambda}{2} I_G(t)$ on $[1/128, 1]$, proving $\mathcal{C}[\psi_b](\tfrac12) \le \tfrac12 b_b$.
   - Summing in outward-rounded `mpmath.iv` yields the certified 15-digit upper bounds in **Verification**.

2. **Certified infinite-dimensional KKT lower bounds (Part 2 of `certify_bssc_outer_theorems.py`):** By Claim 1(c), it suffices to lower-bound $F(\nu)$ on symmetric $\nu_J = \bar\nu_J$ (for $F_J$) or skew-mirror $\nu_K = \bar\nu_G$ (for $F_{GK}$ and $F_{GK, \lambda}$). For any rational witness points $0 < x_L < \tfrac12 < r_L < x_R < 1$ (and $\tfrac12 < b_R < 1$ for the $b$-leg), set $w_L = \frac{x_R - 1/2}{x_R - x_L}$, $w_R = \frac{1/2 - x_L}{x_R - x_L}$, $u_{L1} = \frac{x_L}{r_L}$, and $u_{B1} = \frac{1/2}{b_R}$. Since $\mathcal{C}[f]$ dominates every convex combination, evaluating the outer envelope at $w_L x_L + w_R x_R = \tfrac12$, the inner envelope at $(1 - u_{L1})\cdot 0 + u_{L1} r_L = x_L$ (and trivially at $x_R$), and the $b$-envelope at $(1 - u_{B1})\cdot 0 + u_{B1} b_R = \tfrac12$ yields the exact linear minorant
   $$F(\nu) \;\ge\; C_0 + \int_0^1 \ell(\theta)\, d\nu(\theta) \qquad \forall\, \nu \in \mathcal{M},$$
   where $C_0 = (1+\lambda) I_Y(\tfrac12) + w_L\big[(1-\lambda) I_Y(x_L) - 2 u_{L1} I_Y(r_L)\big] - w_R (1+\lambda) I_Y(x_R)$ and
   $$\ell(\theta) = -w_L(1-\lambda)\phi(\theta; x_L) + 2 w_L u_{L1}\phi(\theta; r_L) + w_R(1+\lambda)\phi(\theta; x_R) + u_{B1}\big[(1-\lambda)\phi(\theta; 1-b_R) - (1+\lambda)\phi(\theta; b_R)\big]$$
   (dropping the $u_{B1}$ bracket and symmetrizing $\ell_{\mathrm{sym}}(\theta) = \tfrac12(\ell(\theta) + \ell(1-\theta))$ for $F_J$). Note that $\phi(\theta; t) = (1-t)\theta\log_2\theta + t(1-\theta)\log_2(1-\theta) - q(\theta, t)\log_2 q(\theta, t)$ has $q(\theta, t) \ge \min(t, 1-t) > 0$ uniformly on $\theta \in [0, 1]$, so it has no division singularity anywhere on $[0, 1]$. For explicit exact rational multipliers $(\lambda_0, \lambda_1)$, we certify $\ell(\theta) - (\lambda_0\theta + \lambda_1(1-\theta)) > 0$ for all $\theta \in [0, 1]$ in 140-bit `mpmath.iv` (using exact monotone enclosures of $x\log_2 x$ on $[0, 1/1024]$ and $[1023/1024, 1]$, and centered MVT subdivision on $[1/1024, 1023/1024]$). Integrating against any $\nu \in \mathcal{M}$ gives
   $$F(\nu) \;\ge\; C_0 + \int_0^1 \big(\lambda_0 \theta + \lambda_1(1-\theta)\big)\, d\nu(\theta) \;=\; C_0 + \lambda_0 + \lambda_1.$$

3. **Certified exact binary-alphabet uniqueness (Part 3 of `certify_bssc_outer_theorems.py`):** For $F_J$ (4 equations in $(\alpha, r_L, x_L, x_R)$), $F_{GK}$ (6 equations in $(g_0, g_1, r_L, x_L, x_R, b_R)$), and $F_{GK, \lambda^*}$ at fixed exact rational $\lambda^*$ (6 equations), we apply the **Interval Krawczyk Theorem** in 140-bit `mpmath.iv` with forward-mode dual-number interval Jacobians to certify the existence of an exact stationary root $z^*$ inside a box $Z^*$ of radius $10^{-22}$ (contraction ratios $< 5 \times 10^{-18}$). Using the exact algebraic identity for $\mathcal{L}(g_0, g_1) = w_0 \ell(\theta_0) + w_1 \ell(\theta_1)$ (where $w_0 = g_0 + g_1$, $\theta_0 = g_0 / w_0$, $w_1 = 2 - w_0$, $\theta_1 = (1-g_0)/w_1$):
   $$\frac{\partial \mathcal{L}}{\partial g_0} = \big[\ell(\theta_0) + (1-\theta_0)\ell'(\theta_0)\big] - \big[\ell(\theta_1) + (1-\theta_1)\ell'(\theta_1)\big], \qquad \frac{\partial \mathcal{L}}{\partial g_1} = \big[\ell(\theta_0) - \theta_0\ell'(\theta_0)\big] - \big[\ell(\theta_1) - \theta_1\ell'(\theta_1)\big],$$
   the stationarity equations $\partial_{g_0}\mathcal{L} = \partial_{g_1}\mathcal{L} = 0$ at $z^*$ imply $\ell'(\theta_0^*) = \ell'(\theta_1^*) = (\ell(\theta_1^*) - \ell(\theta_0^*))/(\theta_1^* - \theta_0^*)$ identically (so the secant line $L(\theta)$ through $(\theta_0^*, \ell(\theta_0^*))$ and $(\theta_1^*, \ell(\theta_1^*))$ is an exact double tangent). For all $z \in Z^*$, we certify in 140-bit `mpmath.iv`:
   - *Exact envelope attainment:* the chords $(r_L^*, x_L^*, x_R^*[, b_R^*])$ attain the exact concave envelopes of $F(G^*)$ with zero gap (via strict local concavity around each tangency point and strict positivity outside);
   - *Strict KKT separation:* $\ell''(\theta) > 0$ on neighborhoods containing $\theta_0^*, \theta_1^*$ (using $\frac{\partial^2\phi}{\partial\theta^2}(\theta; t) = \frac{t(1-t)}{\ln 2 \cdot \theta(1-\theta) q(\theta, t)}$) and $\ell(\theta) - L(\theta) > 0$ everywhere outside those neighborhoods.

   Consequently, $\ell(\theta) > L(\theta)$ for every $\theta \in [0, 1] \setminus \{\theta_0^*, \theta_1^*\}$. For any minimizing pair $(\nu_G, \nu_K) \in \mathcal{M} \times \mathcal{M}$, letting $\tilde\nu_G = \tfrac12(\nu_G + \bar\nu_K)$, Claim 1(c) gives $0 = \int_0^1 [\ell(\theta) - L(\theta)]\, d\tilde\nu_G(\theta)$, forcing $\operatorname{supp}(\nu_G) \cup \operatorname{supp}(\bar\nu_K) = \operatorname{supp}(\tilde\nu_G) \subseteq \{\theta_0^*, \theta_1^*\}$. Since $\theta_0^* \neq \theta_1^*$, the two linear constraints $\int \theta\, d\nu = \int(1-\theta)\, d\nu = 1$ uniquely force $\nu_G = \nu_{G^*}$ and $\nu_K = \nu_{\bar G^*}$ (and symmetrically $\nu_J = \nu_{\mathrm{BSC}(\alpha^*)}$ for $F_J$). $\square$

### Proof of Claim 5 (Generalized Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem)
For any code with independent $M_1, M_2$ and memoryless channels $V = \{Y, Z, A_1, \dots, A_m\}$, condition (i) together with $I(M_r; u^n) \ge 0$ gives
$$n(R_1 + R_2 - \epsilon_n) \;\le\; \sum_{u \in V} \mu_u\big(I(M_1; u^n) + I(M_2; u^n)\big) + \sum_{r \in \{1, 2\}} \sum_{u \neq v} \Big(f_r(u, v)\big[I(M_r; u^n) - I(M_r; v^n)\big] + s_r(u, v) I(M_r; u^n) + t_r(u, v) I(M_r; v^n)\Big).$$
On each directed edge $(u, v)$ with hybrid $W_{uv, i} = (u^{i-1}, v_{i+1}^n)$, combine:
1. $f_r[I(M_r; u^n) - I(M_r; v^n)] = \sum_{i=1}^n [g_r(I(W_{uv,i}; u_i) - I(W_{uv,i}; v_i)) + f_r(I(M_r; u_i \mid W_{uv,i}) - I(M_r; v_i \mid W_{uv,i}))] + g_r(\Sigma_v - \Sigma_u)$,
2. $s_r I(M_r; u^n) \le s_r \sum_{i=1}^n I(M_r, W_{uv,i}; u_i) - s_r \Sigma_u$ (chain rule forward in $i$),
3. $t_r I(M_r; v^n) \le t_r \sum_{i=1}^n I(M_r, W_{uv,i}; v_i) - t_r \Sigma_v$ (chain rule backward in $i$, using $\sum_i I(v_i; v_{i+1}^n) = \Sigma_v$).

For the joint sink terms, $I(M_1; u^n) + I(M_2; u^n) \le I(X^n; u^n) = \sum_{i=1}^n I(X_i; u_i) - \Sigma_u$. Collecting all $\Sigma_u$ coefficients gives $\sum_{u \in V} [\sum_{r, v} (g_r(v,u) - t_r(v,u) - g_r(u,v) - s_r(u,v)) - \mu_u] \Sigma_u \le 0$ by condition (ii). Introducing uniform time-sharing $Q \in [n]$ produces the exact same nonpositive linear combination of $I(Q; u)$ terms. Grouping $W_{uv}$ and $M_r \mid W_{uv}$ terms on each edge gives
$$(g_r + s_r) I(W_{uv}; u) + (t_r - g_r) I(W_{uv}; v) + (f_r + s_r) I(M_r; u \mid W_{uv}) + (t_r - f_r) I(M_r; v \mid W_{uv})$$
$$= (g_r + s_r) I_u(p_X) + (t_r - g_r) I_v(p_X) + \mathbb{E}_{W_{uv}}\!\Big[(f_r - g_r)(I_u - I_v)(p_{X|W_{uv}}) + \mathbb{E}_{M_r|W_{uv}}\big[(f_r - t_r) I_v - (f_r + s_r) I_u\big](p_{X|M_r W_{uv}})\Big],$$
and taking upper concave envelopes edge by edge completes the proof. $\square$

## Verification

All scripts live in `attempts/binary-skew-symmetric-bc/code/wave1-nit/` and were run on macOS arm64 with `.venv/bin/python` (`mpmath 1.4.1`, `numpy`, `scipy`).

Commands:
```bash
# 1. Full 140-bit outward-rounded interval certification of Claims 2 & 4 (64.8s)
.venv/bin/python attempts/binary-skew-symmetric-bc/code/wave1-nit/certify_bssc_outer_theorems.py

# 2. Independent black-box verification: direct n=2 multi-letter check of (m),(o),(p),
#    200,001-node sin^2 grid check, 200 random multi-output channels, and negative controls (17s)
.venv/bin/python attempts/binary-skew-symmetric-bc/code/wave1-nit/independent_verify.py

# 3. Generalized Multi-Auxiliary Csiszar-Sum Flow LP with (f,g,s,t) (22s)
.venv/bin/python -c "import sys; sys.path.insert(0, 'attempts/binary-skew-symmetric-bc/code/wave1-nit'); import gen_flow_lp; gen_flow_lp.run_generalized_flow_lp(N=501)"
```

Verbatim key outputs:
```text
[certify_bssc_outer_theorems.py]
=== PART 1: CERTIFIED 15+ DIGIT UPPER BOUNDS (120-bit mpmath.iv) ===
  [UPPER CERTIFIED] Geng F_J (exact rational BSC): <= 0.3693173060305735759097
    (boxes: conc=3, in=113, outL=243, outR=175, b=0)
  [UPPER CERTIFIED] GLN F_GK (exact rational G, K=mirror): <= 0.3692971966457812269097
    (boxes: conc=3, in=115, outL=239, outR=179, b=559)
  [UPPER CERTIFIED] NEW F_{GK, lam*} (exact rational G, K, lam): <= 0.369296945969205910562
    (boxes: conc=3, in=115, outL=243, outR=175, b=561)

=== PART 2: CERTIFIED 15+ DIGIT INFINITE-DIMENSIONAL KKT LOWER BOUNDS ===
  [INF-DIM KKT LOWER CERTIFIED] inf_{all J} F_J(1/2): >= 0.3693173060305694810291
    (boxes: [0,eps]=1, mid=1399, [1-eps,1]=1; min margin=1.023e-17)
  [INF-DIM KKT LOWER CERTIFIED] inf_{all G,K} F_GK(1/2): >= 0.3692971966457761307367
    (boxes: [0,eps]=7, mid=2099, [1-eps,1]=1; min margin=3.692e-17)
  [INF-DIM KKT LOWER CERTIFIED] inf_{all G,K} F_{GK, lam*}(1/2): >= 0.3692969459692008151644
    (boxes: [0,eps]=7, mid=2079, [1-eps,1]=1; min margin=8.46e-19)

=== PART 3: CERTIFIED EXACT BINARY-ALPHABET UNIQUENESS (KRAWCZYK + STRICT CONVEXITY) ===
  [KRAWCZYK CERTIFIED] F_J exact root in box rad=1e-22 (contraction ratio=9.69e-19)
  [EXACT ATTAINMENT CERTIFIED] F_J: chord attains exact envelope for all z in Z*!
  [BINARY UNIQUENESS CERTIFIED] F_J: ell'' >= 0.00025696 on [0.14, 0.24]; min gap outside >= 8.0132e-8
  [KRAWCZYK CERTIFIED] GLN F_GK exact root in box rad=1e-22 (contraction ratio=4.61e-18)
  [EXACT ATTAINMENT CERTIFIED] GLN F_GK: chord attains exact envelope for all z in Z*!
  [BINARY UNIQUENESS CERTIFIED] GLN F_GK: ell'' >= 9.6485e-5 on [0.13,0.23]U[0.75,0.85]; min gap outside >= 4.1065e-9
  [KRAWCZYK CERTIFIED] NEW F_{GK, lam*} (fixed lam*) exact root in box rad=1e-22 (contraction ratio=4.74e-18)
  [EXACT ATTAINMENT CERTIFIED] NEW F_{GK, lam*} (fixed lam*): chord attains exact envelope for all z in Z*!
  [BINARY UNIQUENESS CERTIFIED] NEW F_{GK, lam*} (fixed lam*): ell'' >= 0.00034796 on [0.13,0.23]U[0.75,0.85]; min gap outside >= 9.6892e-9

SUMMARY OF CERTIFIED 140-BIT INTERVAL THEOREMS ON W_BSSC:
  1. inf_{all J}    F_J(1/2)         in [0.369317306030569481, 0.369317306030573576]
  2. inf_{all G,K}  F_GK(1/2)        in [0.369297196645776131, 0.369297196645781227]
  3. NEW F_{GK,lam*}(1/2)            in [0.369296945969200815, 0.369296945969205911]
  4. CERTIFIED STRICT IMPROVEMENT BELOW ENTIRE GLN FAMILY:
     C_sum(W_BSSC) <= 0.3692969459692059 < 0.3692971966457761 <= inf_{all G,K} F_GK(1/2)
     Certified gap: >= 2.5067657e-7 bits!
Total elapsed time: 64.82s

[independent_verify.py]
[CHECK 1] Direct n=2 multi-letter verification (80 random codes, M1 perp M2):
  min slack R1 bound: +1.990e-04 (>= 0 required)
  min slack R2 bound: +1.125e-04 (>= 0 required)
  min slack (p):      +3.116e-04 (>= 0 required)
  min slack (m):      +2.035e-03 (>= 0 required)
  min slack (o):      +6.142e-03 (>= 0 required)
[CHECK 2] Independent 200,001-node sin^2 grid evaluation of NEW F_{GK,lam*}(1/2):
  grid value = 0.369296945967543 (agrees with 140-bit certified 0.369296945969203 to 1.66e-12)
[CHECK 3] Monte Carlo check on 200 random multi-output channels (|G| in {3,4,5,10,30}):
  min F_J found  = 0.3716186439 >= certified inf 0.3693173060
  min F_GK found = 0.3711059474 >= certified inf 0.3692971966
[CHECK 4] Negative controls on 140-bit interval positivity certifier:
  [PASS] Negative control 1 rejected invalid inequality
  [PASS] Negative control 2 rejected invalid KKT bound
```

**Trust base / caveats:** Claims 2 and 4 rely on `mpmath 1.4.1`'s `iv` outward-rounded interval arithmetic library at 140-bit precision (`iv.prec = 140`). Status remains `unverified` pending independent review.

## Dead ends

1. **Individual-message edge sink on the 1-auxiliary-receiver bound $F_J$ ($t_a = \lambda > 0$ on $(Y, J)$):**
   - *Result:* Adding $t_a = \lambda > 0$ on $(Y, J)$ (i.e., using $I(M_1; J^n) \le \sum_i I(M_1, W_{a,i}; J_i) - \Sigma_J$) yields the valid 1-parameter family $F_{J, \lambda}(\tfrac12) = (1+\lambda) I_Y(\tfrac12) + 2\,\mathcal{C}[\tfrac{1-\lambda}{2}(I_Y - I_J) + \mathcal{C}[(1-\lambda) I_J - I_Y]](\tfrac12)$, which increases monotonically with $\lambda$ (`0.369317` at $\lambda = 0$, `0.370323` at $\lambda = 0.01$, `0.381175` at $\lambda = 0.1$).
   - *Obstruction:* At the Geng optimum, $I(U_a^* W_a^*; Y) \approx 0.23535 \gg 0.18466 = \tfrac12 F_J(\tfrac12)$, so the individual-rate bound $R_1 \le I(U_a W_a; Y)$ is strictly inactive. By contrast, in the 2-auxiliary-receiver setting, $I(U_b^* W_b^*; G^*) \approx 0.15865 \ll 0.21080 = I(U_a^* W_a^*; G^*)$, which makes $R_1 \le I(U_a W_a; Y) - I(U_a W_a; G) + I(U_b W_b; G) = 0.18320 < 0.18465$ strictly active and drives Claim 4.
2. **Adding target-side sink $t_a > 0$ on $(Y, G)$, target-side sink $t_b > 0$ on $(G, K)$, or varying $g_b \neq f_b$ in $F_{GK, \lambda}$:**
   - *Obstruction:* (i) At $g_b = f_b$, the general 2-auxiliary formula with $(s_b, t_b)$ has $(f_b - t_b) = \tfrac12(1 - t_a - s_b - t_b)$ and $(f_b + s_b) = \tfrac12(1 - t_a + s_b + t_b)$, which depends **only** on the sum $s_b + t_b$; hence $t_b > 0$ is algebraically redundant with $s_b = \lambda$ (`[proved]`). (ii) At $F_{GK, \lambda^*}$, the directional derivative with respect to $t_a \ge 0$ is $+0.1014 > 0$, so $t_a = 0$ is strictly locally optimal. (iii) As in `2026-11-30` Dead End 2, $g_b = f_b$ sits at a sharp V-shaped kink of $\mathcal{C}[(f_b - g_b)(I_G - I_K) + \mathcal{C}[\psi_b]](\tfrac12)$.
3. **Enhancing $(Y, Z) \to ((Y, J), (Z, \hat J))$ inside Geng's $F_J$ or GLN's $F_{GK}$:**
   - *Obstruction:* By the Data Processing Inequality, replacing $Y$ by $Y' = (Y, J)$ increases $I(U_a W_a; Y) \le I(U_a W_a; Y')$ and $I(U_a; Y \mid W_a) \le I(U_a; Y' \mid W_a)$ term-by-term in both (8c)/(8d) and (m)/(o)/(p), so output enhancement can never improve any bound in this family (`[proved]`). Furthermore, when $X - Y - J$ and $X - Z - \hat J$ are physically degraded (as in Claim 7 of `2026-11-30`), $I(X; Y \mid J) - I(X; \hat J \mid J) = I(X; Y) - I(X; J, \hat J)$ identically, reducing Gohari–Nair Theorem 8 at $\lambda = 1$ to Geng's $F_A$ for the 4-output auxiliary channel $A = (J, \hat J)$ — which by Claim 2(a) is strictly bounded below by $0.369317306$.
4. **Why the improvement from $F_{GK, \lambda}$ is $2.51 \times 10^{-7}$ bits rather than closing the $0.00765$-bit gap to Marton:**
   - *Obstruction:* In $\mathcal{C}[\tfrac{1-\lambda}{2} I_K - \tfrac{1+\lambda}{2} I_G](\tfrac12)$, because $G^*$ and $K^*$ are close ($\max_t (I_{K^*} - I_{G^*})(t) \approx 0.004$ bits), increasing $\lambda$ beyond $\approx 2 \times 10^{-4}$ forces $\tfrac{1-\lambda}{2} I_K - \tfrac{1+\lambda}{2} I_G \le 0$ everywhere on $[0, 1]$, snapping its concave envelope to $0$ (corresponding to $U_b = X$) and saturating the gain at $\lambda^* \approx 1.734 \times 10^{-4}$. Closing the remaining $0.00765$-bit gap requires an outer-bound mechanism beyond uncoupled Csiszár-sum auxiliary-receiver flows (e.g., bounding $I(M_1; M_2 \mid K^n)$ or coupling $(W_a, U_a), (W_b, U_b, V_b), (W_c, V_c)$ jointly).
5. **Direct Mrs. Gerber's Lemma (MGL) on $H(X^n \mid M_1) + H(X^n \mid M_2) \ge H(X^n)$:**
   - *Obstruction:* Applying the Z-channel MGL curve $\min_{H(X)=u} H(Y) = h(h^{-1}(u)/2)$ with $H(Y^n) + H(Z^n) \le 2 n h(1/4)$ gives $R_1 + R_2 \le 2(h(1/4) - h(h^{-1}(1/2)/2)) \approx 1.008$ bits (worse than trivial $1$ bit), because $M_1$ and $M_2$ can share $H(X^n)$ without forcing $I(M_1; Y^n)$ to be small.

## Novelty check

- *Literature and prior attempts consulted:* `problems/binary-skew-symmetric-bc.md`, `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`, `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, `attempts/binary-skew-symmetric-bc/2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`, `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`, plus the literature cited therein (Hajek–Pursley 1979, Nair–El Gamal 2007, Jog–Nair 2009, Geng–Jog–Nair–Wang 2013, Gohari–Nair 2022, Geng ISIT 2025, Gohari–Liu–Nair `GK-outer.pdf` 2025/2026). Web searches for 2025–2026 BSSC outer bounds turned up no tighter published bound than GLN's $F_{GK}$ ($\approx 0.3692972$ bits).
- *Attribution caveat:* We did not read the full text of GLN's Theorem 7 (only the summary in `2026-11-26-claude-opus-5-5-certified-bounds.md`); individual-rate constraints equivalent to $R_1 \le I(U_a W_a; Y) - I(U_a W_a; G) + I(U_b W_b; G)$ and $R_2 \le I(V_c W_c; Z) - I(V_c W_c; K) + I(V_b W_b; K)$ may already be present in GLN's Theorem 7. *(Reviewer, 2026-12-02: they are present. GLN Theorem 9 (Appendix B) contains (19c)–(19d): $R_0+R_1 \le I(W_a;Y)+I(U_a;Y|W_a)+\min\{0,\ I(U_b,W_b;G)-I(U_a,W_a;G),\ \dots\}$, and the mirror (19i)–(19j). At $R_0=0$, the middle branches are exactly the two individual-rate bounds above. Item 2 below must be read as "first evaluation of GLN Thm 9 that uses its individual-rate constraints".)* What is strictly new is:
  1. **First certified proof of the exact infinite-dimensional global infima and unique binary-alphabet optimality of Geng's $F_J$ and GLN's $F_{GK}$ over all arbitrary-alphabet (even continuous) auxiliary channels** (Claims 1–2). Both GLN and `2026-11-26` / `2026-11-30` only had numerical heuristics on ternary–quinary channels suggesting binary optimality.
  2. **First certified BSSC sum-rate outer bound strictly below the infimum of GLN's eq. (16) functional $F_{GK}$** (reviewer: via GLN's own Theorem 9 individual-rate constraints) ($C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \le 0.3692969459692059 < 0.3692971966457761 \le \inf_{\text{all } G, K} F_{GK}(\tfrac12)$, Claims 3–4), showing that combining individual-message edge sinks with GLN's (m)/(o) strictly separates from GLN's sum-rate concave-envelope formula eq. (16) (in contrast to Gohari–Nair Theorem 7 vs. Geng's $F_J$, which `2026-11-30` Claim 6 showed are equal at $J^*$).
  3. **The Generalized Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem with individual-message edge sinks** (Claim 5), strictly extending Claim 5 of `2026-11-30`.

## References

- Prior attempts consulted: `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`, `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, `attempts/binary-skew-symmetric-bc/2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`, `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`.
- B. E. Hajek and M. B. Pursley, "Evaluation of an achievable rate region for the broadcast channel," *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 36–46, 1979.
- C. Nair and A. El Gamal, "An outer bound to the capacity region of the broadcast channel," *IEEE Trans. Inf. Theory*, vol. 53, no. 1, pp. 350–355, 2007.
- V. Jog and C. Nair, "An information inequality for the BSSC channel," *ITA*, 2010; arXiv:0901.1492.
- Y. Geng, V. Jog, C. Nair, and Z. V. Wang, "An information inequality and evaluation of Marton's inner bound for binary input broadcast channels," *IEEE Trans. Inf. Theory*, vol. 59, no. 7, pp. 4095–4105, 2013.
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," *IEEE Trans. Inf. Theory*, vol. 68, no. 2, pp. 701–736, 2022.
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," *Proc. IEEE ISIT*, 2025.
- A. Gohari, Y. Liu, and C. Nair, "A two auxiliary receiver outer bound to the capacity region of a two-receiver discrete memoryless broadcast channel," manuscript (`GK-outer.pdf`), 2025/2026.

## Verification (claude-opus-5-5, 2026-12-02)

This was a quick adversarial referee pass. The full report is
`2026-12-02-claude-audit.md`, and an independent checker is
`code/audit-2026-12-02/audit_edge_sink.py`. Status is set to `community-reviewed`, with the
corrections below.

- **Validity of (p): SURVIVES.** I re-derived it by hand from Fano, the Csiszár sum identity
  and the chain rule, with no product-input or scheme-specific assumption. For $n=3$ the
  underlying $n$-letter identity holds to $2\times10^{-15}$ on random codes and random
  auxiliary channels. The bound $0.3692969460$ lies above Marton's $0.3616428844$.
- **Certified number: SURVIVES.** I re-ran `certify_bssc_outer_theorems.py`; every line
  matches. The upper bound covers $[0,1]$ with outward rounding. The "strictly below
  $\inf_{G,K}F_{GK}$" claim rests on a certified linear minorant valid for every auxiliary
  measure, not on a search.
- **Novelty: corrected in place.** (p) is the sum of GLN Theorem 9's individual-rate
  constraints (19c)–(19d) and (19i)–(19j) at $R_0=0$. So $F_{GK,\lambda}$ evaluates GLN's
  existing Theorem 9; it improves on GLN's simplified eq. (16), not on "the entire GLN
  family". I edited the Summary item 2, the Claim 3 and Claim 4 titles, the Novelty-check
  attribution caveat and its item 2.
- **Claim 5's LP statement: corrected in place.** At the documented `N=501`, the LP returns
  `0.369296736744`. Its support has three auxiliary channels and asymmetric flows, and it
  prices costs only at $t=\tfrac12$. Its grid error, $\approx2.2\times10^{-7}$, matches the
  claimed gain, so it is no evidence at the $10^{-7}$ level. The tag stays `[heuristic]`.
- **Claim 2 binary uniqueness (Part 3): not independently audited.** The re-run passes, but
  the logic was not re-checked line by line.
- **Tags:** none changed. All edits are attribution and accuracy corrections, each marked
  "Reviewer" inline.
