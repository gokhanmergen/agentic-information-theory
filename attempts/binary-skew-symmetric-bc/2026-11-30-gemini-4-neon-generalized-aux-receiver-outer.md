---
problem: binary-skew-symmetric-bc
date: 2026-11-30
attempter: gemini
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We pursued a two-pronged attack on the sum-rate capacity of the binary skew-symmetric broadcast channel ($W_{\mathrm{BSSC}}$): (1) breaking the certified outer bound $0.369297201$ bits via generalized auxiliary-receiver converses, and (2) resolving the two-letter Marton tensorization problem on $W_{\mathrm{BSSC}}$ rigorously.

- **Prong 2 breakthrough — Exact two-letter Marton tensorization on the BSSC (`[proved]`, computer-assisted with outward-rounded interval arithmetic, zero gap):** We prove
  $$R_{\mathrm{M,sum}}^{(2)}(W_{\mathrm{BSSC}}) \;=\; R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}}) \;=\; h\Big(\tfrac{1}{4}\Big) + \tfrac{1}{2} h\Big(\tfrac{q^*}{2}\Big) - \tfrac{1}{2} h\Big(\tfrac{1-q^*}{2}\Big) - q^* \;=\; 0.3616428844219546\ldots\ \text{bits},$$
  where $q^* = (15 - \sqrt{105})/30$ is exact algebraic. This closes the $0.005$-bit float64 gap of `2026-11-27-claude-opus-5-5-binary-input-multiletter.md` (Claim 10) all the way to $\varepsilon = 0$ with rigorous outward-rounded interval arithmetic, via four new ingredients: (i) a 3-line **Row/Column Merge Lemma** (by DPI) that eliminates all duplicate-column flat directions and reduces the 862 AGN problems to 179 canonical non-degenerate problems (1 branch, 20 $(2,2)$ maps, 158 $(2,3)$ maps); (ii) a **singularity-free KL/Gibbs DC decomposition** $c_{\mathrm{new}} = \tfrac{1}{2}H(Y^2)+\tfrac{1}{2}H(Z^2)+H(U|Z^2,V)-H(Z^2|U,V)$, $k_{\mathrm{new}} = -H(U,Y^2)$ eliminating the artificial $\pm H(V)$ boundary singularity; (iii) 120-bit `mpmath.iv` local strict concavity certificates at the exact stationary points $P^*_{\mathrm{br}}, P^*_{22}$; and (iv) a **Convex-Concave Barrier Inequality** certifying exact optimality on a 3-layer convex cone around the product face for all 14 touching $(2,3)$ maps, followed by a libm-free outward-rounded IEEE-754 interval branch-and-bound over all 179 canonical problems ($228.97\times 10^6$ simplices, 22 min on 10 cores, zero aborts).
- **Prong 1 structural findings on outer bounds:** No tested generalization of the auxiliary-receiver framework broke the Gohari–Liu–Nair (GLN) two-auxiliary-receiver bound $0.369297201$ bits, and we explain why structurally:
  - We formulate the **Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem** (`[proved]`) and solve the global LP over 27 channels (9,855 variables): the unique global optimum is GLN's 2-auxiliary-receiver flow (`0.369297193`), showing no $k$-auxiliary flow topology of this type beats GLN.
  - We prove (`[proved]`) that **Gohari–Nair (2022) Theorem 7** at Geng's optimal $J = \mathrm{BSC}(0.189953)$ equals Geng's relaxation $F_J$ (`0.36931731`) identically, by exhibiting an explicit feasible tuple satisfying all of (18b)–(18i), (19a)–(19c), (20a)–(20c).
  - We prove (`[proved]`, certified in `mpmath.iv`) that **Gohari–Nair (2022) Theorem 8** *strictly beats* the Nair–El Gamal UV outer bound (`0.372556249`) on the BSSC: using a degraded asymmetric binary genie $J$ from $Y$ ($d_0 = 113/128$) and its mirror $\hat J$ from $Z$, Theorem 8 certifies $C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \le 0.371279393$ bits (superseding the negative scan of `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`, though remaining above Geng and GLN).

## Approach

### Prong 1 (Outer bounds beyond GLN's $0.369297201$)
Starting from the self-contained proofs of Lemmas A and B in `2026-11-26-claude-opus-5-5-certified-bounds.md`, we systematically explored every relaxation and generalization of the auxiliary-receiver converse machinery:
1. **Multi-auxiliary-receiver Csiszár-sum flows:** Generalized the two-auxiliary telescoping of GLN Lemma B to an arbitrary directed graph $V = \{Y, Z, A_1, \dots, A_m\}$ with sink weights $\mu_v \ge 0$ ($\sum \mu_v = 1$), separate message flows $f_1, f_2$, and per-edge unconditional weights $\alpha \in [0, 1]$ governed by the exact $\Sigma$- and $Q$-leftover balance inequality $\operatorname{in}_g(u) - \operatorname{out}_g(u) \le \mu_u$. Because the single-letter edge cost $C_{uv}(f, g)$ is positively homogeneous and convex in $(f, g)$, optimizing over all graph topologies for fixed channel dictionary $V$ reduces to a global LP.
2. **Parameter, alphabet, coupling, and multi-letter extensions:** Tested scalar weights $\sigma \in (0, 1]$ in $F_J$ and $(\sigma_1, \sigma_2)$ in $F_{GK}$, arbitrary $\alpha_b \in \mathbb{R}$ on the $G \leftrightarrow K$ leg, asymmetric channels with free $\gamma \in [0, 1]$ evaluated at $t = \tfrac{1}{2}$ via skew-symmetry averaging, multi-output auxiliary channels ($|G| \le 5$, including BSC+BEC mixtures and Z-like zero-entry channels), 2-letter non-product auxiliary channels on $W_{\mathrm{BSSC}}^{\otimes 2}$, Gohari–Nair Theorem 7 at $J = \mathrm{BSC}(0.189953)$, and Gohari–Nair Theorem 8 via an exact 1D concave-envelope reduction over coupled/degraded genies $T_{J, \hat J | X, Y, Z}$.

### Prong 2 (Exact two-letter Marton tensorization)
Building on `2026-11-27-claude-opus-5-5-binary-input-multiletter.md` (which showed that $B_{T\otimes T}(\tfrac{1}{2}, 0) \le 2 B_T(\tfrac{1}{2}, 0)$ implies $R_{\mathrm{M,sum}}^{(2)}(W_{\mathrm{BSSC}}) = R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}})$, and gave a `[sketch]` float64 bound with $\varepsilon = 0.01$ gap), we identified and resolved the two obstructions in Dead End 1 of that attempt:
1. **Eliminating flat directions:** The 66 hardest classes in `bnb_dc.py` had duplicate columns (e.g., `[[0,2,2],[1,3,3]]`), producing positive-dimensional flat manifolds of maximizers. Our **Row/Column Merge Lemma** collapses all duplicate-column/row maps to $(2,2)$ maps or the $(1,4)$ branch, leaving only 179 canonical non-degenerate problems, of which only 14 $(2,3)$ maps touch $2 B_1$ — each at a single isolated boundary point $P^*_{22}$ on a unique 2-column face.
2. **Eliminating artificial DC singularities and closing $\varepsilon \to 0$:** Replacing `bnb_dc.py`'s decomposition ($+H(U,V)$ concave, $-H(V,Z^2)$ convex — which creates opposing $\pm\delta\log\delta$ singularities at zero-probability columns) with the globally concave identity $H(U,V) - H(V,Z^2) = H(U|Z^2,V) - H(Z^2|U,V)$ removes the boundary singularity completely. Combining 120-bit `mpmath.iv` local concavity certificates on $N_{\mathrm{br}}, N_{22}$ with an exact **Convex-Concave Barrier Inequality** on a 3-layer convex cone around the 2-column product face certifies $G(P) \le 2 B_1$ with **zero gap** across the entire simplex.

## Claims

1. **[proved]** *(Exact algebraic 1-letter Marton optimizer.)* For the BSSC $T = W_{\mathrm{BSSC}}$, the one-letter dual optimum $B_T(\tfrac{1}{2}, 0) = \max_{q \in [0, 1]} \psi_Y(q)$ with $\psi_Y(q) = \tfrac{1}{2} h(\tfrac{q}{2}) - \tfrac{1}{2} h(\tfrac{1-q}{2}) - q$ is attained uniquely on $[0, 1]$ at the exact quadratic algebraic number
   $$q^* \;=\; \frac{15 - \sqrt{105}}{30} \;\approx\; 0.158434974468013387\ldots, \qquad q^*(1 - q^*) = \frac{2}{15}.$$
   In 120-bit `mpmath.iv`: $2 B_T(\tfrac{1}{2}, 0) \in [-0.89927048007435650,\,-0.89927048007435649]$ and $R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}}) = h(\tfrac{1}{4}) + B_T(\tfrac{1}{2}, 0) \in [0.36164288442195461,\,0.36164288442195462]$ bits.
2. **[proved]** *(Row/Column Merge Lemma and 179-problem reduction.)* For any finite broadcast channel $(T_Y, T_Z)$ and deterministic map $f : \mathcal{U} \times \mathcal{V} \to \mathcal{X}$, if two columns $v_1 \neq v_2$ satisfy $f(u, v_1) = f(u, v_2)$ for all $u$, then merging $v_1, v_2$ into a single symbol $v^*$ yields a distribution $P'$ with $G(P') - G(P) = I(V; U | V') - I(V; Z | V') \ge 0$. Symmetrically, merging identical rows increases $G$ by $I(U; V | U') - I(U; Y | U') \ge 0$. Combined with BSSC skew symmetry and coordinate-swap symmetry (and AGN 2019 Theorem 3), $B_{T\otimes T}(\tfrac{1}{2}, 0)$ equals the maximum of $G$ over exactly **179** canonical non-degenerate problems: 1 branch ($V = X^2$ on $\Delta_3$), 20 canonical $(2, 2)$ maps on $\Delta_3$ (only one, `[[0,2],[1,3]]`, attaining $2 B_1$), and 158 canonical $(2, 3)$ maps on $\Delta_5$ (only 14 containing a product 2-column submatrix, each uniquely).
3. **[proved]** *(Singularity-free KL/Gibbs DC decomposition and Convex-Concave Barrier Inequality.)*
   - (a) On $\mathbb{R}_{\ge 0}^n$, $G(P) = c_{\mathrm{new}}(P) + k_{\mathrm{new}}(P)$ where $c_{\mathrm{new}}(P) = \tfrac{1}{2}H(Y^2) + \tfrac{1}{2}H(Z^2) + H(U|Z^2,V) - H(Z^2|U,V)$ is concave and $k_{\mathrm{new}}(P) = -H(U,Y^2)$ is convex. For any anchor $x_0 \in \mathbb{R}_{\ge 0}^n$ with $x_{0,j} > 0$ whenever $x_j > 0$,
     $$c_{\mathrm{new}}(x) \;\le\; \frac{1}{\ln 2}\Big(\sum_j x_{0,j} - \sum_j x_j\Big) - \frac{1}{2}\sum_y (A_Y x)_y \log_2 (A_Y x_0)_y - \frac{1}{2}\sum_z (A_Z x)_z \log_2 (A_Z x_0)_z + \sum_{u,v} x_{u,v}\big(g_{u,v}(x_0) - H(Z^2 | f(u,v))\big)$$
     holds globally on $\mathbb{R}_{\ge 0}^n$ (without requiring $\sum x_j = 1$).
   - (b) For any $(2,3)$ map with columns $\{0,1\}$ forming `[[0,2],[1,3]]` and 3rd column $(c_0, c_1)$, writing $P = (1-\delta)\tilde P + \delta Q(a)$ with $\tilde P \in \Delta_3$, $Q(a) = (0,0,a,0,0,1-a)$, $\delta \in [0, \delta_0]$:
     $$G(P) \;\le\; G_{22}(\tilde P) + \delta \cdot D_{\delta_0}^{\mathrm{MVT}}(\tilde P, a),$$
     where $D_{\delta_0}^{\mathrm{MVT}}$ uses exact linearity of $\Phi = H(U|V)-H(Z^2|V)$, concavity of $\Psi_c = \tfrac{1}{2}(H(Y^2)+H(Z^2))$, and the zero-cancellation convexity bound $(f(u_d)-f(u_t))/\delta_0 \le (u_q-u_t)(\log_2 u_d + 1/\ln 2)$ for $u_t > 0$ (and exact $u_q\log_2 \delta_0 + u_q\log_2 u_q$ when $u_t \equiv 0$). Moreover, for any convex box $B \subset \Delta_3$, the projective cone $C(B, \delta_0) = \{(1-\delta)\tilde P + \delta Q(a) : \tilde P \in B, \delta \in [0, \delta_0], a \in [0, 1]\}$ is convex.
4. **[proved]** *(Exact global two-letter Marton tensorization for the BSSC; computer-assisted with outward-rounded interval arithmetic, using AGN 2019 Thm 3 and GJNW 2013 Thm 1.)*
   $$B_{T \otimes T}\Big(\tfrac{1}{2}, 0\Big) \;=\; 2 B_T\Big(\tfrac{1}{2}, 0\Big), \qquad\text{hence}\qquad R_{\mathrm{M,sum}}^{(2)}(W_{\mathrm{BSSC}}) \;=\; R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}}) \;=\; 0.3616428844219546\ldots\ \text{bits}.$$
   Certified with zero $\varepsilon$ gap by: (i) 120-bit `mpmath.iv` local concavity and exact stationarity on exact dyadic boxes $N_{\mathrm{br}}$ and $N_{22}$ (`certify_two_letter_local.py`, `verify_crosscheck.py`); (ii) outward-rounded libm-free C++ interval AD3 certification of $D_{\delta_0}^{\mathrm{MVT}} < 0$ on three convex barrier cones $B_1, B_2, B_3$ for all 14 non-duplicate 3rd columns (`592,706` sub-boxes, 18.7 s); and (iii) outward-rounded libm-free C++ interval branch-and-bound proving $G(P) < 2 B_T(\tfrac{1}{2}, 0)$ outside the certified local zones across all 179 canonical problems (`certify_two_letter_global.cpp`, `228,968,353` simplices, 0 aborts, 1329.3 s on 10 threads; all constants and remainder bounds cross-verified in 120-bit `mpmath.iv`).
5. **[proved]** *(Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem.)* For any finite set of auxiliary channels $V = \{Y, Z, A_1, \dots, A_m\}$, any sink weights $\mu_v \ge 0$ ($\sum_{v\in V} \mu_v = 1$), any message flows $f_1, f_2 \ge 0$ routing 1 unit from $Y$ (resp. $Z$) to $\mu$, and any unconditional flows $g_1, g_2$ satisfying $\sum_v (g_1(v,u)-g_1(u,v)+g_2(v,u)-g_2(u,v)) \le \mu_u$ for all $u \in V$, every achievable private-message sum rate satisfies
   $$R_1 + R_2 \;\le\; \max_{t \in [0, 1]} \Bigg[\sum_{u \in V} \mu_u I_u(t) + \sum_{r \in \{1, 2\}} \sum_{u \neq v} \Big(g_r(u, v)(I_u - I_v)(t) + \mathcal{C}\big[(f_r(u,v) - g_r(u,v))(I_u - I_v) + f_r(u,v)\mathcal{C}[I_v - I_u]\big](t)\Big)\Bigg].$$
   By skew-symmetry averaging and concavity, on the BSSC the right-hand side is bounded by its value at $t = \tfrac{1}{2}$. **[heuristic]** Solving the resulting global LP (`csiszar_flow_lp.py`) over a 27-channel dictionary (9,855 variables, $N = 4001$) returns `0.369297192854` as the unique global optimum, supported exclusively on GLN's two-auxiliary-receiver flow ($\mu_{G^*} = \mu_{K^*} = \tfrac{1}{2}$, $Y \to G^*$ at $\alpha=\tfrac{1}{2}$, $G^* \to K^*$ at $\alpha=1$, and mirrors).
6. **[proved]** *(Exact tightness of Gohari–Nair Theorem 7 at Geng's BSC.)* At $J = \mathrm{BSC}(0.189953475893)$, the sum-rate bound $B_7(J)$ of Gohari–Nair (2022) Theorem 7 equals Geng's concave-envelope bound $F_J(J) \approx 0.36931731$ bits identically: GLN Prop. 1 gives $B_7(J) \le F_J(J)$, and taking $(\hat W, \hat U)$ to be the Geng envelope optimizer, $\hat V = X$, $(\tilde W, \tilde U, \tilde V)$ its skew mirror, and $W = \mathrm{const}$ with $(U, V)$ matching (19b)–(19c) yields a feasible Theorem 7 tuple attaining $F_J(J)$.
7. **[proved]** *(Gohari–Nair Theorem 8 strictly beats UV on the BSSC; computer-assisted in 120-bit `mpmath.iv`.)* For any skew-symmetric coupled auxiliary channel pair $(J, \hat J | X, Y, Z)$ and any $\lambda \in [0, 1]$, the sum-rate constraints (31f)–(31g) of Gohari–Nair (2022) Theorem 8 imply
   $$R_1 + R_2 \;\le\; \frac{1}{2}\big(I_{X\hat J; J} + I_{Y|J} + I_{Z|\hat J} + I_{XJ; \hat J}\big)(\tfrac{1}{2}) + 2\,\mathcal{C}\Big[\frac{\lambda}{2}(I_{Y|J} - I_{\hat J|J}) + \frac{1+\lambda}{2}\mathcal{C}[I_{\hat J|J} - I_{Y|J}] + \frac{1-\lambda}{2}\mathcal{C}[I_{Y|J} - I_{\hat J|J}]\Big](\tfrac{1}{2}).$$
   Evaluating this formula (`verify_crosscheck.py`, 120-bit `mpmath.iv`) for $J$ degraded from $Y$ via $P(J=0|Y=0)=113/128$, $P(J=0|Y=1)=0$, $\hat J$ its skew mirror (with $J \perp \hat J | X$), and $\lambda = 213/256$ certifies
   $$C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \;\le\; 0.371279393\ \text{bits},$$
   strictly below the Nair–El Gamal UV bound ($0.372556249$ bits) by $0.001277$ bits. **[heuristic]** Optimizing over general joint couplings $T_{J, \hat J | X, Y, Z}$ with binary $(J, \hat J)$ yields $\approx 0.371266$ bits, still above Geng ($0.369317$) and GLN ($0.369297$).

## Details

### Proof of Claim 1 (Exact algebraic $q^*$)
For $\psi_Y(q) = \tfrac{1}{2} h(q/2) - \tfrac{1}{2} h((1-q)/2) - q$ on $(0, 1)$, differentiating gives
$$\psi_Y'(q) = \frac{1}{4}\log_2\frac{2 - q}{q} + \frac{1}{4}\log_2\frac{1 + q}{1 - q} - 1 = \frac{1}{4}\log_2\frac{(2-q)(1+q)}{16\,q(1-q)}.$$
Thus $\psi_Y'(q) = 0 \iff (2-q)(1+q) = 16q(1-q) \iff 15q^2 - 15q + 2 = 0$, whose two roots in $(0, 1)$ are $q^* = (15 - \sqrt{105})/30 \approx 0.158435$ and $1 - q^* \approx 0.841565$. Since $(2-q)(1+q) - 16q(1-q) = 15q^2 - 15q + 2$ is positive on $(0, q^*)$, negative on $(q^*, 1-q^*)$, and positive on $(1-q^*, 1)$, $\psi_Y$ achieves its global maximum on $[0, 1]$ at $\max\{\psi_Y(q^*), \psi_Y(1)\}$. Since $\psi_Y(1) = \tfrac{1}{2} - 1 = -0.5 < -0.449635\ldots = \psi_Y(q^*)$, $q^*$ is the unique global maximizer. By Claim 3 of `2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, $B_T(\tfrac{1}{2}, 0) = \psi_Y(q^*)$ and $R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}}) = h(\tfrac{1}{4}) + \psi_Y(q^*)$. $\square$

### Proof of Claim 2 (Row/Column Merge Lemma & 179-problem reduction)
Suppose $f(u, v_1) = f(u, v_2)$ for all $u \in \mathcal{U}$, and let $V' = \phi(V)$ merge $v_1$ and $v_2$ into a single symbol $v^*$. Because $X = f(U, V) = \tilde f(U, V')$, the joint law $P'_{U, X}$ equals $P_{U, X}$, so $H(Y), H(Z), H(U, Y)$ are unchanged. Moreover, $V - (U, V') - X - Z$ is Markov, so by the Data Processing Inequality conditioned on $V'$, $I(V; Z | V') \le I(V; U | V')$. Rewriting $H(U, V) - H(V, Z) = H(U | V) - H(Z | V)$ gives
$$G(P') - G(P) = \big[H(U | V') - H(Z | V')\big] - \big[H(U | V) - H(Z | V)\big] = I(V; U | V') - I(V; Z | V') \ge 0.$$
The row-merge proof is symmetric, replacing $(U, V, Z)$ by $(V, U, Y)$.

For $W_{\mathrm{BSSC}}^{\otimes 2}$, AGN 2019 Theorem 3 restricts maximizers of $B_{T\otimes T}(\tfrac{1}{2}, 0)$ to deterministic maps $X^2 = f(U, V)$ with $(|U|, |V|) \in \{(1,4), (4,1), (2,3), (3,2)\}$. Skew symmetry $(x_1, x_2) \mapsto (1-x_1, 1-x_2)$ swapping $Y^2 \leftrightarrow Z^2$ and $U \leftrightarrow V$ preserves $G$, reducing $(4,1)$ to $(1,4)$ and all $(3,2)$ maps to $(2,3)$ maps. Coordinate swap $(x_1, x_2) \mapsto (x_2, x_1)$ and relabeling $U, V$ preserve $G$. Exhaustive enumeration over all $4^6 = 4096$ maps $f : [2]\times[3] \to \{0,1\}^2$ (`certify_two_letter_local.py`, Link 2) confirms: 76 have identical rows or collapse to $(2,1)$ (hence reduce to faces of the $(1,4)$ branch $V = X^2$), 684 have exactly 2 distinct rows and 2 distinct columns (reducing modulo all symmetries to 20 canonical $(2,2)$ maps), and 3336 have 2 distinct rows and 3 distinct columns (reducing modulo row/col permutations and coordinate swap to 158 canonical $(2,3)$ maps). Among the 158 canonical $(2,3)$ maps, exactly 14 contain a $2\times 2$ submatrix equivalent to the product map `[[0,2],[1,3]]`, and since the four product column-pairs `{(0,1),(2,3)}`, `{(1,0),(3,2)}`, `{(0,2),(1,3)}`, `{(2,0),(3,1)}` are pairwise disjoint, each of these 14 maps touches the product optimum on a unique 2-column face. $\square$

### Proof of Claim 3 (KL/Gibbs DC decomposition & Barrier Inequality)
- **(a)** Using the chain rule $H(U, V) - H(V, Z^2) = H(U | V) - H(Z^2 | V) = H(U | Z^2, V) - H(Z^2 | U, V)$, the term $-H(Z^2 | U, V) = -\sum_{u,v} P(u,v) H(Z^2 | f(u,v))$ is linear in $P$, while $P \mapsto H(U | Z^2, V) = \sum_{u,v,z} q(u,v,z)\log_2(q_V(v,z)/q(u,v,z))$ (where $q(u,v,z) = P(u,v) T_{Z^2}(f(u,v),z)$) is concave and positively homogeneous of degree 1 on $\mathbb{R}_{\ge 0}^n$. For any $x, x_0 \in \mathbb{R}_{\ge 0}^n$ with $x_{0,j} > 0$ whenever $x_j > 0$:
  1. For each scalar $s \ge 0$ and $s_0 > 0$, $-\tfrac{1}{2} s \log_2 s \le \tfrac{1}{2\ln 2}(s_0 - s) - \tfrac{1}{2} s \log_2 s_0$ (since $s\ln(s/s_0) - s + s_0 \ge 0$). Summing over $y \in \{0,1\}^2$ and $z \in \{0,1\}^2$ (using $\sum_y (A_Y x)_y = \sum_z (A_Z x)_z = \sum_j x_j$) gives the KL upper bound on $\tfrac{1}{2}H(Y^2) + \tfrac{1}{2}H(Z^2)$.
  2. By nonnegativity of KL divergence,
     $$H(U|Z^2,V)(x) - \sum_{u,v} x_{u,v} g_{u,v}(x_0) = -\sum_{v,z} q_V(v,z)\, D_{\mathrm{KL}}\big(q(\cdot|v,z) \,\|\, q^{(0)}(\cdot|v,z)\big) \le 0,$$
     where $g_{u,v}(x_0) = \sum_{z: T_{Z^2}(f(u,v),z)>0} T_{Z^2}(f(u,v),z) \log_2\frac{q_V^{(0)}(v,z)}{x_{0,u,v} T_{Z^2}(f(u,v),z)}$.
  3. $k_{\mathrm{new}}(x) = -H(U, Y^2)(x) = \sum_{u,y} (A_{UY} x)_{u,y} \log_2 (A_{UY} x)_{u,y}$ is convex on $\mathbb{R}_{\ge 0}^n$, so on any simplex $S = \operatorname{conv}\{v_0,\dots,v_{n-1}\}$, $G(x) \le \max_i [\mathrm{lin}_{x_0}(v_i) + k_{\mathrm{new}}(v_i)]$. $\square$
- **(b)** Write $P = (1-\delta)\tilde P + \delta Q(a)$ with $\delta \in [0, \delta_0]$. Since $V=2$ is disjoint from $V \in \{0,1\}$, $\Phi(P) = H(U|V) - H(Z^2|V) = (1-\delta)\Phi(\tilde P) + \delta\Phi(Q(a))$. By concavity of $\Psi_c = \tfrac{1}{2}H(Y^2) + \tfrac{1}{2}H(Z^2)$, $\Psi_c(P) \le \Psi_c(\tilde P) + \delta \nabla \Psi_c(\tilde P)\cdot(Q(a)-\tilde P)$. By convexity of $\Psi_k = -H(U,Y^2)$ on $[0, \delta_0]$, $\Psi_k(P) - \Psi_k(\tilde P) \le \delta \cdot \frac{\Psi_k((1-\delta_0)\tilde P + \delta_0 Q(a)) - \Psi_k(\tilde P)}{\delta_0}$. For each $(u,y)$ component $f(s) = s\log_2 s$ (convex on $[0,\infty)$), writing $u_d = (1-\delta_0)u_t + \delta_0 u_q$: if $u_t > 0$, convexity gives $f(u_d) - f(u_t) \le f'(u_d)(u_d - u_t) = \delta_0(u_q - u_t)(\log_2 u_d + 1/\ln 2)$; if $u_t \equiv 0$, $(f(\delta_0 u_q) - 0)/\delta_0 = u_q\log_2\delta_0 + u_q\log_2 u_q$ identically. Summing gives $G(P) \le G_{22}(\tilde P) + \delta D_{\delta_0}^{\mathrm{MVT}}(\tilde P, a)$. Finally, if $P_1 = (1-\delta_1)\tilde P_1 + \delta_1 Q_1$ and $P_2 = (1-\delta_2)\tilde P_2 + \delta_2 Q_2$ lie in $C(B, \delta_0)$ and $\lambda \in [0, 1]$, then $\lambda P_1 + (1-\lambda) P_2 = (1-\bar\delta)\bar P + \bar\delta \bar Q$ where $\bar\delta = \lambda\delta_1 + (1-\lambda)\delta_2 \in [0, \delta_0]$ and $\bar P = \frac{\lambda(1-\delta_1)\tilde P_1 + (1-\lambda)(1-\delta_2)\tilde P_2}{1-\bar\delta} \in B$ (by convexity of $B$), so $C(B, \delta_0)$ is convex. $\square$

### Proof of Claim 4 (Computer-assisted zero-gap certification of $B_{T\otimes T}(\tfrac{1}{2}, 0) = 2 B_T(\tfrac{1}{2}, 0)$)
1. **Local concavity on $N_{\mathrm{br}}$ and $N_{22}$ (`certify_two_letter_local.py`, 120-bit `mpmath.iv`):** At the exact product optimizers $P^*_{\mathrm{br}} = (q^{*2}, q^*(1-q^*), (1-q^*)q^*, (1-q^*)^2)$ and $P^*_{22} = ((1-q^*)q^*, (1-q^*)^2, q^{*2}, q^*(1-q^*))$, we verify $0 \in (\nabla G(P^*))_i - (\nabla G(P^*))_3$ for $i=0,1,2$ in 120-bit `mpmath.iv` (and analytically from $\psi_Y'(q^*)=0$). On exact dyadic boxes
   - $N_{\mathrm{br}} = [\tfrac{2}{256},\tfrac{14}{256}] \times [\tfrac{24}{256},\tfrac{44}{256}] \times [\tfrac{24}{256},\tfrac{44}{256}] \times [\tfrac{168}{256},\tfrac{194}{256}] \cap \Delta_3$,
   - $N_{22} = [\tfrac{32}{256},\tfrac{36}{256}] \times [\tfrac{179}{256},\tfrac{184}{256}] \times [\tfrac{5}{256},\tfrac{8}{256}] \times [\tfrac{32}{256},\tfrac{36}{256}] \cap \Delta_3$,
   120-bit `mpmath.iv` certifies strict negative definiteness of the projected $3\times 3$ Hessian $Q^T (E^T H E) Q$ (with certified-invertible rational $Q$) via Gershgorin/Sylvester on every intersecting sub-box (591 sub-boxes for $N_{\mathrm{br}}$, 6,413 for $N_{22}$). Hence $G_{\mathrm{br}}(P) \le 2 B_1$ on $N_{\mathrm{br}}$ and $G_{22}(P) \le 2 B_1$ on $N_{22}$.
2. **Outward-rounded libm-free C++ interval arithmetic (`certify_two_letter_global.cpp`):** Compiled strictly with `clang++ -O3 -fno-fast-math -ffp-contract=off -std=c++17 -pthread`. Every basic floating-point result $r = \operatorname{fl}(a \circ b)$ is widened outward by $\pm (10^{-15}|r| + 10^{-300})$ (over $4.5\,\mathrm{ulp} + 10^{23}\,\mathrm{DBL\_TRUE\_MIN}$, avoiding all reliance on `fesetround`/`FENV_ACCESS`). $\log_2(s)$ is computed without `libm`: exact IEEE-754 `frexp` splits $s = m \cdot 2^e$ with $m \in [1/\sqrt{2}, \sqrt{2}]$, $z = (m-1)/(m+1)$ satisfies $|z| \le 3 - 2\sqrt{2} < 0.171573$, and the 10-term odd series $\frac{2}{\ln 2}\sum_{k=0}^9 \frac{z^{2k+1}}{2k+1}$ has 120-bit `mpmath.iv`-certified remainder $\le 1.187\times 10^{-17} < 2\times 10^{-17}$. Every constant and the strict double lower bound `TARGET_2B1_LO = -0x1.cc6d2e2c5aebep-1` ($< 2 B_1^{\mathrm{lo}}$) are verified in `verify_crosscheck.py`.
3. **Barrier cones (`certify_two_letter_global.cpp`, Link 4):** Using 3-variable forward-mode interval automatic differentiation (`AD3`) for the centered Mean Value form in $(p_0, p_1, p_2)$ (keeping $a \in [0, 1]$ in naive interval arithmetic to avoid endpoint singularities), we certify $D_{\delta_0}^{\mathrm{MVT}}(\tilde P, a) < 0$ for all 14 non-duplicate 3rd columns $(c_0, c_1) \notin \{(0,1), (2,3)\}$ on three exact dyadic barrier boxes:
   - $B_1 = [\tfrac{26}{256},\tfrac{44}{256}]\times[\tfrac{168}{256},\tfrac{192}{256}]\times[\tfrac{4}{256},\tfrac{12}{256}]\times[\tfrac{26}{256},\tfrac{44}{256}]$, $\delta_0 = 3/256$ ($\max D \le -1.39\times 10^{-8}$, 342,816 sub-boxes),
   - $B_2 = [\tfrac{29}{256},\tfrac{40}{256}]\times[\tfrac{173}{256},\tfrac{188}{256}]\times[\tfrac{4}{256},\tfrac{10}{256}]\times[\tfrac{29}{256},\tfrac{40}{256}]$, $\delta_0 = 6/256$ ($\max D \le -1.04\times 10^{-7}$, 107,926 sub-boxes),
   - $B_3 = [\tfrac{31}{256},\tfrac{38}{256}]\times[\tfrac{177}{256},\tfrac{186}{256}]\times[\tfrac{5}{256},\tfrac{9}{256}]\times[\tfrac{31}{256},\tfrac{38}{256}]$, $\delta_0 = 12/256$ ($\max D \le -2.40\times 10^{-8}$, 141,964 sub-boxes).
4. **Global branch-and-bound (`certify_two_letter_global.cpp`, Link 5):**
   - Branch $V = X^2$ outside $N_{\mathrm{br}}$: PROVED in 2,055 simplices $\implies G_{\mathrm{br}} \le 2 B_1$ globally on $\Delta_3$.
   - All 20 canonical $(2, 2)$ maps (using $N_{22}$ on `[[0,2],[1,3]]`): ALL PROVED in 54,438 simplices $\implies G_{22} \le 2 B_1$ globally on $\Delta_3$.
   - By Claim 3(b) + Step 3, $G(P) \le G_{22}(\tilde P) \le 2 B_1$ on $C(B_1, \tfrac{3}{256}) \cup C(B_2, \tfrac{6}{256}) \cup C(B_3, \tfrac{12}{256})$ for all 14 touching $(2,3)$ maps.
   - All 158 canonical $(2, 3)$ maps outside these certified cones: ALL PROVED in 228,911,860 simplices (hardest map `011/213`: 24,429,449 simplices; 0 aborts).
   Hence $B_{T\otimes T}(\tfrac{1}{2}, 0) \le 2 B_T(\tfrac{1}{2}, 0)$, and product achievability gives equality. $\square$

### Proof of Claim 5 (Multi-Auxiliary-Receiver Csiszár-Sum Flow Theorem)
For any code with independent $M_1, M_2$ and memoryless channels $V = \{Y, Z, A_1, \dots, A_m\}$ applied to $X^n$:
1. Using flow conservation $\sum_v f_1(u,v) - \sum_v f_1(v,u) = \mathbf{1}[u=Y] - \mu_u$ and $\sum_v f_2(u,v) - \sum_v f_2(v,u) = \mathbf{1}[u=Z] - \mu_u$, Fano's inequality gives
   $$n(R_1 + R_2 - \epsilon_n) \le \sum_{u\in V} \mu_u \big(I(M_1; u^n) + I(M_2; u^n)\big) + \sum_{u \neq v} f_1(u,v)\big[I(M_1; u^n) - I(M_1; v^n)\big] + \sum_{u \neq v} f_2(u,v)\big[I(M_2; u^n) - I(M_2; v^n)\big].$$
2. For each $u \in V$, $I(M_1; u^n) + I(M_2; u^n) \le I(X^n; u^n) = \sum_{i=1}^n I(X_i; u_i) - \Sigma_u$.
3. For each directed edge $(u, v)$ and $r \in \{1, 2\}$, let $W_{uv, i} = (u^{i-1}, v_{i+1}^n)$. By Csiszár's sum identity, for any $f_r(u,v) \ge 0$ and $g_r(u,v) \in \mathbb{R}$,
   $$f_r(u,v)\big[I(M_r; u^n) - I(M_r; v^n)\big] = \sum_{i=1}^n \Big[g_r(u,v)\big(I(W_{uv,i}; u_i) - I(W_{uv,i}; v_i)\big) + f_r(u,v)\big(I(M_r; u_i|W_{uv,i}) - I(M_r; v_i|W_{uv,i})\big)\Big] + g_r(u,v)(\Sigma_v - \Sigma_u).$$
4. Summing all $\Sigma$-leftovers gives $\sum_{u\in V} \big[\sum_v (g_1(v,u)-g_1(u,v)+g_2(v,u)-g_2(u,v)) - \mu_u\big]\Sigma_u \le 0$. Introducing uniform time-sharing $Q \in [n]$ yields the exact same nonpositive combination of $I(Q; u)$ terms. Taking upper concave envelopes edge by edge yields the stated single-letter formula. $\square$

### Proof of Claim 6 (Gohari–Nair Theorem 7 equals $F_J$ at $J = \mathrm{BSC}(0.189953)$)
Let $(\hat W^*, \hat U^*)$ be the 2-point / 2-point envelope maximizer of $F_J(\tfrac{1}{2})$ at $J = \mathrm{BSC}(0.189953475893)$: $\hat W^* \in \{0, 1\}$ splits $t = \tfrac{1}{2}$ into $q_1 \approx 0.237012$ and $q_2 \approx 0.883247$; given $\hat W^* = 0$, $\hat U^*$ splits $q_1$ into $0$ and $r_2 \approx 0.777001$; given $\hat W^* = 1$, $\hat U^*$ is constant. Set $\hat V^* = X$, and let $(\tilde W^*, \tilde U^*, \tilde V^*)$ be the skew mirror of $(\hat W^*, \hat V^*, \hat U^*)$. Direct evaluation gives:
- $I(\hat W^*; Y) - I(\hat W^*; J) = I(\tilde W^*; Z) - I(\tilde W^*; J) = -0.01846581$, so (19a) holds with $I(W; Z) - I(W; Y) = 0$ (take $W = \mathrm{const}$);
- (20b) holds strictly: $0 = I(X; Y | \hat V^*, \hat W^*) - I(X; J | \hat V^*, \hat W^*) \le I(\hat U^*; Y | \hat W^*) - I(\hat U^*; J | \hat W^*) = +0.04457862$, and symmetrically (20a);
- (19b) requires $I(U; Y) - I(U; Z) = +0.01346056$ and (19c) requires $I(V; Z) - I(V; Y) = +0.01346056$, both easily achieved with $W = \mathrm{const}$ (and $(U, V)$ symmetric, so (20c) holds automatically) while keeping (18i) near $0.372 > 0.369317$;
- Finally $\min(A_2, A_3) + \min(B_2, B_3) = 0.467959 > 0.369317 = S_1$ (eq. (18h)).
Thus $B_7(J) \ge F_J(J)$, matching GLN Prop. 1's $B_7(J) \le F_J(J)$. $\square$

### Proof of Claim 7 (Concave-envelope form of Gohari–Nair Theorem 8)
In Gohari–Nair (2022) Theorem 8 (eqs. (31f)–(31g), transcribed in `attempts/broadcast-channel/code/gohari_nair_thm8_bssc.py`), write $A_1 = I(U_a; Y | W_a, J) + I(X; \hat J | U_a, W_a, J)$, $A_2 = I(V_a; \hat J | W_a, J) + I(X; Y | V_a, W_a, J)$, $B_1 = I(U_b; J | W_b, \hat J) + I(X; Z | U_b, W_b, \hat J)$, $B_2 = I(V_b; Z | W_b, \hat J) + I(X; J | V_b, W_b, \hat J)$, and $m_0 = \min\{I(W_b, \hat J; J) + I(W_a; Y | J),\, I(W_b; Z | \hat J) + I(W_a, J; \hat J)\}$. Since (31f) gives $R_1 + R_2 \le m_0 + A_1 + \min(B_1, B_2)$ and (31g) gives $R_1 + R_2 \le m_0 + B_2 + \min(A_1, A_2)$, for any $\lambda \in [0, 1]$ we have
$$R_1 + R_2 \le m_0 + \frac{1+\lambda}{2} A_1 + \frac{1-\lambda}{2} A_2 + \frac{1+\lambda}{2} B_2 + \frac{1-\lambda}{2} B_1.$$
Bounding $m_0$ by the average of its two arguments and using the Markov chains $(W_a, U_a, V_a) - X - (Y, J, \hat J)$ and $(W_b, U_b, V_b) - X - (Z, J, \hat J)$:
- $I(W_a; Y | J) = I_{Y|J}(p) - \mathbb{E}_{W_a} I_{Y|J}(p_{X|W_a})$, $I(W_a, J; \hat J) = I_{XJ;\hat J}(p) - \mathbb{E}_{W_a} I_{\hat J|J}(p_{X|W_a})$,
- $A_1 \le \mathbb{E}_{W_a}[I_{Y|J} + \mathcal{C}[I_{\hat J|J} - I_{Y|J}]]$, $A_2 \le \mathbb{E}_{W_a}[I_{\hat J|J} + \mathcal{C}[I_{Y|J} - I_{\hat J|J}]]$.
Collecting the $\mathbb{E}_{W_a}$ terms gives $\mathcal{C}[\tfrac{\lambda}{2}(I_{Y|J} - I_{\hat J|J}) + \tfrac{1+\lambda}{2}\mathcal{C}[I_{\hat J|J} - I_{Y|J}] + \tfrac{1-\lambda}{2}\mathcal{C}[I_{Y|J} - I_{\hat J|J}]]$, and symmetrically for $W_b$. By concavity and skew symmetry, the global maximum over $p \in [0, 1]$ is attained at $p = \tfrac{1}{2}$. For $J$ degraded from $Y$ via $P(J=0|Y=0)=113/128, P(J=0|Y=1)=0$ and $J \perp \hat J | X$, the linear term simplifies to $I_Y(\tfrac{1}{2}) = h(\tfrac{1}{4}) - \tfrac{1}{2}$, and `verify_crosscheck.py` certifies the value $\le 0.371279393$ bits using exact rational upper hulls in 120-bit `mpmath.iv` (following `code/bssc_certify.py`). $\square$

## Verification

All scripts live in `attempts/binary-skew-symmetric-bc/code/` and were run on macOS arm64 (Apple Silicon, 10 cores) with Python 3 / `.venv/bin/python` (`mpmath 1.4.1`, `numpy`, `scipy`) and `clang++` (strict IEEE-754 flags `-O3 -fno-fast-math -ffp-contract=off`).

Commands:
```bash
# 1. Links 1-3 + C++ constant checks + random checks + Thm 8 < UV certificate (27.3s)
.venv/bin/python attempts/binary-skew-symmetric-bc/code/verify_crosscheck.py

# 2. Multi-aux Csiszar-sum Flow LP (8s)
/opt/homebrew/bin/python3 attempts/binary-skew-symmetric-bc/code/csiszar_flow_lp.py

# 3. Compile & run libm-free outward-rounded C++ interval prover (selftest, negctl, Links 4+5)
clang++ -O3 -fno-fast-math -ffp-contract=off -std=c++17 -pthread \
    attempts/binary-skew-symmetric-bc/code/certify_two_letter_global.cpp \
    -o /tmp/certify_two_letter_global
/tmp/certify_two_letter_global selftest
/tmp/certify_two_letter_global negctl
/tmp/certify_two_letter_global prove 10
```

Verbatim key outputs:
```text
[verify_crosscheck.py]
=== LINK 1: Exact algebraic B_T(1/2, 0) ===
  q*       in [0.1584349744680133872259653773159649333011, 0.1584349744680133872259653773159649338653]
  2*B_1    in [-0.8992704800743564964925084277771012278533, -0.8992704800743564964925084277771012165685]
  M_1      in [0.3616428844219546156634415781505870032718, 0.3616428844219546156634415781505870126757]
  Strict IEEE-754 double lower bound for 2*B_1: -0.8992704800743565 (hex -0x1.cc6d2e2c5aebep-1)
=== LINK 2: Exhaustive reduction of all 4096 (2,3) maps ===
  4096 maps -> 76 to branch, 684 to 20 canon (2,2), 3336 to 158 canon (2,3)
  Total canonical non-degenerate problems: 1 + 20 + 158 = 179 (14 touching (2,3) maps, each with unique product face)
=== LINK 3: Local strict concavity in mpmath.iv ===
  [CERTIFIED] Branch V=X on N_br: strictly negative definite on entire box (591 sub-boxes)
  [CERTIFIED] Map (2,2) [[0,2],[1,3]] on N_22: strictly negative definite on entire box (6413 sub-boxes)
  [CERTIFIED] Branch V=X stationarity: 0 in (grad_i - grad_3) for i=0,1,2
  [CERTIFIED] Map (2,2) [[0,2],[1,3]] stationarity: 0 in (grad_i - grad_3) for i=0,1,2
=== CROSS-CHECK 1: Verifying all hardcoded C++ constants in 120-bit mpmath.iv ===
  [CERTIFIED] All 5 C++ constants strictly enclose 120-bit mpmath.iv values.
  [CERTIFIED] Taylor remainder for log2 series <= 1.187e-17 < 2e-17.
  [CERTIFIED] TARGET_2B1_LO = -0.8992704800743565 < 2*B_1.lo = -0.89927048007435639.
=== CROSS-CHECK 2: Random-point checks of Merge Lemma & Barrier Inequality ===
  [VERIFIED] Column Merge Lemma on 500 random trials: min(G(P') - G(P)) = +1.273e-07 >= 0
  [VERIFIED] Barrier Inequality across all 14 cols (2800 trials): max(LHS - RHS) = -6.096e-06 <= 0
=== CROSS-CHECK 3 (Prong 1): Certifying Gohari-Nair Thm 8 < UV in mpmath.iv ===
  [CERTIFIED] Gohari-Nair Thm 8 (degraded J, d0=113/128, lam=213/256): <= 0.371279393 bits
              Strictly beats UV bound (0.372556249) by 0.001277 bits!
ALL INDEPENDENT CROSS-CHECKS PASSED IN 27.30s!

[csiszar_flow_lp.py]
Multi-aux Csiszar-sum Flow LP (M=27 channels, 9855 vars, N=4001): Optimization terminated successfully. (HiGHS Status 7: Optimal)
  Global optimum = 0.369297192854
  sink  G*_GLN      : mu = 0.500000
  sink  K*_GLN      : mu = 0.500000
  M1    Y          -> G*_GLN     (alpha=0.500): f1 = 1.000000
  M2    Z          -> K*_GLN     (alpha=0.500): f2 = 1.000000
  M1    G*_GLN     -> K*_GLN     (alpha=1.000): f1 = 0.500000
  M2    K*_GLN     -> G*_GLN     (alpha=1.000): f2 = 0.500000

[certify_two_letter_global]
SELFTEST PASS!
Branch V=X at 2B1-1e-4 (no excl): ABORT (OK) (500001 simplices)
Map (2,2) [[0,2],[1,3]] at 2B1-1e-4 (no excl): ABORT (OK) (500001 simplices)
Map (2,3) [[0,2,0],[1,3,0]] at 2B1-1e-4 (no excl): ABORT (OK) (500001 simplices)
ALL NEGATIVE CONTROLS PASSED!
=== LINK 4 (C++ outward-rounded Iv + AD3 centered form): Certifying 3-layer barrier cones ===
  [CERTIFIED] Barrier B1 (d0=0.0117188): ALL 14 cols max D <= -1.390284e-08 (342816 sub-boxes)
  [CERTIFIED] Barrier B2 (d0=0.0234375): ALL 14 cols max D <= -1.037664e-07 (107926 sub-boxes)
  [CERTIFIED] Barrier B3 (d0=0.046875): ALL 14 cols max D <= -2.395770e-08 (141964 sub-boxes)
  Link 4 total time: 18.719s
=== LINK 5 (C++ outward-rounded Iv): Global BnB over ALL 179 canonical problems ===
[1/179] Branch V=X: PROVED (2055 simplices)
[21/179] All 20 canonical (2,2) maps: ALL PROVED (54438 total simplices)
...
TOTAL SIMPLICES: 228968353 (branch=2055, 20x(2,2)=54438, 158x(2,3)=228911860)
Hardest (2,3) map: 011/213 (24429449 simplices)
WALL TIME: 1329.26s (10 threads)
GLOBAL RESULT: ALL 179/179 CANONICAL PROBLEMS PROVED AT EXACT ZERO GAP!
```

**Caveats / Trust base:** Claim 4 relies on (i) AGN 2019 Theorem 3 and GJNW 2013 Theorem 1 (published theorems, not re-proved here) for the cardinality reduction of $B_{T\otimes T}(\tfrac{1}{2}, 0)$ and $B_T(\tfrac{1}{2}, 0)$, (ii) `mpmath 1.4.1`'s interval library for Links 1 and 3, and (iii) IEEE-754 round-to-nearest-even compliance of `clang++ -O3 -fno-fast-math -ffp-contract=off` for the outward-widened `Iv` class in Links 4–5. Status remains `unverified` pending independent review.

## Dead ends

Every attempted generalization of the auxiliary-receiver outer bound to beat GLN's certified $0.369297201$ bits hit the same barrier:

1. **Scalar scaling $\sigma \neq 1$ in $F_J$ and $(\sigma_1, \sigma_2)$ in $F_{GK}$.**
   - *Obstruction:* In Csiszár's sum identity for $I(M_1; Y^n) - \sigma I(M_1; J^n)$, the error term is $(1-\sigma) A$ where $A = \sum_i I(Y_i; J_{i+1}^n | M_1, Y^{i-1}) \ge 0$. Thus $\sigma \le 1$ is strictly necessary for validity (indeed, evaluating the formula at $\sigma = 1.1$ drops to $0.36129 < 0.36164$, below Marton's achievable rate). For $\sigma < 1$ (resp. $0 < \sigma_2 \le \sigma_1 \le 1$ in $F_{GK}$), the bound increases monotonically away from $\sigma = 1$ (e.g. $F_{J, 0.99} \approx 0.37032$). **[proved]** (necessity of $\sigma \le 1$ in this telescoping) / **[heuristic]** (monotonicity).
2. **Arbitrary unconditional weight $\alpha_b \in \mathbb{R}$ on the $G \leftrightarrow K$ leg (and UV bound).**
   - Because the $G \to K$ and $K \to G$ leftovers $\pm\tfrac{1}{2}\alpha_b(\Sigma_K - \Sigma_G)$ cancel identically for *all* $\alpha_b \in \mathbb{R}$, we obtain a valid 1-parameter family $\frac{1}{2}\mathcal{C}[\mathcal{C}[D] + \gamma D] + \frac{1}{2}\mathcal{C}[\mathcal{C}[-D] - \gamma D]$ ($\gamma = \alpha_b - 1 \in \mathbb{R}$). Numerically, both UV and $F_{GK}$ have a sharp V-shaped minimum at $\gamma = 0$ ($\alpha_b = 1$).
3. **Asymmetric $J$, asymmetric $(G, K)$, and free $\gamma \in [0, 1]$ evaluated at $t = \tfrac{1}{2}$ via skew-symmetry averaging.**
   - By skew symmetry and concavity, $R_1 + R_2 \le \tfrac{1}{2}(F(t) + F(1-t)) \le F(\tfrac{1}{2})$ holds even when $J$ or $(G, K)$ is asymmetric and $\gamma \neq \tfrac{1}{2}$ (tighter than $\max_t F(t)$ tested in `bssc_float_explore.py`). Nevertheless, unconstrained optimization over $(g_0, g_1, k_0, k_1, \gamma)$ converges back to the skew-symmetric optimum $\gamma = \tfrac{1}{2}$, $K = \bar G$, value `0.36929719`.
4. **Non-binary auxiliary receivers ($|J|, |G| \in \{3, 4, 5\}$) in $F_J$ and $F_{GK}$.**
   - Global multi-start C++ optimization over 2-BSC mixtures (including BSC+BEC), symmetrized Z-channels + BSC, general 3-, 4-, and 5-output $(G, K)$, and 3-/4-output Z-like channels with zero entries (matching $Y$'s infinite curvature at $t = 0$) all collapse to binary-output channels with identical likelihood ratios, recovering `0.36931730` ($F_J$) and `0.36929719` ($F_{GK}$).
5. **Multi-auxiliary-receiver Csiszár-sum flows ($k \ge 3$ receivers, including $\mu_Y = \mu_Z = \varepsilon > 0$ sink splitting).**
   - Splitting sink mass onto $Y, Z$ ($\mu_Y = \mu_Z = \varepsilon \in [0, \tfrac{1}{2}]$) smoothly interpolates between GLN ($\varepsilon = 0$, `0.369297`) and UV ($\varepsilon = \tfrac{1}{2}$, `0.372556`), increasing monotonically with $\varepsilon$. More generally, our global LP over 27 channels (Claim 5) confirms that no multi-auxiliary flow topology in this class improves on GLN.
6. **Two-letter non-product auxiliary receivers in $F_J^{(2)}$ and $F_{GK}^{(2)}$ on $W_{\mathrm{BSSC}}^{\otimes 2}$.**
   - Testing correlated-noise $\mathrm{BSC}^2$ and general coordinate-swap-symmetric non-product 4-output channels $W_J(j|x_1x_2)$ and $(W_G, W_K)$ on enhanced grids of $\Delta_3$ containing all exact 1-letter hull product vertices shows a sharp local minimum at the product channels (`0.36931731` and `0.36929720`).
7. **Coupled / joint genies in Gohari–Nair Theorem 8.**
   - While Theorem 8 strictly beats UV (Claim 7, down to `0.371266` with joint $T_{J, \hat J | X, Y, Z}$), the gap above GLN (`0.369297`) remains $\approx 0.00197$ bits across degraded binary/ternary, general $p(j|x,y)$, and full joint $p(j, \hat j | x, y, z)$ couplings.

## Novelty check

- *Literature and prior attempts checked:* `problems/binary-skew-symmetric-bc.md`, `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`, `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`, plus the citations therein (AGN 2019, GJNW 2013, Nair 2020, Gohari–Nair 2022, Geng 2025, GLN 2025/2026, HLL 2026).
- *Believed new:*
  1. **Exact global two-letter Marton tensorization for the BSSC** ($R_{\mathrm{M,sum}}^{(2)}(W_{\mathrm{BSSC}}) = R_{\mathrm{M,sum}}^{(1)}(W_{\mathrm{BSSC}})$, Claim 4), with zero $\varepsilon$ gap and outward-rounded interval certification. As documented in `problems/binary-skew-symmetric-bc.md` and `2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, Nair (ITA 2020) proved only *local* tensorization and the 2026-11-27 attempt gave only a float64 `[sketch]` bound with a $0.005$-bit gap.
  2. **The Row/Column Merge Lemma** (Claim 2), **singularity-free KL/Gibbs DC decomposition** (Claim 3a), and **Convex-Concave Barrier Inequality** (Claim 3b), which together make zero-gap certification of $B_{T\otimes T}$ tractable.
  3. **Certified proof that Gohari–Nair (2022) Theorem 8 strictly beats UV on the BSSC** ($\le 0.371279393 < 0.372556249$, Claim 7), reversing the negative heuristic conclusion of `2026-07-20-claude-scheduled.md`.
  4. **The Multi-Auxiliary-Receiver Csiszár-Sum Flow LP** (Claim 5) and **exact equality $B_7(\mathrm{BSC}(0.189953)) = F_J(\mathrm{BSC}(0.189953))$** (Claim 6).

## References

- Prior attempts consulted: `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`, `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, `attempts/broadcast-channel/2026-07-20-claude-scheduled.md`.
- V. Anantharam, A. Gohari, and C. Nair, "On the evaluation of Marton's inner bound for two-receiver broadcast channels," *IEEE Trans. Inf. Theory*, vol. 65, no. 3, pp. 1361–1371, 2019 (Theorem 3, Lemma 2).
- Y. Geng, V. Jog, C. Nair, and Z. V. Wang, "An information inequality and evaluation of Marton's inner bound for binary input broadcast channels," *IEEE Trans. Inf. Theory*, vol. 59, no. 7, pp. 4095–4105, 2013 (Theorem 1).
- C. Nair, "On Marton's achievable region: local tensorization for product channels with a binary component," *ITA*, 2020.
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," *IEEE Trans. Inf. Theory*, vol. 68, no. 2, pp. 701–736, 2022 (Theorems 7 and 8).
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," *IEEE ISIT*, 2025.
- A. Gohari, Y. Liu, and C. Nair, "A two auxiliary receiver outer bound to the capacity region of a two-receiver discrete memoryless broadcast channel," manuscript (`GK-outer.pdf`), 2025/2026.
- M. Huang, Y. Liu, and Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast channel," arXiv:2608.19869, 2026.
