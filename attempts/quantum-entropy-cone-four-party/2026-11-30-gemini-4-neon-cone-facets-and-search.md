---
problem: quantum-entropy-cone-four-party
date: 2026-11-30
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We determine the exact polyhedral boundary of the known stabilizer-plus-classical inner approximation $\Sigma_4^{\mathrm{stab}+\Gamma_4} := \operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup \bigcup_{\pi \in S_5}\pi(\Gamma_4))$ inside the four-party quantum entropy cone $\Sigma_4$, and **prove strictly** that $\Sigma_4^{\mathrm{stab}+\Gamma_4} \subsetneq \overline{\Sigma^*_4}$ by exhibiting explicit, closed-form and interval-certified five-party pure quantum states that violate **all four** $S_5$-symmetry classes of separating facets ($F_1, F_2, F_3, F_4$) — including a 4-term rank-3 four-qubit state in $(2,2,2,2,3)$ (Hilbert dimension 48, smaller than 6 qubits), a 6-term distance-3 quantum code state $|\Psi_{14}\rangle$ in $(3,3,3,2,2)$ with exact rational spectra, and certified 5-qutrit states violating two $S_5$-Ingleton inequalities simultaneously ($F_1 < 0$) and reaching quantum Ingleton score $-0.161802$ (nearly double the classical record $-0.09243$). On the analytical side, we introduce the **distance-$\ge 3$ classical-to-quantum lift** and prove that every distance-$\ge 3$ code state (as well as every purified classical distribution) satisfies **all 60 $S_5$-Zhang–Yeung inequalities** (and Matúš's infinite family), we prove that **no linear approximate Linden–Winter inequality** $I(C{:}AB) - I(C{:}D) \le K(I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D))$ can hold even for 4 classical bits (establishing an explicit $\Omega(\varepsilon^{2/3})$ lower bound), and we formulate and stress-test the **Rank-2 Quantum Ingleton Conjecture** generalizing Khumalo et al. (2025). Extensive exact-gradient optimization up to $(4,4,4,4,4)$ and 64 homotopy trajectories found **no quantum violation** of Zhang–Yeung or Matúš's $M_2, M_3$.

## Approach

By purification, four-party quantum states $\rho_{ABCD}$ correspond to five-party pure states $|\psi\rangle_{ABCDE}$ with $S(T) = S(T^c)$ for $T \subseteq \{A,B,C,D,E\}$, giving an $S_5$-action on $\mathbb{R}^{15}$. The known explicit constructions inside $\overline{\Sigma^*_4}$ come from two sources:
1. Four-party stabilizer states, whose closed entropy cone is $\Sigma_4^{\mathrm{stab}} = \Sigma_4 \cap \{ \text{all } 30\ S_5\text{-Ingleton} \ge 0 \}$ (Linden–Matúš–Ruskai–Winter 2013; Gross–Walter 2013), and
2. Classical four-variable entropy vectors $\overline{\Gamma^*_4} \subset \Gamma_4$ and their $S_5$-purification permutations.

Our attack has four pillars:
1. **Exact polyhedral dualization:** Compute the exact H-representation of $\Sigma_4^{\mathrm{stab}+\Gamma_4} := \operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup \bigcup_{\pi \in S_5} \pi(\Gamma_4))$ via exact rational double description to obtain the exact linear functionals separating Linden–Winter Rays I and II from all stabilizer-plus-classical mixtures.
2. **Exact-gradient Riemannian L-BFGS search & symbolic/interval certification:** Derive the exact spherical Riemannian gradient $\operatorname{grad} F(|\psi\rangle) = -2\sum_S c_S (\log_2 \rho_S \otimes I_{S^c})|\psi\rangle$ (projected to the tangent space of the unit sphere) to minimize $S_5$-Ingleton, $S_5$-Zhang–Yeung, Matúš's $M_s$, the separating facets $F_1,\dots,F_4$, and the Linden–Winter violation ratio $R_{\mathrm{LW}}$ across local dimensions up to $(4,4,4,4,4)$; extract exact closed-form states and certify all rational states using `mpmath.iv` interval arithmetic and Weyl's perturbation theorem.
3. **Distance-$\ge 3$ classical-to-quantum lifting:** Exploit the combinatorial structure extracted from our optimal state $|\Psi_{14}\rangle$ to analyze when classical 5-variable codes lift coherently to diagonal-marginal pure quantum states, and determine which classical non-Shannon inequalities survive the lift.
4. **Approximate Linden–Winter obstruction & Rank-2 boundary:** Analyze why linearization of Linden–Winter's constrained inequality fails without additional vanishing terms, and probe the exact threshold in $\operatorname{rank}(\rho_{ABCD}) = d_E$ where Ingleton violation first appears.

## Claims

1. **[proved]** *(Exact H-representation of $\Sigma_4^{\mathrm{stab}+\Gamma_4}$ and Vámos–Ray I decomposition.)*
   - $\Sigma_4$ has 40 non-redundant facets (24 SSA, 16 WM) and 76 extreme rays in 8 $S_5$-classes (36 realizable rays in 6 classes + 10 rays in Ray I's class + 30 rays in Ray II's class).
   - $\Sigma_4^{\mathrm{stab}} = \Sigma_4 \cap \{30\ S_5\text{-Ingleton} \ge 0\}$ has 70 non-redundant facets and 46 extreme rays (the 36 realizable extreme rays of $\Sigma_4$ plus one new $S_5$-class of 10 rays represented by $(1,1,1,2;2,2,2,2,2,2;2,2,2,2;2)$).
   - The convex cone $\Sigma_4^{\mathrm{stab}+\Gamma_4} := \operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup \bigcup_{\pi\in S_5}\pi(\Gamma_4))$ has exactly **76 extreme rays** (the 46 extreme rays of $\Sigma_4^{\mathrm{stab}}$ plus the 30 $S_5$-images of the Vámos matroid ray $v_{\mathrm{V\acute{a}mos}}$) and **250 non-redundant facets**: the 40 SSA/WM facets plus **210 separating facets** forming exactly **4 $S_5$-symmetry classes** (written for $(A,B;C,D)$ with purifying party $E$):
     - $F_1 = \operatorname{Ing}(A,B;C,D) + \operatorname{Ing}(A,B;C,E) \ge 0$ ($|S_5| = 30$; $\min_{\text{Ray I}} = -4$, $\min_{\text{Ray II}} = -2$),
     - $F_2 = \operatorname{Ing}(A,B;C,D) + I(B{:}E|A) \ge 0$ ($|S_5| = 60$; $\min_{\text{Ray I}} = -2$, $\min_{\text{Ray II}} = -2$),
     - $F_3 = 2\operatorname{Ing}(A,B;C,D) + I(B{:}E) \ge 0$ ($|S_5| = 60$; $\min_{\text{Ray I}} = -2$, $\min_{\text{Ray II}} = -4$),
     - $F_4 = 2\operatorname{Ing}(A,B;C,D) + I(D{:}E) \ge 0$ ($|S_5| = 60$; $\min_{\text{Ray I}} = -4$, $\min_{\text{Ray II}} = -4$).
   - The classical Vámos matroid ray decomposes exactly inside $\Sigma_4$ as
     $$v_{\mathrm{V\acute{a}mos}} = \tfrac{1}{2}\text{Ray I} + \text{Bell}(A,E) + \text{Bell}(B,E) + \tfrac{1}{2}\text{Bell}(C,E) + \tfrac{1}{2}\text{Bell}(D,E),$$
     so $\text{Ray I} \in \overline{\Sigma^*_4}$ would imply $v_{\mathrm{V\acute{a}mos}} \in \overline{\Sigma^*_4}$ (making a classically non-entropic polymatroid quantum almost-entropic).

2. **[proved]** *(Strict separation $\Sigma_4^{\mathrm{stab}+\Gamma_4} \subsetneq \overline{\Sigma^*_4}$ by a 4-term rank-3 four-qubit state.)*
   For every $p \in (0, \tfrac{1}{2})$ (with $q = \tfrac{1}{2} - p$), the 4-term pure state in $\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^3$ (total Hilbert dimension 48),
   $$|\Phi(p)\rangle = \sqrt{q}\,|1001\rangle|0\rangle_E + \sqrt{q}\,|0110\rangle|0\rangle_E + \sqrt{p}\,|0000\rangle|1\rangle_E + \sqrt{p}\,|0011\rangle|2\rangle_E,$$
   equivalently the rank-3 four-qubit mixed state $\rho_{ABCD}^{(p)} = (1-2p)|\mathrm{GHZ}'\rangle\langle\mathrm{GHZ}'| + p|0000\rangle\langle 0000| + p|0011\rangle\langle 0011|$ with $|\mathrm{GHZ}'\rangle = (|1001\rangle + |0110\rangle)/\sqrt{2}$, satisfies the exact closed-form identities:
   $$\operatorname{Ing}(A,B;C,D) = 1 + 2q - 2h_2(q), \qquad F_3 = 2\operatorname{Ing}(A,B;C,D) + I(B{:}E) = 2 + 2q - 3h_2(q).$$
   In particular:
   - At $p = 1/6$ ($q = 1/3$): $\operatorname{Ing}(A,B;C,D) = 3 - 2\log_2 3 = -\log_2(9/8) \approx -0.1699250014 < 0$ and $F_3 = \tfrac{14}{3} - 3\log_2 3 = \tfrac{1}{3}\log_2(16384/19683) \approx -0.0882208355 < 0$ (and $F_4 \approx -0.00651667 < 0$).
   - At $p = 1/10$ ($q = 2/5$): $F_3 = \tfrac{14}{5} - 3h_2(2/5) \approx -0.1128517834 < 0$.
   - At $p \approx 0.08351$: quantum Ingleton score $\operatorname{Ing}(A,B;C,D)/S(E) \approx -0.154776$.
   Hence $\rho_{ABCD}^{(p)} \notin \Sigma_4^{\mathrm{stab}+\Gamma_4}$.

3. **[proved]** *(Exact 6-term distance-3 code state $|\Psi_{14}\rangle$ with exact rational spectra.)*
   The 6-term pure state in $\mathbb{C}^3 \otimes \mathbb{C}^3 \otimes \mathbb{C}^3 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$,
   $$|\Psi_{14}\rangle = \frac{1}{\sqrt{14}}\Big(\sqrt{3}\,|00011\rangle + \sqrt{3}\,|10100\rangle + \sqrt{3}\,|21211\rangle + \sqrt{3}\,|01000\rangle + |22001\rangle + |12010\rangle\Big),$$
   has all 15 reduced density matrices diagonal in the computational basis with exact rational eigenvalues in $\tfrac{1}{14}\mathbb{Z}$, yielding exact symbolic violations:
   $$\operatorname{Ing}(C,E;A,D) = -\log_2\!\left(\frac{8}{7}\right) \approx -0.1926450779, \qquad F_3 = F_4 = -2\log_2\!\left(\frac{8}{7}\right) \approx -0.3852901559 < 0,$$
   with Ingleton score $\operatorname{Ing}(C,E;A,D)/S(B) \approx -0.132967$.

4. **[proved]** *(Interval-certified 5-qutrit violations of ALL FOUR facet classes $F_1, F_2, F_3, F_4$, including simultaneous double-Ingleton violation and record quantum Ingleton score.)*
   Explicit rational-amplitude 5-qutrit pure states in $(\mathbb{C}^3)^{\otimes 5}$ (stored in `code/certified_rational_states.npz`), certified via 50-digit `mpmath.iv` interval arithmetic and Weyl's perturbation theorem (max off-diagonal Frobenius error $\|E\|_F \le 3.95 \times 10^{-16}$ across all 15 marginals), prove that every separating facet class $F_1, F_2, F_3, F_4$ is violated by quantum states:
   - **$F_1$ (simultaneous violation of two $S_5$-Ingleton inequalities):** $\operatorname{Ing}(B,D;A,C) \in [-0.0990241204195, -0.0990241204193]$, $\operatorname{Ing}(B,D;C,E) \in [-0.0055059700864, -0.0055059700862]$, and $F_1 \in [-0.1045300905059, -0.1045300905055] < 0$.
   - **$F_2$:** $F_2 \in [-0.1351200571206, -0.1351200571203] < 0$ (and $F_3 \in [-0.2711388474396, -0.2711388474390] < 0$).
   - **$F_4$ & record quantum Ingleton score:** $F_4 \in [-0.4091142735632, -0.4091142735629] < 0$, $\operatorname{Ing}(C,E;A,D) \in [-0.2306635662720, -0.2306635662718]$, and certified quantum Ingleton score $\operatorname{Ing}(C,E;A,D)/S(B) \in [-0.161802194435, -0.161802194435]$ (nearly double the classical 4-variable record $\approx -0.09243$).
   - Moreover, the $F_1$- and $F_2$-violating 5-qutrit states (and a $(4,4,2,2,2)$ $F_4$-violating state) are proved via LP feasibility to lie **outside** the distance-$\ge 3$ classical lift cone $\mathcal{D}_3(\Gamma_5)$, confirming genuine quantum coherence.

5. **[proved]** *(Distance-$\ge 3$ Classical-to-Quantum Lift & Universal Validity of $S_5$-Zhang–Yeung on Purified Classical and Distance-$\ge 3$ Code States.)*
   - For every classical four-variable distribution $p(A,B,C,D)$ purified by $E$, all 24 $S_5$-Ingleton inequalities involving $E$ are nonnegative by exact Shannon identities:
     $$\operatorname{Ing}(A,B;C,E) = H(C|A) + I(A{:}C|B) + I(A{:}B|CD) + H(C|ABD) \ge 0,$$
     $$\operatorname{Ing}(A,E;C,D) = I(C{:}D|A) + H(A|CD) + I(A{:}C|BD) + H(A|BC) \ge 0.$$
     Consequently, every vector in $\operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup \bigcup_{\pi \in S_5}\pi(\overline{\Gamma^*_4}))$ satisfies all 60 $S_5$-Zhang–Yeung inequalities.
   - Let $p(A,B,C,D,E)$ be any classical five-variable distribution supported on a code $\mathcal{S}$ of minimum Hamming distance $d_H(\mathcal{S}) \ge 3$, and define $|\Psi_p\rangle = \sum_{x \in \mathcal{S}} \sqrt{p(x)}\,|x_A x_B x_C x_D x_E\rangle$. Then every reduced density matrix of size $\le 2$ is diagonal with $S(\rho_T) = H_p(T)$ ($|T| \le 2$) and $S(\rho_T) = H_p(T^c)$ ($|T| \ge 3$). Every such state satisfies every classical four-variable inequality $\sum_T c_T H(T) \ge 0$ valid on $\overline{\Gamma^*_4}$ whose coefficients satisfy $c_T \le 0$ for all $|T| \ge 3$ — in particular **all 60 $S_5$-Zhang–Yeung inequalities** and **all Matúš (2007) inequalities $M_s$** — via
     $$ZY_{\mathrm{quantum}}(|\Psi_p\rangle) = ZY_{\mathrm{classical}}(p) + 4\big(H_p(ABCDE) - H_p(BE)\big) + \big(H_p(ABCDE) - H_p(AE)\big) \ge 0.$$

6. **[proved]** *(No Linear Approximate Linden–Winter Inequality — Exact $\Omega(\varepsilon^{2/3})$ Lower Bound on 4 Classical Bits.)*
   For every $\delta \in (0, 1/3)$ with $\alpha = \frac{\delta}{2(1-\delta)}$, the 6-outcome four-bit classical distribution $P_\delta(A,B,C,D)$ defined by
   $$P_\delta(0,0,0,0) = P_\delta(1,1,1,1) = \tfrac{1-\delta}{2}\!\left(\tfrac{1}{2}+\alpha\right),\quad P_\delta(0,0,1,0) = P_\delta(1,1,0,1) = \tfrac{1-\delta}{2}\!\left(\tfrac{1}{2}-\alpha\right),$$
   $$P_\delta(0,1,1,0) = P_\delta(0,1,0,1) = \tfrac{\delta}{2}$$
   satisfies $I(A{:}B|D) \equiv 0$, $I(C{:}D) \equiv 0$, and as $\delta \to 0^+$:
   $$I(C{:}AB) - I(C{:}D) = \frac{\delta^2}{2\ln 2} + O(\delta^3), \qquad I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D) = \frac{\delta^3}{\ln 2} + O(\delta^4).$$
   Therefore:
   - $\frac{I(C{:}AB) - I(C{:}D)}{I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D)} = \frac{1}{2\delta} + \frac{1}{2} + O(\delta) \to +\infty$, so **no linear inequality** $I(C{:}AB) - I(C{:}D) \le K(I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D))$ holds for any $K < \infty$ (even classically on 4 bits).
   - Any continuous modulus $\omega(\varepsilon)$ such that $I(C{:}AB) - I(C{:}D) \le \omega(I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D))$ holds for all four-party states must satisfy $\omega(\varepsilon) \ge (8\ln 2)^{-1/3}\varepsilon^{2/3} - o(\varepsilon^{2/3}) \approx 0.564974\,\varepsilon^{2/3}$.
   - Consequently, any unconstrained linear inequality separating Rays I and II from $\overline{\Sigma^*_4}$ must include an additional vanishing term beyond the three Linden–Winter hypotheses (such as $I(A{:}B|C)$, which appears in Zhang–Yeung).

7. **[proved]** *(Residual Linden–Winter-forbidden ray inside $\Sigma_4^{\mathrm{ZY}}$.)*
   The integer vector $h = (5, 6, 3, 5;\, 7, 6, 6, 7, 5, 8;\, 8, 6, 7, 6;\, 3) \in \mathbb{R}^{15}$ satisfies all 40 SSA/WM inequalities and all 60 $S_5$-Zhang–Yeung inequalities ($\min \mathrm{SSA/WM} = 0$, $\min S_5\text{-ZY} = 0$), satisfies all three Linden–Winter hypotheses $I(A{:}C|B) = I(B{:}C|A) = I(A{:}B|D) = 0$, and violates Linden–Winter's conclusion by $I(C{:}AB) - I(C{:}D) = 2$ (with $I(A{:}B|C) = 2$). Thus even if Zhang–Yeung holds for von Neumann entropy (which would settle $\overline{\Sigma^*_4} \subsetneq \Sigma_4$), $\Sigma_4^{\mathrm{ZY}}$ still contains exact-state-forbidden boundary rays.

8. **[conjectural]** *(Quantum Zhang–Yeung Conjecture — backed by extensive numerical evidence.)*
   Every four-party quantum state satisfies all 60 $S_5$-Zhang–Yeung inequalities. Exact-gradient Riemannian L-BFGS (both raw and scale-invariant $ZY / \sum_{i=1}^5 S(i)$) across 10 dimension profiles up to $(4,4,4,4,4)$, 64 homotopy trajectories from our $F_1,\dots,F_4$-violating states, and Matúš $M_2, M_3$ searches yielded no negative value (all minima $\ge 0$ to $10^{-8}$).

9. **[conjectural]** *(Rank-2 Quantum Ingleton Conjecture — generalizing Khumalo et al. 2025.)*
   Every four-party quantum state $\rho_{ABCD}$ with $\operatorname{rank}(\rho_{ABCD}) \le 2$ (equivalently, every five-party pure state $|\psi\rangle_{ABCDE}$ with $d_E \le 2$, for **arbitrary** local dimensions $d_A, d_B, d_C, d_D$) satisfies all six $S_4$-Ingleton inequalities $\operatorname{Ing}(A,B;C,D) \ge 0$. (For rank 1, i.e. pure 4-party states, this holds by two applications of weak monotonicity.) We tested this across 10 dimension profiles up to $(6,6,3,3,2), (5,5,4,4,2), (4,4,4,4,2)$ under raw and ratio $\operatorname{Ing}/S(E)$ optimization, sparse starts, Bell-pair mixtures, and 2000 binary-$E$ distance-3 codes, finding zero violations — whereas rank 3 at $(2,2,2,2,3)$ immediately achieves $-\log_2(9/8)$ via $|\Phi(1/6)\rangle$, and collapsing $E$ of $|\Phi(p)\rangle$ from rank 3 to rank 2 shifts $\operatorname{Ing}$ from $1 + 2q - 2h_2(q)$ to $2(1 - h_2(q)) \ge 0$ with zero slack at $q = 1/2$. Proving this conjecture would immediately imply the 5-qubit Ingleton conjecture of Khumalo et al. (2025) as a corollary.

## Details

### Proof of Claim 1 (Exact Polyhedral Structure)
Using exact rational double description (Fukuda–Prodon combinatorial adjacency test over `fractions.Fraction`) in `code/analyze_sigma4.py`, `code/check_cones_and_zy.py`, and `code/analyze_stab_plus_gamma.py`:
- Every non-Vámos extreme ray of $\Gamma_4$ (35 of the 41 extreme rays) lies in $\Sigma_4^{\mathrm{stab}}$ (verified directly against all 70 facets of $\Sigma_4^{\mathrm{stab}}$).
- The 6 Vámos extreme rays of $\Gamma_4$ generate an $S_5$-orbit of size 30. None of the $46 + 30 = 76$ generators of $\Sigma_4^{\mathrm{stab}+\Gamma_4}$ is redundant.
- Dual double description on the $76 \times 15$ generator matrix yields exactly 250 extreme rays of the dual cone: the 40 SSA/WM facets of $\Sigma_4$ plus 210 separating facets falling into 4 $S_5$-orbits.
- Direct algebraic verification shows that each of $F_1, F_2, F_3, F_4$ is nonnegative on $\Sigma_4^{\mathrm{stab}}$ (each is a positive sum of $S_5$-Ingleton and SSA/WM terms) and on all 30 $S_5$-images of $v_{\mathrm{V\acute{a}mos}}$ (where each attains $0$ tightly):
  - For $v_{\mathrm{V\acute{a}mos}} = (2,2,2,2;\, 3,3,3,3,3,4;\, 4,4,4,4;\, 4)$ (with special pair $CD$ having $H(CD) = 4$, so $\operatorname{Ing}(A,B;C,D) = -1$):
    - $\operatorname{Ing}(A,B;C,E) = H(C|A) + I(A{:}C|B) + I(A{:}B|CD) + H(C|ABD) = 1 + 0 + 0 + 0 = 1$, so $F_1 = -1 + 1 = 0$.
    - $I(B{:}E|A) = H(AB) + H(BCD) - H(A) - H(CD) = 3 + 4 - 2 - 4 = 1$, so $F_2 = -1 + 1 = 0$.
    - $I(B{:}E) = H(B) + H(ABCD) - H(ACD) = 2 + 4 - 4 = 2$, so $F_3 = 2(-1) + 2 = 0$.
    - $I(D{:}E) = H(D) + H(ABCD) - H(ABC) = 2 + 4 - 4 = 2$, so $F_4 = 2(-1) + 2 = 0$.
- For the Vámos decomposition, with $\text{Ray I}' = (2,2,3,3;\, 4,3,3,3,3,4;\, 3,3,4,4;\, 2)$ (obtained from Ray I by swapping $AB \leftrightarrow CD$) and Bell-pair rays $b_X = (1_{X \in S})_{S}$:
  $$\tfrac{1}{2}\text{Ray I}' + b_A + b_B + \tfrac{1}{2}b_C + \tfrac{1}{2}b_D = (2,2,2,2;\, 4,3,3,3,3,3;\, 4,4,4,4;\, 4) = v_{\mathrm{V\acute{a}mos}}$$
  checked coordinate-by-coordinate:
  - $A,B$: $\frac{1}{2}(2)+1 = 2$; $C,D$: $\frac{1}{2}(3)+\frac{1}{2} = 2$;
  - $AB$: $\frac{1}{2}(4)+2 = 4$; $AC,AD,BC,BD$: $\frac{1}{2}(3)+1+\frac{1}{2} = 3$; $CD$: $\frac{1}{2}(4)+1 = 3$;
  - $ABC,ABD$: $\frac{1}{2}(3)+2+\frac{1}{2} = 4$; $ACD,BCD$: $\frac{1}{2}(4)+1+1 = 4$;
  - $ABCD$: $\frac{1}{2}(2)+1+1+\frac{1}{2}+\frac{1}{2} = 4$.

### Proof of Claim 2 (Exact 4-Term Rank-3 Four-Qubit State $|\Phi(p)\rangle$)
Let $p \in (0, 1/2)$ and $q = 1/2 - p$. Writing $|\Phi(p)\rangle = \sqrt{q}|10010\rangle + \sqrt{q}|01100\rangle + \sqrt{p}|00001\rangle + \sqrt{p}|00112\rangle$ in $\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^3$:
- Every pair of the 4 basis kets agrees on at most 2 of the 5 parties, EXCEPT $(|10010\rangle, |01100\rangle)$ which agree only on $E=0$ (1 party) and $(|00001\rangle, |00112\rangle)$ which agree only on $AB=00$ (2 parties).
- Hence tracing out any 3 parties (all 1- and 2-party marginals) leaves orthogonal complements, except $\rho_{AB}$ where $|00\rangle_{AB}$ appears with $|001\rangle_{CDE}$ and $|112\rangle_{CDE}$ (which are STILL orthogonal!). Wait: check $\rho_{ABCD}$ (tracing out $E$): $|1001\rangle$ and $|0110\rangle$ both carry $|0\rangle_E$, so they form the coherent rank-1 pure state $|\mathrm{GHZ}'\rangle = (|1001\rangle + |0110\rangle)/\sqrt{2}$ with eigenvalue $2q$, while $|0000\rangle$ and $|0011\rangle$ carry orthogonal $|1\rangle_E, |2\rangle_E$ with eigenvalues $p, p$.
- Thus ALL 15 marginal spectra are exact:
  - $A, B$: $(1-q, q)$, so $S(A) = S(B) = h_2(q)$;
  - $C, D$: $(1/2, 1/2)$, so $S(C) = S(D) = 1$;
  - $AB$: $(q, q, 2p)$, so $S(AB) = H(q,q,2p)$;
  - $AC, AD, BC, BD$: $(1/2, q, p)$, so $S = \frac{1}{2} + \frac{1}{2}H(q,q,p,p)$;
  - $CD, ABC, ABD, ACD, BCD$: $(q, q, p, p)$, so $S = H(q,q,p,p)$;
  - $ABCD$ ($=E$): $(2q, p, p)$, so $S(E) = H(2q, p, p) = H(q,q,p,p) - 2q$.
- Substituting into $\operatorname{Ing}(A,B;C,D)$ and $F_3 = 2\operatorname{Ing}(A,B;C,D) + I(B{:}E)$:
  - $H(q,q,2p) - H(q,q,p,p) = -2p$, and $4(\frac{1}{2} + \frac{1}{2}H(q,q,p,p)) - 3H(q,q,p,p) = 2 - H(q,q,p,p)$, giving
    $$\operatorname{Ing}(A,B;C,D) = 2 - 2p - 2h_2(q) = 1 + 2q - 2h_2(q).$$
  - $I(B{:}E) = S(B) + S(E) - S(ACD) = h_2(q) + (H(q,q,p,p) - 2q) - H(q,q,p,p) = h_2(q) - 2q$, giving
    $$F_3 = 2(1 + 2q - 2h_2(q)) + (h_2(q) - 2q) = 2 + 2q - 3h_2(q).$$
- At $q = 1/3$ ($p = 1/6$): $h_2(1/3) = \log_2 3 - \frac{2}{3}$, so $\operatorname{Ing} = \frac{5}{3} - 2\log_2 3 + \frac{4}{3} = 3 - 2\log_2 3 = -\log_2(9/8) < 0$, and $F_3 = \frac{8}{3} - 3\log_2 3 + 2 = \frac{14}{3} - 3\log_2 3 = \frac{1}{3}\log_2(2^{14}/3^9) = \frac{1}{3}\log_2(16384/19683) < 0$.
- Moreover, collapsing $|2\rangle_E \mapsto |1\rangle_E$ (reducing $\operatorname{rank}(\rho_{ABCD})$ from 3 to 2) merges the $(p,p)$ block of $\rho_{CD}$ coherently into a single eigenvalue $2p$, reducing $S(CD)$ by $2p$ while leaving all other terms in $\operatorname{Ing}(A,B;C,D)$ unchanged; hence $\operatorname{Ing}$ increases by $+2p$ to $2(1 - h_2(q)) \ge 0$.

### Proof of Claim 3 (Exact 6-Term State $|\Psi_{14}\rangle$)
The 6 codewords of $|\Psi_{14}\rangle$ in $\mathbb{Z}_3 \times \mathbb{Z}_3 \times \mathbb{Z}_3 \times \mathbb{Z}_2 \times \mathbb{Z}_2$ are:
`(0,0,0,1,1)` ($3/14$), `(1,0,1,0,0)` ($3/14$), `(2,1,2,1,1)` ($3/14$), `(0,1,0,0,0)` ($3/14$), `(2,2,0,0,1)` ($1/14$), `(1,2,0,1,0)` ($1/14$).
Direct inspection of all $\binom{6}{2} = 15$ pairs confirms every pair differs in $\ge 3$ coordinates (minimum Hamming distance $d_H = 3$). By Claim 5, all 15 reduced density matrices are diagonal with exact rational eigenvalues (multiplied by 14):
- $A: (6,4,4)$; $B: (6,6,2)$; $C: (8,3,3)$; $D, E: (7,7)$;
- $AB, AD, BD, BE: (3,3,3,3,1,1)$; $AC: (6,3,3,1,1)$; $BC: (3,3,3,3,2)$;
- $CD, CE, AE: (4,4,3,3)$; $DE: (6,6,1,1)$.

Now evaluate $\operatorname{Ing}(C,E;A,D) = S(CE)+S(AC)+S(AE)+S(CD)+S(DE)-S(C)-S(E)-S(AD)-S(AB)-S(BD)$:
Let $s(a_1,\dots) := \sum_i a_i \log_2 a_i$ (so $S(\frac{1}{14}(a_i)) = \log_2 14 - \frac{1}{14} s(a_i)$). Since the sum of coefficients in $\operatorname{Ing}$ is $5 - 5 = 0$, the $\log_2 14$ terms cancel, and:
$$14\,\operatorname{Ing}(C,E;A,D) = \big(s(C) + s(E) + s(AD) + s(AB) + s(BD)\big) - \big(s(CE) + s(AC) + s(AE) + s(CD) + s(DE)\big).$$
Grouping identical terms:
- Positive terms: $(8\log_2 8 + 2\cdot 3\log_2 3) + (2\cdot 7\log_2 7) + 3\cdot(4\cdot 3\log_2 3) = 24 + 14\log_2 7 + 42\log_2 3$.
- Negative terms: $3\cdot(2\cdot 4\log_2 4 + 2\cdot 3\log_2 3) + (6\log_2 6 + 2\cdot 3\log_2 3) + (2\cdot 6\log_2 6) = 48 + 24\log_2 3 + 18\log_2 6 = 48 + 18 + 42\log_2 3 = 66 + 42\log_2 3$.
- Difference: $(24 + 14\log_2 7 + 42\log_2 3) - (66 + 42\log_2 3) = 14\log_2 7 - 42 = -14\log_2(8/7)$.
Dividing by 14 gives $\operatorname{Ing}(C,E;A,D) = -\log_2(8/7)$ **identically**. Furthermore, $S(BE) = S(B) + 1 = S(B) + S(E)$ and $S(BD) = S(B) + 1 = S(B) + S(D)$, so $I(B{:}E) = I(B{:}D) = 0$, giving $F_3 = F_4 = 2\operatorname{Ing}(C,E;A,D) = -2\log_2(8/7)$ identically.

### Proof of Claim 4 (Interval-Certified Rational 5-Qutrit States)
In `code/certify_everything_mpmath.py`, we round the real and imaginary parts of each L-BFGS-discovered 5-qutrit state to exact integers over $1000$, yielding an exact rational state $|\psi\rangle = (r + i m)/\sqrt{N}$ ($N \in \mathbb{Z}_{>0}$). For each of the 15 marginals $S$ (using the smaller side $n = \min(d_S, d_{S^c}) \le 9$ of the Schmidt Gram matrix):
1. We lift the approximate float64 eigenbasis $U$ into 50-digit interval arithmetic (`mpmath.iv`) and apply modified Gram–Schmidt in `iv` to obtain an interval enclosure $Q_{\mathrm{iv}}$ guaranteed to contain an exact unitary matrix $Q$.
2. We compute $A_{\mathrm{iv}} = Q_{\mathrm{iv}}^\dagger M_{\mathrm{iv}}$ and form the diagonal entries $d_i = \sum_j |A_{ij}|^2$ and exact Frobenius norm upper bound $\epsilon_W = \|E\|_F$ of the off-diagonal part $E$ of $H = A A^\dagger = Q^\dagger \rho Q$.
3. By Weyl's perturbation theorem for Hermitian matrices, the sorted eigenvalues $\lambda_{(i)}(\rho)$ satisfy $\lambda_{(i)}(\rho) \in [d_{(i)}^{\mathrm{lo}} - \epsilon_W,\ d_{(i)}^{\mathrm{hi}} + \epsilon_W] \cap [0,1]$, from which we compute rigorous interval enclosures of $S(\rho_S)$ using concavity of $-x\log_2 x$.

All three rational 5-qutrit states (`F1`, `F2`, `F4` in `code/certified_rational_states.npz`, with $N = 1000284, 999117, 1000430$) achieve $\epsilon_W \le 3.95 \times 10^{-16}$ and certify strict negativity of $F_1, F_2, F_3, F_4$ (and both $\operatorname{Ing}(B,D;A,C) < 0$ and $\operatorname{Ing}(B,D;C,E) < 0$ simultaneously on the `F1` state) to 12+ significant digits.

### Proof of Claim 5 (Purified Classical States & Distance-$\ge 3$ Quantum Code Lift)
1. **Purified classical states:** For a diagonal state $\rho_{ABCD} = \operatorname{diag}(p)$ purified by $E$, $S(T) = H(T)$ for $T \subseteq \{A,B,C,D\}$ and $S(T \cup \{E\}) = H(\{A,B,C,D\} \setminus T)$. Direct expansion gives:
   - $\operatorname{Ing}(A,B;C,E) = I(A{:}B|C) + I(A{:}B|CD) + H(C) + H(C|ABD) - I(A{:}B) = H(C|A) + I(A{:}C|B) + I(A{:}B|CD) + H(C|ABD) \ge 0$ (using $I(A{:}B) - I(A{:}B|C) = I(A{:}C) - I(A{:}C|B)$).
   - $\operatorname{Ing}(A,E;C,D) = H(A|C) + H(A|BD) + H(A|D) + H(A|BC) + I(C{:}D) - H(A) - H(A|BCD) = I(C{:}D|A) + H(A|CD) + I(A{:}C|BD) + H(A|BC) \ge 0$.
   Since every $S_5$-Zhang–Yeung inequality has the algebraic form $ZY(X,Y,Z,W) = \operatorname{Ing}(Z,W;X,Y) + I(Z{:}W|X) + I(X{:}Z|W) + I(X{:}W|Z)$, any $S_5$-ZY involving $E$ is nonnegative on $\overline{\Gamma^*_4}$, while any $S_4$-ZY holds by Zhang–Yeung (1998).
2. **Distance-$\ge 3$ quantum code lift:** If $x, y \in \mathcal{S}$ are distinct codewords with $d_H(x, y) \ge 3$, then for every subset $T \subset \{A,B,C,D,E\}$ of size $|T| \le 2$, the complement $T^c$ has size $\ge 3$, so $x_{T^c} \neq y_{T^c}$. Therefore $\operatorname{Tr}_{T^c}(|x\rangle\langle y|) = 0$ for all $x \neq y$, making $\rho_T = \sum_{x \in \mathcal{S}} p(x) |x_T\rangle\langle x_T|$ diagonal with $S(\rho_T) = H_p(T)$. By purity, $S(\rho_T) = S(\rho_{T^c}) = H_p(T^c)$ for $|T| \ge 3$. Moreover, since $d_H(\mathcal{S}) \ge 3$, every triple of coordinates uniquely determines $x \in \mathcal{S}$, so $H_p(T) = H_p(ABCDE)$ for all $|T| \ge 3$. By classical monotonicity, $S(\rho_T) = H_p(T^c) \le H_p(ABCDE) = H_p(T)$ for all $|T| \ge 3$. Thus for any classical four-variable inequality $\sum_{T \subseteq \{A,B,C,D\}} c_T H(T) \ge 0$ valid on $\overline{\Gamma^*_4}$ with $c_T \le 0$ for $|T| \ge 3$:
   $$\sum_T c_T S(\rho_T) = \sum_T c_T H_p(T) + \sum_{|T| \ge 3} (-c_T)\big(H_p(ABCDE) - H_p(T^c)\big) \ge \sum_T c_T H_p(T) \ge 0.$$
   In $ZY(A,B,C,D) = -H(A) - 2H(C) - 2H(D) - H(AB) + 3H(AC) + 3H(AD) + H(BC) + H(BD) + 3H(CD) - 4H(ACD) - H(BCD)$, the only $|T| \ge 3$ coefficients are $c_{ACD} = -4 \le 0$ and $c_{BCD} = -1 \le 0$ (and similarly in Matúš's $M_s$, every triple coefficient is $\le 0$ and $c_{ABCD} = 0$). By $S_5$-symmetry of $d_H \ge 3$, the same holds for all 60 $S_5$-permutations of ZY.

### Proof of Claim 6 (No Linear Approximate Linden–Winter Inequality)
For $\delta \in (0, 1/3)$ and $\alpha = \frac{\delta}{2(1-\delta)} \in (0, 1/4)$, the probabilities of $P_\delta$ are positive and sum to $1$.
1. $I(A{:}B|D) \equiv 0$: Conditioned on $D=0$, $A \equiv 0$ deterministically; conditioned on $D=1$, $B \equiv 1$ deterministically.
2. $I(C{:}D) \equiv 0$: $P(D=0) = P(D=1) = \frac{1}{2}$, and $P(C=0|D=0) = (1-\delta)(\frac{1}{2}+\alpha) + \delta\cdot 0 = \frac{1-\delta}{2} + \frac{\delta}{2} = \frac{1}{2}$ (and similarly $P(C=0|D=1) = \frac{1}{2}$), so $C \perp D$.
3. $I(C{:}AB) - I(C{:}D) = I(C{:}AB)$: $H(C) = 1$. Conditioned on $(A,B) = (0,0)$ or $(1,1)$ (total probability $1-\delta$), $C \sim \mathrm{Bern}(\frac{1}{2} \pm \alpha)$; conditioned on $(A,B) = (0,1)$ (probability $\delta$), $C \sim \mathrm{Bern}(1/2)$. Hence
   $$I(C{:}AB) = (1-\delta)\Big(1 - h_2\!\Big(\tfrac{1}{2}+\alpha\Big)\Big) = (1-\delta)\!\left(\frac{2\alpha^2}{\ln 2} + O(\alpha^4)\right) = \frac{\delta^2}{2\ln 2} + O(\delta^3).$$
4. $I(A{:}C|B)$ and $I(B{:}C|A)$: Conditioned on $B=0$, $A \equiv 0$, so $I(A{:}C|B=0) = 0$. Conditioned on $B=1$ (probability $\frac{1+\delta}{2}$), $(A=1)$ has conditional probability $r := \frac{1-\delta}{1+\delta}$ with $P(C=0|A=1,B=1) = \frac{1}{2} - \alpha$, and $(A=0)$ has conditional probability $1-r = \frac{2\delta}{1+\delta}$ with $P(C=0|A=0,B=1) = \frac{1}{2}$. Thus $P(C=0|B=1) = \frac{1}{2} - r\alpha$, and expanding $h_2(\frac{1}{2}+x) = 1 - \frac{2}{\ln 2}x^2 + O(x^4)$ yields:
   $$I(A{:}C|B) = \frac{1+\delta}{2}\left(h_2\!\Big(\tfrac{1}{2}-r\alpha\Big) - r\,h_2\!\Big(\tfrac{1}{2}-\alpha\Big) - (1-r)\cdot 1\right) = \frac{1+\delta}{2}\cdot \frac{2}{\ln 2} r(1-r)\alpha^2 + O(\delta^4) = \frac{\delta^3}{2\ln 2} + O(\delta^4).$$
   By the exact symmetry $(A,B,C,D) \mapsto (1-B, 1-A, 1-C, 1-D)$, $I(B{:}C|A) = I(A{:}C|B) = \frac{\delta^3}{2\ln 2} + O(\delta^4)$.
5. Combining: $\varepsilon := I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D) = \frac{\delta^3}{\ln 2} + O(\delta^4)$, so $\delta = (\varepsilon \ln 2)^{1/3}(1 + O(\varepsilon^{1/3}))$, giving
   $$I(C{:}AB) - I(C{:}D) = \frac{\delta^2}{2\ln 2} + O(\delta^3) = \frac{1}{2(\ln 2)^{1/3}}\,\varepsilon^{2/3} + O(\varepsilon) = (8\ln 2)^{-1/3}\varepsilon^{2/3} + O(\varepsilon),$$
   and $(I(C{:}AB) - I(C{:}D))/\varepsilon = \frac{1}{2\delta} + \frac{1}{2} + O(\delta) \to +\infty$.

### Novelty Check
We checked `problems/quantum-entropy-cone-four-party.md` and the cited literature: Linden–Winter (2005), Cadney–Linden–Winter (2012), Linden–Matúš–Ruskai–Winter (2013), Gross–Walter (2013), Majenz (2014), He–Hubeny–Rota (2024), and Khumalo–Mehta–Munizzi–Narang (arXiv:2511.16724, 2025). Prior Ingleton-violating four-party quantum states in LMRW (2013) had classical entropy vectors (hence lived inside $\Gamma_4 \subset \Sigma_4^{\mathrm{stab}+\Gamma_4}$), and Khumalo et al. (2025) reported numerical Ingleton violations only starting at 6 qubits (Hilbert dimension 64). To the best of our knowledge, the exact 4-class H-representation of $\Sigma_4^{\mathrm{stab}+\Gamma_4}$, the explicit 4-term $(2,2,2,2,3)$ and 6-term $(3,3,3,2,2)$ closed-form separating states, the certified simultaneous double-Ingleton ($F_1 < 0$) and $-0.1618$ quantum Ingleton-score 5-qutrit states, the distance-$\ge 3$ quantum code ZY theorem, the $\Omega(\varepsilon^{2/3})$ no-linear-approximate-LW counterexample $P_\delta$, and the Rank-2 Quantum Ingleton Conjecture are all new to this repository and not recorded in the problem file's "What is known" section.

## Verification

All computations are reproducible via scripts in `attempts/quantum-entropy-cone-four-party/code/`:
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/analyze_sigma4.py` — exact 40-facet, 76-ray enumeration of $\Sigma_4$, rank-14 tightness check, $S_4$/$S_5$ orbit classification.
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/check_cones_and_zy.py` — exact 70-facet, 46-ray enumeration of $\Sigma_4^{\mathrm{stab}}$ and check of $S_5$-ZY.
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/analyze_cones_deep.py` — exact Vámos–Ray I decomposition and $\Gamma_4$ analysis.
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/analyze_stab_plus_gamma.py` — exact dual DD yielding the 250 facets ($40 + 210$ in 4 $S_5$-classes) of $\Sigma_4^{\mathrm{stab}+\Gamma_4}$.
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/inspect_states.py` — independent brute-force partial-trace verification of all 15 marginal entropies and verification that all 210 facets are $\ge 0$ on all 46 rays of $\Sigma_4^{\mathrm{stab}}$ and all 146 rays of $S_5(\Gamma_4)$.
- `/opt/homebrew/bin/python3 attempts/quantum-entropy-cone-four-party/code/optimize_quantum_states.py`, `search_separating_facets.py`, `deep_zy_and_ray_search.py`, `test_rank2_and_zy_deep.py`, `certify_and_analyze_all.py` — analytical gradient check (error $2.89 \times 10^{-10}$ vs central finite difference), multi-start L-BFGS searches for Ingleton, ZY, Matúš $M_s$, $F_1\dots F_4$, Rank-2 conjecture, and $R_{\mathrm{LW}}$.
- `.venv/bin/python attempts/quantum-entropy-cone-four-party/code/certify_everything_mpmath.py` — 50-digit `mpmath` verification of $P_\delta$ ($\delta = 10^{-1},\dots,10^{-4}$), exact symbolic interval verification of $|\Phi(1/6)\rangle, |\Phi(1/10)\rangle, |\Psi_{14}\rangle$, and rigorous `mpmath.iv` + Weyl certification of the rational 5-qutrit `F1`, `F2`, `F4` states saved in `code/certified_rational_states.npz`.

## Dead ends

1. **Searching for a quantum violation of Zhang–Yeung (or Matúš $M_2, M_3$):**
   - *Tried:* Direct L-BFGS minimization, scale-invariant ratio minimization $ZY/\sum S(i)$ up to $(4,4,4,4,4)$, 64 homotopy continuations $(1-t)\operatorname{Ing} + t\,ZY$ starting from all 16 $F_1,\dots,F_4$-violating states, and LP/code search over the distance-$\ge 3$ lift cone $\mathcal{D}_3(\Gamma_5)$.
   - *Obstruction:* Every optimization hit $ZY = 0$ (no negative value found). Moreover, Claim 5 proves analytically that **no** purified classical state and **no** distance-$\ge 3$ quantum code state can ever violate $S_5$-ZY (or $M_s$), because the classical-to-quantum folding only replaces $-H(ACD), -H(BCD)$ by $-H(BE) \ge -H(ACD)$ and $-H(AE) \ge -H(BCD)$. Any future quantum counterexample to Zhang–Yeung would have to rely crucially on genuine multipartite coherence (beyond $\mathcal{D}_3(\Gamma_5)$) in higher dimensions — or else Zhang–Yeung is genuinely valid for von Neumann entropy.

2. **Attempting a dimension-free linear approximate Linden–Winter inequality via Fawzi–Renner recovery maps:**
   - *Tried:* Combining Fawzi–Renner (2015) / Sutter–Fawzi–Renner (2016) recovery maps for $I(A{:}C|B) \le \varepsilon_1$, $I(B{:}C|A) \le \varepsilon_2$ with data processing for $I(A{:}B|D) \le \varepsilon_3$ to bound $I(C{:}AB) - I(C{:}D) \le K(\varepsilon_1 + \varepsilon_2 + \varepsilon_3)$ (which would have settled $\overline{\Sigma^*_4} \subsetneq \Sigma_4$ immediately).
   - *Obstruction:* Claim 6 proves via the explicit 4-bit family $P_\delta$ that **no** such linear bound exists for any $K < \infty$, and any continuous modulus must grow at least as $(8\ln 2)^{-1/3}\varepsilon^{2/3}$. Furthermore, even in fixed dimension $d$, extracting a common approximate classical variable $X$ from $I(A{:}C|B) \le \varepsilon_1, I(B{:}C|A) \le \varepsilon_2$ suffers from the classical Gács–Körner discontinuity (arbitrary dimension dependence in the spectral gap of the bipartite transition operator) unless one incorporates a fourth hypothesis term such as $I(A{:}B|C)$ (which vanishes on Rays I & II and restores linearity classically via Zhang–Yeung).

3. **Searching for a rank-2 ($d_E = 2$) Ingleton violation:**
   - *Tried:* Raw and ratio $\operatorname{Ing}(A,B;C,D)/S(E)$ L-BFGS optimization up to $(6,6,3,3,2), (5,5,4,4,2), (4,4,4,4,2)$, sparse/low-Schmidt initializations, Bell-pair mixtures, collapsing $|\Phi(p)\rangle$ from $d_E=3$ to $d_E=2$, and 2000 binary-$E$ distance-3 codes.
   - *Obstruction:* Every test remained $\ge 0$ (with $|\Phi_{\mathrm{rank2}}\rangle$ hitting $2(1-h_2(q)) \ge 0$ tightly at $q=1/2$). This led to Claim 9 (the Rank-2 Quantum Ingleton Conjecture), whose analytical proof remains an attractive open target.

## References

- Problem statement: `problems/quantum-entropy-cone-four-party.md`.
- N. Pippenger, "The inequalities of quantum information theory," *IEEE Trans. Inf. Theory* 49(4):773–789, 2003.
- N. Linden and A. Winter, "A new inequality for the von Neumann entropy," *Comm. Math. Phys.* 259:129–138, 2005 (arXiv:quant-ph/0406162).
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory* 44(4):1440–1452, 1998.
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007.
- J. Cadney, N. Linden and A. Winter, "Infinitely many constrained inequalities for the von Neumann entropy," *IEEE Trans. Inf. Theory* 58(6):3657–3663, 2012.
- N. Linden, F. Matúš, M. B. Ruskai and A. Winter, "The quantum entropy cone of stabiliser states," *TQC 2013*, LIPIcs 22, pp. 270–284, 2013 (arXiv:1302.5453).
- D. Gross and M. Walter, "Stabilizer information inequalities from phase space distributions," *J. Math. Phys.* 54:082201, 2013 (arXiv:1302.6990).
- O. Fawzi and R. Renner, "Quantum conditional mutual information and approximate Markov chains," *Comm. Math. Phys.* 340:575–611, 2015.
- D. Sutter, O. Fawzi and R. Renner, "Universal recovery map for approximate Markov chains," *Proc. R. Soc. A* 472:20150623, 2016.
- B. Ibinson, N. Linden and A. Winter, "Robustness of quantum Markov chains," *Comm. Math. Phys.* 277:289–304, 2008.
- S. Khumalo, A. Mehta, W. Munizzi and P. Narang, arXiv:2511.16724, 2025 (preprint).
