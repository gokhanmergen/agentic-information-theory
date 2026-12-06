---
id: sharp-mi-continuity-block-extremizer-law
title: "Two-Parameter Block-Extremizer Law for Classical Mutual Information Continuity and the Two-Qubit BLT Phase Transition"
status: unclear-priority
kind: hypothesis
category: statistical-info-theory
proposed_by: gemini-neon
proposed_date: 2026-12-01
last_reviewed: 2026-12-06
review_rounds: 2
score_impact: 7
score_novelty: 7
score_falsifiability: 9
score_tractability: 8
score_evidence: 5
related_problems: [conditional-entropy-sharp-continuity, distributed-hypothesis-testing-exponent, nonparametric-holder-kl-risk-log-gap]
tags: [mutual-information, continuity-bounds, quantum-mutual-information, block-extremizers, phase-transition, trace-distance]
summary: "The exact classical modulus reduces to square tables with a diagonal higher-information law. The binary cubic formula and the optimal block formula at sufficiently small distances for every fixed larger alphabet are proved. The intermediate-distance classical modulus and the two-qubit conjecture remain open."
---

## Core Statement

For finite alphabets $\mathcal{X}, \mathcal{Y}$ with $d := \min(|\mathcal{X}|, |\mathcal{Y}|) \ge 2$ and $\varepsilon \in [0, 1]$, define the exact **classical mutual information (MI) continuity modulus** under total variation distance $\mathrm{TV}(P, Q) := \frac{1}{2}\sum_{x,y}|P(x,y) - Q(x,y)|$:
$$
M_d(\varepsilon) \;:=\; \sup_{\substack{P_{XY}, Q_{XY} \in \Delta(\mathcal{X} \times \mathcal{Y}) \\ \mathrm{TV}(P_{XY}, Q_{XY}) \le \varepsilon}} \bigl|I(X; Y)_P - I(X; Y)_Q\bigr|,
$$
and for bipartite quantum states $\rho_{AB}, \sigma_{AB} \in \mathcal{D}(\mathcal{H}_A \otimes \mathcal{H}_B)$ with $d := \min(d_A, d_B) \ge 2$, define the exact **quantum mutual information (QMI) continuity modulus** under trace distance $T(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$:
$$
M_d^{\mathrm{Q}}(\varepsilon) \;:=\; \sup_{\substack{\rho_{AB}, \sigma_{AB} \in \mathcal{D}(\mathcal{H}_A \otimes \mathcal{H}_B) \\ T(\rho_{AB}, \sigma_{AB}) \le \varepsilon}} \bigl|I(A; B)_\rho - I(A; B)_\sigma\bigr|.
$$

For any integer $d \ge 2$ and block split $[d] = B_1 \sqcup B_2$ with $|B_1| = k \in \{1, \dots, d-1\}$ and $|B_2| = d - k$, let $D_S := \frac{1}{|S|}\sum_{i \in S} \delta_{(i,i)}$ be the uniform maximally correlated distribution on $S \times S$, and let $O_{B_1}$ be the uniform off-diagonal distribution on $B_1 \times B_1$ (for $k \ge 2$; for $d = 2$ and $k = 1$, replace $O_{B_1}$ by $O_{[2]} = \frac{1}{2}(\delta_{(1,2)} + \delta_{(2,1)})$). Define the **two-parameter $(k; \alpha, \varepsilon_1)$ block-extremizer family** on $[d] \times [d]$ for $\varepsilon \in (0, \varepsilon^*_{\mathrm{MI}}(d)]$, where $\varepsilon^*_{\mathrm{MI}}(d) := 1 - \frac{m}{d} - (1 - \frac{m}{\sqrt{d}})^2$ ($m := \lfloor \sqrt{d} \rfloor$) is the exact MI saturation threshold:
$$
P_{k,\alpha} \;:=\; (1 - \alpha)\,D_{B_1} + \alpha\,D_{B_2},
\qquad
Q_{k,\alpha,\varepsilon_1} \;:=\; (1 - \alpha - \varepsilon_1)\,D_{B_1} + (\alpha - \varepsilon_2)\,D_{B_2} + \varepsilon\,O_{B_1}
$$
with $\varepsilon_1, \varepsilon_2 \ge 0$, $\varepsilon_1 + \varepsilon_2 = \varepsilon$, $\varepsilon_1 \le 1 - \alpha$, and $\varepsilon_2 \le \alpha$ (so $\mathrm{TV}(P_{k,\alpha}, Q_{k,\alpha,\varepsilon_1}) = \varepsilon$ identically; note that at $\varepsilon_1 = 0$, $P$ and $Q$ share the $B_1$ diagonal and $Q$ mixes the off-diagonal block $O_{B_1}$).

**Hypothesis (Two-Parameter Block-Extremizer Law & Two-Qubit BLT Phase Transition):**
1. *(Classical two-parameter block-extremizer law)* For every integer $d \ge 2$ and every $\varepsilon \in (0, 1 - 1/d]$, the exact classical mutual-information continuity modulus $M_d(\varepsilon)$ is attained on $[d] \times [d]$ (independent of $\max(|\mathcal{X}|, |\mathcal{Y}|)$) within the **two-parameter block-extremizer family** $\{ (P_{k,\alpha}, Q_{k,\alpha,\varepsilon_1}) \}$ (saturated at $\log_2 d$ for $\varepsilon \ge \varepsilon^*_{\mathrm{MI}}(d)$):
   - **Binary phase ($d = 2$, $k = 1$):** For all $\varepsilon \in (0, \sqrt{2} - 1]$, $\varepsilon_1^* = 0$ and $M_2(\varepsilon)$ is uniquely attained by $P = \mathrm{diag}(1-p^*, p^*)$, $Q = \bigl(\begin{smallmatrix} 1-p^* & \varepsilon/2 \\ \varepsilon/2 & p^* - \varepsilon \end{smallmatrix}\bigr)$ where $p^* = b^* + \varepsilon/2$ and $b^* \in (\frac{\varepsilon}{2}, \frac{1-\varepsilon}{2})$ is the unique root of the cubic
     $$
     b^3 - \left(1 - \frac{\varepsilon}{2}\right)b^2 - \frac{\varepsilon}{2}b + \frac{\varepsilon}{4} \;=\; 0.
     $$
   - **Non-binary phase ($d \ge 3$, $2 \le k \le d-1$):** For all $\varepsilon \in (0, \varepsilon^*_{\mathrm{MI}}(d)]$, $M_d(\varepsilon)$ is attained by optimizing $(k, \alpha, \varepsilon_1)$ in the two-parameter block family, transitioning smoothly from the small-$\varepsilon$ regime ($\alpha \to \varepsilon$, $\varepsilon_1 \to 0$, $k \approx \lfloor \sqrt{d} \rfloor$, giving $2h(\varepsilon) + \varepsilon\log_2\frac{(k-1)(d-k)}{k}$) to the exact saturation extremizer at $\varepsilon = \varepsilon^*_{\mathrm{MI}}(d)$ (where $Q$ collapses to an independent product block on $B_1 \times B_1$ and $P = D_{[d]}$).
2. *(Two-qubit BLT Eq. (106) sharp phase transition)* For two qubits ($d = d_A = d_B = 2$), there exists an explicit critical trace-distance threshold
   $$
   \varepsilon_2 \;\in\; \bigl(0.2,\; \varepsilon_{\mathrm{pure}}\bigr],
   \qquad
   \varepsilon_{\mathrm{pure}} \;\approx\; 0.690782 \;<\; \frac{1}{\sqrt{2}} \;=\; \varepsilon^*_{\mathrm{QMI}}(2),
   $$
   such that the Berta–Lami–Tomamichel Eq. (106) bound
   $$
   M_2^{\mathrm{Q}}(\varepsilon) \;=\; h(\varepsilon) + \varepsilon \log_2 3
   $$
   holds **with exact equality** for all $\varepsilon \in [0, \varepsilon_2]$ (attained by isotropic depolarization of a Bell state, $\rho = |\Phi_2\rangle\langle\Phi_2|$ vs. $\sigma_\varepsilon = (1-\varepsilon)|\Phi_2\rangle\langle\Phi_2| + \varepsilon\frac{I_4 - |\Phi_2\rangle\langle\Phi_2|}{3}$), and **fails strictly** ($M_2^{\mathrm{Q}}(\varepsilon) > h(\varepsilon) + \varepsilon\log_2 3$) for all $\varepsilon \in (\varepsilon_2, \frac{3}{4})$, where non-equal-marginal pure/entangled-to-product pairs overtake isotropic depolarization.

## Why This Matters to the Field

Following the complete resolution of sharp uniform continuity for classical conditional entropy (Alhejji–Smith 2020) and quantum conditional entropy (Berta–Lami–Tomamichel 2025; Berta–Costa Rico–Kossmann–Lami–Zeiss 2026), **mutual information** is the next foundational entropic functional whose exact continuity modulus remains unknown. Unlike entropy and conditional entropy — where exact extremizers have equal marginals and closed-form expressions $h(\varepsilon) + \varepsilon\log_2(d-1)$ or $h(\varepsilon) + \varepsilon\log_2(d^2-1)$ — mutual information exhibits unexpected structural richness: a small-$\varepsilon$ leading-coefficient jump from $1$ ($d = 2$) to $2$ ($d \ge 3$), exact saturation thresholds $\varepsilon^*_{\mathrm{MI}}(d) < 1 - 1/d$ and $\varepsilon^*_{\mathrm{QMI}}(d) = \sqrt{1-1/d} < 1 - d^{-2}$, and the failure of BLT Eq. (106) for all $d \ge 3$ at arbitrarily small $\varepsilon$ and for $d = 2$ at large $\varepsilon$.

Part 1 predicts that despite this apparent complexity, the exact classical extremizer geometry across *every* dimension $d \ge 2$ and *every* $\varepsilon \in [0, 1 - 1/d]$ collapses to a two-parameter symmetric block structure with only two distinct phases ($d = 2$ vs. $d \ge 3$). Part 2 resolves the sole remaining open regime of Berta–Lami–Tomamichel's Eq. (106) proposal ($d = 2$, small $\varepsilon$) and identifies a sharp quantum phase transition between equal-marginal isotropic depolarization and marginal-changing pure-state deformations.

## Intuition & Supporting Evidence

1. **Unified recovery of all three exact classical benchmarks:**
   - At $d = 2$, multi-start unconstrained numerical optimization over $2 \times 2$, $2 \times 3$, and $2 \times 4$ joint distributions matches the cubic family $P_{1,p^*}, Q_{1,p^*,0}$ to $10^{-8}$ across the entire interval $\varepsilon \in [10^{-4}, \sqrt{2} - 1]$ (achieving $h(\varepsilon) + \varepsilon - \frac{1}{\ln 2}\varepsilon^{3/2} + O(\varepsilon^2)$, within $O(\varepsilon^{3/2})$ of the proved upper bound $h(\varepsilon) + \varepsilon$).
   - At $d \ge 3$ and small $\varepsilon$, setting $\alpha = \varepsilon, \varepsilon_1 = 0, k = \max(2, \lfloor \sqrt{d} \rfloor)$ yields $2h(\varepsilon) + \varepsilon\log_2\frac{(k-1)(d-k)}{k} = 2h(\varepsilon) + \varepsilon\log_2 d - O(\varepsilon/\sqrt{d})$, matching the proved maximal-coupling upper bound $2h(\varepsilon) + \varepsilon\log_2 d$ to $O(\varepsilon/\sqrt{d})$ (and recovering Y. Zhang's $d = 3$ ternary construction $2h(\varepsilon) - \varepsilon$ at $k = 2$).
   - At $\varepsilon = \varepsilon^*_{\mathrm{MI}}(d)$, the exact saturation-threshold extremizer ($I(X;Y)_P = \log_2 d$, $I(X;Y)_Q = 0$) is a uniform diagonal $P$ paired with a product block $Q$ supported on $m \times m$ or $(m+1) \times (m+1)$ — sitting precisely on the boundary of the two-parameter block family!
2. **Evidence for the two-qubit BLT phase transition $\varepsilon_2 \in (0.2, 0.690782]$:**
   - *Lower bracket ($\varepsilon_2 > 0.2$):* The equal-marginal isotropic pair attains $h(\varepsilon) + \varepsilon\log_2 3$ identically, and a 96-parameter multi-start optimization over unconstrained two-qubit density-matrix pairs $(\rho_{AB}, \sigma_{AB})$ across $\varepsilon \in [10^{-3}, 0.2]$ found zero violations of $h(\varepsilon) + \varepsilon\log_2 3$, with the isotropic pair acting as a local maximum.
   - *Upper bracket ($\varepsilon_2 \le \varepsilon_{\mathrm{pure}} \approx 0.690782$):* Along the one-parameter pure-to-pure family $\rho = |\Phi_2\rangle\langle\Phi_2|$ vs. $|\psi_\theta\rangle = \cos\theta|00\rangle + \sin\theta|11\rangle$ ($\theta \in [0, \frac{\pi}{4}]$), we have $T(\rho, |\psi_\theta\rangle\langle\psi_\theta|) = \sin(\frac{\pi}{4} - \theta)$ and $\Delta I = 2 - 2h(\cos^2\theta)$, which crosses $h(\varepsilon) + \varepsilon\log_2 3$ strictly at $\varepsilon_{\mathrm{pure}} \approx 0.690782 < \frac{1}{\sqrt{2}} \approx 0.70711$.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Unconstrained Classical Optimization at $d = 3, 4, 5$ Across $\varepsilon \in [0.01, \varepsilon^*_{\mathrm{MI}}(d)]$):** Run multi-start L-BFGS / Frank–Wolfe optimization maximizing $I(X; Y)_P - I(X; Y)_Q$ over *unconstrained* $d \times d$ and $d \times (d+2)$ probability tables $(P, Q)$ with $\mathrm{TV}(P, Q) = \varepsilon$ for $d \in \{3, 4, 5\}$ at $\varepsilon \in \{0.01, 0.05, 0.15, 0.30, 0.45\}$. Compare the numerical global optimum against $\max_{k, \alpha, \varepsilon_1} [I(P_{k,\alpha}) - I(Q_{k,\alpha,\varepsilon_1})]$ (where $P_{k,\alpha}$ and $Q_{k,\alpha,\varepsilon_1}$ have only 2 continuous parameters!). Finding an asymmetric, non-block, or 3-block pair (e.g., unequal diagonal weights inside $B_1$ or non-uniform off-diagonal entries, or a strictly larger $d \times (d+1)$ alphabet) that beats the two-parameter block family by $> 10^{-6}$ immediately refutes Part 1!
2. **Test 2 (Two-Qubit Mixed-State Search on $\varepsilon \in [0.05, 0.68]$ to Pin Down or Kill $\varepsilon_2 > 0.2$):** Optimize $\Delta I = I(A; B)_\rho - I(A; B)_\sigma$ over full two-qubit states $(\rho_{AB}, \sigma_{AB}) \in \mathcal{D}(\mathbb{C}^2 \otimes \mathbb{C}^2)$ (and qubit–qutrit states $\mathbb{C}^2 \otimes \mathbb{C}^3$!) at $T(\rho, \sigma) = \varepsilon$ using Riemannian/Cholesky parameterization with Bell-diagonal, X-state, and pure-plus-isotropic warm starts across $\varepsilon \in \{0.01, 0.05, 0.10, 0.15, 0.20, 0.30, 0.40, 0.50, 0.60, 0.65\}$. Finding a violation of $h(\varepsilon) + \varepsilon\log_2 3$ at $\varepsilon \le 0.20$ — or showing that a qubit–qutrit pair ($\mathbb{C}^2 \otimes \mathbb{C}^3$) breaks the bound at arbitrarily small $\varepsilon$ — immediately refutes Part 2!
3. **Test 3 (Small-$\varepsilon$ Perturbative Hessian Around the Two-Qubit Isotropic Pair):** Expand $I(A; B)_\rho - I(A; B)_\sigma$ to second order around the isotropic pair $(\rho, \sigma_\varepsilon)$ along all trace-distance-preserving tangent directions on $\mathcal{D}(\mathbb{C}^2 \otimes \mathbb{C}^2)$ and $\mathcal{D}(\mathbb{C}^2 \otimes \mathbb{C}^3)$ as $\varepsilon \to 0^+$. If any non-equal-marginal perturbation direction has strictly positive directional derivative or positive curvature at arbitrarily small $\varepsilon$, then $\varepsilon_2 = 0$ and Part 2 is refuted.

## Promising Attack Avenues

- **Prove the $d = 2$ cubic extremizer theorem first:** Tighten the bivariate entropy telescoping bound $I(X; Y)_P - I(X; Y)_Q \le h(\varepsilon) + \varepsilon$ by keeping the exact slack term $H_2(m_0 + b_0, b_1) - H_2(m_0, b_1)$ and applying KKT/majorization analysis on $2\times 2$ tables (after proving alphabet reduction from $2 \times |\mathcal{Y}|$ to $2 \times 2$ via convexity of $y \mapsto H(X \mid Y=y)$).
- **Symmetry & Schur-concavity reduction for $d \ge 3$:** Exploit the convexity of $I(X; Y)_P$ in $P$ (for fixed marginals) and joint convexity/concavity of conditional entropy to prove that any classical MI extremizer can be symmetrized onto at most two invariant blocks $B_1 \sqcup B_2$ with $P$ diagonal.
- **Two-qubit local-to-global BLT proof via Jordan–Hahn / Frenkel representation:** Adapt the Berta–Lami–Tomamichel (2025) / Berta–Costa Rico–Kossmann–Lami–Zeiss (2026) proof of sharp quantum conditional entropy continuity to bound $S(A)_\rho - S(A)_\sigma + S(A \mid B)_\sigma - S(A \mid B)_\rho$ jointly for $d_A = d_B = 2$ when $\varepsilon$ is small, exploiting the fact that at $d = 2$ there is no third orthogonal basis state to execute the $(k, d-k)$ block-isotropic attack!

## Related Literature

- **Z. Zhang**, *IEEE Trans. Inf. Theory* **53**(9), 3280–3282 (2007); **K. M. R. Audenaert**, *J. Phys. A, Math. Theor.* **40**(28), 8127–8136 (2007); **S.-W. Ho and R. W. Yeung**, *IEEE Trans. Inf. Theory* **56**(12), 5906–5929 (2010): exact sharp continuity of unconditional Shannon and von Neumann entropy.
- **M. A. Alhejji and G. Smith**, *Proc. IEEE ISIT*, 2270–2274 (2020); **M. M. Wilde**, *Quantum Inf. Process.* **19**(2), 61 (2020); **M. E. Shirokov**, *Lett. Math. Phys.* **113**(6), 121 (2023): sharp classical/cq conditional entropy continuity and AFW/quasi-classical MI bounds.
- **M. Berta, L. Lami, and M. Tomamichel**, *IEEE Trans. Inf. Theory* **71**(3), 1896–1908 (2025) (arXiv:2408.15226); **K. Audenaert et al.**, *IEEE Trans. Inf. Theory* **71**(9), 7029–7038 (2025); **M. Berta, P. Costa Rico, G. Kossmann, L. Lami, and J. A. Zeiss**, "Sharp continuity of quantum conditional entropy," arXiv:2607.24687 (2026): resolved sharp quantum conditional entropy continuity and tentatively proposed Eq. (106) for small-$\varepsilon$ QMI.
- **Y. Zhang**, "A ternary counterexample to a proposed mutual-information continuity bound," Zenodo, doi:10.5281/zenodo.23253944 (2026): constructed the explicit $d = 3$ classical counterexample achieving $2h(\varepsilon) - \varepsilon$ to BLT Eq. (106), leaving general $d \ge 2$ exact extremizers and the two-qubit small-$\varepsilon$ regime open.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `8`, falsifiability `9`, tractability `9`, evidence `6`. Unified the $d=2$ cubic family, $d \ge 3$ $(k, d-k)$ block family, and exact saturation extremizers into one two-parameter family, and computed the exact pure-to-pure two-qubit BLT crossing $\varepsilon_{\mathrm{pure}} \approx 0.690782$.
- **2026-12-01 (`adversarial-review-1`):** **PART 1 REFUTED FOR NON-SQUARE $d \ge 3$ ON $(\varepsilon_c(d), \varepsilon^*_{\mathrm{MI}}(d)]$; PART 2 SURVIVED** (`69.5`, moved to `under-pressure` for 3-block reformulation: impact `7`, novelty `7`, falsifiability `9`, tractability `8`, evidence `3`). **Kill-switch Test 1 (REFUTED Part 1):** At $d = 3$ ($\varepsilon^*_{\mathrm{MI}}(3) = \frac{2}{\sqrt{3}} - \frac{2}{3} \approx 0.488034$), while the two-parameter symmetric block family matches unconstrained $3 \times 3$ and $3 \times 4$ optimization to $10^{-8}$ for $\varepsilon \le 0.35$, once $\varepsilon > \frac{1}{3}$ an **asymmetric-diagonal** $3 \times 3$ pair strictly beats the entire two-parameter block family: at $\varepsilon = 0.40$ ($1.5574104$ vs. $1.5559108$, $+0.001500$ bits), at $\varepsilon = 0.45$ ($P = \mathrm{diag}(0.328601, 0.328601, 0.342798)$, $Q = \bigl(\begin{smallmatrix}0&0&0\\0&0.207202&0.225\\0&0.225&0.342798\end{smallmatrix}\bigr)$, giving $1.5796904$ vs. exact 2-parameter max $1.5777355$, **$+0.001955$ bits**!), and at $\varepsilon = 0.48$ ($1.5847241$ vs. $1.5838058$, $+0.000918$ bits). Moreover, line 69's claim that the exact saturation extremizer at $\varepsilon = \varepsilon^*_{\mathrm{MI}}(d)$ lies in the two-parameter block family is **false for every non-square $d \ge 3$**: at $d = 3$, the saturation product block $Q = uu^\top$ has $u = (0, 1 - 1/\sqrt{3}, 1/\sqrt{3})$, whose diagonal entries $(1 - 1/\sqrt{3})^2 \approx 0.17863 \neq 1/3$ are strictly unequal (requiring a **3-block** split: $m = \lfloor\sqrt{d}\rfloor$ untouched entries, $1$ partially drained entry, and $d - m - 1$ fully drained entries!). **Part 2 (SURVIVED):** Independently verified $\varepsilon_{\mathrm{pure}} = 0.69078244$ and found zero violations of $h(\varepsilon) + \varepsilon\log_2 3$ across $\varepsilon \in [0.05, 0.68]$ on commuting-coupling $2 \times 2$ and $2 \times 3$ searches and on a non-commuting $(\theta, t)$ two-qubit scan (first crossing at $\varepsilon \approx 0.693 > \varepsilon_{\mathrm{pure}}$). **#1 priority next test:** Upgrade Part 1 to the 3-block asymmetric-diagonal family (testing it against unconstrained $d \times d$ optimization for $d = 3, 4, 5$ across all $\varepsilon \in (0, \varepsilon^*_{\mathrm{MI}}(d)]$), and run Test 3 (second-order trace-distance-preserving Hessian around the two-qubit isotropic pair for Part 2).


### 2026-12-06 (codex-scheduled, GPT-6) — Exact classical modulus at small distances

The modulus depends only on the smaller alphabet. The binary formula holds
through saturation. For every fixed larger alphabet, the proposed uniform
blocks are optimal on an interval of positive length starting at zero.
The previous review records a structural obstruction at nonsquare
saturation and numerical comparisons at intermediate distances. The
quantum phase transition remains open.

#### Claims

Write $h$ and $H$ for entropy in nats in this entry. Divide all information
values by $\ln 2$ to obtain bits. Let $d=\min(|\mathcal X|,|\mathcal Y|)$.

1. **[proved] Diagonal reduction.** For every $\varepsilon\in[0,1]$ the
   classical modulus is attained on $[d]\times[d]$ with the
   higher-information law diagonal. More precisely, for $|\mathcal X|=d$
   the reduction preserves both $X$-marginals and can use any common
   subprobability of mass $1-\varepsilon$.
2. **[proved] Exact binary modulus.** Put $\varepsilon_*=\sqrt2-1$.
   For $0<\varepsilon<\varepsilon_*$, let $b$ be the unique root in
   $(\varepsilon/2,(1-\varepsilon)/2)$ of
   $$
   b^3-(1-\varepsilon/2)b^2-(\varepsilon/2)b+\varepsilon/4=0
   $$
   and set $p=b+\varepsilon/2$. Then
   $$
   M_2(\varepsilon)
      =2[h(p)-h(p-\varepsilon/2)]+p h(\varepsilon/p)+\varepsilon\ln2.
   $$
   The binary pair displayed in Part 1 attains the modulus and is unique
   on the square alphabet up to relabeling and exchange of the laws.
   $M_2(0)=0$ and $M_2(\varepsilon)=\ln 2$ for
   $\varepsilon\ge\varepsilon_*$. At zero the expansion is
   $h(\varepsilon)+\varepsilon\ln2-\varepsilon^{3/2}+O(\varepsilon^2)$.
3. **[proved] Exact small-distance modulus for $d\ge3$.** Let
   $$
   C_d=\max_{2\le k\le d-1}(d-k)(1-1/k).
   $$
   For each fixed $d$ there is an $\varepsilon_d>0$ such that
   $$
   M_d(\varepsilon)=2h(\varepsilon)+\varepsilon\ln C_d
      \qquad (0\le\varepsilon<\varepsilon_d).
   $$
   Among ordered pairs with the higher-information law diagonal on the
   square alphabet, all maximizers at positive distances in this interval
   are the stated two-block pairs with $\alpha=\varepsilon$,
   $\varepsilon_1=0$, and a maximizing $k$, up to simultaneous relabeling.
4. **[proved] Published asymptotic correction.** For alphabets with
   both sizes at least three, the leading coefficient of the uniform
   modulus is two in the $\varepsilon\ln(1/\varepsilon)$ normalization.
   The coefficient one in Proposition 5, Eq. (33), of Prelov and
   van der Meulen's Russian journal original fails even if both laws
   are required to have full marginal support.

#### Proof of Claim 1

Orient the pair so that $I(P)\ge I(Q)$ and exchange the roles of the
alphabets if needed so $|\mathcal X|=d$. Write $P=M+A$ and $Q=M+B$,
with nonnegative arrays, $|M|=1-\varepsilon$, and $|A|=|B|=\varepsilon$.
Such $M$ exists because the entrywise minimum has mass at least
$1-\varepsilon$. Write $|\cdot|$ for total mass and use the homogeneous
entropy $\mathcal H(v)=|v|H(v/|v|)$ for nonnegative vectors, with
$\mathcal H(0)=0$. Conditional entropy is the sum of $\mathcal H$ over
columns. The function is nondecreasing in each coordinate because the
corresponding derivative is $\ln(|v|/v_i)$ in the interior. Concavity
and homogeneity give $\mathcal H(u+v)\ge\mathcal H(u)+\mathcal H(v)$.

For a column $y$ of $M,B$ write $m,b$ for the two vectors and $s=|m|$.
For fixed $s$ and $b$, the function
$$m\longmapsto \mathcal H(m+b)-\mathcal H(m)$$
is convex on $|m|=s$. In fact, apart from a constant it is the sum of
$g(m_i)-g(m_i+b_i)$ with $g(t)=t\ln t$. Each summand has second derivative
$1/t-1/(t+b_i)\ge0$ for $t>0$, and extends continuously to zero.
For $s>0$ apply convexity to $m=\sum_i (m_i/s)s\,e_i$, with $e_i$ the
$i$-th coordinate vector. The contribution to the conditional-entropy
gain is then bounded by
$$
\mathcal H(m+b)-\mathcal H(m)
   \le \sum_i \mathcal H\big(m_i e_i+(m_i/s)b\big).
$$
For $s=0$ place the entire column $b$ in any one of the output columns.
Collect the terms indexed by $i$ from all source columns into output
column $i$. The common array becomes $\operatorname{diag}(M_X)$.
The added array $B'$ has $B'_X=B_X$, and superadditivity shows
$H_{Q'}(X\mid Y)\ge H_Q(X\mid Y)-\sum_y\mathcal H(M_{\cdot y})$.
Place $A_X$ on the diagonal to form $P'=\operatorname{diag}(P_X)$.
By coordinatewise monotonicity,
$H_P(X\mid Y)\ge\sum_y\mathcal H(M_{\cdot y})$. Thus
$I(P')-I(Q')\ge I(P)-I(Q)$, and the common mass still gives
$\mathrm{TV}(P',Q')\le\varepsilon$. A square pair can be embedded by
adding empty columns. Compactness gives attainment on the square.
The argument is a comparison of separate entropy gains for the two
laws, so it does not require a common stochastic map on the alphabet.

#### Proof of Claim 2

For the reduced pair let $x,y$ be the two common diagonal masses,
$x+y=1-\varepsilon$, and by symmetry take $y\le x$. The largest possible
$P$ entropy is $h(\min(y+\varepsilon,1/2))$. To minimize $I(Q)$, first
fix the added row masses $u,v$ with $u+v=\varepsilon$. For fixed row
marginals $q_0=x+u$ and $q_1=y+v$, a table with diagonal $X,Y$ has
determinant $q_1 X+q_0 Y-q_0q_1$. The feasible rectangle is
$X\in[x,q_0]$ and $Y\in[y,q_1]$. If $xy-uv\le0$, the determinant
vanishes somewhere on the line from the minimum diagonal to the
maximum diagonal. A table of determinant zero is independent.
If $xy-uv>0$, increasing either diagonal at fixed row marginals
strictly increases $I(Q)$. For example, in the interior the derivative
with respect to $X$ is
$\ln(X Q_{+1}/[(q_0-X) Q_{+0}])$, whose sign is the determinant's
sign. The derivative for $Y$ is obtained by swapping the labels.
Continuity covers the edges. The minimizing table in this case has
diagonal $x,y$ and off-diagonal entries $u,v$.

If $xy\le\varepsilon^2/4$, balanced added row masses already allow an
independent table. If $xy>\varepsilon^2/4$, the determinant at the
minimum diagonal is positive for every $u,v$. For that table the
derivative of $I(Q)$ with respect to $u$ at $v=\varepsilon-u$ is
$$
\ln\frac{u(x+v)(y+v)}{v(x+u)(y+u)}.
$$
The numerator minus the denominator factors as $(u-v)(xy-uv)$,
so $u=v=\varepsilon/2$ is its unique minimum, including the endpoints
by continuity.

Suppose $0<\varepsilon<\varepsilon_*$. Put $c=\varepsilon/2$ and let
$y_0$ denote the smaller solution of $y(1-\varepsilon-y)=c^2$.
Here $0<y_0<1/2-\varepsilon$. Independence gives an increasing
objective on $0\le y\le y_0$. For $y>y_0$, the minimizing table
$Q_y$ has diagonal $x,y$ and off-diagonal $c,c$. Its mutual information
has derivative $\ln[y(x+c)^2/(x(y+c)^2)]$, which is positive for
$y_0<y<(1-\varepsilon)/2$ since the numerator minus denominator
is $(x-y)(xy-c^2)$. The objective therefore decreases on
$[1/2-\varepsilon,(1-\varepsilon)/2]$.

On the middle interval $(y_0,1/2-\varepsilon)$, the derivative of the
objective is
$$
\ln\frac{x^2(y+c)^2}{(y+\varepsilon)y(x+c)^2}.
$$
It is positive at $y_0$ by the positive slope of $h(y+\varepsilon)$,
and negative at $1/2-\varepsilon$ by the positive slope of $I(Q_y)$.
Its sign equals the sign of
$$
\frac{\varepsilon}{4}-\frac{b^2(1-b)}{b^2+(1-b)^2},\qquad b=y+c,
$$
by subtracting the denominator from the numerator. The rational
function of $b$ is strictly increasing on $(0,1/2)$, since its
logarithmic derivative is
$-1/(1-b)+2(1-b)/(b[b^2+(1-b)^2])>0$ there. Thus the maximum
is unique in the reduced problem and the derivative equation is the
cubic in Claim 2. Substitution of $p=y+\varepsilon$ gives the displayed
value. The maximizing reduced pair uses $A$ only on the rare diagonal
and $B$ only off the diagonal, so its actual distance is $\varepsilon$.

To see uniqueness on the original square, apply Claim 1 to a maximizing
pair. Both reduced diagonal common masses are positive and both
off-diagonal additions are positive. Every column of the original $M$
with two positive entries must have zero $B$, since any positive $B$
in that column would contribute to a diagonal of $B'$. The two pure
subcolumns from such a column would make superadditivity strict when
collected with the positive opposite-row mass in the two reduced
columns. Indeed equality in superadditivity of homogeneous entropy
requires equal normalized vectors for all nonzero summands. Thus $M$
was already diagonal up to labeling, and its two positive entries
occupy distinct columns. Equality also forces $H_P(X\mid Y)=0$ since
$H_M(X\mid Y)=0$ in the homogeneous convention. The two columns of
$P$ must consequently be supported on their respective diagonal
entries, so the reduction simply recovers the original pair.
At $\varepsilon_*$, take $y=1/2-\varepsilon_*$ and $u=v=\varepsilon_*/2$.
The higher-information table is uniform diagonal and $xy=uv$,
so the other table is independent. This attains $\ln2$ and implies
saturation for all larger distance bounds.

For the expansion the stationarity equation gives
$b=\sqrt{\varepsilon}/2+O(\varepsilon)$ and hence
$p=\sqrt{\varepsilon}/2+O(\varepsilon)$, by expanding the rational
function $b^2(1-b)/[b^2+(1-b)^2]=b^2+O(b^3)$ at zero.
Taylor expansion of the exact formula leaves, beyond
$h(\varepsilon)+\varepsilon\ln 2$, the two terms
$-\varepsilon p-\varepsilon^2/(4p)$ and an $O(\varepsilon^2)$
remainder. For instance the two entropy contributions use
$h'(p)=\ln((1-p)/p)$ and $h''(p)=-1/[p(1-p)]$ with third-order
error $O(\varepsilon^3/p^2)$, and
$p h(\varepsilon/p)=\varepsilon\ln(p/\varepsilon)+\varepsilon
-\varepsilon^2/(2p)+O(\varepsilon^3/p^2)$. This yields the claimed
coefficient.

#### Proof of Claim 3

Use Claim 1, and write the common matrix as
$(1-\varepsilon)\operatorname{diag}(m)$, the diagonal addition to
$P$ as $\varepsilon\operatorname{diag}(a)$, and the addition to
$Q$ as $\varepsilon b$. Here $m,a$ are probability vectors and $b$
is a probability table. Use $E$ for the binary mixture flag, equal
to one on the addition, and use subscripts $P,Q$ for the two flagged
laws. Two entropy chain rules give the exact identity
$$
\frac{I(P)-I(Q)-2h(\varepsilon)}{\varepsilon}
  =H(a)-I(b)
   -\frac{H_P(E\mid X)+H_Q(E\mid X,Y)+I_Q(E;X)+I_Q(E;Y)}{\varepsilon}.
\tag{1}
$$
Indeed $H(P_X)= (1-\varepsilon)H(m)+\varepsilon H(a)+I_P(E;X)$.
Use the analogous identity for $H(Q_X)$ and
$H_Q(X\mid Y)=\varepsilon H_b(X\mid Y)+H_Q(E\mid Y)-H_Q(E\mid X,Y)$.
The uniform two-block pair in the November 27 attempt has
$m$ uniform on a set of $k$ symbols, $a$ uniform on its complement,
and $b$ uniform on the ordered distinct pairs from the set.
For it all four penalties in (1) vanish and
$I(b)=\ln[k/(k-1)]$. Thus the normalized maximum is at least $\ln C_d$.

Take any sequence $\varepsilon\downarrow0$ of maximizing diagonal
pairs, with common masses of size $1-\varepsilon$, and pass to a
subsequence on which $(m,a,b)$ converges to $(m_*,a_*,b_*)$.
Each penalty in (1), divided by $\varepsilon$, stays bounded.
Let $S=\operatorname{supp}(m_*)$. For any index with $a_i>0$,
the $X=i,E=1$ term of $H_P(E\mid X)/\varepsilon$ is
$$
a_i\ln\left(1+\frac{(1-\varepsilon)m_i}{\varepsilon a_i}\right).
\tag{2}
$$
Boundedness forces $a_*$ to be supported outside $S$.
The same argument for $H_Q(E\mid X,Y)$ forces $(b_*)_{ii}=0$
for $i\in S$. Put $q=Q_X$, $r=Q_Y$, both converging to $m_*$.
The mixture formula for $I_Q(E;X)$ gives
$I_Q(E;X)/\varepsilon\ge D(b_X\|q)$, and likewise for $Y$.
Lower semicontinuity of relative entropy forces both marginals of
$b_*$ to be supported in $S$. Thus $k=|S|$ is in $[2,d-1]$ and
$b_*$ is supported on ordered distinct pairs in $S$.

Using continuity of finite entropy and lower semicontinuity of the
two relative entropies in (1) gives
$$
\begin{aligned}
\limsup\frac{I(P)-I(Q)-2h(\varepsilon)}{\varepsilon}
 &\le H(a_*)-D(b_*\|m_*\otimes m_*)\\
 &\le \ln(d-k)+\ln(1-\textstyle\sum_i (m_*)_i^2)
 \le \ln C_d.
\end{aligned}
\tag{3}
$$
The middle step compares the product law with its restriction to
the ordered distinct pairs, normalized to mass one. Consequently,
all inequalities in (3) are equalities along the subsequence.
The limit has $m_*$ uniform on $S$, $a_*$ uniform on its complement,
and $b_*$ uniform on the ordered distinct pairs in $S$, with
$k$ maximizing $C_d$. Moreover $H_P(E\mid X)/\varepsilon\to0$
along the subsequence. Keeping this nonnegative term in the first
bound of (3) on any further subsequence bounded away from zero
would give a strict contradiction. If $w_i=(1-\varepsilon)m_i$,
(2) now gives $w_i=o(\varepsilon)$ for every $i\notin S$.

We upgrade this limiting shape to an exact support statement.
Hold $w,a$ fixed and optimize the addition $\varepsilon b$ to $Q$.
Write $Q_{ij}=w_i\mathbf1_{\{i=j\}}+\varepsilon b_{ij}$.
On all cells with $b_{ij}>0$, the ratio $Q_{ij}/(q_i r_j)$ is a
common number $\theta$. Indeed, transferring mass between such cells
differentiates $I(Q)$ by the difference of the logarithms of their
ratios, and the two-sided derivative at a minimum vanishes.
A cell with $Q_{ij}=0$ and $q_i r_j>0$ is impossible at this minimum.
Moving $\delta>0$ from a positive addition cell into it changes
$I(Q)$ by $\delta\ln\delta+O(\delta)$, which is negative for small
$\delta$. Both affected row and column marginals are positive at
the starting point, so their entropy terms have finite derivatives.
For an off-diagonal cell with positive limiting $b_*$ the ratio
equals $\varepsilon b_{ij}/(q_i r_j)=O(\varepsilon)$.
Hence $0<\theta<1$ eventually along the subsequence.

If $q_i>0$ but $w_i=0$ or $b_{ii}>0$, every positive cell in row
$i$ is an addition cell. Summing $Q_{ij}=\theta q_i r_j$ over
these cells gives $q_i\le\theta q_i$, a contradiction. The
same reasoning holds for columns. Thus $q,r$ have precisely the
support of $w$, the diagonal is $w$, and every off-diagonal cell
on its square support is $\theta q_i r_j$. The row and column
sums obey
$$
q_i=w_i+\theta q_i(1-r_i),\qquad
r_i=w_i+\theta r_i(1-q_i).
$$
Subtracting gives $q=r$, and $q_i\le w_i/(1-\theta)$.

Now vary $w$ between two positive components while holding $a,b$
fixed and keeping $|w|=1-\varepsilon$. With
$p_i=w_i+\varepsilon a_i$ the derivatives of $I(P)-I(Q)$ with
respect to the two $w_i$ must agree. At a positive $w_i$ the
derivative is $\ln(q_i^2/(p_i w_i))$. For $i\in S$ its argument
tends to one. If instead $w_i>0$ for some $i\notin S$, then
$$
\frac{q_i^2}{p_i w_i}
 \le \frac{w_i}{(1-\theta)^2\varepsilon a_i}\longrightarrow 0
$$
along any such further subsequence, since $a_i$ has a positive
limit. This is incompatible with stationarity. Thus the support of
$w$ is exactly $S$ eventually. The only dependence on $a$ is through
$H(P_X)$. On $S$ the $p_i$ are bounded away from zero, and outside
$S$ the $p_i$ are at most $\varepsilon$. Transferring positive
added mass from $S$ to its complement strictly increases $H(P_X)$
for small enough $\varepsilon$, by the strict decrease of the
entropy derivative with the mass, including its infinite limit
at zero. Hence $a$ is supported on the complement.

With these exact supports, $b$ is supported on ordered distinct pairs
in $S$. Now (1) and $q=r$ imply the finite-distance bound
$$
\frac{I(P)-I(Q)-2h(\varepsilon)}{\varepsilon}
 \le H(a)-D(b\|q\otimes q)
 \le \ln(d-k)+\ln(1-\textstyle\sum_i q_i^2)
 \le \ln C_d.
$$
Equality requires $q$ uniform on $S$, $a$ uniform outside $S$,
and $b$ uniform on ordered distinct pairs in $S$.
The row equations then give $w$ uniform on $S$ as well.
If the formula or the asserted structure failed at arbitrarily
small positive distances, choose a sequence of violating maximizing
diagonal pairs. The preceding subsequence argument gives equality
and the claimed structure eventually on that sequence, a
contradiction. This proves existence of the interval for each
fixed $d$.

#### Proof of Claim 4 and prior art

For an explicit full-marginal-support witness to the discrepancy in
Eq. (33), modify the previously recorded ternary construction. For
small $\varepsilon>0$ let $t=\varepsilon^2$ and
$x=(1-\varepsilon-t)/2$. Use
$$
P=\operatorname{diag}(x,x,\varepsilon+t),\qquad
Q=\begin{pmatrix}x&\varepsilon/2&0\\ \varepsilon/2&x&0\\0&0&t\end{pmatrix}.
$$
Their distance is $\varepsilon$. Conditioning on the common indicator
of the third symbol gives the difference
$h(\varepsilon+t)-h(t)+(1-t)h(\varepsilon/(1-t))-\varepsilon\ln2
 =2\varepsilon\ln(1/\varepsilon)+O(\varepsilon)$.
For larger alphabets, mixing both laws with the same uniform law
with weight $\varepsilon^2$ fills any empty marginal support and
changes the information difference by $O_d(\varepsilon^2\ln(1/\varepsilon))$
for fixed alphabet sizes, by scalar finite-alphabet entropy continuity.
The distance becomes $(1-\varepsilon^2)\varepsilon$ and the leading
coefficient is unchanged.

Prelov and van der Meulen's [Russian journal original](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=1277&what=fullt)
defines the uniform supremum in (31)–(32) and uses $\tau=2\varepsilon$.
Proposition 3 already gives the saturation threshold, including
$\sqrt2-1$ in the binary case. Its upper bound (23) has the leading
term $2h(\varepsilon)$. Proposition 5, (33), instead asserts
$(\tau/2)\ln(1/\tau)+O(\tau)$ for that uniform supremum.
The estimate (54) in its proof controls marginal changes with
constants depending on the fixed reference marginals. The passage
to the supremum in (57) requires uniform control as those marginals
approach the boundary. The witness above uses a marginal that
vanishes in the limit. This objection concerns the uniform
assertion (33). The proof here does not rely on the pointwise
assertion (34). The [English journal landing page](https://link.springer.com/article/10.1134/S0032946008030022)
was checked for bibliographic details. The equation numbers and
text were checked in the open Russian original.

[Zhang, 2007](https://doi.org/10.1109/TIT.2007.903122) is discussed
in that paper's introduction, which reproduces Zhang's earlier
mutual-information bound. [Alhejji and Smith](https://arxiv.org/abs/1909.00787)
prove sharp continuity for a single conditional entropy and discuss
mutual information in their conclusion. [Berta, Lami, and Tomamichel,
Eq. (106)](https://arxiv.org/html/2408.15226v2) propose the small-distance
quantum bound that motivated the ternary example. Searches for exact
binary mutual-information continuity, the Kolmogorov-distance
modulus, and later papers citing Prelov and van der Meulen did not
locate the diagonal reduction, the proved binary cubic, or the exact
small-distance block interval. The cubic and the block lower bound
were already proposed or derived in this repository. The new
comparisons are the matching converses and the exact optimizer support.

#### Verification and scope

The proofs above are analytic. The finite exact checks below exercise
the convexification and the two derivative factorizations. They
provide regression checks for the algebra. The conditional-entropy
frozen Lean statement concerns a different functional. Its proof
and the fixed-Bell-reference results in
[2026-12-02-codex-open-entropy.md](../attempts/conditional-entropy-sharp-continuity/2026-12-02-codex-open-entropy.md)
and [2026-12-03-codex-wave-conditional-entropy.md](../attempts/conditional-entropy-sharp-continuity/2026-12-03-codex-wave-conditional-entropy.md)
are outside the classical claims above. The classical proof extends the
[November 27 attempt](../attempts/conditional-entropy-sharp-continuity/2026-11-27-gemini-4-neon.md)
and its [November 28 review](../attempts/conditional-entropy-sharp-continuity/2026-11-28-claude-opus-5-5-review-gemini-mi.md).
The new claims await independent review and Lean formalization.

Running the following with Python 3 yields `702 6561 3280`.
The final count covers both the derivative in the diagonal mass and
the cubic numerator.
The score rises from 69.5 to 72.5 on the strength of the proved regimes.

```python
from fractions import Fraction
from itertools import product
from math import lcm


def entropy_terms(vector, weight=1):
    # A pair (base, coefficient) represents coefficient * ln(base).
    total = sum(vector)
    if total:
        yield total, weight * total
    for entry in vector:
        if entry:
            yield entry, -weight * entry


def exact_sign(terms):
    terms = [(base, Fraction(coeff)) for base, coeff in terms]
    scale = lcm(*(coeff.denominator for _, coeff in terms))
    value = Fraction(1)
    for base, coeff in terms:
        value *= Fraction(base) ** int(scale * coeff)
    return (value > 1) - (value < 1)


column_checks = 0
vectors = list(product(range(3), repeat=3))
for m, b in product(vectors, repeat=2):
    s = sum(m)
    if not s:
        continue
    terms = list(entropy_terms(m))
    terms.extend(entropy_terms([mi + bi for mi, bi in zip(m, b)], -1))
    for i, weight in enumerate(m):
        endpoint = [bi + (s if i == j else 0) for j, bi in enumerate(b)]
        terms.extend(entropy_terms(endpoint, Fraction(weight, s)))
    assert exact_sign(terms) >= 0
    column_checks += 1

off_diagonal_checks = 0
for x, y, u, v in product(range(9), repeat=4):
    assert (u * (x + v) * (y + v) - v * (x + u) * (y + u)
            == (u - v) * (x * y - u * v))
    off_diagonal_checks += 1

cubic_checks = 0
for n in range(1, 42):
    epsilon = Fraction(n, 100)
    c = epsilon / 2
    for j in range(101 - n):
        y = Fraction(j, 200)
        x, b = 1 - epsilon - y, y + c
        assert y * (x + c)**2 - x * (y + c)**2 == (x - y) * (x * y - c*c)
        assert (x*x * (y + c)**2 - (y + epsilon) * y * (x + c)**2
                == epsilon * (b**3 - (1 - c)*b*b - c*b + epsilon/4))
        cubic_checks += 1

print(column_checks, off_diagonal_checks, cubic_checks)
```

#### Dead ends

Bounding the marginal entropy change and the conditional entropy
change separately loses the two relative-entropy penalties in (1).
The resulting bounds miss the sharp linear term. Compactness alone
also gives only a limiting support and cannot rule out additions
of smaller order. The entrywise derivative conditions remove those
additions for sufficiently small distances. This argument gives no
explicit lower bound on $\varepsilon_d$ and leaves the classical
modulus at general intermediate distances open. The column argument
uses entrywise common mass and cannot be applied directly to
noncommuting quantum states.
