---
id: sharp-mi-continuity-block-extremizer-law
title: "Two-Parameter Block-Extremizer Law for Classical Mutual Information Continuity and the Two-Qubit BLT Phase Transition"
status: unclear-priority
kind: hypothesis
category: statistical-info-theory
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 7
score_novelty: 7
score_falsifiability: 9
score_tractability: 8
score_evidence: 3
related_problems: [conditional-entropy-sharp-continuity, distributed-hypothesis-testing-exponent, nonparametric-holder-kl-risk-log-gap]
tags: [mutual-information, continuity-bounds, quantum-mutual-information, block-extremizers, phase-transition, trace-distance]
summary: "Hypothesizes that the exact classical mutual-information continuity modulus M_d(ε) is always attained on an explicit two-parameter block mixture of maximally correlated and off-diagonal blocks (unifying d=2, d≥3 small-ε, and exact saturation), and that for two qubits the Berta–Lami–Tomamichel bound h(ε) + ε log₂ 3 holds sharply up to a sharp phase transition ε₂ ∈ (0.2, 0.6908)."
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
