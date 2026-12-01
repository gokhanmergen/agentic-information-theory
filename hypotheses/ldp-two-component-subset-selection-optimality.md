---
id: ldp-two-component-subset-selection-optimality
title: "Two-Component Adjacent Subset-Selection Mixture Optimality and Phase Transitions in ε-LDP Minimax KL Estimation"
status: active-priority
kind: hypothesis
category: security-privacy
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 7
score_novelty: 7
score_falsifiability: 9
score_tractability: 8
score_evidence: 7
related_problems: [ldp-minimax-kl-sharp, minimax-kl-large-alphabet, covert-communication-second-order]
tags: [local-differential-privacy, minimax-risk, kl-divergence, subset-selection, phase-transition, f-divergence]
summary: "Hypothesizes that the exact asymptotically minimax-optimal ε-LDP channel for discrete distribution estimation under KL (and strictly convex f-divergence) loss is always attained within the convex hull of at most two adjacent Subset-Selection layers θ Q_s ⊕ (1−θ) Q_{s+1}, producing an alternating phase diagram of pure-layer intervals separated by strict mixture windows."
---

## Core Statement

Consider estimating an unknown discrete probability distribution $P \in \Delta_k$ on $[k] = \{1, \dots, k\}$ ($k \ge 2$) from $n$ i.i.d. samples $X_1, \dots, X_n \sim P$ passed through a non-interactive **$\varepsilon$-locally differentially private ($\varepsilon$-LDP)** channel $Q : [k] \to \mathcal{Y}$, satisfying $Q(y \mid x) \le e^\varepsilon Q(y \mid x')$ for all $x, x' \in [k]$ and $y \in \mathcal{Y}$. Let $\mathcal{Q}_\varepsilon(k)$ be the set of all such channels, and define the minimax expected Kullback–Leibler (KL) risk (in nats):
$$
R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon) \;:=\; \inf_{Q \in \mathcal{Q}_\varepsilon(k)} \inf_{\hat{P}} \sup_{P \in \Delta_k} \mathbb{E}_{Y^n \sim (QP)^{\otimes n}}\!\bigl[D_{\mathrm{KL}}(P \mathbin{\|} \hat{P}(Y^n))\bigr].
$$
Because privacy noise prevents zero-probability symbols from having vanishing output density, $R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon)$ decays as $\Theta(n^{-1/2})$ rather than $\Theta(n^{-1})$, with asymptotic leading constant governed by the boundary Gaussian shift experiment with generalized-KL loss $\varphi(u, v) := u\ln(u/v) - u + v$:
$$
C_{\mathrm{KL}}(Q) \;:=\; \sup_{P_0 \in \partial\Delta_k} V\!\bigl(C_{Z(P_0)}(Q, P_0)\bigr),
\qquad
V(\Sigma) \;:=\; \inf_{\hat{v}} \sup_{u \in \mathbb{R}_+^{|Z|}} \mathbb{E}_{X \sim \mathcal{N}(u, \Sigma)}\!\left[\sum_{a \in Z} \varphi(u_a, \hat{v}_a(X))\right],
$$
where $Z(P_0) := \{a \in [k] : P_0(a) = 0\}$ and $C_Z(Q, P_0) := (M_{P_0}(Q)^{-1})_{ZZ}$ is the principal submatrix of the inverse Fisher matrix $M_{P_0}(Q) := \sum_y \frac{Q_y Q_y^\top}{Q_y^\top P_0}$.

For each $s \in \{1, \dots, k-1\}$, let $Q_s \in \mathcal{Q}_\varepsilon(k)$ denote the symmetric **$s$-Subset Selection (SS)** mechanism outputting $S \in \binom{[k]}{s}$ with
$$
Q_s(S \mid x) \;=\; \frac{e^\varepsilon \mathbf{1}_{x \in S} + \mathbf{1}_{x \notin S}}{\binom{k-1}{s-1} e^\varepsilon + \binom{k-1}{s}},
$$
and for $\theta \in [0, 1]$ let $\theta Q_s \oplus (1-\theta) Q_{s+1}$ denote the direct-sum channel that runs $Q_s$ with probability $\theta$ and $Q_{s+1}$ with probability $1-\theta$ (revealing which layer was selected).

**Hypothesis (Two-Component Adjacent Subset-Selection Optimality & Phase-Transition Law):**
1. *(Two-component adjacent sufficiency for KL loss)* For every alphabet size $k \ge 2$ and every privacy budget $\varepsilon > 0$, the exact asymptotic minimax $\varepsilon$-LDP KL risk constant $C_{\mathrm{KL}}^*(k, \varepsilon) := \lim_{n \to \infty} \sqrt{n}\,R_{\mathrm{KL}}^{\mathrm{LDP}}(k, n, \varepsilon)$ equals $\inf_{Q \in \mathcal{Q}_\varepsilon(k)} C_{\mathrm{KL}}(Q)$ and is **attained within the convex hull of at most two adjacent Subset-Selection layers**:
   $$
   C_{\mathrm{KL}}^*(k, \varepsilon) \;=\; \min_{1 \le s \le \lfloor k/2 \rfloor} \min_{\theta \in [0, 1]} C_{\mathrm{KL}}\!\bigl(\theta\, Q_s \oplus (1-\theta)\, Q_{s+1}\bigr)
   $$
   (with the convention that for $k \in \{2, 3\}$, pure Randomized Response $Q_1$ is uniquely optimal for all $\varepsilon > 0$, and for $s = \lfloor k/2 \rfloor$ at even $k$, $Q_{s+1}$ is omitted).
2. *(Alternating pure/mixture phase diagram)* For every $k \ge 4$, the privacy half-line $\varepsilon \in (0, \infty)$ partitions into alternating **pure-layer intervals** (where $\theta \in \{0, 1\}$ and a single pure $Q_s$ is optimal) separated by **nonempty open two-component mixture windows** $(\varepsilon_{s, L}(k), \varepsilon_{s, R}(k))$ containing each adjacent-layer crossover point $\varepsilon_s^*(k)$ (defined by $C_{\mathrm{KL}}(Q_s) = C_{\mathrm{KL}}(Q_{s+1})$), on which the unique optimal $S_k$-symmetric mechanism satisfies $\theta^*(\varepsilon) \in (0, 1)$ strictly.
3. *(Exclusion of $\ge 3$-layer and non-SS improvements; extension to $f$-divergences)* No convex combination of three or more Subset-Selection layers, no non-adjacent pair $\theta Q_s \oplus (1-\theta) Q_{s'}$ ($|s - s'| \ge 2$), and no non-symmetric/non-staircase $\varepsilon$-LDP channel strictly improves on the two-component adjacent family. Furthermore, the same two-component adjacent Subset-Selection sufficiency holds for every strictly convex $f$-divergence loss $D_f(P \mathbin{\|} \hat{P})$ whose asymptotic minimax risk is governed by an $S_k$-invariant functional of the Fisher information matrix (including Hellinger, $\chi^2$, and Rényi $\alpha$-divergences with $\alpha \in (0, 2]$).

## Why This Matters to the Field

In locally differentially private distribution estimation, Subset Selection ($Q_s$, Ye–Barg 2018) is widely regarded as the canonical optimal mechanism — provably achieving exact asymptotic optimality for $\ell_2^2$ risk in key regimes and order-optimal rates for $\ell_1$ risk. Recent boundary-Gaussian minimax computations revealed a genuine surprise for KL divergence loss: at $k \ge 4$ near the crossover budgets $\varepsilon_s^*(k)$, direct-sum mixtures $\theta Q_s \oplus (1-\theta) Q_{s+1}$ *strictly outperform every pure Subset-Selection mechanism*, refuting exact $(1+o(1))$-minimaxity of pure Subset Selection!

This hypothesis replaces the refuted "pure SS optimality" picture with a crisp, structural **two-component sufficiency and phase-transition law**: it explains *why* pure SS fails near crossovers (strict convexity of the vertex local risk $\sqrt{\mathrm{diag}(\Sigma)}\,W_{k-1}(\rho)$ as a function of the tangent Fisher parameters $(\alpha, \beta)$) while predicting that optimal $\varepsilon$-LDP privatization never needs more than two adjacent subset sizes. Proving it would resolve the exact optimal mechanism structure for $\varepsilon$-LDP distribution estimation under KL and general $f$-divergences; refuting it (e.g., via a strict 3-layer optimum or a face-dominance breakdown) would uncover an even richer geometry of the $\varepsilon$-LDP polytope.

## Intuition & Supporting Evidence

1. **Extreme-point reduction via $S_k$-symmetrization:** By Kairouz–Oh–Viswanath (2016), every extreme ray of the $\varepsilon$-LDP channel cone has binary-ratio entries $\{1, e^\varepsilon\}$. Direct-sum symmetrization $\bar{Q} := \frac{1}{k!}\bigoplus_{\pi \in S_k} Q^\pi$ maps any single binary column of Hamming weight $s$ directly onto $Q_s$. Hence, provided the minimax risk functional $Q \mapsto C_{\mathrm{KL}}(Q)$ is convex under direct-sum mixing (which holds whenever $I \mapsto V((I^{-1})_{ZZ})$ is convex in the Fisher matrix $I$), the global optimum over all of $\mathcal{Q}_\varepsilon(k)$ must lie in the $(k-1)$-simplex of layer mixtures $\bigoplus_{s=1}^{k-1} \lambda_s Q_s$.
2. **Two-parameter Carathéodory geometry at vertices:** At any vertex $P_0 = e_i$ of $\Delta_k$, the tangent Fisher matrix of any $S_k$-symmetric layer mixture $Q = \bigoplus_s \lambda_s Q_s$ lies in the **two-dimensional** exchangeable cone $I(Q) = \alpha(Q) I_d + \beta(Q) J_d$ ($d = k-1$), where $(\alpha(Q), \beta(Q)) = \sum_s \lambda_s (\alpha_s, \beta_s)$ is a convex combination of the discrete curve $\{(\alpha_s, \beta_s)\}_{s=1}^{k-1} \subset \mathbb{R}^2$. By Carathéodory's theorem on the Pareto frontier of a 2D convex hull, whenever vertex risk dominates all higher-support boundary faces, every Pareto-optimal $(\alpha, \beta)$ is attained by a convex combination of **at most two** points on the lower convex envelope of $\{(\alpha_s, \beta_s)\}$ — and the unimodal concavity of $(\alpha_s, \beta_s)$ in $s$ forces those two points to be adjacent layers $\{s, s+1\}$!
3. **Converged boundary-Gaussian numerics for $k = 2, \dots, 6$:**
   - $k = 2$: pure binary RR ($Q_1$) is universally Blackwell-optimal (Kairouz–Oh–Viswanath 2016).
   - $k = 3$: $C_{\mathrm{KL}}(Q_1) < C_{\mathrm{KL}}(Q_2)$ across all $e^\varepsilon \in [1.01, 30]$; pure $Q_1$ is optimal everywhere.
   - $k = 4$: $Q_1$ and $Q_2$ cross at $e^{\varepsilon_1^*} \approx 1.6379$ ($\varepsilon_1^* \approx 0.4934$), with a strict mixture window $e^\varepsilon \in (1.61, 1.69)$ and peak relative gain $0.178\%$ at $0.528 Q_1 \oplus 0.472 Q_2$ (directly verified without interpolation at $e^\varepsilon = 1.64$ with Gauss–Hermite order $G = 24$ to $4\times 10^{-7}$ accuracy).
   - $k = 5$: crossover at $e^{\varepsilon_1^*} \approx 2.6942$ ($\varepsilon_1^* \approx 0.9911$), peak gain $0.250\%$ at $0.543 Q_1 \oplus 0.457 Q_2$; full-simplex optimization over $\Delta_4$ returns only $\{Q_1, Q_2\}$.
   - $k = 6$: crossovers at $e^{\varepsilon_1^*} \approx 4.3864$ (gain $0.281\%$, $0.548 Q_1 \oplus 0.452 Q_2$) and $e^{\varepsilon_2^*} \approx 1.351$ (gain $\approx 0.008\%$, $0.514 Q_2 \oplus 0.486 Q_3$).
   - Face-dominance checks at $k = 4, 5$ show all positive-support boundary faces achieve at most $0.686$–$0.793$ of the vertex risk.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Non-Convexity of the 2D Pareto Frontier / Non-Adjacent Pair Test at $k \in \{6, 7, 8, 10\}$):** Compute the exact vertex Fisher coordinates $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ for all $s = 1, \dots, k-1$ across $k \in \{6, 7, 8, 10\}$ and $e^\varepsilon \in (1, 50]$. Check explicitly whether the upper/Pareto boundary of $\mathrm{conv}\{(\alpha_s, \beta_s)\}_{s=1}^{k-1}$ in the Loewner/risk direction ever contains a **non-adjacent edge** connecting $s$ and $s + 2$ (skipping $s + 1$), or whether the boundary Gaussian risk $\sqrt{\mathrm{diag}}\,W_{k-1}(\rho)$ is minimized on the full simplex $\Delta_{k-1}$ by a strictly **3-component** mixture $\lambda_{s_1} Q_{s_1} \oplus \lambda_{s_2} Q_{s_2} \oplus \lambda_{s_3} Q_{s_3}$. Either finding immediately refutes Part 1 & Part 3.
2. **Test 2 (Face-Dominance Breakdown Test at Large $k$ or Small $\varepsilon$):** Because Carathéodory's 2D reduction relies on *vertices* ($|Z| = k-1$) dominating all higher-support faces ($|Z| = k - r$, $r \ge 2$) of $\partial\Delta_k$, check the face-to-vertex ratio $\max_{2 \le r \le k-1} \frac{\sqrt{\mathrm{diag}_r}\,W_{k-r}(\rho_r)}{\sqrt{\mathrm{diag}_1}\,W_{k-1}(\rho_1)}$ for $k \in \{6, 8, 12, 20\}$ across $\varepsilon \in [0.05, 5]$ (using the tight bounds $d V_1 \sqrt{1 + (d-1)\rho} \le W_d(\rho) \le d V_1$). If a non-vertex face ($r \ge 2$) ever beats vertices at some $(k, \varepsilon)$, then the local optimization becomes a multi-face minimax problem ($\max_r \Phi_r(\lambda)$), which can require $\ge 3$ active SS layers to equalize multiple active faces — falsifying Part 1!
3. **Test 3 (Convexity Check of $I \mapsto V((I^{-1})_{ZZ})$ for Non-Symmetric Channels at $k = 4$):** Test whether $V(\Sigma)$ is convex as a function of the precision matrix $I = \Sigma^{-1}$ on general (non-exchangeable) $3\times 3$ positive-definite matrices $\Sigma$. If there exist two non-exchangeable $3\times 3$ Fisher matrices $I_1, I_2$ (coming from a non-$S_4$-symmetric $\varepsilon$-LDP channel and a permutation of it) with $V(((I_1+I_2)/2)^{-1}) > \frac{1}{2}V(I_1^{-1}) + \frac{1}{2}V(I_2^{-1})$ — or an explicit non-symmetric $\varepsilon$-LDP channel $Q$ beating $\min_\theta C_{\mathrm{KL}}(\theta Q_1 \oplus (1-\theta) Q_2)$ at $k = 4, e^\varepsilon = 1.64$ — then symmetrization optimality fails and Part 1 & Part 3 are falsified.

## Promising Attack Avenues

- **Prove rigorous Le Cam achievability for boundary KL risk:** Complete the upper-bound half $\limsup_{n\to\infty} \sqrt{n}\,R_{\mathrm{KL}}(Q) \le C_{\mathrm{KL}}(Q)$ for fixed $\varepsilon$-LDP channels (using local asymptotic normality near $\partial\Delta_k$ plus an adaptive boundary-shrunk Bayes estimator) to place $C_{\mathrm{KL}}(Q)$ on fully rigorous footing.
- **Prove vertex dominance and Pareto-hull adjacency analytically:** Compute closed-form expressions for $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ of $Q_s$ and verify analytically whether the curve $s \mapsto (\alpha_s, \beta_s)$ is strictly convex/concave in $s$ (which would rigorously establish that every extreme edge of $\mathrm{conv}\{(\alpha_s, \beta_s)\}$ connects adjacent indices $s, s+1$!).
- **Exact characterization for $\chi^2$ and Hellinger $f$-divergences:** Unlike KL (where $V(\Sigma)$ has no closed form), $\chi^2$ and squared-Hellinger losses yield explicit algebraic or trace-form local risks on the interior/boundary — making them ideal toy regimes for proving the exact two-component adjacent-SS theorem first!

## Related Literature

- **J. C. Duchi, M. I. Jordan, and M. J. Wainwright**, *Proc. 54th IEEE FOCS*, 429–438 (2013); *J. Amer. Statist. Assoc.* **113**(521), 182–201 (2018): initiated minimax statistical theory under $\varepsilon$-LDP.
- **P. Kairouz, S. Oh, and P. Viswanath**, "Extremal mechanisms for local differential privacy," *J. Mach. Learn. Res.* **17**(17), 1–51 (2016): proved binary-ratio extreme-point characterization of $\mathcal{Q}_\varepsilon(k)$ and universal optimality of binary RR for $k = 2$.
- **M. Ye and A. Barg**, "Optimal schemes for discrete distribution estimation under locally differential privacy," *IEEE Trans. Inf. Theory* **64**(8), 5662–5676 (2018): introduced Subset Selection $Q_s$ and proved exact asymptotic optimality under $\ell_2^2$ risk in specific regimes; did not study KL boundary experiments or two-layer direct-sum mixtures.
- **T. Wang, J. Blocki, N. Li, and S. Jha**, *USENIX Security* (2017); **J. Acharya, Z. Sun, and H. Zhang**, *AISTATS* (2019); **J. Sima et al.**, *AISTATS* (2024): analyzed variance tradeoffs, Hadamard response, and online KL risk under LDP, without establishing the two-component mixture phase diagram.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `8`, falsifiability `9`, tractability `8`, evidence `6`. Grounded in the boundary Gaussian shift experiment reduction and converged $k = 2, \dots, 6$ crossover computations.
- **2026-12-01 (`adversarial-review-1`):** Stress-tested vertex Pareto geometry, face dominance, and the $f$-divergence extension in Python; promoted to `active-priority` (`75.5`: impact `7`, novelty `7`, falsifiability `9`, tractability `8`, evidence `7`). **Kill-switch Test 1 (PASSED cleanly):** Verified the exact vertex Fisher coordinates $(\alpha_s(\varepsilon), \beta_s(\varepsilon))$ to $10^{-15}$ and scanned the upper-right Pareto frontier of $\operatorname{conv}\{(\alpha_s, \beta_s)\}_{s=1}^{k-1}$ exhaustively across all $k \in \{4, \dots, 30\}$ and 40 values of $e^\varepsilon \in [1.01, 100]$ — **0 non-adjacent Pareto edges found** (every frontier edge strictly connects adjacent layers $\{s, s+1\}$, noting that for odd $k$ the pair $\{ \lfloor k/2 \rfloor, \lfloor k/2 \rfloor + 1\}$ is active at small $\varepsilon$, which is covered by Eq. (43)). **Kill-switch Test 2 (subtlety flagged):** For *sub-optimal* layers $s$ at large $e^\varepsilon$ (e.g., $k=6, e^\varepsilon=50, s=3, r=4$), we found **29 rigorous hits** where a positive-support face ($r \ge 2$) strictly beats vertices (lower-bound ratio $1.132$–$1.275$). At the *optimal* layer $s^*$, the rigorous lower bound stays $\le 0.608$ across $k \in \{6, 8, 12, 20\}$, but the loose upper bound grows to $4.13$ at $k=20$, so exact face dominance at large $k$ remains unverified. **Part 3 caveat:** The general $f$-divergence claim needs domain tightening — reverse $\chi^2$ and Rényi $\alpha > 1$ diverge on $\partial\Delta_k$, while interior $O(1/n)$ regimes at $U_k$ have 1D scalar Fisher info (pure $Q_{s^*}$ optimal with no mixture windows). **#1 priority next test:** Evaluate exact $W_d(\rho)$ (via Gauss–Hermite quadrature) on $k \in \{8, 12\}$ at $s^*$ to settle Test 2 face dominance, and run Test 3 (non-exchangeable $3\times 3$ precision-matrix convexity of $I \mapsto V(I^{-1})$).
