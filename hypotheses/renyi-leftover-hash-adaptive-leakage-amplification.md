---
id: renyi-leftover-hash-adaptive-leakage-amplification
title: "Sharp Rényi-Entropy Leftover Hash Amplification Under Adaptive Bounded-Storage Leakage"
status: unclear-priority
kind: hypothesis
category: security-privacy
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 7
score_novelty: 4
score_falsifiability: 8
score_tractability: 8
score_evidence: 3
related_problems: [secret-key-capacity-public-discussion, secret-sharing-optimal-info-ratio, intrinsic-vs-secret-key-gap]
tags: [leftover-hash-lemma, renyi-entropy, privacy-amplification, fuzzy-extractors, adaptive-leakage, cryptography]
summary: "Hypothesizes a sharp centered L_α Leftover Hash inequality for pairwise-independent hashing at Rényi orders α ∈ (1, 2], yielding an exact unified tradeoff m ≤ ((α−1)/α)k + (1/α)ℓ − log₂(1/ε) for adaptive seed-dependent ℓ-bit bounded-storage leakage that matches the unconditional planted-subset converse and simultaneously interpolates classical TV privacy amplification and unpredictability extraction."
---

## Core Statement

Let $\mathcal{X} = \{0, 1\}^n$ and let $X \sim P_X$ be a discrete random variable whose order-$\alpha$ Rényi entropy satisfies
$$
H_\alpha(X) \;:=\; \frac{1}{1 - \alpha}\log_2\!\left(\sum_{x \in \mathcal{X}} P_X(x)^\alpha\right) \;\ge\; k, \qquad \alpha \in (1, 2].
$$
Let $\mathrm{Ext} : \{0, 1\}^n \times \{0, 1\}^d \to \{0, 1\}^m$ be a seeded extractor (writing $h_S(x) := \mathrm{Ext}(x, S)$ for uniform public seed $S \sim U_d$), and let $P_{Y_s} \in \Delta(\{0, 1\}^m)$ denote the induced output distribution of $Y_s := h_s(X)$ for a fixed seed $s \in \{0, 1\}^d$, with $U_m$ the uniform distribution on $\{0, 1\}^m$.

In the **adaptive bounded-storage leakage model** (seed-dependent leakage of $\ell \in \{0, 1, \dots, m - 1\}$ bits), an unbounded adversary first observes the public seed $S$ and then computes an arbitrary $\ell$-bit leakage $L = f(X, S) \in \{0, 1\}^\ell$. Measure the remaining unpredictability of $Y = h_S(X)$ given $(S, L)$ by the **worst-case adaptive guessing probability** (equivalently, worst-case conditional average min-entropy $\widetilde{H}_\infty(h_S(X) \mid S, f(X, S))$):
$$
P_{\mathrm{guess}}^{\mathrm{adapt}}(\mathrm{Ext}; X, \ell) \;:=\; \sup_{f : \mathcal{X} \times \{0, 1\}^d \to \{0, 1\}^\ell} 2^{-\widetilde{H}_\infty(h_S(X) \mid S, f(X, S))} \;=\; \mathbb{E}_S\!\left[\sum_{j=1}^{2^\ell} p_{(j)}(S)\right],
$$
where $p_{(1)}(s) \ge p_{(2)}(s) \ge \dots \ge p_{(2^m)}(s)$ are the sorted probability masses of $P_{Y_s}$ (the equality holds identically by choosing $f(x, s)$ to index the $2^\ell$ heaviest images of $h_s$). Call $\mathrm{Ext}$ **$(\alpha, k, \ell, \varepsilon)$-adaptive-leakage-resilient** if for every source $X$ with $H_\alpha(X) \ge k$,
$$
P_{\mathrm{guess}}^{\mathrm{adapt}}(\mathrm{Ext}; X, \ell) \;\le\; (1 + \varepsilon)\, 2^{\ell - m}
\qquad\Longleftrightarrow\qquad
\inf_{f : \mathcal{X} \times \{0, 1\}^d \to \{0, 1\}^\ell} \widetilde{H}_\infty\bigl(h_S(X) \mid S, f(X, S)\bigr) \;\ge\; m - \ell - \log_2(1 + \varepsilon).
$$

**Hypothesis (Sharp Rényi-$\alpha$ Centered Leftover Hash & Adaptive-Leakage Tradeoff):**
1. *(Centered $L_\alpha$ Leftover Hash Inequality)* For every $\alpha \in (1, 2]$, every output length $m \ge 1$, every distribution $P_X$ on $\mathcal{X}$, and every **pairwise-independent (strongly universal$_2$)** hash family $\{h_S : \mathcal{X} \to \{0, 1\}^m\}$,
   $$
   \mathbb{E}_S\!\left[\|P_{h_S(X)} - U_m\|_\alpha^\alpha\right] \;\le\; \kappa_\alpha \cdot 2^{-(\alpha - 1) H_\alpha(X)},
   $$
   where $\kappa_\alpha := \sup_{M \ge 2} \bigl[(1 - M^{-1})^\alpha + (M - 1) M^{-\alpha}\bigr] \in [1, 2]$ (attaining $\kappa_2 = 1$ at $\alpha = 2$ and $\kappa_\alpha \to 2$ as $\alpha \to 1^+$).
2. *(Exact Optimal Adaptive-Leakage Extraction Tradeoff)* By Hölder's inequality applied to Part 1, pairwise-independent hashing is $(\alpha, k, \ell, \varepsilon)$-adaptive-leakage-resilient whenever
   $$
   m \;\le\; \frac{\alpha - 1}{\alpha}\, k \;+\; \frac{1}{\alpha}\,\ell \;-\; \log_2\!\left(\frac{\kappa_\alpha^{1/\alpha}}{\varepsilon}\right),
   $$
   and this tradeoff is **information-theoretically tight up to an $O(1)$ additive constant** over *all* seeded extractors (even with unbounded seed length $d$): specifically, for every $\mathrm{Ext}$ and every $\ell \in [0, m - 1]$ with $2^{\ell - m} \le \frac{1}{2}$ and $\varepsilon \in (2^{-\ell}, 1/2)$, the planted-subset source $X = q\, U_A + (1 - q)\, U_n$ ($|A| = 2^\ell$, $q = 2^{-\frac{\alpha - 1}{\alpha}(k - \ell)}$) forces
   $$
   m \;\le\; \frac{\alpha - 1}{\alpha}\, k \;+\; \frac{1}{\alpha}\,\ell \;-\; \log_2\!\left(\frac{1}{\varepsilon}\right) + O(1).
   $$
   Furthermore, the same tradeoff holds in the presence of classical side information $E$ upon replacing $H_\alpha(X)$ with the **Arimoto conditional Rényi entropy** $H_\alpha^{\mathrm{A}}(X \mid E) := \frac{\alpha}{1 - \alpha}\log_2 \sum_e P_E(e) \bigl(\sum_x P_{X|E}(x|e)^\alpha\bigr)^{1/\alpha}$.
3. *(Optimal Short-Seed Scaling for $\alpha \in (1, 2]$)* Among all $(\alpha, k, \ell, \varepsilon)$-adaptive-leakage-resilient extractors achieving $m = \frac{\alpha - 1}{\alpha} k + \frac{1}{\alpha}\ell - \log_2(1/\varepsilon) - O(1)$ for $k \le n - 2$ and $\ell \le m - 1$, the minimum seed length $d^*(\alpha, n, k, \ell, \varepsilon)$ satisfies
   $$
   d^*(\alpha, n, k, \ell, \varepsilon) \;=\; \log_2(n - k) + \frac{\alpha}{\alpha - 1}\log_2\!\left(\frac{1}{\varepsilon}\right) + O\!\left(\log\log(1/\varepsilon) + \frac{1}{\alpha - 1}\right),
   $$
   smoothly extending the Radhakrishnan–Ta-Shma (2000) seed-length bound $\log_2(n - k) + 2\log_2(1/\varepsilon)$ from $\alpha = 2$ to all $\alpha \in (1, 2]$.

## Why This Matters to the Field

Privacy amplification and fuzzy extractors sit at the core of information-theoretic cryptography (`secret-key-capacity-public-discussion`, `secret-sharing-optimal-info-ratio`, `intrinsic-vs-secret-key-gap`). Classical Leftover Hash Lemma (LHL) bounds suffer two well-known structural bottlenecks:
1. **Rényi-order gap:** In finite-blocklength secret-key distillation and biometric fuzzy extractors, the source's Rényi entropy $H_\alpha(X)$ at $\alpha \in (1, 2)$ can be dramatically larger than its collision entropy $H_2(X)$ or min-entropy $H_\infty(X)$. While Hayashi (2011) and Dupuis (2023) bounded the *uncentered* Rényi divergence $D_\alpha(P_{h_S(X), S} \| U_m \times P_S)$ for universal$_2$ hashing, applying $D_\alpha$ directly to adaptive leakage loses an exponential factor $2^{(m-\ell)/\alpha}$, and uncentered $\sum_y p_y^\alpha - M^{1-\alpha}$ **cannot** bound the centered norm $\|P - U_m\|_\alpha^\alpha$ for $\alpha < 2$ because small fluctuations $\delta$ contribute $\delta^\alpha \gg \delta^2$!
2. **Adaptive leakage gap:** Real-world leakage-resilient key derivation and bounded-storage cryptography face adversaries whose $\ell$-bit leakage $L = f(X, S)$ adapts to the public seed/helper string $S$ (Barak et al. 2011; Dodis–Pietrzak–Wichs 2014).

The formula $m \le \frac{\alpha - 1}{\alpha} k + \frac{1}{\alpha}\ell - \log_2(1/\varepsilon)$ unifies two previously separate regimes in a single sharp law:
- Setting $\ell = 0$ recovers the exact unpredictability / min-entropy extraction ceiling $m \le \frac{\alpha - 1}{\alpha} k - \log_2(1/\varepsilon)$ (giving $\frac{1}{2} H_2(X)$ at $\alpha = 2$).
- Setting $\ell = m - 1$ solves $m(1 - \frac{1}{\alpha}) = \frac{\alpha - 1}{\alpha} k - \frac{1}{\alpha} - \log_2(1/\varepsilon) \iff m = k - \frac{\alpha}{\alpha - 1}\log_2(1/\varepsilon) - \frac{1}{\alpha - 1}$, recovering the **exact** Hayashi–Dupuis Rényi LHL entropy loss $\frac{\alpha}{\alpha - 1}\log_2(1/\varepsilon)$!

## Intuition & Supporting Evidence

1. **Exact verification at $\alpha = 2$:** For $\alpha = 2$, $\|P_{Y_s} - U_m\|_2^2 = \sum_y P_{Y_s}(y)^2 - 2^{-m}$. Pairwise independence gives $\mathbb{E}_S\sum_y P_{Y_s}(y)^2 \le 2^{-H_2(X)} + 2^{-m}$, so $\mathbb{E}_S\|P_{Y_s} - U_m\|_2^2 \le 2^{-H_2(X)}$ holds with exact constant $\kappa_2 = 1$. By Cauchy–Schwarz, $\sum_{j=1}^{2^\ell}(p_{(j)}(s) - 2^{-m}) \le 2^{\ell/2}\|P_{Y_s} - U_m\|_2$, immediately proving Part 2 at $\alpha = 2$ with $m \le \frac{1}{2} k + \frac{1}{2}\ell - \log_2(1/\varepsilon)$.
2. **Exact matching converse for all $\alpha \in (1, 2]$:** Take $A \subset \{0, 1\}^n$ with $|A| = 2^\ell$ and $X = q\, U_A + (1 - q)\, U_n$ where $q = 2^{-\frac{\alpha - 1}{\alpha}(k - \ell)}$ (assuming $n \gg k$). Then $\sum_x P_X(x)^\alpha \approx 2^\ell (q / 2^\ell)^\alpha = q^\alpha 2^{-(\alpha - 1)\ell} = 2^{-(\alpha - 1)k}$, so $H_\alpha(X) \approx k$. For *every* seed $s$ and *every* function $h_s$, the image $h_s(A)$ has size at most $2^\ell$, so the adaptive adversary setting $A(s) \supseteq h_s(A)$ captures mass at least $q + (1 - q) 2^{\ell - m} \approx 2^{\ell - m} + 2^{-\frac{\alpha - 1}{\alpha}(k - \ell)}$. Requiring this excess to be $\le \varepsilon \cdot 2^{\ell - m}$ forces $m \le \frac{\alpha - 1}{\alpha} k + \frac{1}{\alpha}\ell - \log_2(1/\varepsilon)$ unconditionally!
3. **Why Part 1 is non-trivial for $\alpha \in (1, 2)$ yet passes all canonical stress regimes:**
   - *Point-mass source ($k = 0$):* $P_X = \delta_{x_0}$ gives $\|P_{Y_s} - U_m\|_\alpha^\alpha = (1 - 2^{-m})^\alpha + (2^m - 1)2^{-\alpha m} \le \kappa_\alpha = \kappa_\alpha \cdot 2^{-(\alpha - 1)\cdot 0}$. (Note that for $m = 2, \alpha = 1.5$, this equals $1.0245 > 1$, proving $\kappa_\alpha > 1$ is necessary!)
   - *Flat $k$-source ($K = 2^k \gg M = 2^m$):* For a random function $h_S$, bin fluctuations have size $\delta \sim \sqrt{M/K}$, giving $\|P_{Y_s} - U_m\|_\alpha^\alpha \sim M^{1-\alpha} (M/K)^{\alpha/2} = 2^{m(1 - \alpha/2) - \frac{\alpha}{2} k} \le 2^{-(\alpha - 1)k}$ for all $m \le k$ (since $\alpha \le 2 \implies 1 - \alpha/2 \ge 0$).
   - *Flat $k$-source with $m > k$:* $K$ bins have mass $1/K$ and $M - K$ have mass $0$, yielding $\|P_{Y_s} - U_m\|_\alpha^\alpha \approx K^{1-\alpha} = 2^{-(\alpha - 1)k}$.
   - *Two-point check ($m = 2, \alpha = 1.5$, $X = U_{\{0,1\}}$):* Exact expectation under pairwise-independent hashing is $\frac{1}{4}(1.0245) + \frac{3}{4}(0.500) = 0.6311 < 0.7071 = 2^{-0.5}$.
   - *Non-reduction to Hayashi (2011):* Around $U_m$, $\|P - U_m\|_\alpha^\alpha = \Theta(\delta^\alpha M^{1-\alpha}) \gg \Theta(\delta^2 M^{1-\alpha}) = \sum_y P(y)^\alpha - M^{1-\alpha}$, so Part 1 **cannot** be deduced from Hayashi's uncentered $\alpha$-moment inequality $\mathbb{E}_S\sum_y P_{Y_s}(y)^\alpha \le 2^{-(\alpha-1)H_\alpha(X)} + 2^{-(\alpha-1)m}$.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Direct Numerical Maximization of the Centered $L_\alpha$ Ratio Over $\Delta_{2^n}$):** Fix affine pairwise-independent hashing $h_{a,b}(x) = (ax + b)_{\text{top } m}$ over $\mathbb{F}_{2^n}$ for $n \in \{4, 5, 6\}$, $m \in \{1, 2, 3, 4\}$, and $\alpha \in \{1.05, 1.2, 1.5, 1.8\}$. Maximize the ratio
   $$
   R_\alpha(P_X) \;:=\; \frac{\mathbb{E}_{a, b}\!\left[\|P_{h_{a,b}(X)} - U_m\|_\alpha^\alpha\right]}{2^{-(\alpha - 1) H_\alpha(X)}}
   $$
   over arbitrary distributions $P_X \in \Delta_{2^n}$ (seeding with Dirac mixtures, power-law tails, flat subsets, and random Dirichlet priors via projected L-BFGS / mirror ascent). Any $P_X$ achieving $R_\alpha(P_X) > \kappa_\alpha$ falsifies the sharp constant in Part 1; growth of $\sup_{P_X} R_\alpha(P_X)$ with $n$ or $m$ refutes Part 1 completely!
2. **Test 2 (Adversarial Minimal Pairwise-Independent Family vs. $3$-Wise Independence Check):** Construct a *non-affine*, minimal-size pairwise-independent family (e.g., an $\mathrm{OA}(2, 2^n, 2^m)$ orthogonal array or subgroup-correlated pairwise-independent hash) and evaluate $R_\alpha(P_X)$ at $\alpha = 1.25$ on subgroup-uniform sources $P_X = U_H$ ($H \le \mathbb{F}_2^n$). Because $\alpha \in (1, 2)$ lies strictly below $2$ (unlike $\alpha > 2$), check whether mere pairwise independence suffices or whether a $3$-point correlation anomaly forces $R_\alpha(P_X) \to \infty$ as $n \to \infty$ (which would refute Part 1 for general pairwise-independent families while rescuing it for $3$-wise independent or Toeplitz families).
3. **Test 3 (Conditional Rényi Entropy Selection — Arimoto vs. Sibson vs. Petz):** On a $4 \times 2$ joint source $P_{XE}$ (and $8 \times 3$ asymmetric sources) with $\alpha \in \{1.2, 1.5, 1.8\}$, compute $\mathbb{E}_{S, E}\bigl[\|P_{h_S(X)|E} - U_m\|_\alpha^\alpha\bigr]$ and compare against $\kappa_\alpha 2^{-(\alpha - 1) H_\alpha^{\mathrm{A}}(X|E)}$ (Arimoto), Sibson, and Petz conditional Rényi entropies. Any counterexample to the Arimoto side-information bound immediately falsifies the side-information clause of Part 2.

## Promising Attack Avenues

- **Interpolation / von Bahr–Esseen inequality for centered sums of pairwise-independent indicators:** For a fixed output $y \in \{0, 1\}^m$, write $P_{Y_S}(y) - 2^{-m} = \sum_{x \in \mathcal{X}} P_X(x) (\mathbf{1}\{h_S(x) = y\} - 2^{-m})$. Notice that the summands $Z_x := P_X(x)(\mathbf{1}\{h_S(x) = y\} - 2^{-m})$ are **mean-zero and pairwise independent**! Apply the von Bahr–Esseen (1965) inequality for $\alpha \in (1, 2]$—which gives $\mathbb{E}\bigl|\sum_x Z_x\bigr|^\alpha \le c_\alpha \sum_x \mathbb{E}|Z_x|^\alpha$ for *independent* (or martingale-difference) summands—and investigate whether pairwise independence suffices (or whether a sharp Riesz–Thorin / Marcinkiewicz interpolation between $L_1$ and $L_2$ on the hash operator $T_S : \ell_\alpha(\mathcal{X}) \to \ell_\alpha(\{0,1\}^m)$ proves Part 1 cleanly!).
- **Exact sharp constant $\kappa_\alpha$ via convexity on the simplex:** Prove that for fixed $n, m$, the ratio $P_X \mapsto \mathbb{E}_S\|P_{h_S(X)} - U_m\|_\alpha^\alpha / (\sum_x P_X(x)^\alpha)$ is maximized at a vertex $P_X = \delta_{x_0}$ (or characterize the exact extremizer if it lies in the interior).
- **Short-seed lower and upper bounds via $\delta$-almost universal$_2$ / expander-walk extractors:** Combine Radhakrishnan–Ta-Shma's (2000) probabilistic-method lower bound on $H_\alpha$-sources with Rényi-preserving seeded extractors (Trevisan / Raz–Reingold–Vadhan / Guruswami–Umans–Vadhan) to pin down the exact $\frac{\alpha}{\alpha - 1}\log_2(1/\varepsilon)$ seed-length coefficient in Part 3.

## Related Literature

- **R. Impagliazzo, L. A. Levin, and M. Luby**, *Proc. 21st ACM STOC*, 12–24 (1989); **C. H. Bennett, G. Brassard, C. Crépeau, and U. M. Maurer**, *IEEE Trans. Inf. Theory* **41**(6), 1915–1923 (1995): classical Leftover Hash Lemma and universal$_2$ privacy amplification.
- **J. Radhakrishnan and A. Ta-Shma**, "Bounds for dispersers, extractors, and depth-two superconcentrators," *SIAM J. Discrete Math.* **13**(1), 2–24 (2000): tight entropy-loss and seed-length lower bounds for min-entropy extractors.
- **M. Hayashi**, "Exponential decreasing rate of leaked information in universal random privacy amplification," *IEEE Trans. Inf. Theory* **57**(6), 3989–4001 (2011); **F. Dupuis**, "Privacy amplification and decoupling without smoothing," *IEEE Trans. Inf. Theory* **69**(12), 7784–7792 (2023): Rényi-$\alpha$ privacy amplification for $\alpha \in (1, 2]$ via uncentered $D_\alpha$ bounds without centered $L_\alpha$ adaptive-leakage optimality.
- **B. Barak, Y. Dodis, H. Krawczyk, O. Pereira, K. Pietrzak, F.-X. Standaert, and Y. Yu**, "Leftover Hash Lemma, Revisited," *CRYPTO 2011*, LNCS **6841**, 1–20 (2011); **Y. Dodis, K. Pietrzak, and D. Wichs**, "Key derivation without entropy waste," *EUROCRYPT 2014*, LNCS **8441**, 93–110 (2014): unpredictability applications and adaptive-leakage key derivation under min-entropy / collision entropy ($\alpha = 2, \infty$).
- **Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith**, "Fuzzy extractors: How to generate strong keys from biometrics and other noisy data," *SIAM J. Comput.* **38**(1), 97–139 (2008): average conditional min-entropy and fuzzy extractor foundations.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `8`, novelty `8`, falsifiability `9`, tractability `8`, evidence `5`. Derived the exact planted-subset converse $m \le \frac{\alpha-1}{\alpha} k + \frac{1}{\alpha}\ell - \log_2(1/\varepsilon)$, confirmed that it unifies $\alpha = 2$ unpredictability and Hayashi–Dupuis Rényi LHL ($\ell = m - 1$), verified non-reduction to uncentered $D_\alpha$ bounds via the $\delta^\alpha \gg \delta^2$ scaling check, and designed three immediately runnable numerical kill switches.
- **2026-12-01 (adversarial-review-1):** Downgraded to `under-pressure` (`review_rounds: 1`; composite `61.5`: impact `7`, novelty `4`, falsifiability `8`, tractability `8`, evidence `3`). **Three decisive findings:** (1) *Sign check passed:* The $+\frac{1}{\alpha}\ell$ sign in $m \le \frac{\alpha-1}{\alpha}k + \frac{1}{\alpha}\ell - \log_2(\kappa_\alpha^{1/\alpha}/\varepsilon)$ is algebraically consistent with the stated target $\widetilde{H}_\infty \ge m - \ell - \log_2(1+\varepsilon)$ (equivalently $m - \ell \le \frac{\alpha-1}{\alpha}(k-\ell) - \log_2(\cdot)$, so remaining min-entropy decreases with $\ell$). (2) *Sharp constant $\kappa_\alpha$ in Part 1 is **falsified for every $\alpha \in (1, 2)$**:* Even a fully random hash function (a pairwise-independent family) on a flat source of size $K = c M$ as $M \to \infty$ attains the exact Poisson($c$) ratio $\mathbb{E}[|\mathrm{Poisson}(c)-c|^\alpha]/c > \kappa_\alpha$: numerically $1.18778 > 1.14296$ at $\alpha = 1.5$ ($c=0.13$), $1.04914 > 1.00739$ at $\alpha = 1.8$ ($c=0.15$), and $1.00978 > 1.00000$ at $\alpha = 1.95$ ($c=0.16$), while bijective hashing only matches $\kappa_\alpha$. (3) *Parts 1 & 2 (with relaxed constant $2^{2-\alpha}(1-2^{-m})$) are **elementary 5-line corollaries of Riesz–Thorin interpolation**:* Defining $(Tv)(s,y) := \sum_x v(x)(\mathbf{1}\{h_s(x)=y\} - 2^{-m})$ gives $\|T\|_{\ell_1 \to L_1} \le 2(1-2^{-m})$ trivially and $\|T\|_{\ell_2 \to L_2} = \sqrt{1-2^{-m}}$ by pairwise independence; Riesz–Thorin immediately yields $\mathbb{E}_S\|P_{h_S(X)} - U_m\|_\alpha^\alpha \le 2^{2-\alpha}(1-2^{-m}) 2^{-(\alpha-1)H_\alpha(X)}$ and—applying Hölder + Jensen before $\mathbb{E}_E$—immediately proves Part 2 including the exact Arimoto conditional Rényi entropy bound! This collapses the novelty of Parts 1–2 (`novelty: 4`). **#1 next test:** Refocus the entry strictly on (a) determining the true universal sharp constant $C_\alpha^* \in [\sup_c \mathbb{E}[|\mathrm{Pois}(c)-c|^\alpha]/c,\, 2^{2-\alpha}]$ over pairwise-independent families, and (b) rigorously testing Part 3's short-seed lower bound $d^* = \log_2(n-k) + \frac{\alpha}{\alpha-1}\log_2(1/\varepsilon)$ at $\ell = 0$ (where unpredictability is strictly weaker than TV).
