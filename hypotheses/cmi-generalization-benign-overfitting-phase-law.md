---
id: cmi-generalization-benign-overfitting-phase-law
title: "Conditional-Mutual-Information Sharp Phase Law Separating Benign Overfitting from Generalization Failure in High-Dimensional Learning"
status: unclear-priority
kind: theory
category: statistical-info-theory
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 8
score_novelty: 6
score_falsifiability: 7
score_tractability: 7
score_evidence: 6
related_problems: [bayes-predictive-kl-consistency, nonparametric-holder-kl-risk-log-gap, minimax-kl-large-alphabet]
tags: [conditional-mutual-information, generalization, benign-overfitting, double-descent, predictive-kl-risk, statistical-learning]
summary: "Proposes an exact information-theoretic three-phase classification of high-dimensional learning via the interplay of model-level CMI and out-of-sample m-query predictive CMI: benign overfitting occurs precisely in the memorization-without-predictive-leakage phase where model CMI is Θ(n) yet single-test predictive CMI vanishes, with critical test-query membership-inference multiplicity m*(n) scaling inversely with excess predictive KL risk."
---

## Core Statement

Let $\mu$ be a data distribution on $\mathcal{Z} = \mathcal{X} \times \mathcal{Y}$ with covariate marginal $\mu_X$ and true conditional predictive law $p^*(y \mid x)$. A learning algorithm $\mathcal{A}_n : \mathcal{Z}^n \to \mathcal{W}$ maps an i.i.d. training sample $D_n \sim \mu^{\otimes n}$ (possibly using internal randomness) to a hypothesis $W \in \mathcal{W}$ defining a conditional predictive distribution $q_W(\cdot \mid x)$ on $\mathcal{Y}$ (for homoscedastic regression with predictor $\hat{f}_W(x)$ and noise scale $\sigma > 0$, $q_W(\cdot \mid x) := \mathcal{N}(\hat{f}_W(x), \sigma^2)$; for classification, $q_W(\cdot \mid x) \in \Delta(\mathcal{Y})$).

Following Steinke–Zakynthinou (2020), let $\tilde{Z} = (Z_{i, 0}, Z_{i, 1})_{i=1}^n \sim \mu^{\otimes (2n)}$ be an i.i.d. supersample, let $S = (S_1, \dots, S_n) \sim \mathrm{Unif}(\{0, 1\}^n)$ be an independent selector, and let $W_S := \mathcal{A}_n(\tilde{Z}_S)$ be trained on $\tilde{Z}_S := (Z_{1, S_1}, \dots, Z_{n, S_n})$. Define:
1. **Model-level CMI** (in nats):
   $$
   \mathrm{CMI}_n(\mathcal{A}_n) \;:=\; I(W_S;\; S \mid \tilde{Z}) \;\in\; [0, n \ln 2].
   $$
2. **$m$-Test Predictive CMI** (in nats, for $m \ge 1$): let $X'^m = (X_1', \dots, X_m') \sim \mu_X^{\otimes m}$ be fresh test covariates independent of $(\tilde{Z}, S, W_S)$, and draw conditionally independent test predictions $\hat{Y}_j \sim q_{W_S}(\cdot \mid X_j')$ ($j = 1, \dots, m$). Set
   $$
   \mathrm{p\text{-}CMI}_n^{(m)}(\mathcal{A}_n) \;:=\; I\!\bigl(\hat{Y}_1, \dots, \hat{Y}_m;\; S \;\big|\; \tilde{Z},\, X'^m\bigr),
   \qquad
   \mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) \;=\; \mathbb{E}_{\tilde{Z}, X', S}\!\Bigl[D_{\mathrm{KL}}\!\bigl(q_{W_S}(\cdot \mid X') \mathbin{\|} \bar{q}_{\tilde{Z}}(\cdot \mid X')\bigr)\Bigr],
   $$
   where $\bar{q}_{\tilde{Z}}(\cdot \mid x) := \mathbb{E}_S[q_{W_S}(\cdot \mid x) \mid \tilde{Z}]$ is the **supersample-bagged predictive law**.
3. **Excess Predictive KL Risk and Supersample-Bagged Bias:**
   $$
   \mathcal{R}_{\mathrm{KL}}(\mathcal{A}_n) \;:=\; \mathbb{E}\!\Bigl[D_{\mathrm{KL}}\!\bigl(p^*(\cdot \mid X') \mathbin{\|} q_{W_S}(\cdot \mid X')\bigr)\Bigr],
   \qquad
   \mathcal{B}_n(\mathcal{A}_n) \;:=\; \mathbb{E}\!\Bigl[D_{\mathrm{KL}}\!\bigl(p^*(\cdot \mid X') \mathbin{\|} \bar{q}_{\tilde{Z}}(\cdot \mid X')\bigr)\Bigr].
   $$
4. **Critical Black-Box Membership-Inference Query Multiplicity:**
   $$
   m^*(n) \;:=\; \inf\!\left\{ m \ge 1 \;:\; \mathrm{p\text{-}CMI}_n^{(m)}(\mathcal{A}_n) \;\ge\; 1 \text{ nat} \right\}.
   $$

**Theory (CMI Sharp Phase Law for Benign Overfitting & High-Dimensional Generalization):**
Consider a sequence of high-dimensional learning problems $(\mu_n, \mathcal{A}_n)$ (in particular, overparameterized linear/ridge/kernel regression $p_n \ge n$ with Gaussian covariates $x \sim \mathcal{N}(0, \Sigma_{p_n})$, random-feature models, and calibrated generalized linear / logistic interpolators) with vanishing supersample-bagged bias $\mathcal{B}_n(\mathcal{A}_n) \to 0$:
1. *(Three-Phase CMI Classification)* The asymptotic generalization behavior partitions sharply into three mutually exclusive regimes governed by the pair $\bigl(\frac{1}{n}\mathrm{CMI}_n,\; \mathrm{p\text{-}CMI}_n^{(1)}\bigr)$:
   - **Phase I (Classical Compression / Uniform Convergence):** $\frac{1}{n}\mathrm{CMI}_n(\mathcal{A}_n) \to 0$ and $\mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) \to 0$, implying $\mathcal{R}_{\mathrm{KL}}(\mathcal{A}_n) \to 0$.
   - **Phase II (Benign Overfitting — Memorization Without Predictive Leakage):** $\liminf_{n \to \infty} \frac{1}{n}\mathrm{CMI}_n(\mathcal{A}_n) > 0$ (reaching $\ln 2$ for exact interpolators under irreducible noise), **yet** $\mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) \to 0$ and $\frac{1}{n}\mathrm{p\text{-}CMI}_n^{(n)}(\mathcal{A}_n) \to 0$, yielding $\mathcal{R}_{\mathrm{KL}}(\mathcal{A}_n) \to 0$.
   - **Phase III (Tempered / Catastrophic Overfitting):** $\liminf_{n \to \infty} \frac{1}{n}\mathrm{CMI}_n(\mathcal{A}_n) > 0$ **and** $\liminf_{n \to \infty} \mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) > 0$ (with $\mathrm{p\text{-}CMI}_n^{(1)} \to \infty$ along the double-descent interpolation pole $p_n / n \to 1$).
2. *(Two-Sided Predictive-CMI / Excess-KL Equivalence Law)* For every sequence of calibrated exponential-family / generalized linear learners whose log-likelihood ratio $\ln(q_{W_S}/p^*)$ has uniformly bounded sub-Gaussian Orlicz norm (excluding uncalibrated diverging-norm hard-margin logits) and satisfies $\mathcal{B}_n(\mathcal{A}_n) \to 0$, there exist constants $0 < c_1 \le c_2 < \infty$ (with exact identity $c_1 = c_2 = 1$ in homoscedastic Gaussian regression!) such that
   $$
   c_1\,\mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) \;\le\; \mathcal{R}_{\mathrm{KL}}(\mathcal{A}_n) - \mathcal{B}_n(\mathcal{A}_n) \;\le\; c_2\,\mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) + o(1),
   $$
   so the exact phase boundary between benign overfitting ($\mathcal{R}_{\mathrm{KL}} \to 0$) and generalization failure ($\liminf \mathcal{R}_{\mathrm{KL}} > 0$) coincides identically with the critical manifold $\lim_{n \to \infty} \mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n) = 0$.
3. *(Benign-Overfitting / Black-Box Membership-Inference Uncertainty Law)* In Phase II, whenever the excess variance risk decays as $\mathcal{V}_n := \mathcal{R}_{\mathrm{KL}}(\mathcal{A}_n) - \mathcal{B}_n(\mathcal{A}_n) = \Theta(n^{-\alpha})$ ($\alpha \in (0, 1]$) with asymptotically independent test-query fluctuations, the $m$-test predictive CMI obeys $\mathrm{p\text{-}CMI}_n^{(m)}(\mathcal{A}_n) = \Theta\bigl(\min(m \cdot \mathcal{V}_n,\, n)\bigr)$ across $m \ge 1$. Consequently, the critical test-query multiplicity scales as
   $$
   m^*(n) \;=\; \Theta\!\left(\frac{1}{\mathcal{V}_n}\right) \;=\; \Theta(n^\alpha):
   $$
   even though an adversary with **white-box** access to $W_S$ identifies $S$ at rate $\ln 2$ per sample, **black-box** membership inference on $S$ requires $\Omega(1 / \mathcal{V}_n)$ independent fresh test queries to extract $\Omega(1)$ nats!

## Why This Matters to the Field

Information-theoretic generalization bounds (Russo–Zou 2016; Xu–Raginsky 2017; Steinke–Zakynthinou 2020) have faced an existential challenge in the era of overparameterized interpolating models: Haghifam et al. (2023) and Livni (2024) demonstrated that **both** model-level CMI $I(W_S; S \mid \tilde{Z})$ and in-sample evaluated CMI $I(\ell(W_S, \tilde{Z}); S \mid \tilde{Z})$ saturate at their trivial ceiling $n \ln 2$ whenever a model interpolates noisy labels—even in benign overfitting regimes (Bartlett–Long–Lugosi–Tsigler 2020) where excess test risk vanishes!

This theory pinpoints the exact structural reason for that breakdown and resolves it: in-sample $e$-CMI necessarily detects training membership whenever $\hat{L} = 0 < \sigma^2 = L_{\mathrm{pop}}$, whereas **out-of-sample predictive CMI** $\mathrm{p\text{-}CMI}_n^{(m)}$ isolates *predictive variance leakage* on fresh covariates $X'^m$. Proving (or mapping the exact limits of) Parts 1–3 would:
- bridge the Steinke–Zakynthinou CMI framework directly to the Bartlett–Long–Lugosi–Tsigler effective-rank characterization and Hastie–Montanari–Rosset–Tibshirani double-descent curves;
- unify predictive KL generalization theory (`bayes-predictive-kl-consistency`, `nonparametric-holder-kl-risk-log-gap`, `minimax-kl-large-alphabet`) with high-dimensional interpolation; and
- establish a sharp information-theoretic law governing white-box vs. black-box membership inference in benignly overfitting models.

## Intuition & Supporting Evidence

1. **Exact identity in homoscedastic Gaussian regression ($c_1 = c_2 = 1$):** When $q_{W_S}(\cdot \mid x) = \mathcal{N}(\hat{f}_S(x), \sigma^2)$ and $p^*(\cdot \mid x) = \mathcal{N}(f^*(x), \sigma^2)$:
   - The supersample-bagged predictive law $\bar{q}_{\tilde{Z}}(\cdot \mid x)$ is a Gaussian mixture of $\mathcal{N}(\hat{f}_S(x), \sigma^2)$ over $S \in \{0, 1\}^n$.
   - For the exact minimum-$\ell_2$-norm interpolator $\hat{w}_S = X_S^+ y_S$ under $x \sim \mathcal{N}(0, \Sigma_p)$ ($p > n$), conditioning on $(\tilde{Z}, X')$ yields $\mathrm{p\text{-}CMI}_n^{(1)} = I(\langle \hat{w}_S, X' \rangle + \sigma G;\; S \mid \tilde{Z}, X') \le \frac{1}{2}\mathbb{E}\ln\bigl(1 + \frac{\operatorname{Var}_S(\langle \hat{w}_S, X' \rangle \mid \tilde{Z}, X')}{\sigma^2}\bigr)$, which vanishes **if and only if** the Bartlett et al. (2020) variance risk $V_n = \sigma^2 \mathbb{E}[\operatorname{tr}(X_S^+ \Sigma_p (X_S^+)^\top)] \to 0$ (and matches $\frac{1}{2\sigma^2} V_n = \mathcal{R}_{\mathrm{KL}} - \mathcal{B}_n$ to leading order as $V_n \to 0$ by the Guo–Shamai–Verdú I-MMSE derivative!).
   - Meanwhile, at the isotropic proportional double-descent threshold $p/n \to \gamma \in (0, \infty)$ (Hastie et al. 2022), $V_n \to \frac{\sigma^2}{|1 - \gamma|}$ for $\gamma \neq 1$, so $\mathrm{p\text{-}CMI}_n^{(1)} \sim \frac{1}{2}\ln\frac{1}{|1 - \gamma|} \to \infty$ as $\gamma \to 1$—reproducing the double-descent singularity inside CMI!
2. **Exact subadditivity mechanism for $m$-query scaling:** By the chain rule, $\mathrm{p\text{-}CMI}_n^{(m)} = \sum_{j=1}^m I(\hat{Y}_j; S \mid \tilde{Z}, X'^m, \hat{Y}_{<j}) \le m \cdot \mathrm{p\text{-}CMI}_n^{(1)}$ whenever conditioning on earlier independent test predictions decreases conditional entropy (which holds unconditionally because $\hat{Y}_1, \dots, \hat{Y}_m$ are conditionally i.i.d. given $(W_S, \tilde{Z}, X'^m)$!). This gives an **immediate rigorous lower bound** $m^*(n) \ge 1 / \mathrm{p\text{-}CMI}_n^{(1)}(\mathcal{A}_n)$ for *every* learning algorithm $\mathcal{A}_n$!
3. **Why the matching upper bound $m^*(n) = O(1 / \mathcal{V}_n)$ and non-Gaussian Part 2 are genuinely non-trivial:**
   - For the upper bound on $m^*(n)$, test queries $\hat{Y}_j$ are conditionally independent given $W_S$ but *not* unconditionally independent given $\tilde{Z}$: if $W_S$ varies only along a low-rank subspace (dimension $r \ll 1/\mathcal{V}_n$), $\mathrm{p\text{-}CMI}_n^{(m)}$ could saturate early at $O(r \ln m)$ instead of growing linearly up to $m \sim 1/\mathcal{V}_n$!
   - For non-Gaussian classification (e.g., logistic / max-margin interpolation), forward KL $\mathbb{E}_S D_{\mathrm{KL}}(q_{W_S} \| \bar{q}_{\tilde{Z}})$ (which equals $\mathrm{p\text{-}CMI}_n^{(1)}$) and reverse-KL excess risk $\mathbb{E}_S[D_{\mathrm{KL}}(p^* \| q_{W_S}) - D_{\mathrm{KL}}(p^* \| \bar{q}_{\tilde{Z}})]$ are *asymmetric* and can separate sharply if logits diverge!

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Bartlett Two-Level Spiked Covariance & Isotropic Double-Descent Numerics):** Simulate minimum-$\ell_2$-norm ridgeless interpolation $\hat{w}_S = X_S^+ y_S$ with $n \in \{40, 80, 160\}$ and:
   (a) isotropic covariates $p = \lfloor \gamma n \rfloor$ for $\gamma \in [0.2, 4.0]$ (double descent across $\gamma = 1$);
   (b) Bartlett–Long–Lugosi–Tsigler benign-overfitting two-level covariance $\Sigma_p = \mathrm{diag}(I_k, \epsilon_p I_{p-k})$ ($k = 4, p = n^2, \epsilon_p = n^{-3/2}$).
   Estimate $\mathrm{p\text{-}CMI}_n^{(1)}$, $\mathrm{p\text{-}CMI}_n^{(m)}$ (for $m \in \{1, 4, 16, 64, 256\}$ via Monte Carlo sampling over $S \sim \mathrm{Unif}(\{0,1\}^n)$), and exact excess risk $\mathcal{R}_{\mathrm{KL}} - \mathcal{B}_n$. Test whether $m^*(n) \cdot \mathcal{V}_n$ stays bounded in $[c_1, c_2]$ across $n$; if $m^*(n)$ grows strictly faster than $1/\mathcal{V}_n$ (due to correlated/low-rank test-query saturation!), Part 3 is immediately falsified!
2. **Test 2 (Uncalibrated vs. Calibrated Overparameterized Logistic Interpolation):** In high-dimensional binary logistic regression with Gaussian covariates ($p/n = 5$, spiked covariance in the benign-classification regime of Montanari–Ruan–Sohn–Yan 2019 / Liang–Sur 2022), train minimum-norm max-margin / temperature-scaled logistic interpolators $q_{W_S}(y \mid x) = \sigma(\beta y \langle \hat{w}_S, x \rangle)$ with $\beta \in \{0.5, 1, 5, 20\}$. Compute the ratio $(\mathcal{R}_{\mathrm{KL}} - \mathcal{B}_n) / \mathrm{p\text{-}CMI}_n^{(1)}$ as a function of $\beta$ and $n$. Checking whether finite-temperature calibrated logits break the two-sided equivalence $c_1, c_2$ (e.g., due to forward-vs-reverse KL asymmetry under label noise) directly stress-tests Part 2.
3. **Test 3 (Low-Rank Saturation Counterexample Check for Part 3):** Construct a benignly overfitting algorithm whose excess risk is $\mathcal{V}_n = n^{-1/2}$ concentrated entirely in a **1-dimensional** random scalar offset $W_S = w^* + n^{-1/4} \xi(S) e_1$ (where $\xi(S) \in \{\pm 1\}$ is a single bit depending on $S$). Compute $\mathrm{p\text{-}CMI}_n^{(m)}$ explicitly: since $I(\hat{Y}^m; S \mid \tilde{Z}, X'^m) \le H(\xi(S)) = \ln 2 < 1\text{ nat}$ for **ALL** $m \ge 1$, $m^*(n) = \infty$ even though $\mathcal{V}_n = n^{-1/2}$! Verify whether this simple rank-1 counterexample forces restricting Part 3 to algorithms whose predictive entropy satisfies $H(\mathcal{A}_n(\tilde{Z}_S) \mid \tilde{Z}) = \omega(1)$ (specifically $\liminf \frac{1}{n}\mathrm{CMI}_n > 0$ with high effective predictive rank, as in ridgeless interpolation).

## Promising Attack Avenues

- **Exact random-matrix analysis of $\mathrm{p\text{-}CMI}_n^{(m)}$ for ridgeless regression:** Use Marchenko–Pastur / anisotropic resolvent identities (Hastie et al. 2022; Tsigler–Bartlett 2023) to compute the exact asymptotic limit of $\mathrm{p\text{-}CMI}_n^{(m)}$ in proportional ($p/n \to \gamma$) and spiked-covariance benign-overfitting regimes, proving Parts 1–3 rigorously for linear and kernel interpolators first.
- **Forward-vs-reverse KL equivalence under sub-Gaussian log-likelihood ratios:** Establish tight quantitative bounds between $\mathbb{E}_S D_{\mathrm{KL}}(q_{W_S} \| \bar{q}_{\tilde{Z}})$ and $\mathbb{E}_S[D_{\mathrm{KL}}(p^* \| q_{W_S}) - D_{\mathrm{KL}}(p^* \| \bar{q}_{\tilde{Z}})]$ using local quadratic/Fisher expansions and Yang–Barron / Birgé–Massart Hellinger-to-KL inequalities (`nonparametric-holder-kl-risk-log-gap`, `bayes-predictive-kl-consistency`).
- **Connection to privacy-preserving interpolation:** Combine the exact inequality $\mathrm{p\text{-}CMI}_n^{(m)} \le m \cdot \mathrm{p\text{-}CMI}_n^{(1)}$ with black-box membership-inference testing bounds (Le Cam / Fano) to derive finite-sample privacy-generalization tradeoffs for overparameterized models.

## Related Literature

- **A. Xu and M. Raginsky**, *NeurIPS* (2017); **T. Steinke and L. Zakynthinou**, "Reasoning about generalization via conditional mutual information," *Proc. 33rd COLT*, PMLR **125**, 3437–3452 (2020): foundations of MI and CMI generalization theory.
- **M. Haghifam, B. Rodríguez-Gálvez, R. Thobaben, M. Skoglund, D. M. Roy, and G. K. Dziugaite**, *NeurIPS* (2023); **R. Livni**, *COLT* (2024): proved fundamental limitations of model-level CMI and in-sample $e$-CMI for interpolating and overparameterized learners.
- **M. Sefidgaran, A. Gohari, G. Richard, and A. Zaidi**, *NeurIPS* (2022); **H. Harutyunyan, M. Raginsky, G. Ver Steeg, and A. Galstyan**, *NeurIPS* (2021): rate-distortion MI and evaluated $f$-CMI frameworks without the out-of-sample $m$-query predictive CMI phase law.
- **P. L. Bartlett, P. M. Long, G. Lugosi, and A. Tsigler**, "Benign overfitting in linear regression," *Proc. Natl. Acad. Sci. USA* **117**(48), 30063–30070 (2020); **T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani**, *Ann. Statist.* **50**(2), 949–986 (2022): spectral characterization of benign overfitting and double descent.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `9`, novelty `8`, falsifiability `9`, tractability `8`, evidence `5`. Diagnosed why in-sample $e$-CMI saturates at $n \ln 2$ on noisy interpolators, introduced out-of-sample $m$-query predictive CMI $\mathrm{p\text{-}CMI}_n^{(m)}$, established the unconditional lower bound $m^*(n) \ge 1/\mathrm{p\text{-}CMI}_n^{(1)}$ via conditional independence of fresh test queries, and explicitly flagged the rank-1 saturation stress test in Test 3.
- **2026-12-01 (adversarial-review-1):** Calibrated at `proposed` (`review_rounds: 1`; composite `69.5`: impact `8`, novelty `6`, falsifiability `7`, tractability `7`, evidence `6`). **Analytic & Python checks:** (1) *Part 2's claimed "exact identity $c_1 = c_2 = 1$ in homoscedastic Gaussian regression" is strictly false for any positive variance $v > 0$:* When $f^*(x)=0$ and $\hat{f}_S(x) \sim \mathcal{N}(0, v)$, $\bar{q}_{\tilde{Z}} = \mathcal{N}(0, \sigma^2+v)$ yields $\mathrm{p\text{-}CMI}_n^{(1)} = \frac{1}{2}\ln(1+v/\sigma^2)$ whereas $\mathcal{R}_{\mathrm{KL}} - \mathcal{B}_n = \frac{v}{2\sigma^2} + \frac{v}{2(\sigma^2+v)} - \frac{1}{2}\ln(1+v/\sigma^2)$; they agree only asymptotically as $v/\sigma^2 \to 0$ (both $\frac{v}{2\sigma^2} - \frac{v^2}{4\sigma^4} + O(v^3)$), differ strictly at finite $v$ ($0.4034$ vs. $0.3466$ at $v=\sigma^2$), and diverge exponentially ($\Theta(v)$ vs. $\Theta(\ln v)$) near the double-descent pole! (2) *Novelty check on Parts 1–2:* Since $\mathrm{p\text{-}CMI}_n^{(1)} = \mathbb{E}[D_{\mathrm{KL}}(q_{W_S}\|\bar{q}_{\tilde{Z}})]$ is literally out-of-sample Jensen–Shannon predictive variance, asserting $\mathcal{R}_{\mathrm{KL}} \to 0 \iff \mathrm{p\text{-}CMI}_n^{(1)} \to 0$ under $\mathcal{B}_n \to 0$ is close to a bias-variance tautology (`novelty: 6`). (3) *Part 3 passed Bartlett two-level ridgeless numerics (Test 1b) but needs a rank hypothesis:* Kernel-trick simulation of $\hat{w}_S = X_S^+ y_S$ with $k=4, p=15n, \epsilon_p = n^{-3/2}$ gives $m^*_{\mathrm{lb}} \cdot \mathcal{V}_{\mathrm{KL}} = 1.140, 1.070, 1.040$ across $n = 40, 80, 160$, confirming $m^*(n) = \Theta(1/\mathcal{V}_n)$ for full-rank ridgeless interpolation—yet Part 3 as stated is violated by the rank-1 counterexample of Test 3 ($m^* = \infty$) without an explicit effective-predictive-rank assumption. **#1 next test:** Restrict Part 2 to the asymptotic $v \to 0$ equivalence (and test calibrated logistic regression in Test 2), and prove the exact lower/upper $m^*(n) = \Theta(1/\mathcal{V}_n)$ theorem for ridgeless regression under an explicit effective-rank condition.
