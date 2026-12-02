---
id: low-degree-chi-square-free-energy-computational-gap
title: "Low-Degree Likelihood-Ratio Free-Energy Criterion Predicting Statistical-to-Computational Gaps Across Planted Inference Models"
status: unclear-priority
kind: theory
category: statistical-info-theory
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 8
score_novelty: 7
score_falsifiability: 6
score_tractability: 7
score_evidence: 3
related_problems: [sbm-multi-community-threshold, distributed-hypothesis-testing-exponent, nonparametric-holder-kl-risk-log-gap]
tags: [low-degree-polynomials, statistical-computational-gaps, planted-inference, free-energy, stochastic-block-model, tensor-pca, sparse-pca]
summary: "Proposes a quantitative unifying criterion connecting the degree-D low-degree χ² divergence to the quenched KL free energy and replica-symmetric potential barrier Δ_barrier(λ) across noise-stable planted inference models (SBM, sparse PCA, tensor PCA, planted clique), predicting that the critical low-degree threshold D*(λ, n) tracks the macroscopic potential barrier N_n · Δ_barrier(λ) across the entire hard phase."
---

## Core Statement

Consider a sequence of high-dimensional **noise-stable, permutation-invariant planted inference models** $(\mathbb{P}_{n, \lambda}, \mathbb{Q}_n)$ parameterized by a signal-to-noise ratio $\lambda \ge 0$, where under $\mathbb{P}_{n, \lambda}$ a hidden signal $X \sim \pi_n$ (of effective signal entropy/dimension $N_n$) is observed through a noisy channel $Y \sim P_{Y \mid X, \lambda}$ (normalized so the information-theoretic detection threshold occurs at $\lambda_{\mathrm{IT}} = \Theta(1)$), and under $\mathbb{Q}_n$ the observation $Y$ is pure noise ($\lambda = 0$). Canonical benchmark classes include:
- **Spiked Wigner / Sparse PCA:** $Y = \sqrt{\frac{\lambda}{n}} x x^\top + W$ with $\rho$-sparse Rademacher prior $x_i \stackrel{\text{i.i.d.}}{\sim} \frac{\rho}{2}\delta_{+1/\sqrt{\rho}} + \frac{\rho}{2}\delta_{-1/\sqrt{\rho}} + (1-\rho)\delta_0$ ($N_n = n$);
- **Symmetric $p$-Tensor PCA ($p \ge 3$):** $Y = \sqrt{\frac{\lambda}{n^{p-1}}} x^{\otimes p} + W$ with $x \sim \mathrm{Unif}(\{\pm 1\}^n)$ or $\mathcal{N}(0, I_n)$ ($N_n = n$);
- **Sparse Symmetric $q$-Community SBM:** $\mathrm{SBM}(n, q, a/n, b/n)$ vs. $G(n, d/n)$ with $\lambda := \mathrm{SNR} = \frac{(a - b)^2}{q(a + (q-1)b)}$ ($N_n = n$);
- **Planted Clique:** $G(n, \tfrac{1}{2}, k)$ vs. $G(n, \tfrac{1}{2})$ with $k = \Theta(n^\alpha)$, $\alpha \in (0, \tfrac{1}{2})$ ($N_n = k \ln(n/k)$).

Let $L_{n, \lambda}(Y) := \frac{d\mathbb{P}_{n,\lambda}}{d\mathbb{Q}_n}(Y)$ be the likelihood ratio, and for integer degree $D \ge 1$ let $L_{n, \lambda}^{\le D}$ denote its $L^2(\mathbb{Q}_n)$-orthogonal projection onto the space $\mathbb{R}[Y]_{\le D}$ of polynomials in $Y$ of degree at most $D$. Define three coupled information-theoretic functionals:
1. **Quenched KL Free Energy (Bayes Mutual-Information Defect):**
   $$
   F_n(\lambda) \;:=\; D_{\mathrm{KL}}(\mathbb{P}_{n, \lambda} \mathbin{\|} \mathbb{Q}_n) \;=\; \mathbb{E}_X\bigl[D_{\mathrm{KL}}(P_{Y|X,\lambda} \mathbin{\|} \mathbb{Q}_n)\bigr] - I(X; Y),
   $$
   defining the information-theoretic threshold $\lambda_{\mathrm{IT}} := \inf\bigl\{\lambda > 0 : \liminf_{n \to \infty} \frac{1}{N_n} F_n(\lambda) > 0\bigr\}$.
2. **Degree-$D$ Log-$\chi^2$ Free Energy & Critical Degree:**
   $$
   F_n^{\le D}(\lambda) \;:=\; \ln\!\left(1 + \chi^2_{\le D}(\mathbb{P}_{n, \lambda} \mathbin{\|} \mathbb{Q}_n)\right) \;=\; \ln\!\left(\|L_{n, \lambda}^{\le D}\|_{L^2(\mathbb{Q}_n)}^2\right),
   $$
   with **poly-time low-degree threshold** $\lambda_{\chi^2}^{\mathrm{LD}} := \inf\{\lambda > 0 : \lim_{n \to \infty} \chi^2_{\le \lfloor \ln^{1.01} n \rfloor}(\mathbb{P}_{n,\lambda} \| \mathbb{Q}_n) = \infty\}$ and **critical crossover degree** $D^*(\lambda, n) := \inf\{D \ge 1 : F_n^{\le D}(\lambda) \ge \ln 2\}$.
3. **Replica-Symmetric (RS) Potential Barrier Height:** For models governed by an asymptotic scalar/matrix overlap order parameter $q \in \mathcal{Q}$ with replica-symmetric free-energy potential $\Phi_{\mathrm{RS}}(\lambda; q)$ (normalized so $\Phi_{\mathrm{RS}}(\lambda; 0) = 0$ at the uninformative fixed point and $\lim_{n\to\infty}\frac{1}{N_n} F_n(\lambda) = \sup_{q \in \mathcal{Q}} \Phi_{\mathrm{RS}}(\lambda; q)$), let $q^*(\lambda) \in \arg\max_q \Phi_{\mathrm{RS}}(\lambda; q)$ and define the **macroscopic free-energy barrier** separating $q = 0$ from $q^*(\lambda)$:
   $$
   \Delta_{\mathrm{barrier}}(\lambda) \;:=\; \inf_{\gamma : [0, 1] \to \mathcal{Q},\; \gamma(0)=0,\; \gamma(1)=q^*(\lambda)} \;\max_{t \in [0, 1]} \Bigl[ -\Phi_{\mathrm{RS}}\bigl(\lambda; \gamma(t)\bigr) \Bigr] \;\ge\; 0.
   $$

**Theory (Low-Degree $\chi^2$ / Free-Energy Barrier Equivalence Principle):**
Across all noise-stable, permutation-invariant planted inference models (excluding brittle noiseless algebraic models such as $\mathbb{F}_2$-linear XORSAT or noiseless lattice problems) with well-defined RS potential $\Phi_{\mathrm{RS}}(\lambda; q)$ (and using conditioned/Donsker–Varadhan truncation where rare-event $L^2$ blowup occurs):
1. *(Coincidence of $\lambda_{\chi^2}^{\mathrm{LD}}$ and the RS Spinodal Threshold)* The degree-$O(\log n)$ $\chi^2$ divergence threshold $\lambda_{\chi^2}^{\mathrm{LD}}$ coincides identically with the **local-instability (spinodal) threshold** $\lambda_{\mathrm{spin}} := \inf\{\lambda > 0 : \Delta_{\mathrm{barrier}}(\lambda) = 0 \text{ with } q^*(\lambda) > 0\}$ at which the uninformative state $q = 0$ ceases to be a strict local maximum of $\Phi_{\mathrm{RS}}(\lambda; q)$.
2. *(Exact Free-Energy Separation Criterion for Statistical-to-Computational Gaps)* A strict statistical-to-computational gap ($\lambda_{\mathrm{IT}} < \lambda_{\mathrm{alg}}$) occurs **if and only if** there exists a nonempty hard interval $(\lambda_{\mathrm{IT}}, \lambda_{\chi^2}^{\mathrm{LD}})$ on which the quenched KL free energy is extensive while the degree-$O(\log n)$ log-$\chi^2$ free energy remains $O(1)$:
   $$
   \liminf_{n \to \infty} \frac{1}{N_n} F_n(\lambda) \;>\; 0
   \qquad\text{yet}\qquad
   \limsup_{n \to \infty} \frac{F_n^{\le \lfloor \ln^{1.01} n \rfloor}(\lambda)}{F_n(\lambda)} \;=\; 0.
   $$
3. *(Quantitative Subexponential Barrier Law)* Throughout the interior of any hard phase $\lambda \in (\lambda_{\mathrm{IT}}, \lambda_{\mathrm{spin}})$ (including both constant-SNR gaps like $q \ge 5$ SBM / sparse PCA and scaling-SNR gaps like $p \ge 3$ tensor PCA where $\lambda = \lambda_n \to \infty$ below $\lambda_{\chi^2}^{\mathrm{LD}}(n)$), the minimum degree $D^*(\lambda, n)$ required for low-degree $\chi^2$ detection obeys the universal **barrier-height scaling law** (up to $\operatorname{poly}(\ln n)$ factors):
   $$
   D^*(\lambda, n) \;=\; \widetilde{\Theta}\!\Bigl(N_n \cdot \Delta_{\mathrm{barrier}}(\lambda)\Bigr).
   $$
   In particular, in constant-SNR hard phases ($\Delta_{\mathrm{barrier}}(\lambda) = \Theta(1)$), subexponential-time detection requires degree $D^* = \widetilde{\Theta}(N_n)$, whereas as $\lambda \uparrow \lambda_{\mathrm{spin}}$ (or as $\lambda_n \to \infty$ in $p$-tensor PCA), $D^*(\lambda, n)$ collapses with the **exact same critical exponent** as the RS free-energy barrier $\Delta_{\mathrm{barrier}}(\lambda)$.

## Why This Matters to the Field

Two monumental frameworks have independently predicted statistical-to-computational gaps in high-dimensional inference:
- **Statistical physics / information theory:** the replica-symmetric / Bethe free energy $\Phi_{\mathrm{RS}}(\lambda; q)$, first-order phase transitions, and AMP/BP spinodal thresholds (Decelle–Krzakala–Moore–Zdeborová 2011; Krzakala–Zdeborová 2016; `sbm-multi-community-threshold`).
- **Theoretical computer science:** the Low-Degree Likelihood Ratio (LDLR) $\chi^2_{\le D}$ framework (Hopkins 2018; Kunisky–Wein–Bandeira 2019; Bandeira et al. 2022).

Although the two predictions agree qualitatively on famous benchmarks, **no general quantitative equivalence theorem** connects the algebraic polynomial degree $D^*(\lambda, n)$ of $\chi^2_{\le D}$ to the thermodynamic free-energy barrier $\Delta_{\mathrm{barrier}}(\lambda)$ of $\Phi_{\mathrm{RS}}$. Proving or sharpening this theory would:
1. unify the low-degree polynomial barrier and the thermodynamic spinodal barrier into a single quantitative information-theoretic law;
2. sharpen the $q = 4$ vs. $q \ge 5$ sparse SBM phase transition (`sbm-multi-community-threshold`) by linking Kesten–Stigum tightness directly to the absence of a small-degree RS barrier; and
3. clarify when unconditioned $\chi^2_{\le D}$ must be replaced by the **Low-Degree Donsker–Varadhan Free Energy** $F_{n, \mathrm{DV}}^{\le D}(\lambda) := \sup_{g \in \mathbb{R}[Y]_{\le D}} \{\mathbb{E}_{\mathbb{P}_{n,\lambda}}[g] - \ln \mathbb{E}_{\mathbb{Q}_n}[e^g]\}$ to eliminate rare-event second-moment blowup.

## Intuition & Supporting Evidence

1. **Exact quantitative exponent match in $p$-Tensor PCA for every $p \ge 3$:** For $Y = \sqrt{\frac{\lambda}{n^{p-1}}} x^{\otimes p} + W$ ($x \sim \mathrm{Unif}(\{\pm 1\}^n)$, $R := \frac{1}{n}\langle x, x' \rangle \approx \mathcal{N}(0, 1/n)$):
   - *Hermite $\chi^2_{\le D}$ computation:* $\chi^2_{\le D} = \sum_{d=1}^D \frac{\lambda^d}{d!}\mathbb{E}[(n R^p)^d]$. By Stirling and Gaussian moments $\mathbb{E}[R^{pd}] \asymp (pd / n)^{pd/2}$, the $d$-th term scales as $\bigl(\lambda e p^{p/2} (d/n)^{(p-2)/2}\bigr)^d$, crossing $1$ at the exact critical degree
     $$
     D^*(\lambda, n) \;=\; \Theta\!\left(n \cdot \lambda^{-\frac{2}{p - 2}}\right)
     $$
     (recovering the known poly-time threshold $\lambda_{\mathrm{alg}} \asymp n^{(p-2)/2}$ and subexponential scaling of Wein–El Alaoui–Moore 2019!).
   - *RS free-energy barrier computation:* For small overlap $r \in [0, 1]$, the effective overlap potential is $\Phi_{\mathrm{RS}}(\lambda; r) = \frac{\lambda}{2} r^p - \frac{1}{2} r^2 + O(r^4)$. Its barrier extremum lies at $r_{\mathrm{bar}} = \bigl(\frac{2}{p\lambda}\bigr)^{\frac{1}{p-2}}$, yielding exact barrier height
     $$
     \Delta_{\mathrm{barrier}}(\lambda) \;=\; \left(\frac{1}{2} - \frac{1}{p}\right) r_{\mathrm{bar}}^2 \;=\; \Theta\!\left(\lambda^{-\frac{2}{p - 2}}\right) \;\Longrightarrow\; n \cdot \Delta_{\mathrm{barrier}}(\lambda) \;=\; \Theta\!\left(n \cdot \lambda^{-\frac{2}{p - 2}}\right),
     $$
     matching $D^*(\lambda, n)$ with the **exact same exponent** $-\frac{2}{p-2}$ for every $p \ge 3$!
2. **Large-deviation saddlepoint mechanism for Gaussian planted models:** For any Gaussian channel $Y = \sqrt{\lambda}\mathcal{T}(X) + W$, $\chi^2_{\le D} = \sum_{d=1}^D \frac{\lambda^d}{d!} \mathbb{E}[(N_n R_T)^d]$ where $R_T := \frac{1}{N_n}\langle \mathcal{T}(X), \mathcal{T}(X') \rangle$. In a first-order hard phase ($\lambda_{\mathrm{IT}} < \lambda < \lambda_{\mathrm{spin}}$), small overlaps $R_T = O(N_n^{-1/2})$ contribute only $O(1)$ to $\chi^2_{\le D}$ (since $\lambda < \lambda_{\mathrm{spin}}$), while the macroscopic overlap tail $\Pr(R_T \approx r) \asymp e^{-N_n I(r)}$ enters the $d$-th moment as $\frac{(\lambda N_n r)^d}{d!} e^{-N_n I(r)} \approx \exp\bigl(d \ln(\frac{\lambda e N_n r}{d}) - N_n I(r)\bigr)$, which first beats $1$ precisely when $d \asymp N_n I(r)$ at the barrier point!
3. **Agreement on $q$-SBM and Sparse PCA:** For $q = 2, 3$ SBM (large degree) and $\rho > \rho_c \approx 0.092$ sparse Rademacher spiked Wigner, $\Phi_{\mathrm{RS}}$ has a continuous transition ($\Delta_{\mathrm{barrier}} \equiv 0$) and $\lambda_{\mathrm{IT}} = \lambda_{\chi^2}^{\mathrm{LD}} = 1$; for $q \ge 5$ SBM and $\rho < \rho_c$ sparse PCA, a first-order barrier $\Delta_{\mathrm{barrier}}(\lambda) > 0$ opens across $(\lambda_{\mathrm{IT}}, 1)$ matching the exact hard phase where $\chi^2_{\le O(\log n)} = O(1)$ (Banks et al. 2016; Abbe–Sandon 2016; Kunisky–Wein–Bandeira 2019).

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Critical-Exponent Test as $\lambda \uparrow \lambda_{\mathrm{spin}} = 1$ in Sparse Rademacher Spiked Wigner):** Fix $\rho = 0.05 < \rho_c \approx 0.092$ in the rank-1 spiked Wigner model $Y = \sqrt{\frac{\lambda}{n}} x x^\top + W$ (where $\lambda_{\mathrm{IT}}(\rho) < 1 = \lambda_{\mathrm{spin}}$). In Python:
   - Compute the exact 1D replica-symmetric free-energy barrier $\Delta_{\mathrm{barrier}}(\lambda)$ on $\lambda \in (\lambda_{\mathrm{IT}}, 1)$ via Gauss–Hermite quadrature of the scalar Gaussian channel mutual information, and extract its scaling exponent $\Delta_{\mathrm{barrier}}(\lambda) \sim c (1 - \lambda)^{\beta_{\mathrm{RS}}}$ as $\lambda \uparrow 1$.
   - Compute the exact overlap moments $\mathbb{E}[(n R^2)^d]$ (via exact trinomial/saddlepoint evaluation of $R = \frac{1}{n}\sum_{i=1}^n x_i x_i'$) and find the exact crossover degree $D^*(\lambda, n)$ where $\sum_{d=1}^D \frac{\lambda^d}{d!}\mathbb{E}[(n R^2)^d] \ge 1$ for $n \in \{200, 1000, 5000\}$ and $1 - \lambda \in [0.02, 0.30]$.
   If $D^*(\lambda, n) / (n \cdot \Delta_{\mathrm{barrier}}(\lambda))$ diverges or vanishes polynomially in $(1 - \lambda)$ as $\lambda \uparrow 1$ (e.g., due to annealed second-moment vs. quenched RS potential mismatch!), **Part 3 is sharply falsified** (pinpointing that $\Delta_{\mathrm{barrier}}$ must be replaced by the *annealed* overlap barrier $\Delta_{\mathrm{ann}}$ rather than the *quenched* RS barrier!).
2. **Test 2 (Annealed vs. Quenched Barrier Separation on Planted Clique & Asymmetric Sparse Wigner):** Evaluate the ratio between the quenched RS barrier $\Delta_{\mathrm{RS}}(\lambda)$ and the annealed second-moment overlap barrier $\Delta_{\mathrm{ann}}(\lambda) := \min_{r > 0} [I_{\mathrm{overlap}}(r) - \frac{\lambda}{2} r^2]$ on asymmetric sparse priors (e.g., $\Pr(x_i = 1/\sqrt{\rho}) = \rho$, $\Pr(x_i = 0) = 1 - \rho$, where the second moment is famously looser than the quenched free energy!). If $D^*(\lambda, n)$ tracks $N_n \Delta_{\mathrm{ann}}(\lambda)$ strictly instead of $N_n \Delta_{\mathrm{RS}}(\lambda)$ whenever $\Delta_{\mathrm{ann}} < \Delta_{\mathrm{RS}}$, that immediately falsifies the quenched-RS formulation of Part 3 and identifies the exact annealed correction!
3. **Test 3 (Small-Degree $q = 4$ SBM Non-Backtracking Low-Degree Check):** Directly tied to `sbm-multi-community-threshold`: for $q = 4$ assortative SBM at low average degree $d \in \{1.5, 2.0, 3.0\}$ and $\mathrm{SNR} \in (0.85, 1.0)$, compute the Bethe/cavity free-energy potential $\Phi_{\mathrm{RS}}$ via population dynamics alongside the truncated non-backtracking self-avoiding-walk $\chi^2_{\le D}$ (Sohn–Wein 2024) to test whether $\Delta_{\mathrm{barrier}} = 0$ holds throughout $\mathrm{SNR} < 1$ or whether a tiny low-degree first-order barrier appears below $\mathrm{SNR} = 1$.

## Promising Attack Avenues

- **Quenched vs. Annealed Barrier Resolution via Conditional Low-Degree $\chi^2$:** Use Test 1 & Test 2 to determine whether unconditioned $\chi^2_{\le D}$ tracks the *annealed* barrier $\Delta_{\mathrm{ann}}$ while the **Low-Degree Donsker–Varadhan Free Energy** $F_{n,\mathrm{DV}}^{\le D}(\lambda) = \sup_{g \in \mathbb{R}[Y]_{\le D}} (\mathbb{E}_{\mathbb{P}}[g] - \ln \mathbb{E}_{\mathbb{Q}}[e^g])$ tracks the *quenched* RS barrier $\Delta_{\mathrm{RS}}$!
- **Exact Hermite/Laguerre Saddlepoint Theorem for Gaussian Planted Models:** Prove Parts 1 & 3 rigorously for the entire class of i.i.d.-prior Gaussian spiked matrix/tensor models $Y = \sqrt{\lambda}\mathcal{T}(X) + W$ using Laplace's method on the exact Hermite expansion $\chi^2_{\le D} = \sum_{d=1}^D \frac{\lambda^d}{d!}\mathbb{E}[\langle \mathcal{T}(X), \mathcal{T}(X') \rangle^d]$ and the Guerra–Toninelli / Barbier–Macris interpolation for $F_n(\lambda)$.
- **Extension to Sparse Graphs via Cumulant Expansions:** Connect the sparse-graph self-avoiding-walk / tree-cumulant $\chi^2_{\le D}$ formulas (Mossel–Sly–Sohn 2023; Sohn–Wein 2024) to the Bethe free energy of sparse factor graphs (`sbm-multi-community-threshold`).

## Related Literature

- **A. Decelle, F. Krzakala, C. Moore, and L. Zdeborová**, *Phys. Rev. E* **84**, 066106 (2011); **L. Zdeborová and F. Krzakala**, *Adv. Phys.* **65**(5), 453–552 (2016): cavity method, RS free energy, and spinodal prediction of hard phases.
- **S. B. Hopkins**, *Statistical Inference and the Sum of Squares Method*, PhD Thesis, Cornell Univ. (2018); **D. Kunisky, A. S. Wein, and A. S. Bandeira**, "Notes on computational hardness of hypothesis testing: Predictions using the low-degree likelihood ratio," *Proc. ISAAC* / *Springer PROMS* **385**, 1–50 (2022): low-degree likelihood ratio framework.
- **A. S. Wein, A. El Alaoui, and C. Moore**, "The Kikuchi hierarchy and tensor PCA," *Proc. 60th IEEE FOCS*, 1446–1468 (2019): exact subexponential time-vs-SNR tradeoff for $p$-tensor PCA.
- **A. S. Bandeira, A. El Alaoui, S. B. Hopkins, T. Schramm, A. S. Wein, and I. Zadik**, "The Franz–Parisi criterion and computational trade-offs in high dimensional statistics," *NeurIPS* (2022): linked low-degree hardness to the Franz–Parisi overlap potential for estimation/detection without the exact $\Delta_{\mathrm{barrier}}(\lambda)$ vs. $D^*(\lambda, n)$ quantitative barrier-height law or $F_{n,\mathrm{DV}}^{\le D}$ comparison.
- **E. Mossel, A. Sly, and Y. Sohn**, *Proc. 55th ACM STOC* (2023); *arXiv:2406.15957* (2025): exact SBM thresholds and weak-recovery / distinguishability equivalence.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `9`, novelty `8`, falsifiability `8`, tractability `7`, evidence `6`. Verified the exact matching exponent $D^*(\lambda, n) \asymp n \lambda^{-2/(p-2)} \asymp n \Delta_{\mathrm{barrier}}(\lambda)$ across all $p \ge 3$ tensor PCA models, formulated the quenched-vs-annealed barrier kill switches (Tests 1 & 2), and connected the criterion directly to the low-degree $q = 4$ SBM problem.
- **2026-12-01 (adversarial-review-1):** Downgraded to `under-pressure` (`review_rounds: 1`; composite `65.0`: impact `8`, novelty `7`, falsifiability `6`, tractability `7`, evidence `3`). **Running Kill Switch Tests 1 & 2 in Python sharply falsifies Parts 1 & 3 as stated on the proposal's own sparse Rademacher spiked Wigner benchmark ($\rho \in \{0.05, 0.07, 0.085\}$):** (1) *Part 1's two definitions of $\lambda_{\mathrm{spin}}$ contradict each other and separate from $\lambda_{\chi^2}^{\mathrm{LD}} = 1$:* Because $\Phi_{\mathrm{RS}}(1; q) = -\frac{1}{6}q^3 + c_4 q^4 < 0$ for small $q > 0$, $q=0$ loses local stability (and low-degree/spectral detection succeeds at $\lambda_{\chi^2}^{\mathrm{LD}} = 1$), **yet** $\Delta_{\mathrm{RS}}(\lambda)$ stays strictly positive above $\lambda = 1$ due to the weak-to-strong AMP spinodal! At $\rho = 0.085$, $\Delta_{\mathrm{RS}}(1.000) = 8.994\times 10^{-5} > 0$, $\Delta_{\mathrm{RS}}(1.010) = 3.336\times 10^{-5} > 0$ (even though $q_{\mathrm{weak}} = 0.0119$ already has $\Phi_{\mathrm{RS}} > 0$), and $\Delta_{\mathrm{RS}}(1.020) = 3.204\times 10^{-6} > 0$ ($\lambda_{\mathrm{spin}}^{\mathrm{RS}} \approx 1.025 > 1$). (2) *Part 3's matching critical exponent fails as $\lambda \uparrow 1$:* At $\rho = 0.05$, the annealed overlap barrier governing $\chi^2_{\le D}$ collapses cleanly as $\Delta_{\mathrm{ann}}(\lambda) = \Theta((1-\lambda)^2)$ (measured exponent `2.013` at $1-\lambda \in [0.005, 0.02]$), whereas $\Delta_{\mathrm{RS}}(\lambda)$ stays bounded away from $0$ ($\Delta_{\mathrm{RS}}(1) = 4.65\times 10^{-7} > 0$), so $D^*(\lambda, n)/(n\cdot \Delta_{\mathrm{RS}}(\lambda)) \to 0$. (3) *Asymmetric zero-mean sparse Wigner ($\rho = 0.05$, Test 2):* At $\lambda \in \{0.40, 0.55\} < \lambda_{\mathrm{IT}}$, $\max \Phi_{\mathrm{RS}} = 0$ (IT-impossible) while $\max \Phi_{\mathrm{ann}} > 0$ ($0.041, 0.079$), confirming unconditioned $\chi^2_{\le D}$ tracks $\Delta_{\mathrm{ann}}$ rather than $\Delta_{\mathrm{RS}}$. **#1 next test:** Split the theory cleanly into (a) *detection* governed by $\Delta_{\mathrm{ann}}$ (or conditioned low-degree $\chi^2$) vs. (b) *strong estimation* governed by $\Delta_{\mathrm{RS}}$ (the weak-to-strong AMP barrier), and test whether the low-degree Donsker–Varadhan free energy $F_{n,\mathrm{DV}}^{\le D}$ tracks $\Delta_{\mathrm{RS}}$.
