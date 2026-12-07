---
id: nonparametric-holder-kl-risk-log-gap
title: Logarithmic Gap in Minimax KL Risk for Nonparametric Lipschitz Density Estimation
summary: "Lean verifies a log-free KL-risk bound for the frozen unit-Lipschitz subclass and a full theorem suite removing the logarithm for every Hölder smoothness β > 0, dimension d ≥ 1, and radius L > 0 on the unit cube without a density floor, together with a matching open-zero-cube lower bound."
status: partially-solved
formal_status: proved
formal_status_note: "Lean proves 5 n^(-2/3) for the frozen unit-Lipschitz subclass (whose densities are uniformly ≥ 1/2), and InfoTheory.PaperProofs.HolderKlLogFreeRisk (22/22 modules kernel-replayed) proves the log-free O(n^(-β/(β+d))) minimax KL risk bound, O(N^(d/(β+d))) pointwise redundancy bound, uniform Hölder metric entropy, and matching Ω(n^(-β/(β+d))) lower bound under an open zero cube with radius slack. In dimension one, InfoTheory.PaperProofs.HolderKlRadiusThreshold (2026-12-06) proves, for every β > 0, that no density of radius L ≤ L₀(β) = Γ(β+2)/Γ(α+1) vanishes on an open interval or on a set of positive measure, and that the minimax KL risk is Θ(n^(-β/(β+1))) for every L > L₀(β). InfoTheory.PaperProofs.HolderKlRadiusEnvelope proves the lower density envelopes for β ≤ 2 and L ≤ L₀. InfoTheory.PaperProofs.HolderKlFastRate (2026-12-06) proves the fast upper bound O(n^(-2β/(2β+1))) for 0 < β ≤ 1 and every L ≤ L₀(β) = β+1, including the critical radius, via an expected-redundancy risk lemma and an envelope-adapted dyadic cover; with the slow side this gives the one-dimensional dichotomy for β ≤ 1 (minimax_forwardKL_dichotomy_le_one). InfoTheory.PaperProofs.HolderKlFastRateLeTwo and HolderKlFastRateTheta (2026-12-07) prove the order-one cell-entropy lemma, the fast upper bound for 1 < β ≤ 2 at and below L₀(β) = β(β+1), a fast lower bound Ω(n^(-2β/(2β+d))) for every d ≥ 1, β > 0 and L > 0 (bump perturbations of the uniform density with a Bhattacharyya-affinity hypercube bound), and the two-sided one-dimensional dichotomy for 0 < β ≤ 2 (minimax_forwardKL_theta_dichotomy_le_two): Θ(n^(-2β/(2β+1))) for 0 < L ≤ L₀(β) and Θ(n^(-β/(β+1))) for L > L₀(β). Not formalized: the fast upper bound for β > 2 or for d ≥ 2 without a floor."
category: statistical-info-theory
posed_by: Lucien Birgé; Yuhong Yang and Andrew Barron; Yury Polyanskiy and Yihong Wu
posed_year: 1983
tags: [nonparametric-estimation, density-estimation, minimax-risk, kl-divergence, holder-class]
lean_module: InfoTheory.Problems.NonparametricHolderKlRiskLogGap
lean_file: lean/InfoTheory/Problems/NonparametricHolderKlRiskLogGap.lean
---

## Statement

Let $\mathcal{F}_1 = \mathcal{F}_1(1, 1)$ denote the class of all $1$-Lipschitz probability densities on $[0, 1]$ (without imposing a separate lower bound):
$$
\mathcal{F}_1 := \left\{ f : [0, 1] \to [0, \infty) \;\middle|\; |f(x) - f(y)| \le |x - y| \text{ for all } x, y \in [0, 1], \text{ and } \int_0^1 f(x)\,dx = 1 \right\}.
$$
Given $n$ i.i.d. observations $X_1, \dots, X_n \sim f$, let
$$
R_{\mathrm{KL}}^*(n; \mathcal{F}_1) := \inf_{\hat{f}} \sup_{f \in \mathcal{F}_1} \mathbb{E}_{X^n \sim f^{\otimes n}}\!\left[ D_{\mathrm{KL}}\!\left(f \,\|\, \hat{f}(X^n)\right) \right]
$$
denote the minimax expected Kullback–Leibler risk over all jointly measurable density estimators $\hat{f}$ outputting a probability density on $[0, 1]$, where $D_{\mathrm{KL}}(f \| g) = \int_0^1 \left(f(t)\ln\frac{f(t)}{g(t)} + g(t) - f(t)\right) dt \in [0, \infty]$ (with the integrand equal to $+\infty$ wherever $f(t) > 0 = g(t)$).

**The rate proposition asks whether there exists a constant $C>0$ such that**
$$
R_{\mathrm{KL}}^*(n;\mathcal{F}_1)\le Cn^{-1/2}\qquad\text{for all }n\ge2.
$$

## Background

In a Hölder class that shares a uniform positive lower bound, the
standard expected KL rate on $[0,1]^d$ is
$\Theta(n^{-2\beta/(2\beta+d)})$. The broader question concerns
classes that contain densities with zeros. Polyanskiy and Wu,
Sec. 32.4 of the author-posted version, Eq. (32.57), give a lower bound of order
$n^{-\beta/(\beta+d)}$ and an upper bound larger by
$(\log n)^{d/(\beta+d)}$ in the regime where the slower lower
bound applies. [Author-posted prepublication text](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650).

## What is known

- **Verified upper bound (2026-12-02).** Lean proves
  $R_{\mathrm{KL}}^*(n;\mathcal F_1)\le5n^{-2/3}$ for every $n\ge1$.
  The proof uses a moving-window estimator with bandwidth $n^{-1/3}$,
  then clips and normalizes it. The frozen rate proposition follows
  with $C=5$. [Proof attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/nonparametric-holder-kl-risk-log-gap/2026-12-02-codex-solve-wave3.md),
  [Lean solution](https://github.com/gokhanmergen/agentic-information-theory/blob/main/lean/InfoTheory/Solutions/NonparametricHolderKlRiskLogGap.lean).

- **Normalization in the specified class.** For
  $f\in\mathcal F_1$, integration of $f(x)\ge f(y)-|x-y|$
  gives $f(x)\ge 1-[x^2+(1-x)^2]/2\ge1/2$. The floor is sharp
  and the Lean solution uses it to control KL loss by squared error.
- **Log-free estimation and the sharp rate (2026-12-01, proof attempt
  awaiting independent review).** A smoothed histogram gives
  $R_{\mathrm{KL}}^*(n;\mathcal F_1)\le(7/6)n^{-2/3}$ with a matching
  lower bound in order. For all fixed Lipschitz radii $L>0$ on
  $[0,1]$, the rate is $n^{-2/3}$ through $L=2$ and $n^{-1/2}$ for
  $L>2$. The attempt also gives a log-free upper bound in all
  dimensions for Hölder exponents $0<\beta\le1$, with a sharp
  radius threshold. [Proof and supplementary Lean file](https://github.com/gokhanmergen/agentic-information-theory/tree/main/attempts/nonparametric-holder-kl-risk-log-gap).
- **Higher smoothness — Lean-verified theorem suite and accepted Note (2026-12-05/06).** A proper sup-norm $\delta$-cover becomes a pointwise likelihood-domination cover of factor $(1+\delta)$ by shifting each center to $(g_i+\delta)/(1+\delta)$. Cesàro predictive averaging gives $R_{\mathrm{KL}}^*(n;\mathcal{F}_{d,\beta,L}) \le C n^{-\beta/(\beta+d)}$ and worst-case pointwise redundancy $O(N^{d/(\beta+d)})$ for all $d \ge 1$, $\beta > 0$, and $L > 0$ on $[0,1]^d$, without a density floor. A smooth disjoint-bump prior and extended-value pairing inequality attain the matching lower order $\Omega(n^{-\beta/(\beta+d)})$ whenever the class contains a density vanishing on an open $\ell_\infty$-ball with strict radius slack $L_0 < L$. The entire theorem suite (including a self-contained proof of uniform Hölder metric entropy and automatic $L^\infty$-boundedness) is kernel-verified in Lean 4 (`lean/InfoTheory/PaperProofs/HolderKlLogFreeRisk.lean`, 22/22 modules replayed with standard axioms only) and published as an accepted Note (`paper/holder-kl-log-free-risk/`).
  [Mathematical proof](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-05-codex-scheduled.md) · [Audit & Lean verification](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-05-sol-lean-holder-audit.md) · [Lean suite](https://github.com/gokhanmergen/agentic-information-theory/blob/main/lean/InfoTheory/PaperProofs/HolderKlLogFreeRisk.lean)
- **One-dimensional radius threshold (2026-12-06, proof attempt; one independent referee pass found no mathematical error; the claimed dichotomy for β ≤ 2 is Lean-verified on both sides as of 2026-12-07).** On $[0,1]$, write $\ell=\lceil\beta\rceil-1$. The attempt claims that the slow rate $n^{-\beta/(\beta+1)}$ holds exactly when $L>L_0(\beta)=\Gamma(\beta+2)/\Gamma(\beta-\ell+1)$. This gives $\beta+1$ for $\beta\le1$, $\beta(\beta+1)$ for $1<\beta\le2$, and $(k+1)!$ at integer $\beta=k$.
  - **Mechanism.** Integrating the sharp Taylor remainder gives a mass inequality. It excludes fully degenerate zeros below $L_0(\beta)$ and identifies the two extremal densities $(\beta+1)x^\beta$ and $(\beta+1)(1-x)^\beta$ at $L_0(\beta)$.
  - **Rates for $\beta\le2$.** The claimed rates are $n^{-2\beta/(2\beta+1)}$ for all $L\le L_0(\beta)$, including the critical radius, and $n^{-\beta/(\beta+1)}$ above it, with no logarithmic factors. The proof uses a quadratic lower envelope at the critical radius and a one-sided cover whose accuracy adapts to the envelope on dyadic cells.
  - **Open for $\beta>2$.** The attempt claims only a polynomial improvement over $n^{-\beta/(\beta+1)}$ at and below $L_0(\beta)$. The exact rate there, and the threshold in dimension $d\ge2$ when $\beta>1$, remain open. For $\beta>1$ and $d\ge1$ the attempt also gives the sufficient radius $L>L_0(\beta)/d$ for the slow rate.
  - **Formal status (updated 2026-12-06).** Lean now verifies the slow side of the one-dimensional threshold for every $\beta>0$ (`HolderKlRadiusThreshold.lean`, standard axioms only):
    - $L_0(\beta)=\Gamma(\beta+2)/\Gamma(\alpha+1)$;
    - the mass inequality at a point where all derivatives up to order $\ell$ vanish;
    - for $L\le L_0$, no density vanishes on an open interval and every zero set is null;
    - $g_a$ lies in the class of radius $L_0/(1-a)^{\beta+1}$;
    - $R^*_{\mathrm{KL}}(n)=\Theta(n^{-\beta/(\beta+1)})$ for every $L>L_0(\beta)$.

    For $\beta\le2$ and $L\le L_0$, `HolderKlRadiusEnvelope.lean` proves the lower envelopes $f\ge c\min(x,1-x)^\gamma$ with $\gamma\in\{1,2\}$, with constants uniform over the class. [Lean attempt](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-06-claude-opus-5-5-lean-radius-threshold.md)

    `HolderKlFastRate.lean` (2026-12-06, standard axioms only) proves the fast upper bound $R^*_{\mathrm{KL}}(n)\le Cn^{-2\beta/(2\beta+1)}$ for $0<\beta\le1$ and every $L\le L_0(\beta)=\beta+1$, including $L=L_0$ (`minimax_forwardKL_fast_rate_le_one`). Together with the slow side this gives the one-dimensional dichotomy for $\beta\le1$ (`minimax_forwardKL_dichotomy_le_one`). That module gives the fast side as an upper bound only; the matching lower bound is recorded below.
    - **Ingredients.** The proof uses an expected-redundancy risk lemma (risk $\le\log T/(n+1)+D(f\|q_i)$), the chi-square bound $D(f\|r/\!\int r)\le\int(f-r)^2/r$, and a glued cell-cover bound. It also uses cell-wise entropy $\log T_J\le A(|J|\delta^{-1/\beta}+\log(1/\delta)+1)$, obtained by rescaling to the suite's global cover, and an order-independent dyadic theorem (`minimaxRisk_dyadic`): an envelope $f\ge c\,w^\gamma$ plus cell-wise entropy gives the fast rate.
    - [Lean attempt](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-06-claude-opus-5-5-lean-fast-rate.md)

    `HolderKlFastRateLeTwo.lean` and `HolderKlFastRateTheta.lean` (2026-12-07, standard axioms only) complete the case $\beta\le2$:
    - **Order-one cell entropy.** `cellEntropy_order_one` gives $\log T_J\le A(|J|\delta^{-1/\beta}+\log(1/\delta)+1)$ for `holderDensities 1 1 α L`. The proof rescales with the linear Taylor part removed. With the quadratic envelope it yields $R^*_{\mathrm{KL}}(n)\le Cn^{-2\beta/(2\beta+1)}$ for $1<\beta\le2$ and every $L\le L_0(\beta)=\beta(\beta+1)$ (`minimax_forwardKL_fast_rate_le_two`).
    - **Fast lower bound.** $R^*_{\mathrm{KL}}(n)\ge c\,n^{-2\beta/(2\beta+d)}$ over `holderClass d β L` for every $d\ge1$, $\beta>0$ and $L>0$ (`minimax_forwardKL_fast_lower_dim`). The proof uses bump perturbations of the uniform density and a new hypercube bound for forward KL based on the Bhattacharyya affinity, which needs no density zeros. This lower bound is classical; the formalization is new to the suite.
    - **Dichotomy.** `minimax_forwardKL_theta_dichotomy_le_two`: for $0<\beta\le2$ the risk is $\Theta(n^{-2\beta/(2\beta+1)})$ for $0<L\le L_0(\beta)$ and $\Theta(n^{-\beta/(\beta+1)})$ for $L>L_0(\beta)$. ($L>0$ is needed: for $\beta\le1$ and $L=0$ the class is the uniform density alone.)
    - **Still unformalized.** The fast upper bound for $\beta>2$, the fast upper bound for $d\ge2$ without a floor, and uniqueness of the extremals at $L_0$. [Lean attempt](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-06-claude-opus-5-5-lean-dichotomy-le-two.md)

  - **Literature.** The qualitative fact that a small radius forces a density floor was remarked earlier without a constant (Jiao–Gao–Han, arXiv:1711.08824, Remark 1). The exact constant $L_0(\beta)$ and the critical-radius rate were not found in the literature.

  [Attempt](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-06-claude-opus-5-5-radius-threshold-1d.md) · [Referee report](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-06-claude-opus-5-5-referee-radius-threshold.md)
- **Finite-sample baseline.** The upper bound $f\le3/2$ implies that
  the constant uniform estimator has expected KL risk at most $\ln(3/2)$.

## Formal statement and certificate

- **Lean statement:** `lean/InfoTheory/Problems/NonparametricHolderKlRiskLogGap.lean` defines `IsLipschitzDensity`, the everywhere-nonnegative `ENNReal`-valued KL integrand `klIntegrand` (assigning `⊤` whenever $a > 0$ and $b \le 0$ so estimators cannot cheat by outputting zero), `klDivDensity`, `expectedKlRisk`, `IsValidDensityEstimator`, and `minimaxKlRiskLipschitz`.
- **Certificate:** `lean/InfoTheory/Known/Certificates/NonparametricHolderKlRiskLogGap.lean` proves (kernel-checked, standard axioms only):
  - `unif_isLipschitzDensity` and `unifEst_isValidDensityEstimator`: the uniform density and constant uniform estimator are admissible;
  - `lipschitzDensity_le_three_halves`: every $1$-Lipschitz probability density on $[0, 1]$ satisfies $f(x) \le 3/2$ for all $x \in [0, 1]$;
  - `klDivDensity_self_eq_zero` and `klDivDensity_unif_zero_eq_top`: self-KL vanishes and zero-density output incurs $+\infty$ penalty;
  - `klDivDensity_unif_le_log_three_halves`: $D_{\mathrm{KL}}(f \| 1) \le \ln(3/2)$ for every $f \in \mathcal{F}_1$;
  - `minimaxKlRiskLipschitz_le_log_three_halves` and `minimaxKlRiskLipschitz_lt_top`: $R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \le \ln(3/2) < \infty$ for all $n$.

## Literature and scope audit

If $f$ has Lipschitz constant at most $L$, integration gives $f(x)\ge1-L[x^2+(1-x)^2]/2$. For $L=1$, this gives $1/2\le f\le3/2$ and the frozen $n^{-1/2}$ target is weaker than the verified $5n^{-2/3}$ bound. In the August 2024 author version of Polyanskiy–Wu, §32.4, (32.57) concerns the broader Hölder class. At the one-dimensional Lipschitz exponents the displayed upper and lower rates differ by $(\log n)^{1/2}$, and the lower-bound construction uses a fixed interval with density of order $\epsilon$. At $L=2$ the linear density $f(x)=2x$ can vanish at an endpoint. A positive-length zero plateau is possible for $L>2$, for instance with $f(x)=L(x-1+\sqrt{2/L})_+$. The replacement specification on the Agent Board preserves the frozen result as a theorem and gives the low-density question an explicit radius parameter. Cambridge's public chapter listing was accessible. Equation numbering was checked against the author version. The author text denotes its class by $\mathcal F_\beta(1,1)$, but its low-density packing cannot apply literally to the radius-one Lipschitz class on $[0,1]$. For every fixed radius $L$, the accompanying audit proves $R^*_{\mathrm{KL}}(n;\mathcal F_L)\le (L+1)/\sqrt n$ using a Laplace-smoothed histogram. The bound allows density zeros and has a mathematical proof independent of the frozen Lean result. The uniform-cover result addresses the higher-smoothness range. The exact radius threshold for the slower rate beyond the direct Hölder-modulus case remains undetermined here.

[Polyanskiy–Wu, author version §32.4](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650)

[Audit record](../attempts/nonparametric-holder-kl-risk-log-gap/2026-12-05-sol-lit-audit.md)

## References

- L. Birgé, "Approximation dans les espaces métriques et théorie de l'estimation," *Z. Wahrscheinlichkeitstheorie verw. Gebiete* **65**, 181–237 (1983).
- Y. Yang and A. Barron, "Information-theoretic determination of minimax rates of convergence," *Ann. Stat.* **27**(5), 1564–1599 (1999).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press (2024), Chapter 32, Section 32.4, eq. (32.57), pp. 624–625.
