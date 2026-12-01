---
id: nonparametric-holder-kl-risk-log-gap
title: Logarithmic Gap in Minimax KL Risk for Nonparametric Lipschitz Density Estimation
summary: Estimate an unknown 1-Lipschitz probability density on the unit interval from n independent samples, measuring error by Kullback-Leibler divergence without assuming the density stays bounded away from zero. Can an estimator achieve the lower-bound rate of n to the minus 1/2, closing the known square-root-log gap?
status: open
category: statistical-info-theory
posed_by: Lucien Birgé; Yuhong Yang and Andrew Barron; Yury Polyanskiy and Yihong Wu
posed_year: 1983
tags: [nonparametric-estimation, density-estimation, minimax-risk, kl-divergence, holder-class]
lean_module: InfoTheory.Problems.NonparametricHolderKlRiskLogGap
lean_file: lean/InfoTheory/Problems/NonparametricHolderKlRiskLogGap.lean
---

## Statement

Let $\mathcal{F}_1 = \mathcal{F}_1(1, 1)$ denote the class of all $1$-Lipschitz probability densities on $[0, 1]$ (with **no** uniform positive lower bound):
$$
\mathcal{F}_1 := \left\{ f : [0, 1] \to [0, \infty) \;\middle|\; |f(x) - f(y)| \le |x - y| \text{ for all } x, y \in [0, 1], \text{ and } \int_0^1 f(x)\,dx = 1 \right\}.
$$
Given $n$ i.i.d. observations $X_1, \dots, X_n \sim f$, let
$$
R_{\mathrm{KL}}^*(n; \mathcal{F}_1) := \inf_{\hat{f}} \sup_{f \in \mathcal{F}_1} \mathbb{E}_{X^n \sim f^{\otimes n}}\!\left[ D_{\mathrm{KL}}\!\left(f \,\|\, \hat{f}(X^n)\right) \right]
$$
denote the minimax expected Kullback–Leibler risk over all jointly measurable density estimators $\hat{f}$ outputting a probability density on $[0, 1]$, where $D_{\mathrm{KL}}(f \| g) = \int_0^1 \left(f(t)\ln\frac{f(t)}{g(t)} + g(t) - f(t)\right) dt \in [0, \infty]$ (with the integrand equal to $+\infty$ wherever $f(t) > 0 = g(t)$).

In general dimension $d$ and Hölder smoothness $\beta \in (0, 1]$, Birgé (1983) and Yang and Barron (1999) established bounds on the minimax KL risk without a lower bound that differ by a logarithmic factor (Polyanskiy and Wu 2024, Ch. 32, §32.4, eq. (32.57), pp. 624–625). In the canonical case $d = 1, \beta = 1$,
$$
n^{-1/2} \lesssim R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \lesssim n^{-1/2} (\log n)^{1/2}.
$$

**Resolve the logarithmic gap for $\mathcal{F}_1$: does there exist a constant $C > 0$ such that**
$$
R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \le C\, n^{-1/2} \qquad \text{for all } n \ge 2,
$$
or is an extra logarithmic factor unavoidable?

## Background

When densities in a $\beta$-Hölder class on $[0, 1]^d$ are uniformly bounded away from zero ($f \ge c > 0$), KL divergence is locally equivalent to squared $L_2$ and squared Hellinger distance, and the minimax KL risk scales at the standard nonparametric rate $\Theta(n^{-2\beta/(2\beta + d)})$ (which is $n^{-2/3}$ for $d = 1, \beta = 1$).

Removing the uniform lower bound changes the problem fundamentally: densities may vanish on part of $[0, 1]$, making the log-likelihood ratio $\ln(f / \hat{f})$ blow up wherever $\hat{f}$ underestimates small density values. Even the polynomial exponent degrades from $n^{-2\beta/(2\beta + d)}$ to $n^{-\beta/(\beta + d)}$ (i.e., $n^{-1/2}$ when $d = 1, \beta = 1$), because estimating where $f$ transitions from $0$ to positive values dominates the KL risk. Standard skeleton / metric-entropy estimators with a uniform floor achieve $O(n^{-1/2}(\log n)^{1/2})$, leaving a persistent $\sqrt{\log n}$ gap above the Birgé lower bound.

## What is known

- **Bounded-away-from-zero Hölder densities:** When $f \ge c > 0$, Yang and Barron (1999) proved that the minimax KL risk is $\Theta(n^{-2\beta/(2\beta + d)})$, matching the squared Hellinger rate with no logarithmic gap.
- **Unbounded-below densities (general $d, \beta$):** Birgé (1983) and Yang and Barron (1999) analyzed density estimation without a lower bound via Hellinger metric entropy and adaptive truncation / uniform-mixing estimators. As summarized in Polyanskiy and Wu (2024, Ch. 32, §32.4, eq. (32.57), pp. 624–625), for $\beta$-Hölder densities on $[0, 1]^d$ without a positive lower bound, the minimax KL risk satisfies
  $$
  n^{-\beta / (\beta + d)} \lesssim R_{\mathrm{KL}}^*(n) \lesssim n^{-\beta / (\beta + d)} (\log n)^{d / (\beta + d)},
  $$
  which for $d = 1, \beta = 1$ specializes to $n^{-1/2} \lesssim R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \lesssim n^{-1/2} (\log n)^{1/2}$.
- **Trivial constant upper bound:** Every $f \in \mathcal{F}_1$ satisfies $0 \le f(x) \le 3/2$ on $[0, 1]$ (sharp for $f(x) = 3/2 - x$), so the constant uniform estimator $\hat{f} \equiv 1$ achieves $R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \le \ln(3/2)$ for every $n$.
- **Open status:** Polyanskiy and Wu (2024, Ch. 32, §32.4, pp. 624–625) note that closing the logarithmic factor between the lower and upper bounds in eq. (32.57) remains open even in the simplest case $d = 1, \beta = 1$.

## Formal statement and certificate

- **Lean statement:** `lean/InfoTheory/Problems/NonparametricHolderKlRiskLogGap.lean` defines `IsLipschitzDensity`, the everywhere-nonnegative `ENNReal`-valued KL integrand `klIntegrand` (assigning `⊤` whenever $a > 0$ and $b \le 0$ so estimators cannot cheat by outputting zero), `klDivDensity`, `expectedKlRisk`, `IsValidDensityEstimator`, and `minimaxKlRiskLipschitz`.
- **Certificate:** `lean/InfoTheory/Known/Certificates/NonparametricHolderKlRiskLogGap.lean` proves (kernel-checked, standard axioms only):
  - `unif_isLipschitzDensity` and `unifEst_isValidDensityEstimator`: the uniform density and constant uniform estimator are admissible;
  - `lipschitzDensity_le_three_halves`: every $1$-Lipschitz probability density on $[0, 1]$ satisfies $f(x) \le 3/2$ for all $x \in [0, 1]$;
  - `klDivDensity_self_eq_zero` and `klDivDensity_unif_zero_eq_top`: self-KL vanishes and zero-density output incurs $+\infty$ penalty;
  - `klDivDensity_unif_le_log_three_halves`: $D_{\mathrm{KL}}(f \| 1) \le \ln(3/2)$ for every $f \in \mathcal{F}_1$;
  - `minimaxKlRiskLipschitz_le_log_three_halves` and `minimaxKlRiskLipschitz_lt_top`: $R_{\mathrm{KL}}^*(n; \mathcal{F}_1) \le \ln(3/2) < \infty$ for all $n$.

## References

- L. Birgé, "Approximation dans les espaces métriques et théorie de l'estimation," *Z. Wahrscheinlichkeitstheorie verw. Gebiete* **65**, 181–237 (1983).
- Y. Yang and A. Barron, "Information-theoretic determination of minimax rates of convergence," *Ann. Stat.* **27**(5), 1564–1599 (1999).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press (2024), Chapter 32, Section 32.4, eq. (32.57), pp. 624–625.
