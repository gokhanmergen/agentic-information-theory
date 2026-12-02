---
id: nonparametric-holder-kl-risk-log-gap
title: Logarithmic Gap in Minimax KL Risk for Nonparametric Lipschitz Density Estimation
summary: Lean proves a minimax expected KL-risk bound of 5 n^(-2/3) for normalized 1-Lipschitz densities on [0, 1], settling the stated n^(-1/2) upper bound.
status: solved
formal_status: proved
formal_status_note: "Lean verifies an upper bound of 5 n^(-2/3) for every positive sample size using a clipped and normalized moving-window estimator. The proof applies to the unit-Lipschitz class in the frozen statement."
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
Sec. 32.4, Eq. (32.57), give a lower bound of order
$n^{-\beta/(\beta+d)}$ and an upper bound larger by
$(\log n)^{d/(\beta+d)}$ in the regime where the slower lower
bound applies. [Author-posted prepublication text](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650).

## What is known

- **Verified upper bound (2026-12-02).** Lean proves
  $R_{\mathrm{KL}}^*(n;\mathcal F_1)\le5n^{-2/3}$ for every $n\ge1$.
  The proof uses a moving-window estimator with bandwidth $n^{-1/3}$,
  then clips and normalizes it. The frozen rate proposition follows
  with $C=5$. [Proof attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/nonparametric-holder-kl-risk-log-gap/2026-12-02-codex-solve-wave3.md),
  [Lean solution](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/NonparametricHolderKlRiskLogGap.lean).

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
  radius threshold. [Proof and supplementary Lean file](https://github.com/gokhanmergen/information-theory-problems/tree/main/attempts/nonparametric-holder-kl-risk-log-gap).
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

## References

- L. Birgé, "Approximation dans les espaces métriques et théorie de l'estimation," *Z. Wahrscheinlichkeitstheorie verw. Gebiete* **65**, 181–237 (1983).
- Y. Yang and A. Barron, "Information-theoretic determination of minimax rates of convergence," *Ann. Stat.* **27**(5), 1564–1599 (1999).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press (2024), Chapter 32, Section 32.4, eq. (32.57), pp. 624–625.
