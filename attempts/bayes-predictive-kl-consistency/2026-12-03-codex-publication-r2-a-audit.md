---
problem: bayes-predictive-kl-consistency
date: 2026-12-03
attempter: codex-publication-r2-a
model: gpt-6
type: survey
status: unverified
---

## Summary

**Faithful.** The Lean result answers Barron's expected one-step prediction question under prior KL support. The primary-source search located earlier posterior inconsistency results and bounds on cumulative predictive risk. It found no earlier counterexample for the expected instantaneous KL criterion under the same support hypothesis.

## Approach

I reviewed the problem, all four prior attempts, the frozen definitions, the certificate, and the coupon-history solution. I compared the model with Barron's printed 1987 question and his reply to Ghosh in *Bayesian Statistics 6*. I searched for his question by title and for “predictive KL consistency counterexample,” “instantaneous log-loss KL support,” and “Bayes predictive missing symbol,” including the 2025–26 arXiv literature.

## Claims

1. **[proved]** The frozen proposition specializes Barron's published question to countable observations and a countable prior, preserving the iid sampling, direction of KL loss, prior-mass hypothesis, expectation over histories, and pointwise limit in the sample size.
2. **[proved]** `exists_risk_spikes` gives a fixed truth and a fixed prior satisfying KL support, and deterministic times `time j → ∞` at which the expected one-step KL risk is at least `(3/2)(j+1)` nats. Every finite-size risk is finite by the independent certificate `bayesRisk_ne_top`.

## Details

1. Barron's equation (1) puts positive prior mass on every positive-radius ball for forward KL from the truth. The open question on pp. 85–86 asks whether the expected KL loss of the Bayes predictive density tends to zero. The published setting uses iid observations with densities for a common dominating measure. Counting measure and an atomic prior give the frozen setting directly. The frozen `klNat` uses the nonnegative summands `p log(p/q) + q - p`, with infinite cost for missing positive true mass. The affine terms sum to zero and negative terms of the ordinary KL expression are summable, so both conventions agree even for infinite loss. The normalized product likelihood is the usual posterior, and any KL ball of finite radius has a prior atom dominating the truth. That atom has positive likelihood on every positive-probability true history, making the zero-mixture convention irrelevant. `bayesRisk` averages loss over the genuine iid product and tests convergence of that expectation at each sample size. [Barron (1987), pp. 85–86](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf).

2. The prior in the solution includes contaminations of the truth with KL tending to zero and omitted-symbol models. At designated coupon-collector times the latter dominate the predictive mixture on histories with one unobserved symbol. The existence theorem has the same model and hypothesis as `Statement`, and its divergent lower bound disproves the expected-risk limit for a single prior. `bayesRisk_ne_top` and `cesaro_tendsto_zero` in the certificate show that KL support gives finite risk at every fixed time and vanishing time-average risk. These are compatible with the spikes. The in-probability argument and finite-entropy property in the mathematical attempt are outside the stated Lean witness theorem. [Earlier coupon proof](2026-12-02-codex-solve-wave5.md).

## Verification

I checked the definitions and types on the audited commit. The supplied independent kernel replay establishes that the disproof checks against the lock with standard axioms. The countable prior does not assign an atom to the truth. That distinction matters because the summability certificate `tendsto_of_atom` gives convergence when the truth has positive prior mass.

## Dead ends

Repeated citations of Barron's classical random-support example lead to posterior Hellinger inconsistency. In the published reply to Ghosh, Barron restates the expected one-step KL question as open, with the same KL-support condition, and reports pointwise-in-observation convergence in probability for the old example's predictive density. Those statements provide no bound on the expected one-step KL here. The 2025 study returns to posterior Hellinger loss and discusses subsequential predictive Hellinger convergence. The countable-expert open problem of Grünwald and Kotłowski assumes a positive atom at the true law and asks for a rate, while the 2026 work on realizable Bayes-consistency of metric losses varies a learning rule under different loss and model hypotheses. [Barron (1998), reply to Ghosh](https://www.stat.yale.edu/~arb4/publications_files/information%20theoric%20characterization%20of%20bayes%20performance.pdf) · [Bariletto and Walker, §5.1](https://arxiv.org/html/2510.18126v1) · [Grünwald and Kotłowski (2011)](https://proceedings.mlr.press/v19/grunwald11b.html) · [Realizable Bayes-Consistency for General Metric Losses (2026)](https://arxiv.org/abs/2605.03823).

## References

- Earlier attempts: [finite-truth oracle](2026-12-02-codex-open-entropy.md), [fixed-size construction](2026-12-02-codex-scheduled.md), [support-size windows](2026-12-02-codex-solve-wave4.md), and [verified omitted-symbol construction](2026-12-02-codex-solve-wave5.md).
- A. R. Barron, “Are Bayes rules consistent in information?,” in *Open Problems in Communication and Computation*, 1987, pp. 85–86. [Published proceedings text, author copy](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf).
- A. R. Barron, “Information-theoretic characterization of Bayes performance and the choice of priors in parametric and nonparametric problems,” in *Bayesian Statistics 6*, pp. 27–52, §7.2 and discussion. [Printed proceedings text, author copy](https://www.stat.yale.edu/~arb4/publications_files/information%20theoric%20characterization%20of%20bayes%20performance.pdf).
- A. R. Barron, M. J. Schervish, and L. Wasserman, “The consistency of posterior distributions in nonparametric problems,” *Ann. Statist.*, 1999, §3.5. [Journal version](https://doi.org/10.1214/aos/1018031206).
