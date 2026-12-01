---
id: minimax-kl-large-alphabet
title: Exact Leading Constant of Minimax KL Risk for Large-Alphabet Distribution Estimation
summary: Estimate a distribution over k symbols from n samples, with error measured by KL divergence. What is the exact worst-case risk when k and n grow proportionally? In particular, do simple add-constant estimators stay optimal, or do estimators using finer count information do strictly better?
status: open
category: statistical-info-theory
posed_by: Dietrich Braess and Thomas Sauer; Sudeep Kamath, Alon Orlitsky, Dheeraj Pichapati, and Ananda Theertha Suresh
posed_year: 2004
tags: [minimax-risk, kl-divergence, large-alphabet, distribution-estimation, statistical-info-theory]
lean_module: InfoTheory.Problems.MinimaxKlLargeAlphabet
lean_file: lean/InfoTheory/Problems/MinimaxKlLargeAlphabet.lean
---

## Statement

Given $n$ i.i.d. samples $X_1, \dots, X_n$ from an unknown discrete distribution $P \in \Delta_k$ on an alphabet of size $k$, let
$$
r_{k, n} := \inf_{\hat{P}} \sup_{P \in \Delta_k} \mathbb{E}_{X^n \sim P^{\otimes n}} \big[ D_{\mathrm{KL}}(P \mathbin{\|} \hat{P}(X^n)) \big]
$$
denote the **minimax expected Kullback–Leibler risk** of discrete distribution estimation.

**Determine the exact limiting minimax KL risk constant**
$$
c(\alpha) := \lim_{n \to \infty} r_{\lfloor \alpha n \rfloor, n}
$$
**in the high-dimensional proportional regime $k / n \to \alpha \in (0, \infty)$.**

A sharp structural question — formalized in the accompanying Lean statement — asks whether the two-parameter **Braess–Sauer (2004) add-constant family** (which assigns weight $\beta_0 > 0$ to unseen symbols with count $N_a = 0$ and weight $N_a + \beta_1$ to seen symbols with count $N_a \ge 1$, proven asymptotically minimax-optimal in the classical regime $k = o(n)$) remains asymptotically minimax-optimal in the proportional regime $k / n \to \alpha \in (0, \infty)$, or whether estimators that depend non-trivially on higher-order frequency counts ($N_a = 1, 2, \dots$) achieve a strictly smaller limiting constant $c(\alpha)$.

## Background

Estimating a discrete probability distribution under KL divergence (equivalently, expected universal-compression redundancy / worst-case regret of predictive probability assignments) is one of the oldest problems in statistical information theory. In the classical low-dimensional regime ($k$ fixed, $n \to \infty$), Krichevsky and Trofimov (1981) and Braess and Sauer (2004) showed that the minimax KL risk is $\frac{k-1}{2n}(1 + o(1))$ (in nats), achieved by a simple add-$\beta$ estimator with boundary adjustment ($\beta_0 = 3/4, \beta_1 = 1/2$).

When the alphabet size $k$ grows proportionally with the sample size $n$ ($k / n \to \alpha \in (0, \infty)$), a constant fraction of symbols appear $0, 1, 2, \dots$ times (the Poissonized Good–Turing regime). In this regime, the classical $\frac{k-1}{2n}$ approximation breaks down, and pinning down the exact minimax constant $c(\alpha)$ and optimal estimator remains open.

## What is known

- **Small-alphabet regime ($k = o(n)$):** Braess and Sauer (2004) proved $r_{k, n} = \frac{k - 1}{2 n} + o(k/n)$ (in nats), achieved by the two-parameter Braess–Sauer estimator ($\beta_0 = 3/4$ for unseen symbols, $\beta_1 = 1/2$ for seen symbols), improving on the standard Krichevsky–Trofimov add-$1/2$ estimator whose worst-case risk at the simplex boundary is slightly larger ($\approx 0.509 \cdot k/n$).
- **Ultra-large-alphabet regime ($k \gg n$):** Paninski (2004) and Kamath, Orlitsky, Pichapati, and Suresh (2015) proved $r_{k, n} = \ln(k / n) + o(1)$ (in nats), with sharp lower-order asymptotics.
- **Proportional regime ($k / n \to \alpha \in (0, \infty)$):**
  - *(Unverified, probably wrong; flagged 2026-11-28.)* This bullet used to say that Kamath, Orlitsky, Pichapati, and Suresh (COLT 2015) proved sharp bounds for every $\alpha > 0$, with $r_{n,n} \in (0.42, 0.50)$ nats. The PMLR abstract (v40:1066–1100) does not support this. It treats $\ell_2^2$, $\ell_1$, $\chi^2$ and smooth losses, and says only that KL was "resolved" earlier. The numerical interval has no source and should not be relied on.
  - Mourtada (arXiv:2504.21787, v3 23 Jan 2026) studies KL estimation *with high probability*. He shows the Laplace estimator is optimal among confidence-independent estimators, and gives sparsity-adaptive smoothing for $k > n$. He does not give constants in the proportional regime.
  - Orlitsky and Suresh (2015) showed that modified Good–Turing estimators are competitive against the best *natural* (label-invariant) estimator on every distribution, yet the exact minimax value $c(\alpha)$ and the exact asymptotic minimax-optimal estimator in the proportional regime $k / n \to \alpha \in (0, \infty)$ remain open.

## Formal statement and certificate

- **Provenance (2026-11-28): no source found.** We found no paper that asks whether the
  two-parameter Braess–Sauer family is asymptotically minimax for `k/n → α`. The formal question
  is probably a catalog formulation (the "never actually posed" defect type). The headline
  question, the value of `c(α)`, is natural but also lacks a located source.

- **Adversarial check (2026-11-27): Statement is faithful.** Every Braess–Sauer estimator has full support, so all KL values are finite. The family is a subset of the full-support estimators that `minimaxKLRisk` ranges over. So `minimaxKLRisk ≤ braessSauerKLRisk` always holds, and `Statement` asks for the reverse inequality up to `o(1)` when `k = max 2 ⌊αn⌋`. Bits vs nats does not matter for an `o(1)` question. A literature search (2026-11) found no resolution: Kamath–Orlitsky–Pichapati–Suresh (2015) give only bounds for `k/n → α`.
- **Certificate** `lean/InfoTheory/Known/Certificates/MinimaxKlLargeAlphabet.lean` (kernel-checked, standard axioms only). For every `k ≥ 1` it proves:
  - both risks are reals in `[0, log₂(n+k)]` (`minimaxKLRisk_nonneg`, `braessSauerKLRisk_le_log2`);
  - the Laplace estimator belongs to the family (`laplaceEst_isBraessSauer`);
  - `minimaxKLRisk ≤ braessSauerKLRisk`;
  - **regression** for `n = 0`: both risks equal `log₂ k`, the classical value `min_Q max_P D(P‖Q)` (`minimaxKLRisk_zero_samples`, `braessSauerKLRisk_zero_samples`).
- Not certified: the `(k-1)/(2n)` and `log(k/n)` asymptotics.

## References

- R. E. Krichevsky and V. K. Trofimov, "The performance of universal encoding," *IEEE Trans. Inf. Theory* **27**(2), 199–207 (1981).
- D. Braess and T. Sauer, "Bernstein polynomials and learning theory," *J. Approx. Theory* **128**(2), 187–206 (2004).
- L. Paninski, "Variational minimax estimation of discrete distributions under KL loss," *Advances in Neural Information Processing Systems (NeurIPS)* **17** (2004).
- S. Kamath, A. Orlitsky, D. Pichapati, and A. T. Suresh, "On learning distributions from their samples," *Proc. 28th COLT*, PMLR **40**, 1066–1100 (2015).
- A. Orlitsky and A. T. Suresh, "Competitive distribution estimation: Why is Good–Turing good," *Advances in Neural Information Processing Systems (NeurIPS)* **28** (2015).
