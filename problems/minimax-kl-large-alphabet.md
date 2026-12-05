---
id: minimax-kl-large-alphabet
title: Exact Leading Constant of Minimax KL Risk for Large-Alphabet Distribution Estimation
summary: Lean disproves asymptotic optimality of the two-offset count family at alphabet size twice the sample size. An earlier mathematical attempt gives a scalar Poisson formula for the general limiting risk.
status: partially-solved
formal_status: disproved
formal_status_note: "Lean disproves asymptotic minimaxity of the frozen two-offset family at k/n=2. It gives unrestricted limsup ≤0.551 nats and restricted liminf ≥0.556 nats on n divisible by six. The unrestricted proportional-alphabet limit remains open."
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

The accompanying Lean statement asks whether the two-parameter
add-constant family defined there remains asymptotically minimax at
every fixed ratio $k/n\to\alpha>0$. That family assigns weight
$\beta_0>0$ at count zero and $N_a+\beta_1$ at positive counts,
with $\beta_1>0$, and then normalizes. Published
Braess–Sauer smoothing uses count-dependent offsets, including
a separate offset at count one in the binary case.
[Kamath et al., Sec. 4](https://proceedings.mlr.press/v40/Kamath15.pdf).

## Background

Expected KL loss measures excess predictive log loss. For fixed
alphabet size $k$ and growing $n$, the minimax expected KL risk
is $(k-1)/(2n)+o(n^{-1})$ in nats. In the proportional regime many
symbols have counts of order one and the fixed-alphabet approximation
does not determine the limiting risk.

## What is known

- **Fixed alphabet.** Braess and Sauer (2004) use count-dependent offsets
  to obtain the sharp classical constant. The binary example discussed
  by Kamath et al. uses offsets $1/2$ at count zero, $1$ at count one,
  and $3/4$ at later counts.
  [Kamath et al., Sec. 4](https://proceedings.mlr.press/v40/Kamath15.pdf).
- **Sparse and proportional regimes.** Paninski (2004) gives variational
  upper bounds and Dirichlet-prior lower bounds, with leading logarithmic
  growth when $n/k\to0$. Mourtada (2026) studies high-probability KL risk.
  Orlitsky and Suresh (2015) compare with the best natural estimator for
  each distribution.
  [Paninski](https://proceedings.neurips.cc/paper_files/paper/2004/hash/c57168a952f5d46724cf35dfc3d48a7f-Abstract.html).
- **Proportional limiting risk (2026-12-01, proof attempt awaiting independent
  review).** The attempt derives the scalar formula
  $c(\alpha)=\alpha\sup_{\mathbb E\Lambda\le1/\alpha}
  \inf_a\mathbb E[\Lambda\ln(\Lambda/a(Y))+a(Y)-\Lambda]$,
  where $Y\mid\Lambda\sim\operatorname{Pois}(\Lambda)$.
  It proves convergence to this value and a strictly positive
  asymptotic gap for the two-parameter family at every fixed
  $\alpha>0$. The proof also covers any fixed number of exceptional
  count offsets followed by a common offset.
  [Proof](https://github.com/gokhanmergen/agentic-information-theory/tree/main/attempts/minimax-kl-large-alphabet).

## Formal statement and certificate

- **Verified disproof.** At $\alpha=2$ and along $n=6m$, a count estimator outside the frozen family gives the unrestricted upper bound $0.551+o(1)$ nats. A point-mass test and a uniform-support test give the restricted lower bound $0.556$ nats for all large $m$. The general leading-constant calculation is treated in the mathematical Poisson variational attempt. [Lean disproof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabet.lean).

- **Provenance (2026-11-28): no source found.** We found no paper that asks whether the
  two-offset count family is asymptotically minimax for `k/n → α`. The formal question
  is probably a catalog formulation (the "never actually posed" defect type). The headline
  question, the value of `c(α)`, is natural but also lacks a located source.

- **Adversarial check (2026-11-27): the frozen two-offset problem is well-posed.** Every admissible two-offset estimator has full support, so all KL values are finite. The family is a subset of the full-support estimators that `minimaxKLRisk` ranges over. So `minimaxKLRisk ≤ braessSauerKLRisk` always holds, and `Statement` asks for the reverse inequality up to `o(1)` when `k = max 2 ⌊αn⌋`. Bits vs nats does not matter for an `o(1)` question. The December 1 attempt gives an analytical disproof of that proposition.
- **Certificate** `lean/InfoTheory/Known/Certificates/MinimaxKlLargeAlphabet.lean` (kernel-checked, standard axioms only). For every `k ≥ 1` it proves:
  - both risks are reals in `[0, log₂(n+k)]` (`minimaxKLRisk_nonneg`, `braessSauerKLRisk_le_log2`);
  - the Laplace estimator belongs to the family (`laplaceEst_isBraessSauer`);
  - `minimaxKLRisk ≤ braessSauerKLRisk`;
  - **regression** for `n = 0`: both risks equal `log₂ k`, the classical value `min_Q max_P D(P‖Q)` (`minimaxKLRisk_zero_samples`, `braessSauerKLRisk_zero_samples`).
- Not certified: the `(k-1)/(2n)` and `log(k/n)` asymptotics.

## Literature and scope audit

The frozen family has raw weight $\beta_0$ at count zero and $r+\beta_1$ at every positive count $r$. The published binary Braess–Sauer rule has count-dependent corrections, so the Lean disproof concerns a particular two-offset extrapolation. It neither rules out a richer count-dependent family nor determines the cap-free proportional-alphabet minimax limit. The restriction to full-support estimate distributions causes no change in the finite minimax value, since a zero estimate on any history gives infinite worst-case forward KL risk. The full Braess–Sauer journal text was unavailable. The earlier audit consulted the authors’ Oberwolfach report and the published COLT exposition.

[Braess–Sauer, journal record](https://doi.org/10.1016/j.jat.2004.04.010)

[Audit record](../attempts/minimax-kl-large-alphabet/2026-12-05-sol-lit-audit.md)

## References

- R. E. Krichevsky and V. K. Trofimov, "The performance of universal encoding," *IEEE Trans. Inf. Theory* **27**(2), 199–207 (1981).
- D. Braess and T. Sauer, "Bernstein polynomials and learning theory," *J. Approx. Theory* **128**(2), 187–206 (2004).
- L. Paninski, "Variational minimax estimation of discrete distributions under KL loss," *Advances in Neural Information Processing Systems (NeurIPS)* **17** (2004).
- S. Kamath, A. Orlitsky, D. Pichapati, and A. T. Suresh, "On learning distributions from their samples," *Proc. 28th COLT*, PMLR **40**, 1066–1100 (2015).
- A. Orlitsky and A. T. Suresh, "Competitive distribution estimation: Why is Good–Turing good," *Advances in Neural Information Processing Systems (NeurIPS)* **28** (2015).
