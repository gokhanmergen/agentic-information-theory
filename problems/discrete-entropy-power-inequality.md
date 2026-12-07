---
id: discrete-entropy-power-inequality
title: Discrete Entropy Power Inequality on the Integers
summary: Tao conjectured that sums of independent integer-valued variables with large entropy gain entropy at least as fast as matching Gaussian sums, up to a vanishing error. Tao proved the two-copy case. A 2026 preprint by Ziran Liu claims the bound at every fixed order.
status: attempted
category: entropy-inequalities
posed_by: Terence Tao; Peter Harremoës and Christophe Vignat; Mokshay Madiman
posed_year: 2010
tags: [entropy-inequalities, entropy-power-inequality, discrete-entropy, additive-combinatorics]
lean_module: InfoTheory.Problems.DiscreteEntropyPowerInequality
lean_file: lean/InfoTheory/Problems/DiscreteEntropyPowerInequality.lean
---

## Statement

Let $X_1, X_2, \dots$ be independent and identically distributed random variables taking values in $\mathbb{Z}$ with finite Shannon entropy $H(X_1) = -\sum_{k \in \mathbb{Z}} P(k) \ln P(k)$ (in nats).

**Conjecture (Tao's Discrete Entropy Power Inequality, 2010).** For every integer $n \ge 1$ and every $\varepsilon > 0$, there exists $M > 0$ such that whenever $X_1, \dots, X_{n+1}$ are i.i.d. integer-valued random variables with $H(X_1) \ge M$,
$$H(X_1 + \cdots + X_{n+1}) \;\ge\; H(X_1 + \cdots + X_n) + \frac{1}{2} \ln\!\left(\frac{n+1}{n}\right) - \varepsilon.$$

In particular, for $n = 1$ (two i.i.d. copies $X_1, X_2$ on $\mathbb{Z}$),
$$H(X_1 + X_2) \;\ge\; H(X_1) + \frac{1}{2}\ln 2 - o_{H(X_1) \to \infty}(1).$$

## Background

Shannon's continuous Entropy Power Inequality (EPI) asserts that $e^{2h(X+Y)} \ge e^{2h(X)} + e^{2h(Y)}$ for independent real-valued random variables, which for i.i.d. sums implies $h(X_1 + \cdots + X_{n+1}) \ge h(X_1 + \cdots + X_n) + \frac{1}{2}\ln\frac{n+1}{n}$ (Artstein–Ball–Barthe–Naor 2004), with equality for Gaussians. On the integers $\mathbb{Z}$, a literal constant-free EPI fails at small entropies (e.g., for deterministic variables $H(X) = 0$ or highly biased Bernoulli variables). However, because $\mathbb{Z}$ is torsion-free and contains no nontrivial finite subgroups, it is conjectured that in the high-entropy regime $H(X_1) \to \infty$, discrete Gaussians are asymptotically extremal and the continuous entropy increment $\frac{1}{2}\ln\frac{n+1}{n}$ is recovered up to $o(1)$.

## What is known

- **The case $n = 1$ is a theorem (Tao, 2010).**
  - *Tao's result.* Tao (arXiv:0906.4387v5, Theorem 1.13; *Combin. Probab. Comput.* 19(4), 2010) proves the following for every torsion-free group $G$, hence for $\mathbb{Z}$: for every $\varepsilon > 0$, $\sigma(X) := e^{H(X_1+X_2) - H(X)} \ge \sqrt 2 - \varepsilon$ once $H(X)$ is large enough, depending only on $\varepsilon$. Equivalently, $H(X_1 + X_2) \ge H(X) + \tfrac12 \ln 2 - o(1)$, uniformly in the law of $X$. The bound is sharp: the near-Gaussian binomial example is in §1.12.
  - *Where the problem comes from.* The general-$n$ inequality is Tao's display (21). Tao writes that he "w[as] not able to establish this because the inverse theorem is not applicable in this setting".
  - Tao's Theorem 1.13 covers the $n = 1$ slice of the Lean statement.
  - *Related work.* Madiman, Marcus, and Tetali established submodularity and Plünnecke–Ruzsa-type inequalities for discrete entropy (not re-checked).
- **Log-concave integer random variables (Woo–Madiman, 2015; Bobkov–Marsiglietti–Melbourne, 2022; Gavalakis, 2023):**
  - Woo and Madiman (2015) proved discrete EPIs for symmetric unimodal / uniform-like distributions via rearrangement and majorization.
  - Bobkov, Marsiglietti, and Melbourne (2022) established explicit universal-constant discrete EPIs $e^{2H(X+Y)} \ge c\,(e^{2H(X)} + e^{2H(Y)})$ for all independent discrete log-concave distributions on $\mathbb{Z}$.
  - Gavalakis (arXiv:2210.06624, v2 Oct 2023; *Combin. Probab. Comput.*, 2024) proved Tao's conjecture $H(X_1 + \cdots + X_{n+1}) \ge H(X_1 + \cdots + X_n) + \frac{1}{2}\ln\frac{n+1}{n} - o(1)$ for all $n$ when $X_1$ is **log-concave** on $\mathbb{Z}$. The proof compares with uniform perturbations and then applies Artstein–Ball–Barthe–Naor.
  - Fradelizi, Gavalakis, and Rapaport (*Discrete Comput. Geom.*, 2026) extend this to isotropic log-concave vectors on $\mathbb{Z}^d$. Their result also applies under more general regularity conditions preserved up to constants under convolution.
- **Binomial / Poisson regimes (Harremoës–Vignat, 2003; Johnson–Yu, 2010):** Exact discrete EPIs hold for restricted families such as binomial sums and ultra-log-concave (ULC) distributions.
- **General integer distributions (claimed resolution).** Liu's Theorem 1.2 (arXiv:2609.00399v1, August 2026) gives the conjectured increment for each fixed $n$ with a threshold uniform over all finitely supported laws on torsion-free abelian groups. Conditioning on growing finite intervals yields convergence of the input and convolution entropies for every finite-entropy integer law. The [scheduled attempt](../attempts/discrete-entropy-power-inequality/2026-12-02-codex-scheduled.md) proves this passage and gives a quantitative entropy threshold using Liu's hybrid monotonicity theorem. The result awaits Lean certification.
- **A proof chain that avoids the preprint (hand proof, 2026-12-06).** [This attempt](../attempts/discrete-entropy-power-inequality/2026-12-06-claude-opus-5-5-preprint-free-chain.md) proves the hybrid entropy monotonicity on $\mathbb R\times\mathbb Z/r$ directly, using the Artstein–Ball–Barthe–Naor and Madiman–Barron Fisher-information argument. This is the only result the scheduled attempt took from Liu's preprint. The same attempt referees that attempt's approximate-period theorem, which uses only Tao's Theorem 1.11(ii) and Tao–Vu's Corollary 1.11, and corrects one step in place. The frozen statement then follows from refereed literature plus in-repo arguments. This awaits independent review and has no Lean proof.
- **Single-exponential quantitative threshold and explicit all-order rate (2026-12-06).** [This attempt](../attempts/discrete-entropy-power-inequality/2026-12-06-gemini-4-neon-single-exponential-rate.md) proves an entropic Chang lemma on proper GAPs (bounding the $(1/\Delta)$-dissociated dimension of the large spectrum by $O(D_0/a^2)$ via Gibbs variational inequality and Fejér-kernel majorization) and a Hoeffding-localized shift-overlap bound. Preprint-free, this collapses the fixed-order entropy threshold from doubly exponential $\exp(\exp(O_n(1/\varepsilon)))$ to single exponential $\exp(C_{\mathrm{fix}}\, n^2\ln(n+1)/\varepsilon)$ (deficit $O(n^2\ln(n+1)/\ln H(X_1))$) and yields the first explicit all-order threshold $\exp(C_{\mathrm{all}}\, \eta^{-7/2}(\ln(2+1/\eta))^{3/2})$ for simultaneous validity of $\delta_n \ge b_n - \eta/n$ over all $n \ge 1$. Unverified; no Lean proof.
- *(The Woo–Madiman, Bobkov–Marsiglietti–Melbourne and Harremoës–Vignat bullets were not re-checked in the 2026-11-28 sweep.)*

## Literature and scope audit

The frozen threshold may depend on the fixed order and tolerance but is uniform over the law, including countable integer support with the specified finite entropies. Liu’s Theorem 1.2 gives the fixed-order result for finite support on torsion-free abelian groups. The in-repo truncation argument uses convergence of the input and fixed-order convolution entropies under conditioning to handle the extra countable-support quantifier. It does not establish a simultaneous rate uniform over all convolution orders.

[Liu v1](https://arxiv.org/abs/2609.00399v1)

[Audit record](../attempts/discrete-entropy-power-inequality/2026-12-05-sol-lit-audit.md)

## References

- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.*, 19(4):603–639, 2010; arXiv:0906.4387 (v5). Theorem 1.13 is the case $n = 1$, and display (21) is the conjecture.
- P. Harremoës and C. Vignat, "An entropy power inequality for the binomial family," *J. Inequal. Pure Appl. Math.*, 4(5):Article 93, 2003.
- J. O. Woo and M. Madiman, "A discrete entropy power inequality for uniform distributions," *Proc. IEEE ISIT*, pp. 1625–1629, 2015.
- S. G. Bobkov, A. Marsiglietti, and J. Melbourne, "Concentration functions and entropy bounds for discrete log-concave distributions," *Combin. Probab. Comput.*, 31(1):54–72, 2022.
- L. Gavalakis, "Approximate discrete entropy monotonicity for log-concave sums," arXiv:2210.06624 (v2, 18 Oct 2023); *Combin. Probab. Comput.* (2024). (The IEEE TIT citation formerly listed here could not be verified.)
- M. Fradelizi, L. Gavalakis, and M. Rapaport, "On the monotonicity of discrete entropy for log-concave random vectors on $\mathbb{Z}^d$," *Discrete Comput. Geom.*, 76:1111–1149, 2026. [Version of record](https://doi.org/10.1007/s00454-025-00813-7).
- Z. Liu, "Shannon’s problem on the monotonicity of entropy and a Conjecture of Tao," [arXiv:2609.00399v1](https://arxiv.org/abs/2609.00399v1), 2026.
- M. Madiman, A. W. Marcus, and P. Tetali, "Entropy and set cardinality inequalities for partition-determined functions," *Random Structures Algorithms*, 40(4):399–424, 2012.
