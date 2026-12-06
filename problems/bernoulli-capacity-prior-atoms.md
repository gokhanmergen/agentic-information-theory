---
id: bernoulli-capacity-prior-atoms
title: Asymptotic Number of Atoms of the Capacity-Achieving Prior for i.i.d. Bernoulli Samples
summary: For n independent coin flips with unknown bias, the prior distribution that maximizes mutual information between the bias and the sample is always discrete with finitely many atoms. Does the minimum number of atoms grow as n to the power 2/3? An unreviewed proof improves the lower bound to order √(n log n).
status: attempted
category: source-coding
posed_by: Henry H. Mattingly, Mark K. Transtrum, Michael C. Abbott, and Benjamin B. Machta; Yury Polyanskiy and Yihong Wu
posed_year: 2018
tags: [universal-coding, redundancy-capacity, bernoulli-model, reference-prior, discrete-prior]
lean_module: InfoTheory.Problems.BernoulliCapacityPriorAtoms
lean_file: lean/InfoTheory/Problems/BernoulliCapacityPriorAtoms.lean
---

## Statement

Consider the $n$-sample i.i.d. Bernoulli statistical experiment: a parameter $\Theta \in [0, 1]$ is drawn from a prior distribution $\pi$ on $[0, 1]$, and conditionally on $\Theta = \theta$, one observes $X^n = (X_1, \dots, X_n) \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(\theta)$. By sufficiency of the empirical sum $S = \sum_{i=1}^n X_i \sim \mathrm{Binomial}(n, \theta)$, the mutual information satisfies $I(\Theta; X^n) = I(\Theta; S)$.

Let
$$
C_n := \sup_{\pi \in \mathcal{P}([0, 1])} I(\Theta; X^n) = \sup_{\pi \in \mathcal{P}([0, 1])} I(\Theta; S)
$$
be the capacity of the $n$-sample Bernoulli channel (equivalently, the minimax expected KL redundancy of universal source coding for memoryless binary sources). By compactness and Carathéodory's theorem on the $(n+1)$-dimensional simplex of distributions on $\{0, 1, \dots, n\}$, $C_n$ is always achieved by a discrete prior $\pi_n^*$ supported on finitely many atoms in $[0, 1]$. Let $k_n$ be the minimum number of atoms of a capacity-achieving prior for sample size $n$.

**Determine the asymptotic growth rate of $k_n$ as $n \to \infty$; specifically, prove or disprove that**
$$
k_n \asymp n^{2/3},
$$
i.e., that there exist constants $0 < c_1 \le c_2 < \infty$ and $N \in \mathbb{N}$ such that $c_1 n^{2/3} \le k_n \le c_2 n^{2/3}$ for all $n \ge N$.

## Background

In Bayesian statistics (Bernardo's reference priors) and universal source coding (Gallager's redundancy–capacity theorem), the capacity-achieving prior $\pi_n^*$ maximizes the mutual information between the unknown parameter $\Theta$ and the $n$-sample data $X^n$. In the large-sample limit $n \to \infty$, $\pi_n^*$ converges weakly to the continuous Jeffreys prior $\mathrm{Beta}(1/2, 1/2)$ with density $\frac{1}{\pi\sqrt{\theta(1-\theta)}}$ on $(0, 1)$, and the capacity expands as
$$
C_n = \frac{1}{2}\log_2\!\left(\frac{n}{2\pi e}\right) + \log_2 \pi + o(1).
$$

Remarkably, for every finite $n$, the exact optimizer $\pi_n^*$ is **not** continuous — it is a purely atomic distribution whose support size $k_n$ grows slowly with $n$. Understanding how fast $k_n$ grows quantifies the discreteness of exact minimax-optimal priors in exponential families, paralleling the celebrated discreteness phenomenon for amplitude-constrained AWGN channels (Smith 1971; Polyanskiy and Wu 2024, Ch. 13).

## What is known

- **Exact small-$n$ values:** For $n = 1$, $C_1 = 1$ bit and the unique capacity-achieving prior places weight $1/2$ at $\theta = 0$ and weight $1/2$ at $\theta = 1$, giving $k_1 = 2$. Numerical optimization (Mattingly et al. 2018; Abbott and Machta 2019) shows $k_n$ grows very slowly for small $n$ (jumping in discrete steps as $n$ increases).
  - *Correction (2026-12-01).* This entry used to say "$k_n = 2$ for $n = 1, 2$ and $k_n = 3$ for $n = 3, \dots, 6$". That is wrong.
    - $C_2 = \log_2(17/8) > 1$ bit, so $k_2 \ge 3$.
    - $k_5 = 4$, and $k_n \ge 4$ for $n = 6, 7, 8$. This is certified in ball arithmetic using the uniqueness and symmetry results of Zieder et al.
    - Floating-point continuation gives $k_n = 3$ for $n = 2$–$4$, $4$ for $n = 5$–$8$, and so on up to $k_{75} = 15$.
    - See `attempts/bernoulli-capacity-prior-atoms/2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md`.
- **Structure and rigorous bounds (Dytso group).**
  - Zieder, Favano, Barletta and Dytso (arXiv:2401.12818) prove that $\pi_n^*$ is unique and symmetric with atoms at $0$ and $1$, and that $e^{C_n} \le k_n \le 2 + \lfloor n/2 \rfloor$ (with $C_n$ in nats).
  - Baniasadi, Barletta and Dytso (arXiv:2605.12472) prove $k_n = \Omega(\sqrt{n \log\log n})$.
  - An unrefereed refinement (same attempt file) bounds $k_n \le 2 + S_n/2$, where $S_n$ is the number of sign changes of an explicit sequence built from $\Delta^2 \log m$. Numerically this bound is within 1 of $k_n$ for every $n \le 75$.
  - An unreviewed proof (2026-12-02) strengthens the asymptotic lower bound to
    $\liminf_{n\to\infty} k_n/\sqrt{n\ln n}\ge 1/(2\sqrt2)$.
    It also applies to finitely supported priors within $O(n^{-1/2})$ nats of capacity.
    An explicit arcsine grid matches that leading constant at this order of gap.
    The conjectured $n^{2/3}$ growth remains open.
    [Arcsine smoothing proof](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/bernoulli-capacity-prior-atoms/2026-12-02-codex-arcsine-support.md).
  - **Lower bound $k_n = \Omega(n^{2/3})$ via binomial exponential flatness (2026-12-05, unrefereed).** Establishes stretched-exponential interior flatness $E_n(K) = \sum_{s/n \in K}|Q_n^*(s) - e^{-C_n} v_{n,s}| = O(n e^{-c n^{1/3}})$ against the positive harmonic reference output using a $\mathrm{sech}(n^{1/3}(p - p_0))$ weighted KKT inequality, the exact odds-power shift identity $(p/(1-p))^k W_{n,p}(s) = \frac{\binom{n}{s}}{\binom{n}{s+k}} W_{n,p}(s+k)$, Cauchy forward-difference bounds, and binomial characteristic-function frequency splitting. Combined with the count-splitting Chebyshev deconvolution of `2026-12-03-codex-attack-bernoulli-prior.md`, this proves $|\mathrm{supp}(\pi_n^*) \cap J| = \Omega_J(n^{2/3})$ on every compact interior interval $J \subset (0,1)$, settling the lower half $k_n \ge c_1 n^{2/3}$ of the conjecture (the matching upper bound $k_n \le c_2 n^{2/3}$ remains open). [Attempt](../attempts/bernoulli-capacity-prior-atoms/2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md).
- **Trivial upper bound:** Because the sufficient statistic $S$ takes only $n + 1$ values, Carathéodory's theorem (Dubins 1962; Kemperman 1987; Polyanskiy and Wu 2024, Ch. 13, §13.3) yields $k_n \le n + 1$ for every $n \ge 1$.
- **Asymptotic capacity and Jeffreys limit:** Clarke and Barron (1994) and Xie and Barron (1997, 2000) established the asymptotic expansion $C_n = \frac{1}{2}\log_2\!\frac{n}{2\pi e} + \log_2\pi + o(1)$ and weak convergence of $\pi_n^*$ to the Jeffreys prior $\mathrm{Beta}(1/2, 1/2)$.
- **Conjectured $n^{2/3}$ scaling:** Mattingly, Transtrum, Abbott, and Machta (2018) and Abbott and Machta (2019) computed $\pi_n^*$ numerically and gave heuristic scaling arguments predicting $k_n \asymp n^{2/3}$ (with atom spacing scaling as $n^{-2/3}$ in the variance-stabilized arcsine coordinate). Polyanskiy and Wu (2024, Ch. 13, §13.3, p. 248) explicitly highlight this as an open problem: *"It is conjectured that $k_n \asymp n^{2/3}$, but even this is open."*

## Formal statement and certificate

- **Lean statement:** `lean/InfoTheory/Problems/BernoulliCapacityPriorAtoms.lean` defines the binomial transition kernel `binomProb`, the joint distribution `binomJoint` of a $k$-atom prior `(atoms, w)` and sufficient statistic $S \in \mathrm{Fin}(n+1)$, its mutual information `binomMI`, the channel capacity `binomChannelCapacity n`, and the minimum atom count `binomCapacityMinAtoms n`. Merging identical atoms leaves `I(J; S)` unchanged, so `binomCapacityMinAtoms n` is the exact minimum support size $k_n$.
- **Certificate:** `lean/InfoTheory/Known/Certificates/BernoulliCapacityPriorAtoms.lean` proves (kernel-checked, standard axioms only):
  - `binomProb_nonneg` and `binomProb_sum_one`: `binomProb n θ` is a valid probability distribution on `Fin (n + 1)` for every $\theta \in [0, 1]$;
  - `binomChannelCapacity_nonneg`, `binomChannelCapacity_le_log2`, and `binomChannelCapacity_le_logb`: $0 \le C_n \le \log_2(n + 1)$;
  - `one_le_binomChannelCapacity`: $C_n \ge 1$ for all $n \ge 1$ (attained by the two-endpoint prior on $\{0, 1\}$);
  - `binomChannelCapacity_one` and `binomCapacityMinAtoms_one`: exact values $C_1 = 1$ and $k_1 = 2$;
  - `two_le_of_achieves_binomChannelCapacity`: every capacity-achieving prior for $n \ge 1$ has at least $2$ atoms;
  - `binomChannelCapacity_zero` and `binomCapacityMinAtoms_zero`: $C_0 = 0$ and $k_0 = 1$.

## References

- H. H. Mattingly, M. K. Transtrum, M. C. Abbott, and B. B. Machta, "Maximizing the information learned from finite data selects a simple model," *Proc. Natl. Acad. Sci. USA (PNAS)* **115**(8), 1760–1765 (2018).
- M. C. Abbott and B. B. Machta, "A scaling law from discrete to continuous solutions of channel capacity problems in the low-noise limit," *J. Stat. Phys.* **176**, 214–227 (2019).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press (2024), Chapter 13, Section 13.3, p. 248.
- B. S. Clarke and A. R. Barron, "Jeffreys' prior is asymptotically least favorable under entropy risk," *J. Stat. Plann. Inference* **41**(1), 37–60 (1994).
- Q. Xie and A. R. Barron, "Asymptotic minimax regret for data compression, gambling, and prediction," *IEEE Trans. Inf. Theory* **46**(2), 431–445 (2000).
