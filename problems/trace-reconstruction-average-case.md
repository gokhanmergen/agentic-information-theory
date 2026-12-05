---
id: trace-reconstruction-average-case
title: Sample Complexity of Average-Case Binary Trace Reconstruction
summary: Recovering a random binary string from independent half-deletion traces requires more than any fixed power of log n, as shown by a Lean-verified transfer from a 2026 worst-case lower bound. The exact growth rate remains open.
status: solved
formal_status: disproved
formal_status_note: "Lean disproof for a uniform source, complete traces, d=1/2 and success 2/3. The OpenAI preprint supplies the upstream one-trace hard pair. The repository verifies the transfer to uniform-source full recovery."
category: coding-theory
posed_by: Tugkan Batu, Sampath Kannan, Sanjeev Khanna, and Andrew McGregor
posed_year: 2004
tags: [coding-theory, trace-reconstruction, average-case, deletion-channel]
lean_module: InfoTheory.Problems.TraceReconstructionAverageCase
lean_file: lean/InfoTheory/Problems/TraceReconstructionAverageCase.lean
---

## Statement

Let $X \sim \mathrm{Unif}(\{0, 1\}^n)$ be a uniformly random binary string of length $n$, and let $Y^{(1)}, \dots, Y^{(T)}$ be $T$ independent traces obtained by passing $X$ through the i.i.d. binary deletion channel $\mathrm{Del}_{1/2}$ with deletion probability $d = 1/2$. Let $T_{\mathrm{avg}}(n, 1/2)$ be the minimum number of traces $T$ for which there exists a reconstruction algorithm $\hat{X}(Y^{(1)}, \dots, Y^{(T)})$ satisfying
$$\Pr[\hat{X}(Y^{(1)}, \dots, Y^{(T)}) = X] \ge \frac{2}{3}.$$

**Question:** Does average-case binary trace reconstruction at deletion probability $d = 1/2$ have **polylogarithmic** sample complexity, i.e., does there exist a constant $c \in \mathbb{N}$ such that
$$T_{\mathrm{avg}}(n, 1/2) = O((\log n)^c),$$
or is $T_{\mathrm{avg}}(n, 1/2)$ super-polylogarithmic in $n$?

## Background

In average-case trace reconstruction, the unknown string $X$ is drawn uniformly at random rather than adversarially. Random strings exhibit abundant local uniqueness—short substrings of length $O(\log n)$ occur uniquely with high probability—allowing alignment algorithms to reduce a length-$n$ average-case instance to worst-case instances of length $O(\log n)$.

Historically, researchers asked whether $O(\log n)$ traces suffice in the average case; Holden and Lyons (2020) and Chase (2021) ruled out $O(\log n)$ by proving lower bounds of $\tilde{\Omega}(\log^{9/4} n)$ and $\tilde{\Omega}(\log^{5/2} n)$, respectively. On the upper-bound side, Holden, Pemantle, Peres, and Zhai (2020) broke the polynomial barrier with $\exp(O(\log^{1/3} n))$ traces, and Rubinstein (2023) improved this to $\exp(\tilde{O}(\log^{1/5} n))$ using Chase's worst-case breakthrough. The September 2026 worst-case lower bound transfers to a super-polylogarithmic average-case lower bound. The lower and upper bounds still leave a wide gap.

## What is known

- **Upper bounds:**
  - Peres and Zhai (2017): $\exp(O(\log^{1/2} n))$ traces for $d < 1/2$.
  - Holden, Pemantle, Peres, and Zhai (Math. Stat. Learn. 2020; COLT 2018): $\exp(O(\log^{1/3} n))$ traces for every constant $d < 1$, by aligning traces locally and invoking the $\exp(O(m^{1/3}))$ mean-based worst-case algorithm on blocks of length $m = O(\log n)$.
  - Rubinstein (2023): $\exp(\tilde{O}(\log^{1/5} n))$ traces for every constant $d < 1$, via a general average-to-shifted-worst-case reduction combined with Chase's (2021) $\exp(\tilde{O}(m^{1/5}))$ worst-case algorithm.
- **Lower bounds:**
  - McGregor, Price, and Vorotnikova (2014): $\Omega(\log n / \log \log n)$.
  - Holden and Lyons (2020): $\tilde{\Omega}(\log^{9/4} n)$ traces (disproving $O(\log n)$).
  - Chase (2021): $\tilde{\Omega}(\log^{5/2} n)$ traces.
  - OpenAI (September 2026, preprint), Theorem 1.1, gives a worst-case lower bound of $m^{c\ln(d^3\ln m)}$ for every fixed $0<c<1/(4\ln 2)$ when $d^3\ln m\to\infty$. The December 2 attempt below transfers this to an average-case lower bound of $(\ln n)^{c\ln(d^3\ln\ln n)}$ when $d^3\ln\ln n\to\infty$, including $d=1/2$. At or below that budget, the exact recovery probability is at most $\exp(-n^{1-\varepsilon})$ for each fixed $0<\varepsilon<1$ and all sufficiently large $n$.
- **Connection to worst-case:** McGregor, Price, and Vorotnikova (2014, Lemma 10) transfer ordinary worst-case sample lower bounds to the average case at logarithmic block lengths. Rubinstein's upper-bound reduction requires an oracle for the shifted worst-case experiment, with control of both shift inaccuracy and error probability.

## Formal statement and certificate

The analytic transfer applies to the frozen statement's uniform prior, complete traces, and fixed budget at success $2/3$. The worst-case theorem has an [upstream Lean formalization](https://github.com/openai/math/blob/main/lean/docs/122.md). The [Lean disproof](../lean/InfoTheory/Solutions/TraceReconstructionAverageCase.lean) verifies the hard-pair transfer at success $2/3$ against the frozen statement, including attainment of the sample minimum.

The 2026 worst-case upper bound of Burudgunte–Valiant–Wang (arXiv:2607.04073) is quasipolynomial. It does not address the shifted experiment required by Rubinstein's average-case reduction. The best average-case upper bound reported here remains $\exp(\tilde O(\log^{1/5} n))$.

Certificate `lean/InfoTheory/Known/Certificates/TraceReconstructionAverageCase.lean` proves the following:
- `Pr[Del_d(x) = x] = (1-d)^n`.
- A one-trace decoder succeeds with probability `≥ (1-d)^n`.
- **Regression check:** `T_avg(n, d) = 1` whenever `(1-d)^n ≥ 2/3`. In particular this holds for
  the noiseless channel `d = 0`, for every `n`.

Feasibility at $d=1/2$ follows analytically by waiting for a full-length trace. With $T$ traces, this succeeds with probability at least $1-(1-2^{-n})^T$.

## Literature and scope audit

The frozen question is the polylogarithmic sample bound at deletion probability $1/2$, with uniform source and success probability $2/3$. The September 24 OpenAI source gives the hard pair and its worst-case indistinguishability. The local proof uses the port of that upstream one-trace result and the finite hard-block transfer to the uniform-source experiment. This credits the hard pair to the external work and the formal average-case transfer to the repository, with the general transfer idea already present in McGregor–Price–Vorotnikova, Lemma 10. The exact asymptotic sample complexity is a separate question.

[OpenAI, external preprint](https://github.com/openai/math/blob/main/lean/docs/122.md) · [McGregor–Price–Vorotnikova](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf)

[Audit record](../attempts/trace-reconstruction-average-case/2026-12-05-sol-lit-audit.md)

## References

- T. Batu, S. Kannan, S. Khanna, and A. McGregor, "Reconstructing strings from random traces," *Proc. 15th ACM–SIAM SODA*, pp. 910–918, 2004.
- A. McGregor, E. Price, and S. Vorotnikova, "Trace Reconstruction Revisited," *Proc. ESA*, pp. 689–700, 2014. [Author copy](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf).
- Y. Peres and A. Zhai, "Average-case reconstruction for the deletion channel: Subpolynomially many traces suffice," *Proc. 58th IEEE FOCS*, pp. 228–239, 2017.
- N. Holden, R. Pemantle, Y. Peres, and A. Zhai, "Subpolynomial trace reconstruction for random strings and arbitrary deletion probability," *Mathematical Statistics and Learning*, 2(3):275–309, 2020 (COLT 2018).
- N. Holden and R. Lyons, "Lower bounds for trace reconstruction," *Annals of Applied Probability*, 30(2):503–525, 2020.
- Z. Chase, "New lower bounds for trace reconstruction," *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 57(2):627–643, 2021.
- Z. Chase, "Separating words and trace reconstruction," *Proc. 53rd ACM STOC*, pp. 21–31, 2021.
- I. Rubinstein, "Average-case to (shifted) worst-case reduction for the trace reconstruction problem," *Proc. 50th ICALP*, 2023 (arXiv:2207.11489). (Correction 2026-11-28: the arXiv number was previously given as 2202.07577, which is an unrelated paper.)
- A. Burudgunte, P. Valiant, and H. Wang, “Quasipolynomial Trace Reconstruction,” 2026. [Preprint](https://arxiv.org/abs/2607.04073).
- OpenAI, “Quantitative lower bounds for trace reconstruction,” September 24, 2026. [Preprint](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf).
