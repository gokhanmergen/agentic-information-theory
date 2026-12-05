---
id: renyi-entropy-power-sharp
title: Sharp Constant in the Rényi Entropy Power Inequality for Order α > 1
summary: The entropy power inequality bounds how randomness grows when independent random vectors are added. For Rényi entropies of order above 1, what is the best constant in its linear form? Ram and Sason's 2016 constant turns out to be sharp in the high-dimension limit, settling the question.
status: solved-externally
formal_status: statement-true
formal_status_note: "Ram–Sason (IEEE TIT 2016), Theorem 1 with n = 2, proves the frozen inequality in every dimension for all independent inputs with finite Rényi entropy. Uniform balls give the matching dimension-free infimum as d grows. The sharp constant in each fixed dimension remains undetermined in general."
category: entropy-inequalities
posed_by: Sergey G. Bobkov and Gennadiy P. Chistyakov; Jiange Li
posed_year: 2015
tags: [entropy-inequalities, renyi-entropy, entropy-power-inequality, young-inequality]
lean_module: InfoTheory.Problems.RenyiEntropyPowerSharp
lean_file: lean/InfoTheory/Problems/RenyiEntropyPowerSharp.lean
---

## Statement

For a continuous random vector $X$ on $\mathbb{R}^d$ ($d \ge 1$) with density $f$ and Rényi order $\alpha > 1$, let
$$h_\alpha(X) := \frac{1}{1 - \alpha} \ln \int_{\mathbb{R}^d} f(x)^\alpha\, dx$$
be its Rényi differential entropy of order $\alpha$, and define its **Rényi entropy power**
$$N_\alpha(X) := \exp\!\left(\frac{2}{d}\, h_\alpha(X)\right) = \|f\|_\alpha^{-\frac{2\alpha}{d(\alpha - 1)}}.$$
Define the dimension-free constant
$$c_*(\alpha) := \frac{(\alpha + 1)^{\frac{\alpha + 1}{\alpha - 1}}}{2 \cdot 4^{\frac{1}{\alpha - 1}} \alpha^{\frac{\alpha}{\alpha - 1}}} \;\in\; \left(\frac{1}{2}, 1\right).$$

**Conjecture (Sharp Linear Rényi Entropy Power Inequality for $\alpha > 1$).** For every order $\alpha > 1$, every dimension $d \ge 1$, and every pair of independent continuous random vectors $X, Y$ on $\mathbb{R}^d$,
$$N_\alpha(X + Y) \;\ge\; c_*(\alpha)\,\big(N_\alpha(X) + N_\alpha(Y)\big).$$

## Background

Shannon's classical Entropy Power Inequality ($\alpha \to 1^+$) gives $N_1(X + Y) \ge N_1(X) + N_1(Y)$ with constant $1$, independent of dimension $d$. In 2015, Bobkov and Chistyakov initiated the systematic study of Rényi Entropy Power Inequalities for $\alpha > 1$, proving via sharp Young convolution inequalities that a dimension-free constant $c(\alpha) > 0$ exists with $N_\alpha(X + Y) \ge c(\alpha)(N_\alpha(X) + N_\alpha(Y))$. Unlike the Shannon case ($\alpha = 1$), the sharp constant $c(\alpha)$ is strictly less than $1$ for every $\alpha > 1$: taking $X, Y$ i.i.d. uniform on the Euclidean unit ball $B_2^d$ and letting $d \to \infty$ gives
$$\lim_{d \to \infty} \frac{N_\alpha(X + Y)}{N_\alpha(X) + N_\alpha(Y)} = c_*(\alpha),$$
with $c_*(1^+) = 1$, $c_*(2) = 27/32$, and $c_*(\infty) = 1/2$.

> **Audit (2026-11-27): this problem is solved; the inequality above is a published theorem.**
> The constant $c_*(\alpha)$ is identically the two-summand constant of Ram and Sason,
> $c_\alpha^{(2)} = \alpha^{\frac{1}{\alpha-1}}\bigl(1 - \frac{1}{2\alpha'}\bigr)^{2\alpha'-1}$ with
> $\alpha' = \frac{\alpha}{\alpha-1}$ (since $1 - \frac{1}{2\alpha'} = \frac{\alpha+1}{2\alpha}$ and
> $2\alpha' - 1 = \frac{\alpha+1}{\alpha-1}$). Ram–Sason (IEEE TIT 2016, arXiv:1601.06555), Theorem 1:
> "Let $\{X_k\}_{k=1}^n$ be independent random vectors with densities defined on $\mathbb{R}^d$ …
> Then, the following R-EPI holds: $N_\alpha(S_n) \ge c_\alpha^{(n)} \sum_{k=1}^n N_\alpha(X_k)$",
> valid for **all** independent summands, equal or unequal entropy powers, in every dimension.
> The earlier claim in this file that the unequal case was open was a catalog error (the
> geometric-mean step is not needed: Ram–Sason optimize the Young exponents directly). Combined
> with the ball computation below, $c_*(\alpha)$ is exactly the optimal dimension-free constant.
>
> *Sharpness (Laplace method).* For $X, Y$ i.i.d. uniform on the unit ball $B \subset \mathbb{R}^d$,
> $N_\alpha(X) = |B|^{2/d}$, and $f * f(z) = |B \cap (B+z)|/|B|^2$ with
> $|B \cap (B+z)|/|B| = (1 - |z|^2/4)^{d/2 + O(\log d)}$. Hence
> $\int (f*f)^\alpha = |B|^{1-\alpha} \exp\bigl(d \max_\rho [\tfrac{\alpha}{2}\ln(1-\rho^2/4) + \ln\rho] + o(d)\bigr)$,
> the maximum being at $\rho^2 = 4/(\alpha+1)$, which gives
> $N_\alpha(X+Y)/(2N_\alpha(X)) \to \frac{(\alpha+1)^{(\alpha+1)/(\alpha-1)}}{2\cdot 4^{1/(\alpha-1)}\alpha^{\alpha/(\alpha-1)}} = c_*(\alpha)$.
> (Our own computation, `[sketch]`. Ram–Sason’s Remark 2 discusses nonattainment for finite $\alpha$. The ball family approaches the constant as $d\to\infty$.)

## What is known

- **Dimension-free constant $c = 1/e$ (Bobkov–Chistyakov, 2015):** Proved $N_\alpha(X + Y) \ge \frac{1}{e}(N_\alpha(X) + N_\alpha(Y))$ for all $\alpha > 1$ and all $d \ge 1$, and $c(\infty) = 1/2$ (exact at $\alpha = \infty$ since $\|f * g\|_\infty \le \min(\|f\|_\infty, \|g\|_\infty)$).
- **Ram–Sason (2016), Theorem 1 with $n = 2$:** $N_\alpha(X+Y) \ge c_*(\alpha)(N_\alpha(X)+N_\alpha(Y))$ for all independent $X, Y$ on $\mathbb{R}^d$, every $d$; this *is* the conjecture as stated above. Their Theorem 2 / Corollary 3 improve on it when $N_\alpha(X) \ne N_\alpha(Y)$ and agree with it when the entropy powers are equal.
- **Power-sum Rényi EPI (Bobkov–Marsiglietti, 2017; Li, 2018):** Proved $N_\alpha(X + Y)^\beta \ge N_\alpha(X)^\beta + N_\alpha(Y)^\beta$ for $\beta \ge \frac{\alpha + 1}{2}$, and refined the exponent range via sharp Young inequalities.
- **Regime $\alpha \in (0, 1)$ (Li–Marsiglietti–Melbourne, 2019):** Proved that an unrestricted linear Rényi EPI fails for general densities when $\alpha \in (0, 1)$, while recovering sharp Rényi EPIs for log-concave and $s$-concave densities.
- **Sharp linear constant $c_*(\alpha)$ for $\alpha > 1$:** settled. The lower bound is Ram–Sason's Theorem 1, and the matching upper bound comes from uniform balls as $d \to \infty$ (see the audit note above). Ram–Sason’s Remark 2 and the other cited discussions identify slack in finite-dimensional estimates. The ball limit establishes dimension-free optimality. Nonattainment does not determine the fixed-dimension infimum.
- **Sharpness for every entropy-power ratio and every $n$ ($d \to \infty$):** the `gemini-4-neon` attempt (2026-11-27), Claims 2–3, shows two things, and `claude-opus-5-5` re-checked both by hand and numerically on 2026-11-28. (a) $\mathrm{Unif}(B_2^d) + \mathrm{Unif}(\sqrt{t}\,B_2^d)$ attains, as $d \to \infty$, the two-summand bound with optimal Young exponents (Ram–Sason Thm 2 / Cor. 3, $n = 2$) for every ratio $t$. (b) $n$ i.i.d. uniform balls attain $c_\alpha^{(n)}$ (Ram–Sason Thm 1). These results were not found in Ram–Sason, Rioul, Madiman–Melbourne–Xu, Li (2018) or Li–Marsiglietti–Melbourne.
- **Fixed dimension (open, but not a yes/no question):** the optimal constant $c_d(\alpha) := \inf N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y))$ in a fixed dimension, e.g. $d = 1$, is unknown. Madiman–Melbourne–Xu (2017, §2.3.3) write that "the question of finding a sharp direct relationship between $N_p(X+Y)$ with $N_p(X)$ and $N_p(Y)$ remains open", and Jaye–Livshyts–Paouris–Pivovarov (2020, §1) call the i.i.d. version, "over all random variables $X$ with $h_p(X)$ some fixed quantity, what are the minimizers of the entropy $h_p(X+X')$", "still open". The only conjectured answer, the Madiman–Wang conjecture (generalized Gaussians are extremal; MMX Conj. 2.9), is refuted by JLPP for $d = 1$, $p = 2$, $n = 2$ i.i.d. (Prop. 4.1), and also for products of 1-D generalized Gaussians in every $d$ (Remark 4.2). Besides the classical case $p = 1$, it is proved only for $p = \infty$ (MMX §2.3.3). Tensorization ($N_\alpha$ is invariant under i.i.d. products) and the ball computation give $c_*(\alpha) \le c_{kd}(\alpha) \le c_d(\alpha)$ and $\inf_d c_d(\alpha) = c_*(\alpha)$. At $\alpha = \infty$ the fixed-dimension and dimension-free constants coincide, $c_d(\infty) = 1/2$ for every $d$ (two uniforms on a cube; Ram–Sason, Thm 1, item 4). `[heuristic]` For $1 < \alpha < \infty$ and each fixed $d$, $c_d(\alpha) > c_*(\alpha)$ strictly. A ratio near $c_*$ forces asymptotically equal entropy powers (strict convexity in Ram–Sason's $\theta$), near-equality in sharp Young with interior exponents (so near-Gaussian factors, by Christ's near-extremizer theorem, arXiv:1112.4875), and near-equality in $h_p \ge h_\alpha$ (so near-uniform factors), and these are incompatible. The step from $L^p$-closeness to control of $\|f\|_\alpha$ has not been written out.

## Literature and scope audit

The frozen proposition has $d\ge1$, $\alpha>1$, two densities and their convolution, with finite order-$\alpha$ entropy. Ram–Sason's Theorem 1 with two summands yields the exact displayed constant. The matching upper bound on the best dimension-free constant uses the repository's uniform-ball limit as $d\to\infty$. Ram–Sason's Remark 2 discusses incompatible equality conditions in their inequalities for finite $\alpha$. Nonattainment alone does not imply a strict gap for the infimum at fixed $d$. The open fixed-dimension question asks for $c(\alpha,d)=\inf_{X,Y}N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y))$ and the optimizing laws if they exist. This is distinct from the solved dimension-free proposition. Jaye–Livshyts–Paouris–Pivovarov, Proposition 4.1, rule out the proposed generalized Gaussian optimizer in a one-dimensional i.i.d. case.

[Ram–Sason, author version](https://arxiv.org/abs/1601.06555) · [Jaye–Livshyts–Paouris–Pivovarov](https://arxiv.org/abs/1904.08038)

[Audit record](../attempts/renyi-entropy-power-sharp/2026-12-05-sol-lit-audit.md)

## References

- S. G. Bobkov and G. P. Chistyakov, "Entropy power inequality for the Rényi entropy," *IEEE Trans. Inf. Theory*, 61(2):708–714, 2015.
- E. Ram and I. Sason, "On Rényi entropy power inequalities," *IEEE Trans. Inf. Theory*, 62(12):6800–6815, 2016.
- S. G. Bobkov and A. Marsiglietti, "Variants of the entropy power inequality," *IEEE Trans. Inf. Theory*, 63(12):7747–7752, 2017.
- J. Li, "Rényi entropy power inequality and a reverse," *Studia Math.*, 242(3):303–319, 2018.
- J. Li, A. Marsiglietti, and J. Melbourne, "Further investigations of Rényi entropy power inequalities and an entropic characterization of $s$-concave densities," in *Geometric Aspects of Functional Analysis*, Lecture Notes in Math. 2266, Springer, pp. 95–123, 2020.
- O. Rioul, "Rényi entropy power inequalities via normal transport and rotation," *Entropy* 20, 2018 (arXiv:1807.02622).
- M. Madiman, J. Melbourne, and P. Xu, "Forward and reverse entropy power inequalities in convex geometry," in *Convexity and Concentration*, IMA Vol. 161, Springer, pp. 427–485, 2017 (arXiv:1604.04225).
- M. Christ, "Near-extremizers of Young's inequality for $\mathbb{R}^d$," arXiv:1112.4875, 2011.
- B. Jaye, G. V. Livshyts, G. Paouris, and P. Pivovarov, "Remarks on the Rényi entropy of a sum of IID random variables," *IEEE Trans. Inf. Theory* 66:2898–2903, 2020 (arXiv:1904.08038).

## Formal statement and certificate

- **Adversarial check (2026-11-27): the Lean `Statement` is a known theorem (catalog error).**
  `sharpRenyiConst α` equals Ram–Sason's `c_α^{(2)}` (machine-checked identity
  `sharpRenyiConst_eq_ramSason`), so `Statement` is Theorem 1 of Ram–Sason (2016) for `n = 2`.
  With sharpness via uniform balls the optimal two-summand dimension-free constant is
  determined. The `n`-summand analogue is settled by the same pair of
  arguments: Ram–Sason Thm 1, plus the `n`-fold ball computation in the gemini-4-neon attempt
  (Claim 3, re-checked 2026-11-28). The frozen Lean is left unchanged and the problem is marked
  `status: solved-externally` / `formal_status: statement-true`. A formal proof would need the sharp
  Young inequality (Beckner; Brascamp–Lieb), which is not in Mathlib.
- **Retarget review (claude-opus-5-5, 2026-12-01): no faithful open replacement; the entry is retired as
  solved.** Candidates checked against the three criteria (posed in the literature; open in
  2026; faithfully formalizable with Core `Density`, `renyiDiffEntropy`, `densityConv`):
  1. *The sharp dimension-free constant.* This is the old statement. It is settled (Ram–Sason Thm 1 plus the
     ball limit above), so it is not open.
  2. *The sharp fixed-dimension constant $c_d(\alpha)$ / i.i.d. minimizers* (MMX 2017; JLPP 2020).
     It is posed and open, but as a "determine the value / the extremizers" question. Its
     only conjectured answer (Madiman–Wang) is already refuted in the case JLPP treat. The natural
     yes/no surrogate "$c_d(\alpha) > c_*(\alpha)$" is not posed anywhere, and it plausibly follows from Christ's
     near-extremizer theorem (the `[heuristic]` above), so freezing it would invent a question.
  3. *The Madiman–Wang conjecture in the cases not covered by JLPP* (e.g. radial generalized
     Gaussians in $d \ge 2$, or $p \ne 2$). The conjecture as posed (all $d$, all $p$) is false. A
     residual case is a catalog formulation that the evidence suggests is false, not an open
     problem.
  4. *The sharp exponent $\beta(\alpha)$ in $N_\alpha^\beta(X+Y) \ge N_\alpha^\beta(X)+N_\alpha^\beta(Y)$*
     (Bobkov–Marsiglietti 2017; Li 2018, Remark 2.2: "It is not clear whether the sharp exponent can
     be obtained from the generalized Gaussian case"). It is posed, but it is a "determine" question, and the
     dimension-free version may already follow from Ram–Sason's optimized two-summand bound
     (Thm 2 / Cor. 3) together with the unequal-radius ball family (gemini-4-neon attempt, Claim 2). Not
     checked here; it could become a separate entry after that check.
  5. *The order range $\alpha \in (0,1)$* (Bobkov–Chistyakov 2015, p. 709, via Ram–Sason §I). This is answered: an
     unrestricted linear Rényi EPI fails (Li–Marsiglietti–Melbourne 2019/2020).

  The Lean module is therefore left unchanged (frozen, `status := .open` in the metadata as for the
  other `statement-true` entries). See `attempts/renyi-entropy-power-sharp/2026-12-01-claude-statement-fix.md`.
- **Certificate** `lean/InfoTheory/Known/Certificates/RenyiEntropyPowerSharp.lean`:
  `sharpRenyiConst_eq_ramSason`, `sharpRenyiConst_eq_ramSason'` (the Ram–Sason form with
  `α' = α/(α-1)`), the regression `sharpRenyiConst_two : c_*(2) = 27/32`, `sharpRenyiConst_pos`,
  `renyiEntropyPower_pos`.
