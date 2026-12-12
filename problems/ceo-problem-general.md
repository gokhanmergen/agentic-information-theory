---
id: ceo-problem-general
title: Rate-Distortion Region of the General Discrete Memoryless CEO Problem
summary: Two sensors each see a noisy copy of a hidden binary source and separately compress it for a central decoder (the CEO). Which combinations of rates and reconstruction error are achievable? The question is whether the standard Berger–Tung scheme is optimal in this binary symmetric case.
status: partially-solved
category: source-coding
posed_by: Toby Berger, Zhen Zhang, and Harish Viswanathan
posed_year: 1996
tags: [source-coding, ceo-problem, rate-distortion, berger-tung, distributed-source-coding]
lean_module: InfoTheory.Problems.CeoProblemGeneral
lean_file: lean/InfoTheory/Problems/CeoProblemGeneral.lean
---

## Statement

In the two-agent **discrete memoryless CEO problem**, a hidden source $X \sim P_X$ over a
finite alphabet $\mathcal{X}$ is observed through two conditionally independent discrete
memoryless channels $W_1(y_1 \mid x)$ and $W_2(y_2 \mid x)$ (so $Y_1 - X - Y_2$). Two
non-communicating agents observe $Y_1^n$ and $Y_2^n$ and send descriptions at rates $R_1$
and $R_2$ to a Chief Executive Officer (CEO) decoder, which reconstructs $\hat{X}^n$ to
meet an expected single-letter distortion constraint
$\frac{1}{n} \sum_{i=1}^n \mathbb{E}[d(X_i, \hat{X}_i)] \le D$.

The **Berger–Tung inner bound** for the CEO problem (Berger–Zhang–Viswanathan 1996;
El Gamal–Kim 2011, Section 12.4) consists of the closure of all triples $(R_1, R_2, D)$
for which there exist a time-sharing variable $Q$, conditional distributions
$p(u_1 \mid y_1, q)$ and $p(u_2 \mid y_2, q)$ inducing
$p(q) P_X(x) W_1(y_1 \mid x) W_2(y_2 \mid x) p(u_1 \mid y_1, q) p(u_2 \mid y_2, q)$, and a
reconstruction function $g(u_1, u_2, q) \in \hat{\mathcal{X}}$ such that
$\mathbb{E}[d(X, g(U_1, U_2, Q))] \le D$ and:
$$
\begin{aligned}
R_1 &\ge I(Y_1; U_1 \mid U_2, Q), \\
R_2 &\ge I(Y_2; U_2 \mid U_1, Q), \\
R_1 + R_2 &\ge I(Y_1, Y_2; U_1, U_2 \mid Q).
\end{aligned}
$$

**Open question (as formalized in Lean): for the binary symmetric CEO problem
($X \sim \mathrm{Bern}(1/2)$, $W_1 = \mathrm{BSC}(p_1)$, $W_2 = \mathrm{BSC}(p_2)$ with
$p_1, p_2 \in (0, 1/2)$, Hamming distortion, $0 \le D \le 1/2$), does the closure of this
Berger–Tung inner bound equal the exact operational rate-distortion region?**

> **Statement-text fix (2026-11-28, claude-opus-5-5).** This section used to ask whether
> Berger–Tung is tight "for every discrete memoryless two-agent CEO source and every
> single-letter distortion measure". That universal question has a known **negative** answer.
> - *The reduction.* Take $X = (Y_1, Y_2)$ and let $W_1, W_2$ be the coordinate projections.
>   Then $Y_1 - X - Y_2$ holds trivially, so every two-terminal problem with a joint distortion
>   is a CEO instance.
> - *The counterexample.* With $(Y_1, Y_2) \sim \mathrm{DSBS}(p)$ and
>   $d(x, \hat x) = \mathbf 1[\hat x \ne y_1 \oplus y_2]$, Körner–Marton linear coding achieves
>   $(h(p), h(p), 0)$. Every Berger–Tung point with $D = 0$ needs
>   $R_1 + R_2 \ge 1 + h(p)$ [sketch, see the attempt below].
>
> The frozen Lean `Statement` always asked only the binary symmetric question, which is open.
> This fix aligns the text with it; the Lean was not changed. See
> `attempts/ceo-problem-general/2026-11-28-claude-opus-5-5-statement-text-audit.md`.

## Background

Introduced by Berger, Zhang, and Viswanathan (1996) to model distributed estimation and
sensor networks in which multiple noisy observers report to a fusion center without
inter-agent communication, the CEO problem is a structured specialization of multiterminal
source coding in which the observations are conditionally independent given the target
source ($Y_1 - X - Y_2$) and only the hidden source $X$ is reconstructed. Conditional
independence alone does not rule out structured-coding gains. Taking $X = (Y_1, Y_2)$ with
deterministic observation channels embeds every two-terminal problem with a joint distortion,
including Körner–Marton's modulo-2 sum, so Berger–Tung is not universally tight for CEO
instances. The open question concerns natural noisy instances; the canonical one is the binary
symmetric CEO problem, which is the frozen Lean statement.

## What is known

- **Exact operational sum rate and complete symmetric rate-distortion region (2026-12-06, unrefereed).**
  Using an $X^{-i}$-conditioned decomposition of $I(Y_1^n, Y_2^n; M_1, M_2)$ together with a new
  two-variable power-sum inequality $\mathbb{E}[|S_1|^{2m}] + \mathbb{E}[|S_2|^{2m}] \ge (\mathbb{E}[|S_1 + S_2|])^{2m}$
  for independent mean-zero variables, it is proved that for all $0 < p_1 \le p_2 < 1/2$ and all
  $D \in [p_1, 1/2]$, the exact operational minimum sum rate equals $R_1(p_1, D) = 1 - h_2\big(\tfrac{D - p_1}{1 - 2p_1}\big)$
  (and likewise for every weighted face $R_1 + \mu R_2$ with $\mu \ge 1$). For symmetric channels
  $p_1 = p_2 = p \in (0, 1/2)$, this resolves the entire 2D operational rate-distortion region on
  $D \in [0, 1/2]$ and shows that it coincides identically with the Berger–Tung closure
  $\{(R_1, R_2) \ge 0 : R_1 + R_2 \ge R_1(p, D)\}$ (infeasible for $D < p$), including the
  high-noise regime $p \ge (1 - 1/\sqrt{3})/2$ and the endpoint $D = p$. What remains open in
  the frozen statement is the strictly asymmetric helper tradeoff ($p_1 < p_2$, $R_1 + \mu R_2$
  with $\mu \in (0, 1)$, $D \in (p_1, 1/2)$). See
  `attempts/ceo-problem-general/2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md`.

- **Weighted faces for unequal crossovers (2026-12-08, unrefereed).** For $0<p_1\le p_2<1/2$,
  $\rho_j=1-2p_j$, every $D\in[p_1,1/2]$, and every $\mu\ge(\rho_2/\rho_1)^2$, the operational minimum
  of $R_1+\mu R_2$ is $R_1(p_1,D)$, the same as for Berger–Tung. The proof absorbs
  $-(1-\mu)I(X^n;M_2)$ with the tensorized BSC strong data-processing inequality and then reuses
  the separable bias argument through a termwise coefficient lemma. For $D>p_2$, an MGL decoupling
  bound settles the faces $\mu\le\nu(D)$ at the weaker sensor's corner. Together these give the
  whole region to leading order as $D\to1/2$. Open: $\mu\in(\nu(D),(\rho_2/\rho_1)^2)$. That attempt
  conjectured that Berger–Tung equals time sharing between the single-sensor schemes; this is false
  (next bullet). See `attempts/ceo-problem-general/2026-12-08-claude-opus-5-5-weighted-faces.md`.

- **Helper schemes beat single-sensor time sharing (2026-12-12, unrefereed).** For $p_1<p_2$, on every
  face weight $\mu<(\rho_1\rho_2)^2$ and every $D\in[p_1,D_0)$, a helper Berger–Tung scheme (sensor 2
  sends a coarse description, sensor 1 compresses $Y_1$ given it) strictly beats time sharing between
  the single-sensor schemes, so the 2026-12-08 conjecture fails. The attempt also proves the operational
  outer bound $R_1\ge F(R_2)-h\big(\tfrac{D-p_1}{m}\big)$, with $m$ the Bayes decision margin, so
  Berger–Tung is within $h((D-p_1)/m)$ bits of optimal on every face. See
  `attempts/ceo-problem-general/2026-12-12-claude-opus-5-5-helper-gap.md`.

- **Berger–Tung sum rate (2026-12-01, unrefereed).**
  - *Proved.* The BT sum-rate/distortion problem reduces to two independent mean-zero laws of the sensors' posterior biases. So binary test channels and $|Q| \le 2$ suffice.
  - *Conditional on a scalar inequality (E).* If (E) holds, the BT sum rate equals the single-sensor rate $R_1(p_{\min}, D) = 1 - h\big(\tfrac{D - p_{\min}}{1 - 2p_{\min}}\big)$. So under Hamming loss BT gains nothing from the second sensor's sum rate.
    - *Correction, 2026-12-06:* as originally written, (E) had two indices uncrossed, and its grid and near-equality evidence concerned that weaker expression.
    - The corrected (E) is proved in `2026-12-03-codex-wave-ceo.md`, which makes the single-sensor statement unconditional (unreviewed).
  - *Consequence.* The open question becomes whether any scheme can beat the single-sensor rate.
  - See `attempts/ceo-problem-general/2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`.

- **Quadratic Gaussian CEO problem**: completely solved — Oohama (1998, 2005) established
  the sum-rate distortion function, and Prabhakaran, Tse, and Ramchandran (2004) and
  Oohama (2005) proved that the Berger–Tung inner bound is **tight** for the full
  $L$-agent quadratic Gaussian CEO rate-distortion region.
- **Logarithmic-loss CEO problem**: Courtade and Weissman (2014) proved that the
  Berger–Tung inner bound is **tight** for every discrete memoryless $L$-agent CEO problem
  under logarithmic-loss distortion.
- **Asymptotic large-$L$ behavior**: Berger, Zhang, and Viswanathan (1996) determined the
  error-exponent / distortion scaling as the number of agents $L \to \infty$ for general
  discrete sources under Hamming distortion.
- **Binary erasure CEO problem**: Wagner and Anantharam (arXiv:cs/0511103, "An Infeasibility
  Result for the Multiterminal Source-Coding Problem", 2005) prove an improved outer bound.
  Together with Berger–Tung it gives a conclusive **sum-rate** result for the $L$-agent binary
  erasure CEO problem: $X$ uniform on $\{\pm 1\}$, each agent seeing $X$ through an
  independent $\mathrm{BEC}(p)$. The result holds in the limit $\lambda \to \infty$ of distortions
  $d^\lambda$ (cost 1 per erasure, $\lambda$ per error), i.e. for the erasure distortion. The
  limiting sum rate is $(1-D)\ln 2 + L[h(D^{1/L}) - (1-p)h((D^{1/L}-p)/(1-p))]$ for
  $p^L \le D \le 1$, in nats. The Berger–Tung *outer* bound is strictly loose there (their
  App. C). (Fetched 2026-11-28.)
- **Berger–Tung is not tight for every CEO instance**: CEO instances with $X = (Y_1, Y_2)$
  embed Körner–Marton's modulo-2 sum, as explained in the Statement-text fix above.
- **General discrete memoryless CEO (finite $L$, e.g. $L = 2$)**: outside Gaussian
  squared-error and logarithmic loss, the rate-distortion region remains wide open — even
  for the binary symmetric CEO problem ($X \sim \mathrm{Bern}(1/2)$, $W_1 = W_2 = \mathrm{BSC}(p)$,
  Hamming distortion).

## References

- T. Berger, Z. Zhang, and H. Viswanathan, "The CEO problem," *IEEE Trans. Inf. Theory*,
  vol. 42, no. 3, pp. 887–902, 1996.
- Y. Oohama, "The rate-distortion function for the quadratic Gaussian CEO problem,"
  *IEEE Trans. Inf. Theory*, vol. 44, no. 3, pp. 1057–1070, 1998.
- V. Prabhakaran, D. Tse, and K. Ramchandran, "Rate region of the quadratic Gaussian CEO
  problem," *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, p. 119, 2004.
- Y. Oohama, "Rate-distortion theory for Gaussian multiterminal source coding systems with
  several side informations at the decoder," *IEEE Trans. Inf. Theory*, vol. 51, no. 7,
  pp. 2577–2593, 2005.
- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," *IEEE
  Trans. Inf. Theory*, vol. 25, no. 2, pp. 219–221, 1979.
- A. B. Wagner and V. Anantharam, "An infeasibility result for the multiterminal
  source-coding problem," arXiv:cs/0511103, 2005.
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss,"
  *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 740–761, 2014.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011,
  Section 12.4.
