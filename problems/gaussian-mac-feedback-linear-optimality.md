---
id: gaussian-mac-feedback-linear-optimality
title: Optimality of Linear Feedback for the Symmetric K-User Gaussian MAC with Feedback
summary: Several equal-power senders share a Gaussian noise channel to one receiver and see its output through perfect feedback. With three or more senders, can simple linear feedback schemes achieve every possible combination of rates? This is known for two senders and for the maximum total rate.
status: attempted
category: network-info-theory
posed_by: Gerhard Kramer; Ardestanizadeh, Wigger, Kim and Javidi; Sula, Gastpar and Kramer
posed_year: 2002
tags: [network-information-theory, mac, feedback, gaussian-channel, linear-feedback, dependence-balance]
lean_module: InfoTheory.Problems.GaussianMacFeedbackLinearOptimality
lean_file: lean/InfoTheory/Problems/GaussianMacFeedbackLinearOptimality.lean
review: expert-approved (2026-11-27)
---

## Statement

The $K$-user Gaussian multiple-access channel (MAC) with feedback is
$$
Y_i = \sum_{j=1}^K X_{j,i} + Z_i, \qquad Z_i \text{ i.i.d. } \mathcal{N}(0, N),\ N > 0.
$$
The output is fed back noiselessly and causally to all senders:
$X_{j,i} = f_{j,i}(M_j, Y^{i-1})$. Each sender has the same expected block power constraint
$\sum_{i=1}^n \mathbb{E}[X_{j,i}^2] \le nP$. Let $\mathcal{C}_{\mathrm{FB}}(K,P,N)$ be the
capacity region.

A **linear-feedback code** (Ardestanizadeh–Wigger–Kim–Javidi 2012, Def. 1) has inputs of the form
$$
X_{j,i} = w_j(M_j)_i + \sum_{t < i} B_j(i,t)\, Y_t,
$$
where $w_j$ is an arbitrary (nonlinear) map from messages to $\mathbb{R}^n$ and $B_j$ is a
fixed strictly lower-triangular matrix. Let $\mathcal{C}_{\mathrm{LF}}(K,P,N)$ be the region
achievable with such codes. This class contains all non-feedback codes and the schemes of
Schalkwijk–Kailath, Ozarow and Kramer (Fourier-MEC).

**Question.** For $K \ge 3$ and equal powers, is
$$
\overline{\mathcal{C}_{\mathrm{FB}}(K,P,N)} = \overline{\mathcal{C}_{\mathrm{LF}}(K,P,N)}\ ?
$$
In words: is linear feedback capacity-achieving for the symmetric Gaussian MAC with feedback?
The inclusion $\supseteq$ is trivial and the open direction is $\subseteq$. A disproof needs a
rate vector achievable with feedback but not, even approximately, with linear feedback.

## Background

Gaarder and Wolf (1975) showed that feedback can enlarge the capacity region of a MAC. For the
two-user Gaussian MAC, Ozarow (1984) determined the feedback capacity region exactly. His
achievability scheme is a two-user Schalkwijk–Kailath scheme, i.e. a linear-feedback code, and
it is matched by a cut-set-type converse. So for $K = 2$, linear feedback is optimal and the
statement above holds.

For $K \ge 3$ the capacity region is open. Kramer (2002) generalized Ozarow's scheme to
"Fourier-modulated estimate correction" (Fourier-MEC). He showed it is sum-rate optimal for
equal powers above an SNR threshold that depends on $K$, where it meets the cut-set bound.
Kramer and Gastpar (2006) extended the dependence-balance bounds of Hekstra–Willems (1989) to
the Gaussian MAC with feedback. Sula–Gastpar–Kramer (2020) later showed that Fourier-MEC is
sum-rate optimal at *all* SNRs, and state that "cut-set bounds are loose for $J > 2$" (their
Fig. 2: $P = 0.3$, $J = 3$). The cut-set bound is tight for the symmetric sum rate only above
an SNR threshold $P_c(K)$. *(Correction 2026-11-30: this file previously gave the threshold as $2^{K+1}/K^2$. The K=3 attempt below derives it, citing AWKJ 2012 Remark 1, as the root of $(1+K^2P/2)^{K-1}=(1+K^2P/4)^K$, i.e. $P_c(3)\approx0.7191$, $P_c(4)\approx1.3056$, $P_c(5)\approx2.0488$, consistent with the cut-set bound being loose at $P=0.3$, $J=3$. Not yet re-checked against the paper by a human.)*

Ardestanizadeh–Wigger–Kim–Javidi (2012) characterized the **linear-feedback** sum-capacity for
equal powers, showed that Kramer's code achieves it, and recalled the common belief that linear
feedback achieves the sum-capacity. Sula–Gastpar–Kramer (2020) proved this for the sum rate.
Fourier-MEC achieves the feedback sum-capacity of the symmetric $J$-user Gaussian MAC at all
SNRs:
$$
C_{\mathrm{sum}} = \tfrac12\log_2(1 + PJ\beta/N),\qquad (1 + PJ\beta/N)^{J-1} = (1 + P\beta(J-\beta)/N)^J,\ \beta \in [1,J].
$$
Their conclusion leaves open "whether Fourier MEC can achieve all rate points in the capacity
region of the symmetric GMAC with feedback". This entry formalizes the slightly weaker, and
scheme-independent, question of whether linear feedback suffices for the whole region. A
positive answer to Sula–Gastpar–Kramer's question implies a positive answer here.

## What is known

- **$K = 2$:** solved by Ozarow (1984). The region is the union over $\rho\in[0,1]$ of
  $R_j \le \tfrac12\log(1+P_j(1-\rho^2)/N)$ and
  $R_1+R_2 \le \tfrac12\log(1+(P_1+P_2+2\rho\sqrt{P_1P_2})/N)$. It is achieved by a linear
  scheme.
- **Outer bounds for $K \ge 3$:**
  - the cut-set / total-cooperation bound;
  - feedback can at most double the sum capacity (Thomas 1987). Ordentlich extended this to the
    whole region and to colored noise (as cited in AWKJ 2012);
  - the dependence-balance bounds of Hekstra–Willems (1989), as extended by Kramer–Gastpar
    (2006);
  - the Sula–Gastpar–Kramer refinement, combining dependence balance with a Geng–Nair-type
    convex-envelope argument.
- **Sum rate, equal powers:** solved at high SNR by Kramer (2002) and at all SNRs by
  Sula–Gastpar–Kramer (2020). The optimum is achieved by Fourier-MEC, a linear-feedback code.
  The linear-feedback sum-capacity was found earlier by Ardestanizadeh–Wigger–Kim–Javidi (2012).
- **Sum rate, unequal powers:** open. Sula–Gastpar–Kramer (Example 1) show that Fourier-MEC
  falls short of the dependence-balance bound for powers $(1,4,9)$: 1.6215 vs. 1.6427
  bits/use. They also note that Fourier-MEC can be improved by non-uniform modulation
  frequencies. (This regime is *not* part of the formal statement.)
- **Full region, $K \ge 3$:** open, even for equal powers. No non-linear scheme is known to beat
  linear feedback anywhere in the symmetric region. No converse matching linear-feedback rates
  off the sum-rate face is known either.
- Searches up to Nov. 2026 (Sula–Gastpar–Kramer follow-ups, "Gaussian multiple access channel
  feedback capacity region three users") found no resolution. **The expert should confirm.**
- For the *discrete memoryless* two-user MAC with feedback see the catalog entry
  `mac-with-feedback`.

- **K = 3, non-symmetric boundary points (2026-11-30, unrefereed attempt `attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`).** A 4-mode Kramer-type linear code in which user 1 drives two modes achieves a rate point $R^*$ with $R^*_1 > R^*_2 = R^*_3 > 0$ that maximizes $R_1 + \lambda(R_2+R_3)$ over the whole cut-set region, hence over $\mathcal{C}_{\mathrm{FB}}$, for every $\lambda$ in an interval (e.g. $[0.3952, 0.9759]$ at $P/N=1$). This is a computer-assisted proof (interval-arithmetic KKT certificate for a concave program) at $P/N \in \{0.3, 0.5, 1, 2, 3, 5, 10\}$. So linear feedback is optimal at a corner of the $K=3$ region away from the symmetric and two-user points. The attempt also proves the face $R_1 = C(P/N)$ equals $\{C(P/N)\} \times$ Ozarow's region at noise $N+P$ (achieved linearly), and gives a [sketch] extending the arc to $\lambda \to 0$. Numerical gaps between the best linear codes found and the cut-set bound remain for $\lambda \ge 1.1$ and some other directions (a lead, not evidence of suboptimality).

- **K = 3, all SNRs (2026-12-06, unrefereed attempt `attempts/gaussian-mac-feedback-linear-optimality/2026-12-06-claude-opus-5-5-corner-all-snr.md`).** The 4-mode code above has a closed-form steady state. With $B=\beta^2$ and $G=\gamma^2$, its rates are $(\log_2B,\tfrac12\log_2G,\tfrac12\log_2G)$ and its powers are $P_1=(B^2-1)(1+BG)^2/(B+G)^2$, $P_2=P_3=(G^2-1)(G+1)(1+BG)^2/(4G(B+G)^2)$. Its KKT certificate is exact for all $B,G>1$. Two consequences, for every $P/N>0$ and also for every power triple $(P_1,P_2,P_2)$:
  - the corner is on the boundary at every SNR, not only at the seven SNRs above;
  - together with a rate-split arc (the earlier [sketch], now proved), linear feedback attains the support function of $\overline{\mathcal C_{\rm FB}}$ in every direction $(1,\lambda,\lambda)$ with $0\le\lambda\le\lambda_U(P)$. Examples: $\lambda_U(1)=0.9759$, $\lambda_U(10)=0.9617$.

  The directions with $\lambda\in(\lambda_U,1)$, and those with $\lambda>1$ (the cut-set vertex lead of the 2026-12-01 attempt), remain open.

## Notes on the formalization (for expert review)

- **Choice of question (judgment call).** No published conjecture gives a formula for the
  $K\ge3$ feedback region. We therefore formalize "linear feedback is optimal" as equality of
  two operational regions. This avoids writing down the Fourier-MEC region, which has no
  simple closed form in the literature we checked. Two caveats:
  - the linear-feedback region itself is not known in closed form for $K\ge3$;
  - the statement is implied by, but weaker than, Sula–Gastpar–Kramer's Fourier-MEC question.
  Restricting to equal powers matches the published open question. With unequal powers even
  the sum rate is open.
- **Linear-feedback class.** AWKJ's Def. 1 is $X_{ji} = L_{ji}(\theta_j(m_j), y^{i-1})$ with
  $\theta_j$ arbitrary and $L_{ji}$ linear. Since $\theta_j$ is arbitrary, the
  message-dependent part $A_j\theta_j(m_j)$ is an arbitrary map from messages to
  $\mathbb{R}^n$. So the class is exactly $x_j = w_j(m_j) + B_j y$ with $B_j$ strictly lower
  triangular, which is the form used in Lean.
- **Codes.** Encoders are functions of the own message and the full output block. They must be
  causal (depend only on $t < i$) and measurable. Decoders are measurable, one per sender.
  The received block is $n$ passes of $y = \sum_j x_j(y) + z$ starting from $z$. The
  certificate proves this is the unique solution of the causal recursion and is measurable.
- **Power (judgment call).** The constraint is expected block power per sender, averaged over
  uniform message tuples and noise. It is evaluated as an $\mathbb{R}_{\ge0}^\infty$
  `lintegral`, so infinite power is $\top$. This is as in Ozarow, AWKJ and SGK. An almost-sure
  constraint would exclude Schalkwijk–Kailath-type linear schemes outright, which have
  unbounded Gaussian inputs.
- **Error.** Average over uniform message tuples. For each tuple, the error is the noise
  measure of $\{\exists j: \hat M_j \ne M_j\}$.
- **Closures.** Both regions are compared through `closure` in $\mathbb{R}^K$, so boundary
  conventions are irrelevant. No `sSup` appears in the statement.
- **Certificate** (`Known/Certificates/GaussianMacFeedbackLinearOptimality.lean`):
  - well-posedness of the causal recursion;
  - $\mathcal{C}_{\mathrm{LF}} \subseteq \mathcal{C}_{\mathrm{FB}}$;
  - $0$ is achievable;
  - every single-user corner $R\,e_{j}$ with $R < \tfrac12\log_2(1+P/N)$ is achievable by
    (feedback-free, hence linear) codes, via the operational AWGN coding theorem. Hence both
    closures contain $[0,\tfrac12\log_2(1+P/N)]\,e_j$.
- **Since certified** (noted in the 2026-11-28 sweep, since the earlier text of this list was
  stale):
  - the total-cooperation feedback converse `sum_le_of_mem_macFbRegion`,
    $\sum_j R_j\le\tfrac12\log_2(1+K^2P/N)$, via
    `Bridge.gaussian_mac_feedback_sum_rate_converse`;
  - hence `isBounded_macFbRegion` and the compactness of both closures
    (`isCompact_closure_macFbRegion`, `isCompact_closure_macLinearFbRegion`);
  - the regression `pentagon_subset_closure_macLinearFbRegion`: every two-user no-feedback
    Gaussian MAC pentagon, embedded at any pair of senders, lies in both closures.
- **Not certified:** dependence-balance outer bounds sharper than total cooperation, and
  achievability of Ozarow / Fourier-MEC rates.

## References

- N. T. Gaarder and J. K. Wolf, "The capacity region of a multiple-access discrete memoryless
  channel can increase with feedback," *IEEE Trans. Inf. Theory*, vol. 21, no. 1, 1975.
- L. H. Ozarow, "The capacity of the white Gaussian multiple access channel with feedback,"
  *IEEE Trans. Inf. Theory*, vol. 30, no. 4, pp. 623–629, 1984.
- J. A. Thomas, "Feedback can at most double Gaussian multiple access channel capacity,"
  *IEEE Trans. Inf. Theory*, vol. 33, no. 5, 1987.
- A. P. Hekstra and F. M. J. Willems, "Dependence balance bounds for single-output two-way
  channels," *IEEE Trans. Inf. Theory*, vol. 35, no. 1, 1989.
- G. Kramer, "Feedback strategies for white Gaussian interference networks," *IEEE Trans. Inf.
  Theory*, vol. 48, no. 6, 2002.
- G. Kramer and M. Gastpar, "Dependence balance and the Gaussian multiaccess channel with
  feedback," *Proc. IEEE Information Theory Workshop*, 2006.
- E. Ardestanizadeh, M. Wigger, Y.-H. Kim, T. Javidi, "Linear-feedback sum-capacity for Gaussian
  multiple access channels," *IEEE Trans. Inf. Theory*, vol. 58, no. 1, 2012 (arXiv:1002.1781).
- E. Sula, M. Gastpar, G. Kramer, "Sum-rate capacity for symmetric Gaussian multiple access
  channels with feedback," *IEEE Trans. Inf. Theory*, vol. 66, no. 5, pp. 2860–2871, 2020
  (arXiv:1811.09525; ISIT 2018).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 17.
