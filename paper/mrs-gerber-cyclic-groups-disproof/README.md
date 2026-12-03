# Disproof of the Generalized Mrs. Gerber's Lemma Conjecture for Composite Cyclic and Finite Abelian Groups

**Plain-language summary:** Mrs. Gerber's Lemma gives a sharp lower bound on the entropy of a sum of two independent binary random variables through a convex function. In a 2012 preprint, Jog and Anantharam conjectured that the analogous minimum sum-entropy function is convex for every finite abelian group, and they proved this for groups of order 2^n. This paper gives an elementary proof that the conjecture fails on the integers mod 6, where two incomparable subgroups (of orders 2 and 3) compete. Every stated result, including the general-group theorem, is also verified in the Lean 4 proof assistant. The paper also gives an exact second-order law for the minimum sum entropy just below every subgroup entropy threshold, which shows that convexity fails for an infinite family of composite cyclic and finite abelian groups. Independent work on odd orders is credited: 2015 numerics and a 2026 machine-checked archive on the integers mod 3, and a December 2026 preprint covering the integers mod 3 and other odd orders divisible by 3. None of it covers even orders such as 6, 10 or 12. Two independent referee passes found no mathematical errors. Human author sign-off remains before submission (see `REVIEW.md`).

## Overview

This directory contains a draft manuscript prepared for the *IEEE Transactions on Information Theory* disproving the generalized Mrs. Gerber's Lemma convexity conjecture of Jog and Anantharam (2014) for composite cyclic groups and an infinite family of finite abelian groups.

## Main Results

1. **Theorem 1 (Elementary Analytic Disproof on $\mathbb{Z}/6\mathbb{Z}$):** A completely self-contained, zero-computer-assistance proof that at $v = \log_2 3 - \frac{1}{100}$, $u_1 = 1$, $u_2 = \log_2 3$, and $\lambda = \frac{1/100}{\log_2 3 - 1}$,
   $$f_6(\lambda u_1 + (1-\lambda)u_2, v) \ge \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2 > \log_2 3 - \frac{1}{\log_2 3 - 1}\varepsilon^2 \ge \lambda f_6(1, v) + (1-\lambda) f_6(\log_2 3, v),$$
   holding simultaneously for both the inequality-constrained ($f_6$) and equality-constrained ($\tilde{f}_6$) formulations. Independently formalized and machine-verified in Lean 4 + Mathlib (Remark 2).
2. **Theorem 2 & Corollary 1 (Exact Subgroup-Threshold Asymptotics for Arbitrary Finite Abelian Groups):** For every finite abelian group $G$ and every divisor $d \mid |G|$ ($d \ge 2$), proves
   $$\lim_{\varepsilon \to 0^+} \frac{\log_2 d - f_G(\log_2 d - \varepsilon, \log_2 d - \varepsilon)}{\varepsilon^2} = \lim_{\varepsilon \to 0^+} \frac{\log_2 d - \tilde{f}_G(\log_2 d - \varepsilon, \log_2 d - \varepsilon)}{\varepsilon^2} = c(d) := \begin{cases} \ln 2 & (d \text{ odd}), \\ 2\ln 2 & (d \text{ even}). \end{cases}$$
   Consequently, $u \mapsto f_G(u, v)$ and $u \mapsto \tilde{f}_G(u, v)$ fail to be convex whenever $|G|$ admits divisors $2 \le d_1 < d_2$ with $d_2/d_1 < e$ ($d_2$ odd) or $d_2/d_1 < \sqrt{e}$ ($d_2$ even), covering $\mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, $\mathbb{Z}/15\mathbb{Z}$, and an infinite family of composite cyclic and finite abelian groups of positive natural density.

## Compilation

From `paper/mrs-gerber-cyclic-groups-disproof/`:

```bash
/opt/homebrew/bin/tectonic -X compile main.tex
```

## Editorial Status

See `REVIEW.md` for the current editorial status (`t-it-ready`, pending the coordinator's build re-run and human sign-off), the paper-to-Lean verification table, and remaining pre-submission requirements.
