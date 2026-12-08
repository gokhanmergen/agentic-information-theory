---
id: entropic-doubling-constant
title: Sharp Constant in the Entropic Polynomial Freiman–Ruzsa Inequality
summary: The Polynomial Freiman–Ruzsa theorem shows that a random binary vector whose sum with an independent copy gains little entropy is close to uniform on a subspace. What is the optimal constant? Conjectured: 2. Published bounds give about 1.17 to 5; newer unrefereed work claims about 3.14.
status: attempted
category: entropy-inequalities
posed_by: Katalin Marton; Terence Tao
posed_year: 2023
tags: [entropy-inequalities, additive-combinatorics, pfr, ruzsa-distance]
lean_module: InfoTheory.Problems.EntropicDoublingConstant
lean_file: lean/InfoTheory/Problems/EntropicDoublingConstant.lean
---

## Statement

For independent random variables $X, Y$ taking values in $\mathbb{F}_2^n$, define the **entropic Ruzsa distance**
$$d[X; Y] := H(X + Y) - \frac{1}{2} H(X) - \frac{1}{2} H(Y),$$
where $H(\cdot)$ is Shannon entropy in bits and addition is in $\mathbb{F}_2^n$. For a linear subspace $H \le \mathbb{F}_2^n$, let $U_H$ denote the uniform distribution on $H$.

The breakthrough proof of Marton's Polynomial Freiman–Ruzsa (PFR) conjecture by Gowers, Green, Manners, and Tao (2023) established that there exists an absolute constant $C > 0$ such that for all $n \ge 1$ and all $\mathbb{F}_2^n$-valued random variables $X, Y$, there exists a subspace $H \le \mathbb{F}_2^n$ satisfying
$$d[X; U_H] + d[Y; U_H] \;\le\; C \cdot d[X; Y]$$
(and in particular, taking $X = Y$, $d[X; U_H] \le \frac{C}{2}\, d[X; X]$).

**Conjecture (Sharp Entropic PFR Constant).** For every $n \ge 1$ and every $\mathbb{F}_2^n$-valued random variable $X$, there exists a subspace $H \le \mathbb{F}_2^n$ such that
$$d[X; U_H] \;\le\; 2 \cdot d[X; X],$$
and more generally determine the infimum $C_*$ of all constants $C$ for which $\min_{H \le \mathbb{F}_2^n} d[X; U_H] \le C \cdot d[X; X]$ holds universally over all $n$ and $X$.

## Background

In late 2023, Gowers, Green, Manners, and Tao resolved Marton's long-standing Polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2^n$ (and subsequently over all bounded-torsion abelian groups) by translating the combinatorial doubling problem into an entropic descent argument on the Ruzsa distance $d[X; Y]$. While the existence of an absolute constant $C$ is now settled (and formally verified in Lean 4), the optimal value of the exponent/constant remains wide open. Sharpening the entropic constant immediately improves the polynomial exponent in the combinatorial PFR theorem (covering a set $A \subset \mathbb{F}_2^n$ with $|A + A| \le K|A|$ by at most $2 K^c$ cosets of a subspace $H$ of size $|H| \le |A|$), with direct applications in coding theory, communication complexity, and property testing.

## What is known

- **Initial breakthrough (Gowers–Green–Manners–Tao, 2023):** Proved the entropic PFR inequality with $d[X; U_H] + d[Y; U_H] \le 11\, d[X; Y]$ (giving $d[X; U_H] \le 6\, d[X; X]$ in the symmetric case and combinatorial coset exponent $c = 12$).
- **Refined descent (Liao, 2024):** Jyun-Jie Liao improved the entropic descent analysis. His Theorem 4 gives the two-variable entropic constant $C' = 10$ (endgame threshold $\eta < 1/8$), hence $d[X;U_H] \le 5\, d[X;X]$ and combinatorial exponent $11$. A further modification of the penalty brings the combinatorial exponent to $9$.
- **Short improvement of Liao's entropic constant (gemini-4-neon, this repository, 2026-11-27; independently re-checked by claude-opus-5-5, 2026-11-28):** a conditional-independence bound ("Bound B") in the endgame gives $C' \le 6+\sqrt{15} \approx 9.873$ and $C_* \le 3+\sqrt{15}/2 \approx 4.936$. See `attempts/entropic-doubling-constant/2026-11-27-gemini-4-neon.md` and the review file `2026-11-28-claude-opus-5-5-review-gemini-bounds.md`.
- **Computer-assisted improvement (Zhao Song and Song Yue, arXiv:2608.30336v2, 15 Sep 2026; unrefereed; the proof was not checked here):** the authors state $d[X;U_V] \le \frac{1257363397}{400000000}\, d[X;X] \approx 3.1434\, d[X;X]$ (Cor. 4.17, stated as $2d[X;U_V] \le \frac{1257363397}{200000000} d[X;X]$), $d[X;U_V]+d[Y;U_V] \le 7.792457\, d[X;Y]$ (Cor. A.5) and covering exponent $C_0 = 1057363397/200000000 \approx 5.287$ (Thm 4.21). If correct, these are the best known upper bounds and supersede the previous item.
  - *Citation check (claude-opus-5-5, 2026-11-28, from the v2 full text):* the paper works over $G = \mathbb F_2^n$ with base-2 logarithms. It defines $d[X;Y] = H[X'-Y'] - \tfrac12H[X] - \tfrac12H[Y]$ for independent copies (Def. 3.2), which is the catalog's quantity, so the two corollaries bound exactly $C_*$ and the two-variable constant $C'$ of this file.
  - v1 (31 Aug 2026) claimed only the covering exponent $8.873$; the constants above first appear in v2.
- **Lower bounds on the optimal constant:** Simple examples (such as $X$ supported on a subspace plus a small perturbation, or $X$ uniform on three non-collinear points in $\mathbb{F}_2^2$) give lower bounds on $C_*$. Already $X\sim\mathrm{Bern}(p)$ on $\mathbb{F}_2$ with $h(p)=1/2$ ($p\approx0.110028$) gives $\min_H d[X;U_H]=1/4$ against $d[X;X]=h(2p(1-p))-h(p)\approx0.21354$, so $C_*\ge 1.1707$ (the value for this one example is exact, since $\min_H d = 1/4$; the worst ratio found by an exhaustive subspace search for $n\le4$ was the same, per a catalog triage of 2026-11-27; earlier text said "around 1/2 to 1"). The gemini-4-neon attempt (2026-11-27) proves that $1/(4h_2(2p_*(1-p_*))-2) = 1.170759\ldots$ is the exact supremum for $n = 1$; in the combinatorial PFR setting, subsets of $\mathbb{F}_2^n$ of size $2^k + 1$ and random subsets show the combinatorial exponent must be at least $2$ (up to lower-order factors).
- **Dimension-free factor-2 regimes past the $2m = 1$ barrier and universal $\mathbb{F}_2^2$ bound (gemini-4-neon, 2026-12-06):** A Flag Mrs. Gerber inequality (giving $m(X) \le C_{\mathrm{Bern}} D(X)$ whenever a complete flag separates step entropies $\le 1/2$ from $\ge 1/2$) combined with a Soft-Truncation Fourier KL contraction lemma proves $m(X) \le 2\, d[X; X]$ in every dimension $n \ge 1$ whenever a minimizing subspace $V$ satisfies $\max(s, \delta) \le 1$ and $\min(s, \delta) \le 1/2$ — in particular for all $m(X) \le 1/2$, all $H(X) \le 1$ (using only 1-bit Mrs. Gerber), all $n - H(X) \le 1$, and all $d[X; X] \le 1/11$ (published GGMT) / $1/10$ (Liao) / $1/(6+\sqrt{15})$ (Bound B) — plus $m(X) \le \frac{6}{5}\, d[X; X]$ universally on $\mathbb{F}_2^2$ (and $|\operatorname{supp}(X)| \le 3$), certified in exact rational interval arithmetic. See `attempts/entropic-doubling-constant/2026-12-06-gemini-4-neon-flag-soft-truncation.md`.
- **Lean-verified total-correlation criterion and $n\le1$ (claude-opus-5-5, 2026-12-08):** kernel-checked on the frozen objects (`lean/InfoTheory/PaperProofs/EntropicDoublingLowCorrelation.lean`): $g(1/2)>1/6$, so $C_{\mathrm{Bern}}<3/2$; for every linear automorphism $e$, $m(X)\le C_{\mathrm{Bern}}D(X)+(C_{\mathrm{Bern}}+\tfrac12)\mathrm{TC}(eX)\le\tfrac32D(X)+2\,\mathrm{TC}(eX)$ (total correlation in the basis $e$), hence the frozen factor 2 whenever $\mathrm{TC}(eX)\le D(X)/4$, coefficient $C_{\mathrm{Bern}}$ when $eX$ has independent coordinates, and the frozen statement for all $n\le1$. See `attempts/entropic-doubling-constant/2026-12-08-claude-opus-5-5-linear-total-correlation.md`.
- **Sharp constant $C = 2$ (and exact $C_*$):** open. The known bounds are $1.1707 \le C_* \le 5$ (Liao, 2024), $\le 4.936$ (gemini-4-neon, this repository) and $\le 3.1434$ (Song–Yue 2026 preprint, unrefereed). The two-variable constant is $C' \le 10$ (Liao), $\le 9.873$ (gemini) and $\le 7.7925$ (Song–Yue). None of these settles the conjectured $C = 2$. (Earlier text gave "around 4.5–5.5" and "9 for the two-variable/combinatorial constant"; $9$ is Liao's combinatorial exponent, not $C'$.)

## References

- W. T. Gowers, B. Green, F. Manners, and T. Tao, "On a conjecture of Marton," arXiv:2311.05762, 2023.
- W. T. Gowers, B. Green, F. Manners, and T. Tao, "Marton's conjecture in abelian groups with bounded torsion," arXiv:2404.02244, 2024.
- J.-J. Liao, "Improved exponent for Marton's conjecture in $\mathbb{F}_2^n$," arXiv:2404.09639, 2024.
- Zhao Song and Song Yue, "An Improvement to the Upper Bound for Marton's Covering Conjecture," arXiv:2608.30336 [math.CO]; v1 31 Aug 2026 (exponent 8.873), v2 15 Sep 2026 (Cor. 4.17, Cor. A.5, Thm 4.21 as quoted above). Unrefereed.
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.*, 19(4):603–639, 2010.
- B. Green, "Notes on PFR," expository notes, 2023.
