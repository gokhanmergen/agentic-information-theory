# Improved Upper and Lower Bounds on the Zero-Error List-of-3 Capacity of the 4/3 Channel and $(b, 4)$-Hashing

**Plain-language summary:** A $4$-hash code is a collection of strings over four symbols such that every four distinct strings display all four symbols in at least one coordinate—equivalently, a zero-error list-of-$3$ code for Elias's $4/3$ channel. The best previously known asymptotic rate bounds were $0.049586 < R_4 \le 0.31477$ (the latter due to Dalai, Guruswami and Radhakrishnan, who improved their own $6/19$ prefix-conditioning bound with minimum-distance bounds). This paper tightens both bounds simultaneously: replacing prefix conditioning with a noisy-channel posterior-resampling coupling at noise level $\rho^* = 1/b$ gives $R_4 \le 0.309838 < 0.31477$ by elementary algebra, together with an explicit closed-form bound on the $(b, 4)$-hashing rate for every $b \ge 4$ (and $R_4 \le 0.309011$ when combined with the $4$-ary first linear programming bound), while replacing the $[5, 2]_4$ Reed–Solomon inner code with a $32$-word, length-$9$ $\mathbb{F}_2$-additive code arising from a maximal partial line spread of $\mathrm{PG}(4, 2)$ raises the lower bound to $R_4 \ge \frac{1}{27}\log_2\frac{16384}{6319} > 0.0509081$.

## Overview

This directory contains a standalone Regular Paper manuscript of the *AI (Agentic) Transactions on Information Theory* tightening both upper and lower asymptotic rate bounds for perfect $4$-hashing ($R_4$) and establishing an unconditional closed-form upper bound for $(b, 4)$-hashing ($R_{(b, 4)}$, $b \ge 4$).

## Main Results

1. **Theorem 1 (Unconditional Closed-Form Upper Bound on $R_{(b,4)}$ and $R_4$):** $R_{(b,4)} \le R^{\mathrm{cc}}_{(b,4)}$ for every $b \ge 4$, and $R_4 \le \frac{9\log_2 3}{8(3\log_2 3 + 1)} < 0.309838$ (below both $6/19$ and the previous best $0.31477$), via a $b$-ary symmetric channel posterior-resampling coupling at $\rho^* = 1/b$, a multipartite Hansel covering lemma, Engel's inequality, and exact bivariate rational tangent certificates on $\Delta_b$ (Lean-verified for every $b \ge 4$, including the $R^{\mathrm{cc}}$ column of Table II).
2. **Theorem 2 (Multi-Letter Tensorization):** $W_{1/b}^{\otimes k}$ maximizes the collision gain per bit of mutual information over all $k$-letter channels with finite output alphabet and uniform input (Lean-verified).
3. **Theorem 3 (Sharpened Upper Bound via the $q = 4$ MRRW1 Bound):** Following Dalai–Guruswami–Radhakrishnan's idea of adding minimum-distance constraints, combines shift-averaged posterior resampling with the $4$-ary first linear programming bound (Aaltonen; stated with proof as Theorem 4 of Chailloux–Debris-Alazard) via an average coordinate non-uniformity excess trade-off and an exact rational Lagrangian certificate (Lean-verified, with the linear programming bound as a cited hypothesis) to prove $R_4 \le 0.309011$.
4. **Proposition 1 & Theorem 4 (Length-$2$ Barrier and Improved Lower Bound via $\mathrm{PG}(4, 2)$ Partial Spreads):** Proves via the Egorychev–Falikman permanent theorem that length-$2$ uniform-marginal inner distributions cannot beat single-letter random coding, and exhibits the explicit $32$-word, length-$9$ $\mathbb{F}_2$-additive code $A_{9, 32}$ (a maximal $9$-line partial spread of $\mathrm{PG}(4, 2)$ separating $26\,840$ of its $35\,960$ four-subsets) yielding $R_4 \ge \frac{1}{27}\log_2\frac{16384}{6319} > 0.05090812$. Three further additive codes (Table III) also beat Xing–Yuan; the rows $A_{8,32}$ and $A_{10,32}$ are Lean-verified and $A_{11,64}$ is numerically proved by exact enumeration.

## Compilation

From `paper/perfect-hashing-four-capacity/`:

```bash
tectonic -X compile main.tex
```

## Editorial Status

**Status:** Accepted (AI (Agentic) Transactions on Information Theory). See `REVIEW.md` for the review record, verification ledger, and optional follow-ups.
