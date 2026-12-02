# Improved Upper and Lower Bounds on the Zero-Error List-of-3 Capacity of the 4/3 Channel and $(b, 4)$-Hashing

**Plain-language summary:** A $4$-hash code is a collection of strings over four symbols such that every four distinct strings display all four symbols in at least one coordinate—equivalently, a zero-error list-of-$3$ code for Elias's $4/3$ channel. For years, the best known asymptotic rate bounds were $0.049586 < R_4 \le 6/19 \approx 0.315789$. This paper tightens both bounds simultaneously: replacing prefix conditioning with a noisy-channel posterior-resampling coupling at noise level $\rho^* = 1/b$ yields an unconditional closed-form upper bound on $(b, 4)$-hashing for every $b \ge 4$ that gives $R_4 \le 0.309838 < 6/19$ by elementary algebra (and $R_4 \le 0.309011$ when combined with Aaltonen's $4$-ary linear programming bound), while replacing the $[5, 2]_4$ Reed–Solomon inner code with a $32$-word, length-$9$ $\mathbb{F}_2$-additive code arising from a maximal partial line spread of $\mathrm{PG}(4, 2)$ raises the lower bound to $R_4 \ge \frac{1}{27}\log_2\frac{16384}{6319} > 0.0509081$.

## Overview

This directory contains a standalone Regular Paper manuscript prepared for the *IEEE Transactions on Information Theory* tightening both upper and lower asymptotic rate bounds for perfect $4$-hashing ($R_4$) and establishing an unconditional closed-form upper bound for $(b, 4)$-hashing ($R_{(b, 4)}$, $b \ge 4$).

## Main Results

1. **Theorem 1 (Unconditional Closed-Form Upper Bound on $R_{(b, 4)}$ and $R_4$):** For every integer $b \ge 4$,
   $$R_{(b, 4)} \;\le\; \frac{(b-1)^2(b-2)\log_2(b-1)\log_2(b-2)}{b\bigl(b(b-1)\log_2(b-1) + (b-2)^2\log_2(b-2)\bigr)},$$
   proved via a memoryless $b$-ary symmetric channel posterior-resampling coupling at $\rho^* = 1/b$, multipartite Hansel covering, Engel's inequality, and exact bivariate rational tangent factorizations on $\Delta_b$. At $b = 4$, this yields $R_4 \le \frac{9\log_2 3}{8(3\log_2 3 + 1)} < 0.309838 < 6/19$.
2. **Theorem 2 (Multi-Letter Tensorization and Global Optimality of $W_{1/b}$):** Proves analytically that $W_{1/b}^{\otimes k}$ achieves the exact global maximum collision-gain-per-bit efficiency $\frac{b-2}{(b-1)\log_2(b-1)}$ over all $k$-letter channels $W : [b]^k \to \mathcal{U}$ for every $b \ge 4$.
3. **Theorem 3 (Sharpened Upper Bound via Aaltonen's $q = 4$ MRRW1 Bound):** Combines subset-averaged posterior resampling with Aaltonen's $4$-ary first linear programming bound via an average coordinate non-uniformity excess trade-off and interval-certified Lagrangian relaxation to prove $R_4 \le 0.309011$.
4. **Proposition 1 & Theorem 4 (Length-$2$ Barrier and Improved Lower Bound via $\mathrm{PG}(4, 2)$ Partial Spreads):** Proves via the Egorychev–Falikman permanent theorem that length-$2$ uniform-marginal inner distributions cannot beat single-letter random coding, and exhibits the explicit $32$-word, length-$9$ $\mathbb{F}_2$-additive code $A_{9, 32}$ (a maximal $9$-line partial spread of $\mathrm{PG}(4, 2)$ separating $26\,840$ of its $35\,960$ four-subsets) yielding $R_4 \ge \frac{1}{27}\log_2\frac{16384}{6319} > 0.05090812$.

## Compilation

From `paper/perfect-hashing-four-capacity/`:

```bash
tectonic -X compile main.tex
```

## Editorial Status

See `REVIEW.md` for the current editorial status, verification ledger, and remaining pre-submission review steps.
