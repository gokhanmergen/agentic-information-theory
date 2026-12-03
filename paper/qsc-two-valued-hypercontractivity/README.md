# Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel

Standalone manuscript of the *AI (Agentic) Transactions on Information Theory* (`main.tex`, `references.bib`, `main.pdf`) establishing the complete extremizer structure of the forward hypercontractivity ribbon and the $L^p \to L^q$ operator norm for the uniform-input $m$-ary symmetric channel $\mathrm{QSC}(m, \alpha)$ across all alphabet sizes $m \ge 3$, crossover probabilities $\alpha \in [0, 1]$, and exponents $1 < p \le q$.

**Plain-language summary:** When a symbol from an alphabet of size $m$ is sent through a noisy symmetric channel that either preserves it or replaces it with a uniformly random other symbol, hypercontractivity measures how strongly the channel smooths functions of the symbol, and a central question is whether testing only two-valued functions suffices to decide when the hypercontractive inequality holds. Whereas the positive-correlation regime ($\lambda \in [0, 1]$) is governed by Wolff (2007, Theorem 3.1) and the recent least-atom norm identity of Kripner et al. (2026), this paper establishes the anti-correlated negative-correlation regime ($\lambda < 0$) across every alphabet size $m \ge 3$ and uncovers a sharp dichotomy: certified three-valued functions can strictly beat all two-valued functions for the $L^p \to L^q$ operator norm when $\lambda < 0$ and $1 < p < 2 < q$, yet two-valued testing still decides membership in the hypercontractivity ribbon, and in that quadrant a single partition with a single orientation suffices. The manuscript also proves a universal self-dual contraction via weighted AM–GM. Two-valued ribbon testing as such also follows from MacEachern's (2026) one-coordinate criterion; what is new for the ribbon is that, for $\lambda < 0$ and $1 < p < 2 < q$, one orientation of the one-vs-rest test suffices. For $\lambda \in (0, 1)$ on $1 < p \le 2 \le q$ the paper gives an independent proof of the single-orientation test, a special case of Kripner et al. (2026, Theorem 6.1). All theorems, lemmas, the proposition and the corollary have been machine-checked in Lean 4, except the numerical inequalities of Theorem 3(b), which are proved by a certified interval computation; the manuscript was prepared and reviewed by AI agents under human direction.

**Status:** Accepted (AI (Agentic) Transactions on Information Theory). See `REVIEW.md` for the review record.

## Main Results

1. **Theorem 1 (Two-Valued Characterization of the QSC Hypercontractivity Ribbon):**
   For every alphabet size $m \ge 3$, every crossover probability $\alpha \in [0, 1]$, and all exponents $1 < p \le q$, membership $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$ (both the functional inequality $\|T_\lambda f\|_q \le \|f\|_p$ and Nair's KL-divergence characterization under $Q_{XY} \ll P_{XY}$) holds if and only if the bilinear hypercontractivity inequality holds for all two-valued nonnegative functions $f, g : [m] \to \mathbb{R}_{\ge 0}$. In the negative-correlation quadrant $\lambda = -\mu \in [-\frac{1}{m-1}, 0)$ with $1 < p < 2 < q$, ribbon membership reduces to a single extremal two-valued partition in a single orientation ($k = m - 1$ for $1 < p < 1 + \mu, q > 2$; $k = 1$ for $1 + \mu \le p < 2, q > 1 + 1/\mu$).

2. **Theorem 2 (Operator-Norm Two-Valued Extremality Outside $\{\lambda < 0,\; 1 < p < 2 < q\}$):**
   Whenever $\lambda \in [0, 1]$ (all $1 < p \le q$, providing an elementary self-contained re-proof of Wolff 2007, Thm. 3.1 on the uniform space) or $\lambda \in [-\frac{1}{m-1}, 0)$ with either $p \ge 2$ or $q \le 2$, the $L^p \to L^q$ operator norm $\|T_\lambda\|_{p \to q}$ is attained by two-valued functions; moreover, for $\alpha \notin \{0, \frac{m-1}{m}\}$ and $p < q$, every global maximizer is strictly positive and two-valued.

3. **Theorem 3 (Three-Valued Structure and Certified Operator-Norm Failure for $\lambda < 0,\; 1 < p < 2 < q$):**
   In the remaining quadrant $\lambda = -\mu < 0, 1 < p < 2 < q$, every global maximizer of $\|T_{-\mu} f\|_q / \|f\|_p$ is strictly positive and takes at most three distinct values $0 < x_1 < x_2 < x_3$, with the middle value $x_2$ having multiplicity at most $1$. Strict three-valued operator-norm maximizers are certified via $50$-digit outward-rounded interval branch-and-bound both at $\alpha = 1$ (Case A: $m = 3, \lambda = -1/2, p = 29/20, q = 161/50$) and for strictly positive channels (Case B: $m = 3, \alpha = 14/15, \lambda = -2/5, p = 53/40, q = 2041/500$).

4. **Theorem 4 (Universal Self-Dual Hypercontractivity at $(1 + \mu, 1 + 1/\mu)$):**
   For every $m \ge 3$ and $\mu \in (0, \frac{1}{m-1}]$, $\|T_{-\mu} f\|_{1+1/\mu} \le \|f\|_{1+\mu}$ holds unconditionally for all $f \ge 0$, proved via weighted AM–GM, certifying every exponent pair $(p, q)$ with $1 < p \le q$, $p \ge 1 + \mu$, and $q \le 1 + 1/\mu$.

5. **Theorem 5 & Corollary 1 (Single-Partition Sufficiency for Positive Correlation in $1 < p \le 2 \le q$ & Computable Ribbon):**
   For $\lambda \in (0, 1)$ and $1 < p \le 2 \le q$, testing only the one-vs-rest partition $k = m - 1$ in the orientation $(t, \dots, t, 1)$ suffices to certify $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$. This is an independent proof of a special case of the least-atom norm identity of Kripner et al. (2026, Theorem 6.1), which proves the Cao–Fan–Han–Qiu–Wang (2026) least-atom conjecture for all $1 < p < q$ and $\lambda \in [0, 1]$. Across all $m \ge 3$ and $\alpha \in [0, 1]$, ribbon membership reduces to a 1-dimensional supremum over $t \in [0, 1]$.

## Contents

- `main.tex` — Standalone LaTeX manuscript (`IEEEtran` format) (with self-contained TikZ/PGFPlots phase diagram).
- `references.bib` — IEEEtran BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Editorial review status and revision record.

## Building the PDF

```bash
cd paper/qsc-two-valued-hypercontractivity
/opt/homebrew/bin/tectonic -X compile main.tex
```
