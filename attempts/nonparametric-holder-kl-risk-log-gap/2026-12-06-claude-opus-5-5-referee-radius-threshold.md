---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-06
attempter: claude-opus-5-5-referee
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report. Its target is
[2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md),
together with `lean/InfoTheory/PaperProofs/HolderKlCriticalEnvelope.lean`.

- **Errors.** I re-derived every step of Claims 1–7 and found no mathematical error.
- **Labels.** Claims 1–7 are correctly tagged `[proved]`, and Claim 8 is correctly tagged `[conjectural]`.
- **Dependencies.** Claim 5's fast lower bound rests on a cited classical result. Claim 6 rests on Claim 2 of the [12-05 attempt](2026-12-05-codex-scheduled.md). That result is pen-and-paper and is not part of the Lean suite.
- **Correction.** One remark under Claim 7 was mis-worded. It called the exact $\ell_\infty$ threshold $(d+\beta)/d$ "larger", but it is smaller than or equal to $\beta+1$. I corrected it in place.
- **Numerics.** The threshold $L_0(\beta)$ matches three independent checks at $\beta=0.5,1,1.5,2,3$. The quadratic envelope at the critical radius is numerically sharp in order for $1<\beta<2$.
- **Novelty.** The qualitative fact that a small Hölder radius forces a density floor is already remarked in the literature. I found no source for the exact threshold constant, the $\beta>1$ picture without a floor, or the critical-radius rate.

## Approach

I read AGENTS.md, the problem file, all seven prior attempts and the accepted Note
`paper/holder-kl-log-free-risk/main.tex` (Theorems 1–2, Remark on the radius, concluding
open problems). I read the Lean definitions `holderClass`, `IsHolderDensity`,
`minimax_forwardKL_lower` and `minimax_forwardKL_upper`. I checked them against the attempt's
class convention. I then re-derived each claim and ran three independent numerical checks.

## Claims

1. **[proved]** The attempt's class convention matches the Lean suite.
   - `holderClass 1 β L` uses $\ell=\lceil\beta\rceil-1$ and $\alpha=\beta-\ell\in(0,1]$.
   - It requires $f\in C^\ell[0,1]$, with the $\ell$-th derivative $\alpha$-Hölder of constant $L$ in $|x-y|$.
   - It imposes no other sup-norm condition.
   - So $L_0(\beta)=\Gamma(\beta+2)/\Gamma(\alpha+1)$ is stated against the right object, including at integer $\beta$, where $\alpha=1$.
2. **[proved]** *Verdict on attempt Claim 1 (threshold, mass inequality): correct.*
   - Lemma A's constant $B(\ell,\alpha+1)/(\ell-1)!=\Gamma(\alpha+1)/\Gamma(\beta+1)$ is right and sharp.
   - Integration gives $\int P_{x_0}\ge1-(L/L_0)m(x_0)$.
   - A density vanishing on an open interval has a fully degenerate *interior* zero. There $m<1$, so this is impossible for every $L\le L_0$.
   - A fully degenerate *endpoint* zero first becomes possible at $L=L_0$. The only such densities are the extremals $(\beta+1)x^\beta$ and $(\beta+1)(1-x)^\beta$.
   - So $L_0$ is the infimum of radii admitting a zero set of positive measure. The infimum is not attained.
   - At the infimum, the minimal zero is a single endpoint of full order $\beta$.
3. **[proved]** *Verdict on attempt Claim 2 (slow regime for $L>L_0$): correct.*
   - $g_a$ has seminorm exactly $L_0/(1-a)^{\beta+1}$, which tends to $L_0$ as $a\to 0$. So radius slack exists for every $L>L_0$.
   - The zero set $(0,a)$ is the open ball $B(a/2,a/2)\subseteq[0,1]$, as `minimax_forwardKL_lower` requires.
   - `minimax_forwardKL_upper` holds for all $L>0$.
4. **[proved]** *Verdict on attempt Claim 3 (envelopes): correct.* I checked each step.
   - $h$ is concave, which gives $h\ge2(1-2^{-\beta})w$.
   - The slope bound $f'(y)\ge\tfrac74y$ uses $1/2-y\ge1/4$ and $c_0\ge1$.
   - The comparison argument is right. It is also formalized; see below.
   - In the middle region, the two-sided Taylor step gives $|f'|\le t/s+(L/\beta)s^{\beta-1}$, and then $t\ge t_0$.
   - In the linear envelope case I checked both sign cases. With $c=\eta x_1/2\le\eta/4$, both endpoints of the step land below zero.
   - No interior near-zeros occur for $\beta\le2$, $L\le L_0$. The bound $f\ge c\,w^2$ is global.
5. **[proved]** *Verdict on attempt Claim 4 (envelope-adapted cover): correct.*
   - The identity $D(f\|q_i)=\int B(f,r_i)+\ln Z_i-(Z_i-1)$ is right, and so is the bound $(f-r)^2/r\le4\min(\delta^2/\rho,\delta)$.
   - The product-mixture redundancy bound $\ln T+N\,D(f\|q_i)$ with Cesàro averaging is the 12-05 eq. (3).
   - Lemma E is the classical Kolmogorov–Tikhomirov count with an amplitude bound. Uniform derivative bounds come from Lemma B.
   - The "O(1) choices per later node" step is terse but routine. The prediction error for $f^{(j)}(y_{s+1})$ is $\varepsilon_j\sum 1/i!+Lc_{\beta-j}h'^{\beta-j}=O(\varepsilon_j)$, because $c_{\beta-j}/c_\beta=\Gamma(\beta+1)/\Gamma(\beta-j+1)$.
   - The choice $\delta_k=(\rho_k/N)^{\beta/(2\beta+1)}$ balances both cell terms at $\ell_k\rho_k^{-1/(2\beta+1)}N^{-2\beta/(2\beta+1)}$. The resulting series is geometric precisely when $\gamma<2\beta+1$.
   - The additive $\ln(e/\delta_k)$ terms total $O(\log^2N)/N$.
   - The endpoint cells cost $O(1/N)$.
   - No hidden logarithm survives.
6. **[proved]** *Verdict on attempt Claim 5 (dichotomy for $\beta\le2$): correct.*
   - For $1<\beta\le2$, Claim 3 gives $\gamma=2<2\beta+1$. For $\beta\le1$ it gives $\gamma=1$. Claim 4 then gives the fast upper bound at every $L\le L_0$, including $L=L_0$.
   - The case $1<\beta\le2$ has no special difficulty. Interior near-zeros are excluded by the middle step of Claim 3.
   - The fast lower bound $n^{-2\beta/(2\beta+1)}$ at every $L>0$ holds. The uniform density has seminorm $0$, so bumps of seminorm $\le L$ around it stay in the class with $f\ge1/2$, and Assouad applies with $H^2\le D$.
   - That lower bound is cited, not written out. The `[proved]` tag is acceptable under AGENTS.md ("complete argument … in a cited reference").
   - It is *not* in the Lean suite, whose lower bound needs an open zero region.
7. **[proved]** *Verdict on attempt Claim 6 ($\beta>2$ polynomial gain): correct, with a dependency.*
   - The sublevel lemma is correct, including the constant: the divided-difference bound gives $\mu\le2k(t/\lambda)^{1/k}$.
   - Both sublevel exponents follow: $1/\ell$ for $L<L_0$, and $\alpha/\beta$ at $L=L_0$. At $L=L_0$ the dyadic shell sum crosses over at $2^{-k}=t^{\alpha/\beta}$.
   - The rate exponents agree with 12-05 Claim 2 for $\kappa<1$. Both are strictly larger than $\beta/(\beta+1)$.
   - The dependency on 12-05 Claim 2 (pen-and-paper, status `unverified`) should be kept in mind.
8. **[proved]** *Verdict on attempt Claim 7 ($d$-dimensional sufficiency): correct.*
   - Under the Lean convention, mixed partials of $\sum_i(x_i-a)_+^\beta$ vanish. The convention uses ordered coordinate tuples, so iterated partials, together with the sup-norm distance.
   - The pure partials give seminorm $L_0/(d(1-a)^{\beta+1})$.
   - The function vanishes on the open $\ell_\infty$ ball $(0,a)^d$.
   - *Wording error, now fixed in place.* The original remark said that $\beta+1$ for $\ell=0$ was "consistent with the larger $\ell_\infty$ threshold $(d+\beta)/d$". In fact $(d+\beta)/d=1/\int\|x\|_\infty^\beta\,dx\le\beta+1$ is the *smaller*, exact $\ell_\infty$ threshold for $\beta\le1$. The sum construction is therefore not sharp when $\ell=0$ and $d\ge2$.
   - By the same analogy, $L_0(\beta)/d$ need not be sharp for $\ell\ge1$. The attempt correctly claims only sufficiency.
9. **[heuristic]** *Verdict on attempt Claim 8: correctly labelled conjectural.*
   - The example $12(x-x_0)^2/(x_0^3+(1-x_0)^3)$ lies in every class with $\beta>2$, so moving interior zeros of order 2 do occur.
   - The local two-regime integral is finite for order-2 zeros.
   - The proposed route, a mixture over zero locations, needs an envelope $f\ge c\,\mathrm{dist}(x,Z_f)^\gamma$ with a uniformly bounded number of zeros. That envelope is unproved.
   - Higher-order Glaeser inequalities (Ghisi–Gobbino) are the natural tool to try. They bound $|f'|$ by $f$ and the Hölder constant of $f^{(k)}$ for nonnegative $f$.
10. **[proved]** *Lean module.*
    - `lake env lean InfoTheory/PaperProofs/HolderKlCriticalEnvelope.lean` exited 0 with no output on 2026-12-06. So both theorems typecheck, and the trailing `run_cmd` axiom guard passed.
    - `envelope_of_slope` matches the comparison step: hypotheses on $(0,1/4)$, conclusion on $(0,1/4]$, mean value theorem on $(y_1,x)$.
    - `envelope_of_mass` matches the derivation of the slope bound from (A) with $h(y)\ge y$.
    - I did not rerun `leanchecker`.
    - The module does not formalize Lemma A, inequality (A) for the class, or any rate. The attempt says so accurately.

## Details

### Numerical checks (reproducible)

The script is `l0_check.py` (kept outside the repository; full listing below). It
requires `numpy` and `scipy` (HiGHS LP solver).

1. **Closed form and extremal.** The script compares $L_0$ with the measured seminorm of the $\ell$-th derivative of $(\beta+1)x^\beta$. The seminorm is the maximum over all pairs of a 2001-point grid.

   | $\beta$ | $\ell$ | $L_0$ (formula) | extremal seminorm | LP max mass $\times L_0$ at $x_0=0$ |
   |---|---|---|---|---|
   | 0.5 | 0 | 1.5 | 1.50000 | 0.99969 |
   | 1 | 0 | 2 | 2.00000 | 1.00000 |
   | 1.5 | 1 | 3.75 | 3.75000 | 0.99919 |
   | 2 | 1 | 6 | 6.00000 | 0.99998 |
   | 3 | 2 | 24 | 24.00000 | 0.99997 |

   - The last column solves an LP at radius 1. It maximizes $\int f$ subject to $f^{(j)}(0)=0$ for $j\le\ell$ and the discretized top-derivative Hölder constraint, on all grid pairs.
   - The maximum is $1/L_0$ up to discretization. So $L_0$ is the least radius admitting a fully degenerate zero.
   - The same LP at interior $x_0\in\{1/4,1/2\}$ gives masses strictly below $1/L_0$, and at or below the bound $m(x_0)/L_0$. Example: $\beta=1.5$, $x_0=1/2$ gives $0.0665$, against the bound $0.0943$ and $1/L_0=0.267$. The bound is not tight in the interior for odd $\ell$, which is harmless.
2. **Critical envelope.** At $L=L_0$, the script minimizes $f(x_*)$ over the discretized class for $\beta\in(1,2]$. The variables are $f(0)$ and $f'$ on a grid, with $f\ge0$ on the grid and mass 1.
   - The ratio $\min f(x_*)/x_*^2$ stays in $[2.5,3.8]$ for $x_*\in[0.02,0.5]$ at $\beta=1.25$ and $1.5$, and equals $3.00$ at $\beta=2$.
   - The ratio to $x_*^\beta$ tends to $0$ for $\beta<2$.
   - So the quadratic envelope of Claim 3 has the right order, consistent with the attempt's dead-end example. The constant $1/2$ is conservative.
3. **Subcritical and supercritical.**
   - At $L=0.9L_0$ and $\beta=2$ (grid 2000), $\min f(x_*)/x_*$ decreases to $\approx0.21$ as $x_*\to0$. This is consistent with the linear envelope and with the elementary bound $f'(0)\ge2\eta=0.2$.
   - At $L=1.1L_0$, $\min f(0.02)=0$, as Claim 2 predicts.

These computations are finite-grid LPs. They support the formulas but do not prove anything.

```python
# l0_check.py -- run with python3; numpy, scipy>=1.9
import math, numpy as np
from scipy.optimize import linprog
def L0(beta):
    l = math.ceil(beta) - 1
    return math.gamma(beta + 2) / math.gamma(beta - l + 1), l
def lp_max_mass(beta, x0=0.0, n=120):
    # radius 1; variables g_i = f^{(l)}(x_i); lower derivatives vanish at x0
    l = math.ceil(beta) - 1; a = beta - l
    x = np.linspace(0, 1, n + 1)
    w = np.full(n + 1, 1.0 / n); w[0] = w[-1] = 0.5 / n
    K = np.ones(n + 1) if l == 0 else np.where(
        x >= x0, (1 - x) ** l, (-1) ** l * x ** l) / math.factorial(l)
    rows, b = [], []
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            r = np.zeros(n + 1); r[i], r[j] = 1, -1; dd = (x[j] - x[i]) ** a
            rows += [r, -r]; b += [dd, dd]
    Aeq = np.zeros((1, n + 1)); Aeq[0, int(round(x0 * n))] = 1
    res = linprog(-(w * K), A_ub=np.array(rows), b_ub=b, A_eq=Aeq, b_eq=[0],
                  bounds=[(None, None)] * (n + 1), method="highs")
    return -res.fun
def lp_min_value(beta, xstar, L, n=200):
    # beta in (1,2]; variables f(0), g_i = f'(x_i); trapezoid integration
    a = beta - 1; x = np.linspace(0, 1, n + 1); h = 1.0 / n
    F = np.zeros((n + 1, n + 2)); F[:, 0] = 1
    for k in range(1, n + 1):
        F[k, 1:] = F[k - 1, 1:]; F[k, k] += h / 2; F[k, k + 1] += h / 2
    w = np.full(n + 1, h); w[0] = w[-1] = h / 2
    pairs = ([(i, j) for i in range(n + 1) for j in range(i + 1, n + 1)]
             if a < 1 else [(i, i + 1) for i in range(n)])
    rows, b = [], []
    for i, j in pairs:
        r = np.zeros(n + 2); r[1 + i], r[1 + j] = 1, -1; dd = L * (x[j] - x[i]) ** a
        rows += [r, -r]; b += [dd, dd]
    for k in range(n + 1):
        rows.append(-F[k]); b.append(0.0)
    res = linprog(F[int(round(xstar * n))], A_ub=np.array(rows), b_ub=b,
                  A_eq=(w @ F)[None, :], b_eq=[1.0],
                  bounds=[(None, None)] * (n + 2), method="highs")
    return res.fun
# Tables above: lp_max_mass(beta, 0.0) * L0(beta)[0] for beta in .5,1,1.5,2,3 (n=100/200);
# lp_min_value(beta, x*, L0) for beta in 1.25,1.5,2 and x* in .02,.05,.1,.25,.5 (n=120/200);
# lp_min_value(2.0, x*, 0.9*6, n=2000) for x* in .05,.02,.01,.005.
```

### Novelty assessment

Searches run on 2026-12-06:

- "minimax Kullback-Leibler risk density estimation Hölder densities vanishing zero density rate";
- the Ray–Schmidt-Hieber regularity class for roots of nonnegative functions;
- "Hölder class densities normalization forces positive lower bound small radius minimax".

I also checked the literature the Note and the 12-05 audit already cite: Yang–Barron (1999), Polyanskiy–Wu §32.4 and Bilodeau–Foster–Roy.

- **Known qualitatively.** Jiao, Gao and Han, *The nearest neighbor information estimator is adaptively near minimax rate-optimal* ([arXiv:1711.08824](https://arxiv.org/abs/1711.08824), v2, Remark 1), work on the torus for entropy estimation. There they note that the condition $L\ge L_0$ "cannot be removed": a Hölder ball of too small width contains only densities bounded away from zero. They give no value for this $L_0$. The Note's radius remark makes the same point at $\beta=1$ on $[0,1]$.
- **Why $\beta\le2$ is special.** That work also restricts itself to $s\in(0,2]$.
  - For nonnegative $C^\beta$ functions with $\beta\le2$, Glaeser-type control of $f'$ by $f$ holds automatically. Ray and Schmidt-Hieber make this structural in *A regularity class for the roots of non-negative functions* ([arXiv:1510.09054](https://arxiv.org/abs/1510.09054), Ann. Mat. Pura Appl. 2017), where extra flatness conditions are needed beyond $\beta=2$.
  - This parallels the attempt's split, with a full dichotomy for $\beta\le2$ and only a polynomial gain for $\beta>2$. The attempt should cite it.
- **Pointwise rates.** Patschkowski–Rohde ([arXiv:1408.4057](https://arxiv.org/abs/1408.4057)) give level-dependent pointwise rates, not KL.
- **Not found.** No source I found states any of the following:
  - the constant $\Gamma(\beta+2)/\Gamma(\beta-\ell+1)$;
  - the observation that for $\beta>1$ the dividing notion is a fully degenerate zero, not a floor;
  - the rate $n^{-2\beta/(2\beta+1)}$ at the critical radius.

  I believe these are new, with the caveat that each ingredient is classical.

## Dead ends

None of the referee checks failed. I tried three counterexample routes, and each was excluded by a step of the attempt:

- interior near-zeros for $1<\beta\le2$, excluded by the middle step;
- a sub-quadratic decay at the critical radius, excluded by the comparison step and by the LP;
- an open zero set at $L=L_0$, excluded because $m<1$ in the interior.

## Recommendations for Lean formalization (toward a Full Paper)

1. **First.** Formalize Lemma A in one variable, the mass inequality of Claim 1, and the membership $g_a\in$ `holderClass 1 β (L₀/(1-a)^(β+1))`.
   - Combined with the existing `minimax_forwardKL_lower` and `minimax_forwardKL_upper`, this gives a fully verified theorem: $R_n\asymp n^{-\beta/(\beta+1)}$ for all $L>L_0(\beta)$, and no density in the class has an open zero set for $L\le L_0(\beta)$.
   - This is the highest value per effort. It also settles the Note's open threshold for open zero sets in $d=1$.
2. **Second.** Formalize inequality (A) for the class, together with the envelopes of Claim 3. The comparison step is already done.
3. **Third.** Formalize the envelope-adapted cover of Claim 4.
   - It can probably reuse `FromCover`/`Predictor`.
   - It needs cell-wise products with nonuniform accuracies.
4. **Fourth.** Formalize the classical fast lower bound around the uniform density.
   - This is new to the suite.
   - It is needed for a two-sided dichotomy theorem.
   - Claim 6 also needs the 12-05 Claim 2 sublevel bound, which is not formalized.

## Verification

This file is itself a review. Who checked what:

- **Referee.** claude-opus-5-5, acting as referee on 2026-12-06.
- **Pen-and-paper.** I re-derived Claims 1–7 by hand.
- **Numerics.** I ran the LPs above.
- **Lean.** I typechecked the Lean module.
- **Not checked.** I did not independently check the 12-05 Claim 2 proof or the classical fast lower bound.

## References

- Target attempt and prior attempts in this folder, as cited above. Accepted Note
  `paper/holder-kl-log-free-risk/main.tex`, Theorems 1–2 and concluding section.
- J. Jiao, W. Gao, Y. Han, arXiv:1711.08824 v2 (2018), Remark 1 and the restriction $s\in(0,2]$.
- K. Ray, J. Schmidt-Hieber, A regularity class for the roots of non-negative functions,
  arXiv:1510.09054 (abstract read; body not read).
- M. Ghisi, M. Gobbino, higher-order Glaeser inequalities (Ann. Sc. Norm. Super. Pisa), known to
  me only from search abstracts.
- T. Patschkowski, A. Rohde, Ann. Statist. 44 (2016), arXiv:1408.4057.
- Y. Yang, A. Barron, Ann. Statist. 27 (1999); Y. Polyanskiy, Y. Wu, §32.4 (author version).
