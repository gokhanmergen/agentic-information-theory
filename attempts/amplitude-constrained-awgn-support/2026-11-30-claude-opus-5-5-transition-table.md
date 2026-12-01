---
problem: amplitude-constrained-awgn-support
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

We traced the capacity-achieving input (CAID) of the unit-noise amplitude-constrained AWGN
channel for $A\in[0.5,\,25.16]$ by continuing its KKT system in 192-bit ball arithmetic
(python-flint/arb). Each support-size transition is computed as the root of an augmented
system. All **31 transitions** ($K=2\to3$ through $32\to33$) follow the strong
Sharma–Shamai pattern: $K$ grows by one each time, births occur at $0$, and the $0$-atom splits.
Births and splits alternate strictly. No decrease of $K$, no birth away from the origin, and no
near-miss was found. We tabulate every transition amplitude to 25 decimals. Three independent
implementations agree to $\le 4\times10^{-30}$; no interval enclosure is attempted. Before this
work, published values were precise only for the first two transitions, and published support
data covered $A\le10$ only. Our value of the $3\to4$ amplitude corrects the published
$2.907464109453$ in its 8th digit. **No counterexample. All claims are numerical
(`[heuristic]`); nothing is proved.**

## Approach

**Why a new computation.** Published numerics resolve only the first two transitions precisely
(Barletta–Dytso 2026 give $\bar A\approx1.665925641340$ and $\bar{\bar A}\approx2.907464109453$).
Later transitions are known only to the resolution of a 0.05-step amplitude grid, and that grid
data becomes unreliable above $A\approx8$ (see Novelty check). Wang (arXiv:2510.20723) and
Barletta–Dytso (arXiv:2604.14915) both say the large-$A$ problem needs precision beyond double
and a careful quadrature: in the interior the optimal output density is nearly uniform, so the
quantities that decide the support are extremely small. Claim 5 quantifies this. So we do not
run Blahut–Arimoto or any grid method. We solve the KKT stationarity equations of a symmetric
$K$-point input directly, continue them in $A$ with Newton's method in high precision, and solve
for each transition amplitude as the root of an augmented system.

**Set-up** (unit noise, nats). For a symmetric input with atoms $s_j$, masses $q_j$ and output
density $p(y)=\sum_j q_j\varphi(y-s_j)$, the information density / KKT function is
$$i(x)=D(\mathcal N(x,1)\,\|\,p)=-\tfrac12\log(2\pi e)-\int\varphi(y-x)\log p(y)\,dy .$$
$P$ is the CAID iff $i(x)\le C$ on $[-A,A]$, with equality on the support (Smith).
Parametrise by $m=\lfloor K/2\rfloor$ positive atoms $0<x_1<\dots<x_m=A$ (Smith: $\pm A$ is
always in the support), masses $w_i$ on $\pm x_i$, and for odd $K$ an atom at $0$ with mass
$w_0$. The stationarity system is square:
$i(x_i)=C$ $(i\le m)$, $i(0)=C$ (odd $K$), $i'(x_i)=0$ $(i<m)$. Its unknowns are
$x_{1..m-1}$, $w_{1..m-1}$, $[w_0]$ and $C$.

**Event functions.** Barletta–Dytso (arXiv:2609.10039) prove that support changes can happen
only at the origin, and change $K$ by at most one locally. Along a branch of fixed $K$ we
therefore monitor:

| $K$ | "up" event (strong conjecture) | "down" event (would violate monotonicity) |
|---|---|---|
| even | $E_{\rm up}=i(0)-C\uparrow 0$: a new atom is born at $0$ | $E_{\rm dn}=x_1\downarrow0$: the inner pair merges at $0$ |
| odd | $E_{\rm up}=i''(0)\uparrow0$: the $0$-atom splits into $\pm x_1$ | $E_{\rm dn}=w_0\downarrow0$: the $0$-atom dies |

We also monitor the smallest nonzero-atom mass, and the largest value of $i(x)-C$ at local
maxima of $i$ on $(0,A]$ that are not atoms. That value would catch a birth away from the
origin, or any other global KKT failure.
A transition amplitude $A^\star$ is computed by solving the *augmented* system: KKT plus
$E_{\rm up}=0$, with $A$ as an extra unknown. We then enter the new branch by fixing the
newborn parameter ($w_0=\varepsilon$ after a birth, $x_1=\varepsilon$ after a split) at small
$\varepsilon$ and solving for $A(\varepsilon)$. An adaptive continuation in $\varepsilon$ then
develops the new branch before continuation in $A$ resumes.

**Numerics.**
- *Quadrature.* All integrands are a Gaussian times $\log p$, which is analytic in a strip, so
  the trapezoidal rule on a uniform $y$-grid converges geometrically in $1/h$. We truncate at
  $|y-x|\le L$. Derivatives in $x$ are taken under the integral (Hermite-polynomial weights),
  never by finite differences.
- *Main run* (`hp_sweep.py`, `hp_solver.py`):
  - arb at 192 bits; $h=2^{-5}$, $L=16$; Newton to $|{\rm residual}|<2^{-152}\approx 2\times10^{-46}$.
  - Analytic Jacobian, in arb or in float64; the residual is always evaluated in arb. Damping
    uses Deuflhard's natural monotonicity test.
  - The run continues in $A$ from $0.5$ with base step $0.05$, adaptively reduced.
  - At every step it computes the events and a global KKT scan (grid spacing 0.05 on $[0,A]$,
    each local maximum refined by Newton on $i'$).
- *Independent checks.*
  1. `verify_hp.py`: every transition re-solved at 320 bits with $h=2^{-6}$, $L=18$ and the
     exact arb Jacobian.
  2. `verify_mp.py`: a separate mpmath implementation (40 digits, trapezoid $h=0.04$ and $0.03$,
     $L=14$, chord-Newton).
  3. `sweep.py` + `awgn_caid.py`: a separate numpy float64 continuation (finite-difference
     Jacobian, Brent root-finding), run with $h=0.04$/$\Delta A=0.02$ and with
     $h=0.025$/$\Delta A=0.01$, for $A\le16.4$.

## Claims

All claims are numerical. "Verified" means: KKT residual below $10^{-45}$ in 192-bit
arithmetic, and agreement of independent implementations and quadrature steps. It does **not**
mean an interval-arithmetic proof. The trapezoid error is estimated, not bounded, and nothing
between sampled amplitudes is certified.

1. **[heuristic]** (numerical evidence for both forms of the conjecture on $[0.5,\,25.16]$)
   Along 655 sampled amplitudes, the CAID support size $K(A)$ runs through every value
   $2,3,\dots,33$ in order. The 31 changes are, alternately:
   - births ($K$ even $\to$ odd): a new atom of vanishing mass appears at $0$;
   - splits ($K$ odd $\to$ even): the $0$-atom, with mass $w_0>0$, splits into $\pm x_1$ with
     $x_1\propto\sqrt{A-A^\star}$.

   This is exactly the strong Sharma–Shamai picture, and $K$ is nondecreasing on the whole
   range. No "down" event ($w_0\downarrow0$ or $x_1\downarrow0$) occurs, no nonzero-atom mass
   approaches $0$ (minimum $1.47\times10^{-2}$), and no non-atom local maximum of $i$ approaches
   $C$.
2. **[heuristic]** (transition table, below) The amplitudes $A^\star_{K\to K+1}$ for
   $K=2,\dots,32$ are tabulated with 25 decimals. Agreement between implementations:
   - 320-bit / $h=2^{-6}$ re-solve: $\le4.4\times10^{-39}$, limited by the 40 digits stored;
   - mpmath: $\le4\times10^{-30}$;
   - float64 runs: $\le4\times10^{-10}$ ($A\le16.4$).
3. **[heuristic]** (correction of a published value) The splitting amplitude $3\to4$ is
   $\bar{\bar A}=2.90746407185215157977500\ldots$.
   - Barletta–Dytso's reproducibility repository gives $2.907464109453$, which is off by
     $3.76\times10^{-8}$. Our guess, not checked, is that the error comes from their
     finite-difference stencils for $G_A''(0)$; we differentiate under the integral.
   - The binary→ternary amplitude is $\bar A=1.66592564127128265633292\ldots$. They give
     $1.665925641340$, off by $6.9\times10^{-11}$.
   - Both numbers confirm their statement that Sharma–Shamai's $\bar{\bar A}\approx2.786$ is
     inaccurate.
   - At the split, $i''''(0)=-0.290072$, matching their $G_{A_0}^{(4)}(0)\approx-0.290072$.
4. **[heuristic]** (structure along the branches, at all 655 sweep amplitudes)
   - $i$ has *no* local maximum on $(0,A]$ other than the atoms.
   - $E_{\rm up}<0$ and $E_{\rm dn}>0$ hold strictly.
   - On no branch does $E_{\rm up}$ have an interior local maximum, and on none does
     $E_{\rm dn}$ have an interior local minimum. So there is no sign of an "almost-transition"
     that the grid could have stepped over.
   - On every even branch, the origin first turns from a local minimum of $i$ (just after the
     split) into a local maximum: $i''(0)=0$ at $A_{\rm infl}$. Only then is the next atom born
     there. The lag $A_{\rm birth}-A_{\rm infl}$ shrinks from $3.3\times10^{-2}$ ($K=4$) to
     $1.24\times10^{-3}$ ($K=32$), roughly like $A^{-1.8}$ (`data/inflection.txt`).
   - By Barletta–Dytso's local theorem the origin is the only possible inactive contact point,
     so a birth at $0$ needs $i''(0)\le0$; a lag reaching $0$ would therefore be a structural
     change of the transition mechanism. This lag is the smallest margin we found anywhere.
5. **[heuristic]** (the KKT landscape flattens rapidly)
   - At births, $|i''(0)|$ falls from $1.75\times10^{-1}$ ($A=1.67$) to $4.05\times10^{-11}$
     ($A=25.15$).
   - At splits, $|i''''(0)|$ falls from $2.9\times10^{-1}$ to $4.2\times10^{-9}$
     ($A=24.52$).
   - Between consecutive events of the same type, both shrink by a factor that itself decreases
     slowly: from about 13 down to about 2.3 over this range. So the decay is fast, but slower
     than geometric.

   This is the quantitative content behind the precision warnings of Wang (2510.20723) and
   Barletta–Dytso (2604.14915). Consequences:
   - Our float64 continuation agrees with the 192-bit run to $10^{-14}$ for $A<6$, but only to
     $\sim10^{-10}$ at $A\approx16$, and its branch switch fails beyond $A\approx16.5$.
   - Fixed-tolerance solvers with KKT gaps of $10^{-5}$–$10^{-7}$ should misidentify supports
     from $A\approx8$ on. This matches the spurious $K$-jumps in the published grid data (see
     Novelty check).
6. **[heuristic]** (Barletta–Dytso majorization conjecture, their eq. (164)) For every pair of
   consecutive sweep amplitudes with $K\ge3$, including every pair that straddles a transition,
   every partial sum $S_r$ ($r<$ support size) of the decreasingly sorted mass vector strictly
   decreases. The largest increment is $-3.0\times10^{-7}$. So
   $p(A_{j+1})\prec p(A_j)$ along the whole sweep. It had previously been checked numerically
   for $A\le8.2$ only.
7. **[heuristic]** (growth of $K$; descriptive fits only)
   - The gaps between consecutive transitions decrease monotonically, from $1.2415$ to $0.6273$.
   - Bifurcation coefficients: $dA/dw_0$ at births grows from $1.78$ to $2.19$; $(A-A^\star)/x_1^2$
     at splits decreases from $0.576$ to $0.309$.
   - The mass at the origin when it splits, $w_0$, decreases from $0.277$ to $0.0248$.
   - Least-squares fits of $K$ on the transitions with $A>5$ (max residual in units of $K$):

     | model | max residual |
     |---|---|
     | $1.359A-1.98$ | 1.11 |
     | $0.701A\sqrt{\ln A}+0.89$ | 0.60 |
     | $0.415A^{4/3}+2.52$ | 0.12 |
     | $0.460A^{1.304}+2.21$ (free exponent) | 0.015 |

     The free exponent is $1.309$ on $A>10$ and $1.312$ on $A>15$.
   - Over $A\le25$ the data therefore sit closer to the empirical $A^{4/3}$ law of Mattingly et
     al. than to $A\sqrt{\ln A}$, whose local log-slope here is only $\approx1.16$.
   - The range is far from asymptotic, so this says nothing rigorous about asymptotics. Its only
     distinction is that it is computed for the exact optimiser, not an $\varepsilon$-optimal
     one. Barletta–Dytso (2604.14915) argue that the $\varepsilon$-optimal regime is what
     earlier "scaling laws" measured.

## Details

**Transition table.** Full 40-digit values and the full CAID state at each transition are in
`code/transition-table/data/hp_transitions.json`. The CSV is `data/transition_table.csv`.
Columns:
- $C(A^\star)$: capacity in nats.
- $i''(0)$ / $i''''(0)$: the non-vanishing leading derivative at the origin. At a birth
  $i(0)=C$ and $i''(0)<0$; at a split $i''(0)=0$ and $i''''(0)<0$.
- bif. coef.: $dA/dw_0$ for births, $(A-A^\star)/x_1^2$ for splits. Positive means the new atom
  appears as $A$ *increases*.
- mp: $|A^\star_{\rm mpmath}-A^\star_{\rm arb}|$.
- f64: $|A^\star_{\rm float64,h=0.04}-A^\star_{\rm arb}|$, blank where that run stops.

| $K\to K{+}1$ | type | $A^\star$ (25 decimals) | gap | $C(A^\star)$ [nats] | $i''(0)$ / $i''''(0)$ | bif. coef. | mp | f64 |
|---|---|---|---|---|---|---|---|---|
| 2→3 | birth | 1.6659256412712826563329227 | — | 0.570975599676 | $i''$=-1.7534e-01 | 1.7793 | 8.04e-40 | 1.1e-14 |
| 3→4 | split | 2.9074640718521515797750038 | 1.241538 | 0.863145519471 | $i''''$=-2.9007e-01 | 0.5756 | 1.65e-39 | 2.6e-15 |
| 4→5 | birth | 4.0212753222069123233450255 | 1.113811 | 1.067999529451 | $i''$=-3.5266e-03 | 1.5359 | 4.08e-38 | 3.3e-15 |
| 5→6 | split | 5.0580752330273935201939228 | 1.036800 | 1.227084885832 | $i''''$=-2.1468e-02 | 0.4837 | 1.53e-38 | 7.5e-15 |
| 6→7 | birth | 6.0398312466669551031053955 | 0.981756 | 1.357475276715 | $i''$=-2.8856e-04 | 1.5939 | 4.42e-37 | 1.5e-13 |
| 7→8 | split | 6.9789594281356540156880530 | 0.939128 | 1.468069188267 | $i''''$=-2.9369e-03 | 0.4428 | 2.21e-38 | 8.0e-15 |
| 8→9 | birth | 7.8834798596116484136166782 | 0.904520 | 1.564142971651 | $i''$=-3.9172e-05 | 1.6639 | 1.27e-36 | 4.0e-13 |
| 9→10 | split | 8.7590077551623344943451103 | 0.875528 | 1.649097132785 | $i''''$=-5.4741e-04 | 0.4161 | 2.35e-37 | 2.3e-13 |
| 10→11 | birth | 9.6096906207238150692686185 | 0.850683 | 1.725256497305 | $i''$=-7.1023e-06 | 1.7290 | 1.21e-35 | 1.0e-12 |
| 11→12 | split | 10.4387115429342134928335585 | 0.829021 | 1.794282631419 | $i''''$=-1.2442e-04 | 0.3962 | 1.48e-35 | 1.9e-14 |
| 12→13 | birth | 11.2485854341108642465002031 | 0.809874 | 1.857405107850 | $i''$=-1.5625e-06 | 1.7883 | 3.63e-35 | 6.3e-12 |
| 13→14 | split | 12.0413454034324746867261377 | 0.792760 | 1.915559743008 | $i''''$=-3.2570e-05 | 0.3806 | 1.1e-35 | 9.1e-13 |
| 14→15 | birth | 12.8186660519719346623828590 | 0.777321 | 1.969475497837 | $i''$=-3.9570e-07 | 1.8424 | 2.99e-34 | 2.7e-11 |
| 15→16 | split | 13.5819483226147536524302937 | 0.763282 | 2.019731390960 | $i''''$=-9.4913e-06 | 0.3676 | 6.62e-35 | 1.1e-11 |
| 16→17 | birth | 14.3323797878346236419455751 | 0.750431 | 2.066795063604 | $i''$=-1.1166e-07 | 1.8921 | 5.63e-34 | 6.6e-11 |
| 17→18 | split | 15.0709786360168934686287488 | 0.738599 | 2.111049675862 | $i''''$=-3.0113e-06 | 0.3567 | 7.76e-34 | 1.8e-11 |
| 18→19 | birth | 15.7986264921760466990584805 | 0.727648 | 2.152813134975 | $i''$=-3.4354e-08 | 1.9382 | 6.6e-34 | 1.1e-10 |
| 19→20 | split | 16.5160933843393883271807640 | 0.717467 | 2.192352140546 | $i''''$=-1.0242e-06 | 0.3473 | 3.71e-34 |  |
| 20→21 | birth | 17.2240570570087885749862429 | 0.707964 | 2.229892639261 | $i''$=-1.1349e-08 | 1.9812 | 1.29e-32 |  |
| 21→22 | split | 17.9231181342738977302576719 | 0.699061 | 2.265627738038 | $i''''$=-3.6927e-07 | 0.3390 | 6.56e-34 |  |
| 22→23 | birth | 18.6138121818908584212696690 | 0.690694 | 2.299723783355 | $i''$=-3.9801e-09 | 2.0216 | 1.17e-32 |  |
| 23→24 | split | 19.2966194160002129469973945 | 0.682807 | 2.332325094547 | $i''''$=-1.3993e-07 | 0.3317 | 5.89e-33 |  |
| 24→25 | birth | 19.9719726008290973741229508 | 0.675353 | 2.363557693852 | $i''$=-1.4692e-09 | 2.0596 | 2.67e-32 |  |
| 25→26 | split | 20.6402635351225341503863841 | 0.668291 | 2.393532278188 | $i''''$=-5.5358e-08 | 0.3251 | 5.72e-33 |  |
| 26→27 | birth | 21.3018484262196412367794379 | 0.661585 | 2.422346610558 | $i''$=-5.6698e-10 | 2.0956 | 9.17e-32 |  |
| 27→28 | split | 21.9570523782345181353636881 | 0.655204 | 2.450087462070 | $i''''$=-2.2746e-08 | 0.3191 | 5.22e-32 |  |
| 28→29 | birth | 22.6061731679650743549687051 | 0.649121 | 2.476832202322 | $i''$=-2.2753e-10 | 2.1298 | 1.01e-31 |  |
| 29→30 | split | 23.2494844431048140268715937 | 0.643311 | 2.502650111933 | $i''''$=-9.6648e-09 | 0.3136 | 1.39e-31 |  |
| 30→31 | birth | 23.8872384481186111944961514 | 0.637754 | 2.527603473544 | $i''$=-9.4533e-11 | 2.1624 | 4.76e-31 |  |
| 31→32 | split | 24.5196683610392450055578653 | 0.632430 | 2.551748484722 | $i''''$=-4.2318e-09 | 0.3086 | 2.15e-31 |  |
| 32→33 | birth | 25.1469903075415892410871043 | 0.627322 | 2.575136026576 | $i''$=-4.0515e-11 | 2.1935 | 3.96e-30 |  |

**How each row is obtained.**
1. The sweep detects a sign change of $E_{\rm up}$ between two consecutive solved amplitudes.
2. The augmented system is solved by Newton from the linear interpolant, with quadratic
   convergence to a residual $<10^{-45}$.
3. $A^\star$ is checked to lie strictly inside the bracket.
4. The old branch's $E_{\rm up}$ is checked to be $>0$ at the next sweep point, so the old
   $K$-point input is no longer KKT-feasible there.
5. The new branch is solved at $w_0=10^{-20},10^{-12},10^{-8},\dots$ (births) or
   $x_1=10^{-6},10^{-5},\dots$ (splits). In every case $A(\varepsilon)>A^\star$, with the
   predicted linear or quadratic scaling.
   - This direction is not independent evidence. By Smith's uniqueness, the new branch has to
     sit on the side where the old one is infeasible. It is a consistency check of the branch
     switch.
   - What carries the evidence for monotonicity is items 1–4, together with the absence of any
     $E_{\rm dn}$ zero, any vanishing mass and any nonlocal KKT touch along the branches
     (Claims 1 and 4).

**What a counterexample would have looked like.** The weak conjecture fails iff the support
shrinks somewhere as $A$ increases. By Barletta–Dytso's local theorem this can happen only at
the origin: a $0$-atom whose mass reaches $0$ (odd $K$), or an inner pair $\pm x_1$ that merges
at $0$ (even $K$). Both are tracked at every sweep point in 192-bit arithmetic, and neither
occurs on $[0.5,25.16]$.

**Coverage.** The sweep has 655 solved amplitudes with spacing $\le0.05$, except just after
each split, where the new branch is traced in $x_1$-mode up to $x_1=0.4$. There the solved
states are not written to the sweep file, and the largest gap between written points is
$0.107$.

## Verification

- **Three independent implementations agree** (arb 192/320 bit, mpmath 40 digits, float64; see
  Claim 2). The arb and mpmath codes share only the mathematical formulas. Quadrature steps
  ($2^{-5}$, $2^{-6}$, $0.04$, $0.03$) and truncations ($L=14,16,18$) differ.
- **Quadrature.** Re-solving at $h=2^{-4}$ inside the sweep left every $A^\star$ unchanged: the
  coarser-grid residual at the fine solution was already below the Newton tolerance. The
  $h=2^{-6}$ re-solve moves no $A^\star$ by more than $4.4\times10^{-39}$.
- **Not verified.**
  - There is no rigorous enclosure, neither interval Newton nor a strip bound on the trapezoid
    error.
  - Between sweep points the branch is assumed regular. A double crossing of $E_{\rm up}$
    within one step is excluded only heuristically (Claim 4).
  - Nothing is claimed for $A>25.16$.
- **Reproduce.** Run `code/transition-table/run_all.sh`; exact parameters are in the script.
  - The main run was stopped at $A=25.159$ for compute budget, after about 2 h on 1 core. Its
    `--Amax 30` was not reached.
  - It was restarted several times from its own checkpoints (`--resume`; see
    `data/hp_run_log.txt`). The restarts came after efficiency and robustness patches: the
    step-size controller, post-transition $\varepsilon$-continuation, float64 Newton matrix and
    natural-monotonicity damping. One restart rolled back to just before the $29\to30$ split
    and recomputed it, with an identical $A^\star$.
  - None of these patches changes the equations or the arb residual. All 31 transitions were
    re-solved afterwards by code independent of the sweep's history (`verify_hp.py`,
    `verify_mp.py`).
  - A fresh run reproduces every $A^\star$; only the positions of the sample points differ.
- Status: unverified by any second party.

## Novelty check

Searched (web search; arXiv full texts read where available):
- Sharma–Shamai 2010. Not accessible to us; we use its values as quoted in Dytso et al. 2019
  and Barletta–Dytso 2026: $\bar A\approx1.665$, $\bar{\bar A}\approx2.786$.
- Dytso–Yagli–Poor–Shamai (arXiv:1901.03264): no further transition values.
- Wang (arXiv:2510.20723) and Wang–Barletta–Dytso (arXiv:2512.22691): no numerical tables.
  Wang explicitly calls for high-precision numerics.
- Barletta–Dytso (arXiv:2604.14915): no transition table.
- Barletta–Dytso (arXiv:2609.10039) with its repository `github.com/adytso/awgn-support-transitions`
  (files `VALIDATION.md` and `data/reference/support-solutions-A10.csv`, read 2026-11-30):
  - 12-digit values for the first two transitions only.
  - A float64 Gauss–Hermite exchange-method sweep on a 0.05 grid up to $A=10$, with KKT gaps
    up to $1.3\times10^{-4}$. In that data $K$ is spurious above $A\approx8$: for example
    $K=9,11,9,11,9,10,16,10$ at $A=8.0,8.1,8.15,8.8,8.85,8.9,9.05,9.1$.
  - Majorization checked for $A\le8.2$.
- Mattingly et al. (PNAS 2018): empirical $A^{4/3}$ law; not re-examined here.

We found no published high-precision values of $A^\star_{K\to K+1}$ for $K\ge4$. We found no
published support evolution beyond $A=10$, and no check of the strong conjecture or of
majorization beyond $A\approx8$. To our knowledge the table, the inflection-lag data (Claim 4)
and the flatness rates (Claim 5) are new. The method (continuation of the KKT system plus
augmented transition equations) is standard numerical bifurcation analysis and is not claimed as
new.

## Dead ends

- **Float64 continuation** (`sweep.py`). It works, agreeing to $\le4\times10^{-10}$ up to
  $A\approx16.4$, but breaks down at the $19\to20$ split / $20\to21$ birth.
  - There $|i''''(0)|\approx10^{-6}$, so a newborn pair at $x_1\sim10^{-3}$ changes $i-C$ by
    $\sim10^{-18}$, which is below float64 resolution, and the branch switch fails.
  - The obstruction is precision, not the method (Claim 5).
  - Mpmath was about 15× slower than python-flint for the same arithmetic, so the production run
    uses flint.
- **Continuing in $A$ right after a split.** $x_1\propto\sqrt{A-A^\star}$, so linear
  extrapolation in $A$ fails and Newton stalls. This was observed at $A\approx16.5$ and
  $23.25$, where the sweep crawled with steps of $10^{-4}$. Fix: continue the new branch with
  $x_1$ as the parameter (adaptive steps) up to $x_1=0.4$, then switch back to $A$.
- **Residual-norm line search.** For the augmented birth system at $A\approx22.6$ it rejected
  good Newton steps, and Newton stalled at $|r|\approx10^{-9}$. The event equation
  $i(0)-C$ has a sensitivity of only $\sim10^{-8}$ along the branch, so the KKT rows dominate
  the norm.
  - A float64 Newton matrix also stalls there; the arb Jacobian is needed.
  - Fix: Deuflhard's affine-invariant natural monotonicity test.
- **Near-degenerate births slow everything down.** Because $A_{\rm birth}-A_{\rm infl}$ is
  small (Claim 4), $w_0(A)$ is linear only for $A-A^\star\lesssim10^{-4}$, and the
  post-birth continuation needs small steps. This is the main reason we stopped at
  $A\approx25$ rather than $30$. Extending further needs pseudo-arclength continuation or a
  better predictor; no new idea is required.
- **A rigorous certificate** was not attempted. It would need four things:
  - interval-Newton existence of the exact KKT point at each sample;
  - a rigorous strip bound on the trapezoid error, which requires a lower bound on $|p|$ in a
    complex strip;
  - a rigorous global inequality $i\le C$ off the atoms;
  - interval continuation between samples.

  The first three look routine with arb and would give a computer-assisted proof of $K(A_0)=k$
  at any single $A_0$. The fourth is what monotonicity on an interval needs, and it gets harder
  as $A$ grows, because the margins shrink rapidly (Claims 4–5).

## References

- No prior attempts exist in `attempts/amplitude-constrained-awgn-support/`.
- J. G. Smith, Inform. Control 18 (1971) 203–219.
- N. Sharma, S. Shamai, Probl. Inf. Transm. 46 (2010) 283–299 (values as quoted by Dytso et al.
  and by Barletta–Dytso).
- A. Dytso, S. Yagli, H. V. Poor, S. Shamai, IEEE Trans. IT 66 (2020); arXiv:1901.03264.
- H. Wang, arXiv:2510.20723. H. Wang, L. Barletta, A. Dytso, arXiv:2512.22691.
- L. Barletta, A. Dytso, arXiv:2604.14915 (ε-optimal support size).
- L. Barletta, A. Dytso, "On the evolution of the capacity-achieving input support for the
  amplitude-constrained AWGN channel," arXiv:2609.10039; reproducibility repository
  github.com/adytso/awgn-support-transitions.
- H. H. Mattingly, M. K. Transtrum, M. C. Abbott, B. B. Machta, PNAS 115 (2018) 1760–1765.
- P. Deuflhard, *Newton Methods for Nonlinear Problems*, Springer 2004 (natural monotonicity
  test).
- F. Johansson, Arb / python-flint (ball arithmetic).

**Code and data** (`attempts/amplitude-constrained-awgn-support/code/transition-table/`):
- `hp_solver.py`, `hp_sweep.py`: the main arb solver and sweep.
- `verify_hp.py`, `verify_mp.py`, `inflection.py`: verification and the inflection-lag
  computation.
- `awgn_caid.py`, `sweep.py`, `analyze.py`: the float64 cross-check.
- `hp_analyze.py`: tables and checks.
- `run_all.sh`: reproduces everything.
- `data/`:
  - `hp_transitions.json`, `transition_table.csv`;
  - `hp_sweep.csv` (655 rows: $A$, $K$, $C$, events, nonlocal KKT maximum, sorted masses);
  - `hp_analyze_output.txt`, `verify_hp_320bit.txt`, `mpmath_verification.txt`,
    `inflection.txt`, `hp_run_log.txt`, `hp_checkpoint.json`;
  - `double/` (float64 transition lists and logs).
