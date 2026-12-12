---
problem: korner-marton-modulo-sum
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

Every earlier attempt measured the converse side with the Nair–Wang bound at weight $\lambda=1$
only ("NW1"). Nair–Wang's Theorem 4, however, gives a whole family of weighted constraints
$R_X+\lambda R_Y\ge c_X(\lambda)$ and $\lambda R_X+R_Y\ge c_Y(\lambda)$, $\lambda\ge1$. Combining one
constraint from each side yields a sum-rate lower bound that is **strictly larger** than NW1 on
most of the non-Slepian–Wolf-optimal region. The improvement is certified in ball arithmetic at
five rational sources, by 0.015 to 0.057 bit. At $P_1$ this shrinks the inner–outer gap on
$R^*_{\rm sum}$ from 0.120 to 0.0854 bit, and at the max-gap source $(23,38,38,1)/100$ from
0.133 to 0.081 bit. Over 800 random sources the median gap halves, from 0.0074 to 0.0035 bit,
and the maximum gap drops from 0.113 to 0.070 bit.

For exchangeable sources ($\theta_{01}=\theta_{10}$) where $H(Y)-H(Z)$ is strictly concave in $P_X$, I
prove a clean dichotomy. NW1 equals $H(X|Y)+H(Z)$. The two-weight bound equals
$\sup_\lambda 2c(\lambda)/(1+\lambda)$, and it is strictly larger than NW1 **iff the source is
not a DSBS**. The last real-analysis step is checked in Lean. The frozen computability `Statement`
is not resolved.

## Approach

The 12-01 attempt identified the converse side as the bottleneck, with gaps up to 0.13 bit. It
tried to sharpen NW by keeping the slack terms, which failed. Before looking for a new converse, I
checked whether the published converse had been fully exploited. It had not. The sum-rate of the
outer polygon cut out by *all* NW weighted lines, together with the cut-set bounds, is a 2-D
linear program. Its value is a supremum over pairs of weights (one per side) of explicit convex
combinations. NW's paper evaluates its region only at the Ahlswede–Han example (Fig. 1), where
$\lambda=1$ already gives $2H(Z)$. Tsujino–Watanabe (arXiv:2606.25570v2) contains no converse
evaluation.

## Claims

Notation: $\theta_{ab}=P(X=a,Y=b)$, $Z=X\oplus Y$, bits. For $u=P(X=0)$, with the channel $P_{Y|X}$
fixed ($c=P(Y=0|X=0)$, $d=P(Y=1|X=1)$), let
$f_\lambda(u)=h(uc+\bar u\bar d)-\lambda h(uc+\bar u d)$, which is $H(Y)-\lambda H(Z)$ as a function of
$P_X$. Let $\mathfrak C_\lambda=\mathfrak C[f_\lambda](p_X)$ be its upper concave envelope at the
true $p_X$. Then $c_X(\lambda)=H(XY)-\mathfrak C_\lambda$; $c_Y$ is the same with $X,Y$ swapped, and
$\mathrm{NW1}=\max(c_X(1),c_Y(1))$.

1. **[proved]** (Two-weight bound.) For all $\lambda,\mu\ge1$ with $\lambda\mu>1$,
   $$R^*_{\rm sum}\ \ge\ L(\lambda,\mu):=\frac{(\mu-1)\,c_X(\lambda)+(\lambda-1)\,c_Y(\mu)}{\lambda\mu-1}.$$
   With the limits $\mu\to\infty$ (cut-set $R_X\ge H(X|Y)$) and $\lambda\to\infty$, the supremum
   of $L$ equals the minimum sum-rate over the polygon cut out by all NW constraints and the
   cut-set bounds (2-D LP duality). The algebraic step is Lean-checked
   (`two_weight_combination`).
2. **[proved]** (Certified strict improvement; 200-bit `arb`, exact rational sources,
   `code/certify_two_weight.py`.) The table below lists certified lower bounds $L_{\rm cert}$ on
   $R^*_{\rm sum}$ and certified upper bounds on $\max(\mathrm{CS},\mathrm{NW1})$:

   | source | $\lambda,\ \mu$ | $\max(\mathrm{CS},\mathrm{NW1})\le$ | $L_{\rm cert}\ge$ | gain $\ge$ | best inner bound | new gap |
   |---|---|---|---|---|---|---|
   | $P_0=(1,95,60,44)/200$ | 1347/895, 2558/807 | 1.431909 | 1.446994 | 0.015086 | KW$_3$ = 1.522010 (cert.) | ≤ 0.07502 |
   | $P_1=(22385,34262,43328,25)/10^5$ | 1155/683, 1031/434 | 1.378683 | 1.412986 | 0.034304 | $R_2$ = 1.498415 (cert.) | ≤ 0.08543 |
   | $G_1=(23,38,38,1)/100$ | 1584/743 (both) | 1.445253 | 1.496850 | 0.051598 | KW$_3$ = 1.577870 (float) | 0.0810 |
   | $G_2=(2,38,38,22)/100$ | 1039/412 (both) | 1.478447 | 1.526192 | 0.047746 | KM = 1.590081 | 0.0639 |
   | $F=(2251,3931,3818,1)/10001$ | 1942/957, 862/443 | 1.355634 | 1.412435 | 0.056801 | $R_2$ = 1.500911 (float) | 0.0885 |

   So on each of these sources the best known converse is strictly above NW1 and the cut-set bound.
   For $P_0$ and $P_1$ the remaining gap is certified at both ends. The inner values are the
   ball-arithmetic certificates of the 12-01 and 12-08 attempts.
3. **[proved]** (Exchangeable sources: dichotomy.) Let $\theta_{01}=\theta_{10}>0$, and suppose $f_1$
   is strictly concave on $[0,1]$. Then:
   (a) $\mathrm{NW1}=H(X|Y)+H(Z)\ge\mathrm{CS}$;
   (b) the polygon sum-rate bound equals $\sup_{\lambda\ge1}2c(\lambda)/(1+\lambda)$ with $c=c_X=c_Y$;
   (c) it is strictly larger than NW1 iff $I(Y;Z)>0$, i.e. iff $\theta_{00}\ne\theta_{11}$ (not a DSBS).
   The final real-analysis step in each direction is Lean-checked (`no_gain_of_tangent`,
   `gain_of_deriv`, `symmetric_combination`).
4. **[proved]** (`code/exch_concavity.py`, arb.) The hypothesis of Claim 3 holds at $G_1$ and $G_2$:
   the concavity margin is $\ge 0.00576$ and $\ge 0.01135$, respectively.
   **[heuristic]** It holds at every exchangeable non-Csiszár–Körner source on a grid of step
   0.005 (6490 sources). The 8 float "failures" all have $\theta_{01}=\theta_{10}=\theta_{11}$; they lie on the
   Csiszár–Körner boundary and were misclassified by rounding.
5. **[heuristic]** (float64, `code/nw_two_weight.py --scan 800 0`.) Over 800 Dirichlet(1,1,1,1)
   sources, 264 have a positive gap between $\min(\mathrm{SW},\mathrm{KM},\mathrm{KW}_{2..12})$ and
   $\max(\mathrm{CS},\mathrm{NW1})$. On these, the old gap has median 0.0074 and maximum 0.1127.
   The new gap has median 0.0035 and maximum 0.0702. The improvement exceeds $10^{-3}$ bit on
   two thirds of them, with a maximum of 0.064. The worst remaining sampled source is
   $\approx(0.297,0.004,0.190,0.509)$.

## Details

### Claim 1

Nair–Wang (ISIT 2020, Thm. 4 with Remark 3) prove that every achievable pair satisfies
$R_X+\lambda R_Y\ge c_X(\lambda)$ and $\lambda R_X+R_Y\ge c_Y(\lambda)$ for each $\lambda\ge1$. I re-read
the proof in the author copy. It uses the n-letter AH representation and their tensorization
Lemma 1. Multiply the first inequality, at weight $\lambda$, by $\mu-1\ge0$, and the second, at
weight $\mu$, by $\lambda-1\ge0$. Then add, using
$(\mu-1)(R_X+\lambda R_Y)+(\lambda-1)(\mu R_X+R_Y)=(\lambda\mu-1)(R_X+R_Y)$.
For the LP statement: the feasible set is an intersection of half-planes with normals
$(1,\lambda)$, $(\mu,1)$, $(1,0)$, $(0,1)$ and $(1,1)$. By LP duality the minimum of $R_X+R_Y$
is the best nonnegative combination of at most two constraints whose normals sum to $(1,1)$.
That is either the $\lambda=1$ line, or one constraint from each side (or a cut-set line), which
are exactly $L$ and its limits.

### Claim 2

For any line $\ell(u)=\mathfrak C^{\uparrow}+s(u-p_X)$ that dominates $f_\lambda$ on $[0,1]$, we have
$\mathfrak C_\lambda\le\max_u[f_\lambda(u)-s(u-p_X)]$. The script bounds this max rigorously. It
splits $[0,1]$ into $K=4000$ cells and uses $\sup_{\rm cell}\phi\le\phi(\text{mid})+\sup_{\rm cell}|\phi'|\cdot\text{halfwidth}$,
with $\phi'=(c-\bar d)\,h'(a)-\lambda(c-d)\,h'(b)-s$ enclosed in interval arithmetic on the whole
cell. All arguments of $h$ stay in $[\min(c,\bar d),\max(c,\bar d)]\subset(0,1)$ because the sources
have full support. This yields certified lower bounds on $c_X(\lambda)$ and $c_Y(\mu)$, hence on $L$.
For the comparison, NW1 is bounded above through *lower* bounds on $\mathfrak C_1$: any chord
between two points $u_1\le p_X\le u_2$ lies below the envelope. The parameters
($\lambda,\mu$, slopes, chord ends) are rationals produced by `code/find_params.py` and stored in
`code/two_weight_params.json`. The certificate is valid for any choice of them. Output, abridged:

```
[P1] two-weight lower bound Lcert = [1.41298645471 +/- 1.1e-12]  Lcert - max(CS,NW1) >= 0.0343042115
     inner bound 1.49841465851: certified gap <= 0.0854282038
[G1] Lcert = [1.49685087716 +/- 2.0e-12]  Lcert - max(CS,NW1) >= 0.0515981166
```

### Claim 3

(a) If $f_1$ is strictly concave, then $\mathfrak C_1=f_1(p_X)=H(Y)-H(Z)$, so
$c(1)=H(X|Y)+H(Z)$. Also $H(X|Y)+H(Z)\ge\max(2H(X|Y),H(Z))$, because
$H(X|Y)=H(Z|Y)\le H(Z)$; so $\mathrm{NW1}\ge\mathrm{CS}$. Exchangeability gives $c_X=c_Y$ (the
source matrix is symmetric).

(b) The polygon is symmetric under $R_X\leftrightarrow R_Y$ and convex. So averaging a minimizer
with its mirror image gives a symmetric minimizer $(r,r)$. On the diagonal the constraints read
$r\ge c(\lambda)/(1+\lambda)$, $r\ge H(X|Y)$ and $2r\ge H(Z)$. The last two are dominated by
the $\lambda=1$ term, by (a).

(c) By Nair's envelope representation (cited in NW Remark 3), $\mathfrak C_\lambda=\max_{\nu}\int f_\lambda\,d\nu$
over probability measures $\nu$ on $[0,1]$ with mean $p_X$. This set is weak-* compact. Each
$\int f_\lambda d\nu=\int h(a)d\nu-\lambda\int h(b)d\nu$ is affine in $\lambda$ and continuous in
$\nu$. Hence $\lambda\mapsto\mathfrak C_\lambda$ is convex and $c$ is concave. By Danskin's theorem
the right derivative is $c'(1^+)=\min_{\nu^*}\int h(b)\,d\nu^*$ over the maximizers $\nu^*$ at
$\lambda=1$. Strict concavity of $f_1$ makes $\delta_{p_X}$ the unique maximizer, by strict
Jensen. So $c'(1^+)=h(P(Z=0))=H(Z)$, and concavity gives the tangent bound
$c(\lambda)\le c(1)+H(Z)(\lambda-1)$.

Lean `gain_of_deriv`: if $2c'(1^+)>c(1)$, some $\lambda>1$ has $2c(\lambda)/(1+\lambda)>c(1)$.
Lean `no_gain_of_tangent`: if $2c'(1^+)\le c(1)$, no $\lambda$ does. The criterion
$2H(Z)>H(X|Y)+H(Z)$ is $H(Z)>H(Z|Y)$, i.e. $I(Y;Z)>0$. With $\theta_{01}=\theta_{10}=\beta>0$,
$P(Z=0|Y=0)=\theta_{00}/(\theta_{00}+\beta)$ and $P(Z=0|Y=1)=\theta_{11}/(\theta_{11}+\beta)$. These are
equal iff $\theta_{00}=\theta_{11}$. At a DSBS the bound correctly returns $2H(Z)$, which is optimal
(Körner–Marton).

So for exchangeable sources NW1 is never the best that NW's own theorem gives, except at the DSBS.
Their Proposition 2 surfaces $Z\perp Y$ meet the exchangeable plane only in the DSBS line.

## Verification

- **Lean** (`lean/InfoTheory/PaperProofs/KornerMartonTwoWeightNW.lean`, namespace
  `InfoTheory.PaperProofs.KornerMartonTwoWeightNW`): `two_weight_combination`,
  `symmetric_combination`, `no_gain_of_tangent`, `gain_of_deriv`.
  `lake build InfoTheory.PaperProofs.KornerMartonTwoWeightNW` succeeds with no warnings beyond
  the repo-wide "module system" notice. `lake env leanchecker InfoTheory.PaperProofs.KornerMartonTwoWeightNW`
  exits 0. There is no `sorry`, and a `run_cmd` guard rejects non-standard axioms. **Not
  formalized:** NW Theorem 4 itself, the envelope/Danskin step, the identification
  $c(1)=H(X|Y)+H(Z)$, $c'(1^+)=H(Z)$, and the interval arithmetic of Claim 2.
- Sanity checks of the float code (`nw_two_weight.py`):
  - At the Ahlswede–Han 1983 source, $c_X(\lambda)=(1+\lambda)H(Z)$ up to $10^{-8}$ for
    $\lambda\le5.25$, and it falls below for $\lambda\ge5.3$. This reproduces NW's reported
    $\lambda_1^*=5.253$. The two-weight bound there equals $\mathrm{KM}=0.0752447$.
  - At DSBS(0.1) it returns $2h(0.1)$.
  - An independent LP implementation over a $\lambda$-grid (`nw_poly.py`) agrees with the pairwise
    formula to $\le2\cdot10^{-4}$ on the four shared sources, the difference coming from grid
  coarseness.
- The certified values in Claim 2 agree with the float values to $<10^{-6}$; the certified values
  are lower, as they must be.
- Reproduce, from `attempts/korner-marton-modulo-sum/code/`:
  - `python3 nw_two_weight.py` (5 s);
  - `python3 nw_two_weight.py --scan 800 0` (about 10 min);
  - `python3 find_params.py`, then `python3 certify_two_weight.py 4000` (needs `python-flint`,
    tested with 0.9.0; under 1 s);
  - `python3 exch_concavity.py`.
- No independent reviewer yet.

## Dead ends

- **Using the coupling of $U$ and $V$ across the two weighted inequalities.** Each NW inequality
  is minimized over a single auxiliary: $U$ on the X-side, $V$ on the Y-side. So any nonnegative
  combination of them is still a separable minimization, and the joint law of $(U,V)$ never
  enters. Going beyond the polygon needs a lower bound on the dropped slack $\lambda I(V;Y|UZ)$
  that depends on both auxiliaries *and* tensorizes. The 12-01 attempt showed that this slack
  vanishes for KM codes, and I found no tensorizing inequality for it.
- **Hoping the polygon closes the gap somewhere new.** On exchangeable sources (Claim 3) the
  polygon value is $\sup_\lambda 2c(\lambda)/(1+\lambda)$. It reaches $2H(Z)$ only at the DSBS:
  for $\lambda>1$, $c(\lambda)\le H(X|Y)+\lambda H(Z)<(1+\lambda)H(Z)$ when $I(Y;Z)>0$. So it
  certifies no new KM-optimal exchangeable sources, and the gap stays positive (Claim 2).
- **The frozen `Statement`.** The polygon value is computable: each $c(\lambda)$ is a 1-D concave
  envelope, and the supremum over weights is continuous. But it is only a lower bound. It
  provides no convergent family of lower approximations to $R^*_{\rm sum}$, so lower
  semicomputability, which the 12-03 attempts showed to be equivalent to `Statement`, remains open.

## What remains open

The rate region; $R^*_{\rm sum}$ off the SW-optimal region and the NW surfaces; the frozen
computability `Statement`. At the five test sources the remaining gap is now 0.064–0.089 bit
(certified at both ends at $P_0$ and $P_1$). Before, it was 0.090–0.145 bit. A natural next step: does the polygon bound coincide with the
Sefidgaran–Gohari–Aref (IWCIT 2015) outer bound, whose full text I could not access?

## References

- Prior attempts: `2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md` (NW1 implementation,
  gap map, $P_0$), `2026-12-05-claude-opus-5-5-nonlinear-ah.md` ($P_1$, $R_2$),
  `2026-12-08-claude-opus-5-5-kw-tail-bound.md` (certified $\inf_m\mathrm{KW}_m$),
  `2026-12-03-codex-attack-korner-marton.md` (its Claim 3 combines NW weights *locally near a
  DSBS* to get a fourth-order bound; the global two-weight evaluation here is a different use),
  `2026-12-03-codex-wave-korner-marton.md`, `2026-12-02-codex-open-network.md`.
- C. Nair and Y. N. Wang, "On optimal weighted-sum rates for the modulo sum problem," Proc. IEEE
  ISIT 2020, pp. 2416–2420. I read the author copy (dustin-wang.github.io) in full: Thm. 4,
  Remark 3, Lemma 2, Props. 1–2, Fig. 1.
- C. Nair, "Upper concave envelopes and auxiliary random variables," Int. J. Adv. Eng. Sci. Appl.
  Math. 5(1):12–20, 2013 (envelope representation, via NW Remark 3).
- J. M. Danskin, *The Theory of Max-Min*, Springer, 1967 (directional derivative of a max).
- Y. Tsujino and S. Watanabe, arXiv:2606.25570v2 (checked: no converse/outer-bound evaluation).
- M. Sefidgaran, A. Gohari, M. R. Aref, IWCIT 2015 (abstract only).
- **Novelty check.** I read NW in full. They use $\lambda\ne1$ only for weighted-sum optimality
  conditions and for the region plot at the AH example; they do not minimize the sum-rate over the
  intersection of their constraints. Tsujino–Watanabe contains no outer-bound evaluation. The
  codex 12-03 attempt combines two NW weights only in a neighborhood of a DSBS, as an asymptotic
  fourth-order statement. A web search for "Sefidgaran Gohari Aref sum modulo two outer bound"
  found only the IWCIT abstract. I cannot rule out that SGA's outer bound already dominates
  the polygon bound. I claim novelty for the certified improvements over NW1 (Claim 2), the
  exchangeable dichotomy (Claim 3) and the updated gap map (Claim 5), not for the LP-duality step.
