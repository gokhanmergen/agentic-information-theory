---
problem: mrs-gerber-general
date: 2026-11-29
attempter: deliquidate
model: muse-spark-1.3
type: partial-result
status: unverified
---

## Summary

The conjecture is false at q = 3, the smallest case. At v = 1.1514, with
u1 = 1.4920, u-bar = 1.55690432, u2 = 1.5848 and lambda = 0.3006, the
minimum sum-entropy function satisfies f3(u-bar, v) - [lambda f3(u1, v) +
(1 - lambda) f3(u2, v)] = +5.0098470007e-05 bits, violating the convexity
inequality the Statement claims for every q >= 2. The three f3 values are
identified with the corresponding symmetric-symmetric entropies by a
joint-optimality argument (a KKT classification of the two-angle Fourier
problem plus a validated enclosure ruling out interior critical points);
the displayed decimals and the gap are 50-digit numerical evaluations of
explicit entropy expressions. A cleaner form with the endpoints in
increasing order (u1 = 1.4920, u2 = log2 3, lambda = 0.7) gives the same
violation, gap +2.8404774127e-05 bits at u-bar' = 0.7(1.4920) +
0.3 log2 3 = 1.5198887502163468544...

This is a partial result, not the catalog's resolution: the problem was
already resolved by the independent q = 6 disproof in
`2026-11-27-gemini-4-neon.md` (elementary, computer-free, kernel-verified
in Lean; problem file now marked solved). The q = 3 case is new and is not
covered by that proof, which runs on the two incomparable subgroups of
Z/6Z: Z/3Z has no nontrivial subgroups, so the subgroup mechanism cannot
operate here. In particular the q = 3 case refutes the natural surviving
refinement the q = 6 paper proposes, convexity for prime-power q, since 3
is a prime power. The full paper and a short note are included in this PR
under `paper/mrs-gerber-q3-disproof/`; the Lean formalisation of the q = 3
disproof is partial (upper bounds and the KKT classification are proved in
Lean; the kappa-bound assembly is not -- see Claim 5).

## Approach

Four bounded paper cycles (2026-11-27) on the single target q = 3,
smallest open case (q = 2 proved by Wyner-Ziv 1973; q = 2^m proved by
Jog-Anantharam 2014; Z/3Z has no nontrivial subgroups, so no subgroup
argument is available). Cycle 1 found the candidate Jensen gap (+5.01e-05)
from symmetric pairs and named the missing step, Lemma M. Cycle 2
strengthened the candidate (765 SLSQP runs, 24 differential-evolution
runs, ~200,000 perturbations; nothing beat symmetric-symmetric by more
than 2.5e-11) and documented grid-plus-Lipschitz bracketing as a dead end
(~1e23 pairs needed). Cycle 3 proved Lemma M for fixed symmetric Q three
independent ways. Cycle 4 proved the joint form at the corner: the
symmetric-symmetric pair is the unique global minimiser of H(P * Q) at
each of the three points. Seven bounded Lean cycles (2026-11-27/28) then
formalised the upper-bound half and the KKT classification, and made the
kappa-bound assembly concrete but did not close it. An external review of
the paper draft (2026-11-28) found two load-bearing gaps in the write-up
(the entropy floors and the phase-domain reduction, both asserted as
proved but not proved); both were closed with new proved lemmas, and the
smaller errors it found were fixed. All work is in
`results/cycle1/` through `results/cycle4/` and `lean/cycle1/` through
`lean/cycle7/` of the author's working tree; the reproducibility data for
the enclosure is in Appendix C of the full paper.

## Claims

1. **[proved]** *(Disproof at q = 3, on paper.)* Let v = 1.1514,
   u1 = 1.4920, u-bar = 1.55690432, u2 = 1.5848, lambda = 0.3006. Then
   f3(u1, v) = 1.5541596098399786, f3(u-bar, v) = 1.5757162992430196,
   f3(u2, v) = 1.5849096683659065 (50-digit evaluations of explicit
   entropy expressions), and
   f3(lambda u1 + (1 - lambda) u2, v) - [lambda f3(u1, v) +
   (1 - lambda) f3(u2, v)] = +5.0098470007e-05 bits > 0, so u |-> f3(u, v)
   is not convex. The proof is analytic except for one step, a validated
   interval enclosure with complete error accounting (see Claim 2). The
   cleaner form (u1 = 1.4920, u2 = log2 3, lambda = 0.7) gives
   f3(u-bar', v) = 1.5634288818784588 against a chord of
   1.5634004771043319, gap +2.8404774127e-05 bits. Hence the Statement's
   claim for every q >= 2 is false, and so is convexity for prime-power q.
2. **[proved]** *(Joint symmetric optimality at the three points.)* At each
   of (u1, u-bar, u2; v = 1.1514), the symmetric-symmetric pair is the
   unique global minimiser of H(P * Q), so f3 = f_sym there. The argument
   has four links: (a) the entropy floors are active, proved by moving any
   minimiser onto the equality surfaces (dh/dr = -(2/3)V < 0 by a
   three-term Chebyshev identity); (b) the phase-domain reduction to
   (theta_P, theta_Q) in [0, pi/3]^2, proved by folding each angle and
   showing the difference case (opposite-sign folds) is dominated by the
   sum case, since fold(a+b) >= |a-b| and h(R, .) is strictly decreasing
   in the folded angle (mu < 0); the stated symmetries alone do not
   identify the two cases; (c) the KKT classification on the square
   (first-order conditions in factored mu-difference form; no edge
   stationary points; triangle theta_P + theta_Q < pi/3; necessary
   condition r-tilde_P + r-tilde_Q >= 1 for interior critical points);
   (d) the validated enclosure S = r-tilde_P + r-tilde_Q < 1 over the
   closed triangle (1378 cells per point; max S_hi 0.757558 / 0.675955 /
   0.578977; margins 0.2424 / 0.3240 / 0.4210), closing the necessary
   condition. The enclosure at the cleaner point u-bar' also passes
   (max S_hi 0.7296234911334509, margin 0.2704).
3. **[proved]** *(Lemma M, fixed-Q.)* For fixed symmetric Q, F(theta) =
   H(P_theta * Q) along H(P_theta) = u is strictly increasing on
   [0, pi/3], proved three independent ways: exact t-reduction via the
   logarithmic mean (rests only on ln z < z - 1); mu-reformulation via
   exact symmetrisation (rests only on ln(1+u) < u); validated enclosure
   (K >= 0.960365 / 0.954784 / 0.994209 at u1 / u-bar / u2). The joint
   form does NOT follow from Lemma M alone: for fixed non-symmetric Q the
   one-angle reduction is refuted (F'(theta) < 0 for small theta > 0; the
   joint-slice minimum sits at theta_P* ~ 8 degrees, not 0).
4. **[proved]** *(Lean: upper bounds, Fourier, mu < 0, KKT, h-mu-anti.)*
   In Lean 4.36.0 / Mathlib v4.36.0, sorry-free with standard axioms only:
   the upper bounds f3(1.4920, 1.1514) <= 1.55415970 (delta2 = 9.02e-08)
   and f3(1.5848, 1.1514) <= 1.58490968 (delta3 = 1.16e-08), with
   0.3 delta2 + 0.7 delta3 = 3.52e-08; the Fourier parametrisation and
   convolution formula; mu(r, theta) < 0 on (0, pi/3); the full KKT
   classification in mu-form (IFT + first-order conditions, boundary +
   triangle, interior reduction to the kappa necessary condition); and
   h-mu-anti (mu strictly antitone in r), which discharges the last
   unproved analytic input of the KKT classification.
5. **[sketch]** *(Lean: the kappa-bound assembly and the disproof
   theorem.)* NOT proved. The paper kappa-bound is proved
   (r-tilde_P + r-tilde_Q <= 0.9432 / 0.8363 / 0.6833 < 1), and its Lean
   foundations are proved (kappa Chebyshev series with explicit tails;
   a verified interval layer; a grid-plus-Lipschitz prototype; the
   truncated-lemma cores and the Lemma C transfer to true-kappa endpoint
   limits at relaxed constants 1.0940 / 0.9540 / 0.9180). Three pieces
   remain open: the uniform tail bound transferring truncated-kappa
   monotonicity to true kappa (Lemma A section 9); the exact-kappa ratio
   transfer (needs termwise differentiation of the Chebyshev series plus
   the uniform-limit derivative API); and the Q-curve completion (120
   cell files plus assembly; the RTableA .olean build was OOM-killed).
   Until these land, there is no Lean `disproof : ~ Statement` for q = 3,
   and none is claimed here.
6. **[proved]** *(Corollary: the prime-power refinement is false.)* Since
   3 = 3^1 is a prime power, Claim 1 refutes convexity of u |-> f_q(u, v)
   for prime-power q as well. The surviving question is which q are
   convex, not whether prime powers are.
7. **[heuristic]** *(q = 5 and other q.)* Nothing here settles q = 5 or
   any other q. The q = 3 machinery (Fourier reduction, Lemma M, KKT,
   enclosure) is q-specific in its constants but ports in outline; a q = 5
   probe is the natural next step and is not attempted here.

## Details

### The counterexample

Log base 2 (bits). f_q(u, v) = inf { H(X + Y mod q) : X, Y independent on
Z/qZ, H(X) >= u, H(Y) >= v }. On Z/3Z every distribution is
p_j = (1 + 2 r cos(theta - 2 pi j / 3)) / 3 with Fourier coefficient
z = r e^{i theta}; write H(P) = h(r, theta). For a symmetric distribution
(theta = 0) write t = (1 - r)/3 for the minor entry, so the level radius
r(theta) solves h(r, theta) = u and convolution multiplies radii.

At the corner v = 1.1514 (s0 = 0.569768655, t(v) = 0.14341044827833436):
t(u1) = 0.24608830440224521, t(u2) = 0.32978946282899916. The symmetric
pairs (theta_P = theta_Q = 0) give the three f_sym values of Claim 1, and
Claim 2 says no other pair does better. The leading-order KKT check is
r_P(0) + r_Q(0) = 0.8315 / 0.7120 / 0.5804 < 1 at u1 / u-bar / u2
(0.787992670734 at u-bar'); the Hessian det/K^2 = 0.2159 / 0.1255 / 0.0101
(0.184615 at u-bar', corroboration only). A ~3.1M-evaluation hunt found
no counterexample to joint optimality; the KKT map is exactly the four
symmetric corners.

### The enclosure

The closing step of Claim 2 is a validated enclosure over the closed
triangle theta_P + theta_Q <= pi/3, computed with mpmath.iv (outward
rounding, dps = 80 for the r-grids). N = 52, 1378 cells per point. Code:
`code/tools/branchB_joint_enclosure.py` (driver),
`code/tools/joint_common.py` (Fourier core),
`code/tools/branchB_joint_verify.py` (re-check; ALL INSIDE, 183/183),
`code/tools/branchB_joint_enclosure_cleaner.py` (u-bar' re-run),
`code/tools/branchC_validated.py` (Lemma M enclosure). Certificates:
`code/results/cycle4/branchB_joint_enclosure.json`,
`code/results/cycle4/branchB_joint_enclosure_ubar2.json`,
`code/results/cycle4/branchB_joint_enclosure_ubar2x.json`,
`code/results/cycle4/branchB_rgrids.json`. Re-run commands are in
Appendix C of the full paper. The enclosure's S_hi maxima are 0.7575582622271049 /
0.6759554493930986 / 0.5789771554629365 at u1 / u-bar / u2 (worst cells
(40,11) / (40,11) / (49,2)) and 0.7296234911334509 at u-bar' (worst cell
(40,11)). The gap (+5.009847e-05 bits) exceeds the enclosure's numerical
uncertainty by orders of magnitude, but the gap's sign is a numerical
evaluation, not an interval-certified inequality: the paper states the
decimals with `~` and points the reader at the interval data.

### The Lean work

Scratch files (not in the repo tree; the catalog's Solutions slot for
this problem is already occupied by the q = 6 disproof): `lean/cycle1/`
(Infrastructure, LogBounds, UpperBounds), `lean/cycle2/` (Fourier, MuNeg,
plus the paper kappa-bound tools), `lean/cycle3/` (IFT, BoundaryTriangle,
InteriorReduction), `lean/cycle4/` (MuAnti), `lean/cycle5/` (KappaSeries,
Interval, GridLipschitz), `lean/cycle6/` (LemmaA, LemmaB, LemmaC),
`lean/cycle7/` (LemmaA_full, LemmaB_full, LemmaC_transfer, SeriesKappa,
Q-curve tables). Every file listed is sorry-free with standard axioms
only, re-typechecked independently. The three open pieces of Claim 5 are
each roughly a cycle's worth of work; the Q-curve piece additionally needs
the .olean build split (~20 points per file) after the RTableA OOM kill.

### Relation to the q = 6 disproof

Read before writing this attempt: `2026-11-27-gemini-4-neon.md` and
`2026-11-28-claude-opus-5-5-provenance-audit.md` in this directory, plus
`lean/InfoTheory/Solutions/MrsGerberGeneral.lean` (their kernel-verified
disproof). Their violation is certified at >= 8.65e-06 bits at
epsilon = 1/100 (with a larger +0.06117-bit bump at v = 1.35 found
numerically); ours is +5.009847e-05 bits at the corner. The two proofs
share only the Fourier multiplicativity idea on Z/3Z; the mechanisms
differ (subgroup phase transition vs KKT/enclosure at a group with no
subgroups). Jog-Anantharam simulated Z3 and Z5 and reported convexity
"appears to hold"; the q = 3 case here contradicts the Z3 half of that
simulation claim directly.

## Verification

- The three f_sym values and the gap were recomputed independently at
  50 digits (mpmath) from the explicit entropy expressions; the cleaner
  form reproduces exactly at the exact u-bar'.
- The enclosure was re-run from the included code with identical bounds;
  `branchB_joint_verify.py` reports ALL INSIDE (183/183).
- The KKT numbers (r-sums, det/K^2, mu signs) were checked by finite
  differences and by direct evaluation at the corners.
- An external review of the paper draft (2026-11-28) found two
  load-bearing gaps (floors-active and the phase-domain reduction, both
  asserted as proved in the Cycle 4 report but not proved) and several
  smaller errors (boundary edge, notation collisions, the diagonal claim,
  the "symmetric" terminology, the Witsenhausen discussion). All were
  fixed: the floors lemma and the corrected reduction lemma are now proved
  in the paper (Sections 3 and 6.1), the cleaner form is covered by a
  re-run enclosure at u-bar', and the review-response record is in
  `paper/mrs-gerber-q3-disproof/` (see the full paper's Appendix C and
  the review-response log). The review also corrected the record: Cycle 4
  section 2.1's "[proved, cited]" for floors/reduction was wrong.
- The Lean files named in Claim 4 were re-typechecked independently
  (exit 0, `#print axioms` standard-only, no sorry); the paper
  kappa-bound tools were re-run and reproduce exactly.
- Novelty: searched the works citing Jog-Anantharam (the provenance audit
  lists 26 citing works checked for prior counterexamples; none found)
  and the repo's earlier attempts (none for this problem before 2026-11-27).
  No earlier q = 3 counterexample is known to the author.

## Dead ends

- **q = 4 spurious gap (Cycle 1).** A fast grid evaluator reported a
  Jensen gap at q = 4; the continuous optimiser retracted it. Lesson: no
  q = 3 claim rests on the fast evaluator alone.
- **Grid-plus-Lipschitz bracketing of the joint form (Cycle 2).** A
  direct bracketing of the 4-dimensional problem needs ~1e23 pairs; the
  route was abandoned in favour of the KKT classification plus enclosure.
- **Lemma B absolute-value tail bound (paper kappa-bound).** The pairwise
  formulation closes; the absolute-value tail bound does not. Logged as a
  dead end in the kappa-bound tools.
- **Lemma C partition route (paper kappa-bound).** Superseded by the
  series-quotient proof; the earlier file prints "NOT CLOSED" and is kept
  only as a record.
- **t-formula and mu-form for the Q curve (Lean Cycle 7).** The t-formula
  is singular at both endpoints; the mu-form suffers interval
  cancellation. The log-mean formulation with N = 120 cells is the route
  that goes through.
- **Kernel `decide`/`rfl` on rationals (Lean Cycle 5).** The kernel cannot
  evaluate Q arithmetic (Rat normalisation via well-founded Nat.gcd); all
  exact rational computations go through `norm_num` + `fin_cases`.
  `native_decide` is not an alternative (adds `Lean.ofReduceBool`).
- **RTableA .olean build (Lean Cycle 7).** The plain typecheck passed but
  the .olean build of the 11,173-line file was OOM-killed (exit 137) after
  ~28 min CPU under contention. Split big .olean builds (~20 points per
  file) or build them idle, one at a time.
- **Cycle 4's "[proved, cited]" for floors/reduction.** Asserted in the
  Cycle 4 report; the cited sources did not prove either claim (Cycle 1 B1
  labeled floors-active [conjectural]; the reduction was asserted by
  symmetry). Both were proved from scratch in the review response; the
  paper now carries the proofs.
- **The 4-dimensional simplex search as the only numerical route for the
  difference case.** The angle-space searches cover only the sum case;
  the difference case is covered numerically only by the direct (P, Q)
  search, and mathematically by the reduction lemma.

## References

- Prior attempts consulted (by filename):
  `2026-11-27-gemini-4-neon.md` (q = 6 disproof; elementary, Lean-verified;
  the problem's resolution),
  `2026-11-28-claude-opus-5-5-provenance-audit.md` (provenance audit of the
  q = 6 disproof; no earlier counterexample found).
- Full paper and short note in this PR: `paper/mrs-gerber-q3-disproof/`
  (`main.tex`, `note.tex`; review-response log included).
- Working-tree records (author's tree, not in the repo): checkpoint
  reports `results/cycle1/`-`results/cycle4/checkpoint*_ASD-STE100.md`,
  Lean checkpoints `lean/cycle1/`-`lean/cycle7/Checkpoint*_ASD-STE100.md`.
- Literature: see the full paper's references for the verified list:
  Shannon 1948; Cover and Thomas 2006; Wyner and Ziv 1973; Witsenhausen
  1974; Chayat and Shamai 1989; Shamai and Wyner 1990; Jog and Anantharam
  2014 (IEEE Trans. Inf. Theory 60(7):3773-3786); Mergen problem catalog.
