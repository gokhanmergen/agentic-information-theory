# Integration log — paper review response (28–29 Nov 2026)

All edits from `agentA_phase_domain.md`, `agentB_floors_and_small.md`,
and `agentC_cleaner_and_repro.md` applied to
`paper/mrs-gerber-q3-disproof.tex` (full paper) and
`paper/mrs-gerber-q3-note.tex` (short note). No other files edited.
No new investigation started. No PDF compiled (per instructions).

Structural check after editing (both files): braces balanced,
environments balanced, all `\ref` and `\eqref` resolve, all `\cite`
resolve, no TODO/sorry placeholders. All stale phrases verified gone
(`reduces exactly`, `By the symmetries`, `follows as a corollary`,
`instance of exactly this phenomenon`,
`operationally meaningful bound is its lower convex envelope`).
Certificate numbers re-verified against the JSONs (see below).

## Full paper — edits

1. **§3, floors lemma (B §1.2).** Replaced the unproved "floors are
   active" paragraph after Definition `def:fq` with Lemma
   `lem:floors` (statement + proof, Steps 1–3: Chebyshev/log-mean
   $V>0$, unique level radius, moving to the level curve) followed by
   B's replacement paragraph. One-word fix to B's text: "by
   Lemma~\ref{lem:floors} below" → "above" (the lemma precedes the
   paragraph in the paper). The lemma proof cites
   `\eqref{eq:fourier-pmf}` / `\eqref{eq:conv-fourier}` (defined in
   §6.1; forward references, resolve fine). B's report remarks (a)–(d)
   were not pasted (report commentary, not paper text).
2. **§3, tensorization paragraph (B §1.4(b)).** "the two agree at the
   optimum by the activity of the floors" →
   "by Lemma~\ref{lem:floors} (for $u,v\in(1,\log_2 3)$)".
3. **§6.1, level-curve sentence (B §1.4(c)).** Added: existence and
   uniqueness of $r(\theta)$ for $u\in(1,\log_2 3)$ is
   Lemma~\ref{lem:floors} (Step 2); smoothness by the implicit
   function theorem since $\partial h/\partial r<0$ (Step 1).
4. **§6.1, corrected reduction lemma (A §5 + §8).** Replaced the
   "By the symmetries … reduces exactly" paragraph with the fold
   definition and Lemma `lem:reduction` (sum case vs difference case,
   difference case dominated via $\mu<0$) with the full proof (i)–(v),
   then the `eq:J` definition with revised surrounding text, and the
   4-D simplex sentence now states it is the *only* numerical route
   covering the difference case (angle-space searches are sum-case
   only). Adaptations from A's paste-ready text (content unchanged):
   report-internal citations converted to paper refs ("C2-A §4.2" →
   `\eqref{eq:conv-fourier}`; "Lemma 1 of §6.3" →
   Lemma~\ref{lem:mu-neg}; the $h$-decreasing step is phrased via
   $h_2/h_1=-r\mu$ with $h_1<0$ (floors lemma) and $\mu<0$
   (Lemma~\ref{lem:mu-neg}), avoiding the undefined $S$ symbol which
   the paper uses for $\tilde r_P+\tilde r_Q$). The lemma's proof
   cites Lemma~\ref{lem:mu-neg} (§6.3, proved later); the dependency
   is acyclic.
5. **§6.2 Proof 2 notation (B §2).** Replaced the paragraph from "The
   sign of $\mathrm{d}\mu/\mathrm{d}r$…" through the end of Proof 2
   with B's text: definitions of $a_j,b_j,\Lambda,\ell_j,\varrho_j$,
   $a_0>a_1>a_2$, $a_0>0>a_2$, $y=\ell_1$, $V^2>0$ denominator;
   $F(a)\to\Lambda(a)$, $\rho(a)\to\varrho(a)$, dummy $u\to\xi$.
6. **§6.3 boundary (B §3.2).** Proof sketch of Proposition 3 split
   into the two $\pi/3$ edges: $\theta_Q=\pi/3$ compares
   $\mu(R,\Phi)>0$ against $\mu_P<0$; $\theta_P=\pi/3$ compares
   $\mu(R,\Phi)>0$ against $\mu_Q<0$ ($\mu_P=0$ there).
7. **§4.1 terminology (B §4.2(a)–(b)).** "Symmetric" redefined as
   invariant under *some* reflection (two entries equal); peaked
   $P_t$ vs dipped rotations; "convolution of two symmetric
   distributions is symmetric" → "of two peaked symmetric
   distributions is peaked symmetric".
8. **§6.1 symmetric sentence (B §4.2(c)).** Replaced with the
   peaked/dipped form ($P_t$ with $r=1-3t$ vs rotation $(t,t,1-2t)$
   with $t=(1+r)/3$); Fourier form parametrises all distributions.
9. **§6.3 diagonal (B §5.3(a)).** Replaced the paragraph: proved half
   is $D'>0$ on $(\pi/6,\pi/3)$ with $D'(\pi/3)=0$; (D) on $(0,\pi/6]$
   is an unproved numerical observation, not needed for the assembly,
   and does not follow from the global minimum. See "Conflict" below
   for the A-vs-B endpoint discrepancy.
10. **§6.6 assembly (B §1.4(d) + §5.3(b); task item 3).** Proof of
    Theorem `thm:joint` now opens by citing Lemma~\ref{lem:floors}
    (equality surfaces suffice) and Lemma~\ref{lem:reduction} (square
    minimum = global minimum); the false diagonal corollary sentence
    is replaced with "the diagonal inequality … is a numerical
    observation, not used here"; added the ū' joint-form sentence
    (item 13).
11. **Cleaner form, exact ū' (C §1.5; task item 8).** The cleaner
    middle point is now $\bar u' = 0.3\log_2 3 + 0.7\cdot 1.4920 =
    1.5198887502163469\ldots$ (printed rounded as $1.5198887502$),
    in the Introduction, §4.2 (including `eq:gap-clean`), and
    Appendix A. **Integration decision:** the cleaner point was
    previously written $\bar u$, colliding with the main middle point
    $\bar u = 1.55690432$; it is renamed $\bar u'$ throughout, following
    Agent C's notation. No value changed.
12. **Enclosure table, ū' row (C §1.5).** Added to Proposition
    `prop:enclosure`: $\bar u' = 1.5198887502$, 1378 cells, max
    $S_{\mathrm{hi}}$ **0.729623**, margin 0.2704, worst cell
    $(40,11)$, $S \in [0.640, 0.730]$.
13. **KKT numbers at ū' (C §1.4; task item 8).** §6.4: "At the cleaner
    middle point $\bar u'$, $r_P(0)+r_Q(0) = 0.787992670734 < 1$
    likewise." §6.3 Hessian proposition: $\det/K^2 = 0.184615$ at
    $\bar u'$ (corroboration only, as in C).
14. **Appendix C reproducibility (C §2; task item 9).** Added a
    "Reproducibility" paragraph: code paths
    (`tools/branchB_joint_enclosure.py`,
    `tools/branchB_joint_enclosure_cleaner.py`,
    `tools/branchB_joint_verify.py`,
    `tools/branchC_validated.py`, `tools/joint_common.py`), inputs
    (corners, ū', $N=52$, 1378 cells, $N_{\mathrm{SERIES}}=60$,
    `mpmath` bisection dps=80), interval-arithmetic accounting,
    certificates (`branchB_joint_enclosure.json` with the three max
    $S_{\mathrm{hi}}$ values, `branchB_rgrids.json`,
    `branchB_joint_enclosure_ubar2.json` / `_ubar2x.json`,
    `branchB_joint_enclosure.md`), the four re-run commands, and the
    verify-script re-run result (`ALL INSIDE`, 183/183 cells,
    $\kappa$ routes vs direct $\mu$ to 6 decimals, Prop 2 gradient
    signs at all 12 points). Certificate numbers verified against the
    JSONs on disk: main file max $S_{\mathrm{hi}}$
    0.7575582622271049 / 0.6759554493930986 / 0.5789771554629365,
    margins 0.24244173777289513 / 0.3240445506069014 /
    0.4210228445370635, worst (40,11)/(40,11)/(49,2); ubar2x file
    max $S_{\mathrm{hi}}$ 0.7296234911334509, margin
    0.27037650886654907, worst (40,11), $S\in[0.6400615965715967,
    0.7296234911334509]$, $u=1.519888750216347$, 1378 cells.
15. **Witsenhausen (C §3; task item 10).** §8 paragraph (lines
    1034–1044) replaced with C's replacement text (cuts both
    overclaims, states the non-transfer explicitly, keeps the verified
    facts and the QSC scope paragraph unchanged). Subsection retitled
    "The lower convex envelope is the safe bound" → "The lower convex
    envelope, and its limits", per C's recommendation. The
    Jog–Anantharam fixed-channel distinction was **not** asserted
    (C flagged it unverified).
16. **Appendix D ζ-definitions (B §2.5).** Inserted the definitions
    paragraph ($t,\varepsilon,\eta,H,Q,L,\zeta,k,w$) before "The
    $\zeta$-inequality…"; replaced $\sin_j,\cos_j$ with $s_j,c_j$ in
    the $K$-factorisation paragraph.
17. **Appendix F (B §2.5).** Added $Q(\varepsilon)$ and
    $L(\varepsilon)$ definitions where first used.
18. **"Weighted" (C §4; task item 11).** "the Jensen gap of the
    symmetric curve is" → "the weighted Jensen gap of the symmetric
    curve is" in §4 (once). "Midpoint violation" occurs nowhere; no
    other change.

Abstract and Introduction: no change needed — neither states the
reduction via bare symmetry (the Introduction's ingredient (i) states
only that the Fourier parametrisation reduces the joint problem to
$J$ on $[0,\pi/3]^2$, which the corrected lemma establishes).

## Short note — edits (corresponding fixes where affected)

1. **Setting (§3.1).** "The entropy floors are active at the optimum,
   so we work with…" → floors-active for $u,v\in(1,\log_2 3)$ by the
   floors lemma of the companion paper (Chebyshev/log-mean argument).
2. **Symmetric definition + convolution sentence (B §4.2(a)–(b)).**
   Same redefinition as the paper (peaked vs dipped).
3. **§4, "weighted" (C §4).** "the weighted Jensen gap of the
   symmetric curve is" (once).
4. **Cleaner form.** Same exact-ū' treatment as the paper
   ($\bar u' = 1.5198887502163469\ldots$, renamed from $\bar u$;
   `eq:gap-clean` updated).
5. **§sec:reduction.** Symmetric sentence fixed as in the paper (B
   §4.2(c), adapted: "in the sense of \S\ref{sec:counterexample}").
   Level-curve sentence: existence/uniqueness of $r(\theta)$ for
   $u\in(1,\log_2 3)$ is the floors lemma of the companion paper.
   Reduction paragraph replaced with a note-sized corrected version:
   fold definition, sum vs difference case, difference case dominated
   ($\mathrm{fold}(a+b)\ge|a-b|$, $h$ decreasing via $\mu<0$,
   Lemma~\ref{lem:mu-neg}), full proof deferred to the companion
   paper; 4-D simplex sentence now states it is the only numerical
   route covering the difference case.
6. **Boundary paragraph (§sec:kkt).** Same split-edges fix as the
   paper (B §3.2, condensed).
7. **Enclosure table.** Same ū' row as the paper.
8. **r-sums.** Same ū' sentence ($0.787992670734 < 1$).
9. **Assembly.** Proof of Theorem `thm:joint` opens by citing the
   floors lemma and the corrected reduction lemma of the companion
   paper; added the ū' joint-form sentence; "Two further pieces"
   paragraph: diagonal inequality is "a numerical observation, not
   proved and not used here", and $\det/K^2 = 0.184615$ at $\bar u'$
   added.
10. **Reproducibility pointer.** Enclosure section ends with:
    reproducibility data are in Appendix~C of the companion paper.
11. **Witsenhausen.** No change: the note's single mention (that the
    single-use bound $g$ is not generally convex for nonbinary and
    Hamming channels, "in a different sense" from the $f_q$
    violation) states only the verified fact and makes no
    convex-envelope claim about $f_3$.

## Conflict flagged — diagonal endpoint (Agent A §4 vs Agent B §5.1)

Agent A (§4) states the diagonal argument on $(\pi/6,\pi/3]$ is
"Correct"; Agent B (§5.1) states the proved half is $D'>0$ on
$(\pi/6,\pi/3)$, **not** $(\pi/6,\pi/3]$, because $D'(\pi/3)=0$.
B's version was applied, for these reasons (not silently): B verified
it numerically ($D'(\pi/3)\approx2.9\times10^{-7}\approx0$) and
analytically (at $\theta=\pi/3$, $\Phi=2\pi/3$, so
$\mu(R,\Phi)=\mu_P=\mu_Q=0$ by $2\pi/3$-periodicity and oddness of
$\mu$, hence both partials vanish); it is also consistent with the
paper's own KKT enumeration (§6.7), which lists $(\pi/3,\pi/3)$ as a
stationary point (local maximum), and with A's own §4 facts
($\mu(R,\Phi)=0$ at $\Phi=\pi/3$; $\mu(\pi/3)\approx0$ in A's check
G). A's "Correct" is a one-word gloss on the $\Phi>\pi/3$ branch
logic with no endpoint check. The parent may adjudicate; the paper
now states the B version.

## Left out / not applied

- **Agent A §8, `tools/joint_common.py` docstring and C4-C §2:**
  the same "reduces exactly by symmetry" overstatement lives in the
  code docstring and in the Cycle 4 branch report. NOT edited: the
  task covers only the two `.tex` files. The code itself is correct
  (A confirms); only the docstring's reduction claim is wrong.
- **Agent B's $R_{\max}(\Phi)$:** the pasted floors-lemma proof uses
  "$[0,R_{\max}(\Phi)]$" in Step 3 without defining $R_{\max}$
  (the analogue of $r_{\max}(\theta)$ for the convolution). Kept
  verbatim as specified; flagged here as a minor undefined symbol.
- **B's report remarks (a)–(d) after the floors lemma:** report
  commentary, not pasted.
- **Agent C's Lemma M appendix note (§2.5):** C notes the Lemma M
  appendix has the same reproducibility gap (no code paths/commands
  for its 105-cell enclosure) but marks it outside its task's scope;
  likewise not added here.
- **Jog–Anantharam fixed-channel distinction:** not asserted anywhere
  (C flagged it unverified; task item 10).

## Numbers used (all from the reports or the cited files)

- ū' exact $= 0.3\log_2 3 + 0.7\cdot 1.4920 = 1.5198887502163469\ldots$;
  $f_3(\bar u',v) = 1.5634288818784588$; chord $1.5634004771043319$;
  gap $+2.8404774127\times10^{-5}$ (C §1.4, reproduced exactly at the
  exact ū'; at the rounded ū' the gap would be $+2.8404769\times10^{-5}$).
- Enclosure at ū': 1378 cells, max $S_{\mathrm{hi}}$
  0.7296234911334509, margin 0.27037650886654907, worst cell (40,11)
  (C §1.2; verified against
  `results/cycle4/branchB_joint_enclosure_ubar2x.json`).
- KKT at ū': $r_P(0)+r_Q(0) = 0.787992670734 < 1$;
  $\det/K^2 = 0.184615$ (C §1.4, corroboration only).
- No other numbers were introduced. No new references added.
