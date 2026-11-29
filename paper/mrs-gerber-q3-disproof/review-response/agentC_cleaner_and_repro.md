# Agent C — Cleaner form and reproducibility (paper review response)

Date: 2026-11-28. Investigator: Agent C (subagent). No `.tex` file was
edited; this report only. Claim labels per repo house rules:
[proved] / [sketch] / [heuristic] / [conjectural]. Every number below
comes from a run I did or a file I read; the source is cited for each.

## 1. Cleaner-form re-run — VERDICT: joint optimality at ū' is established [proved]

The reviewer's claim (a) was: the cleaner triple
(u₁'=log₂3, ū'=1.5198887502, u₂'=1.4920, λ=0.3, v=1.1514) is not
covered by the joint-optimality theorem, proved only at
(1.4920, 1.55690432, 1.5848). That gap is now **closed**: I re-ran
the C4-B validated enclosure at ū', using the method unchanged.

### 1.1 What was already covered (no new work needed)

- u₁' = log₂3 is the trivial endpoint: f₃(log₂3, v) = log₂3 exactly,
  by the Cycle 1 endpoint result (Proposition elementary (iii) in the
  paper; `minCyclicSumEntropy_top_left` in Lean Cycle 1). No
  optimisation is involved; r = 0 there. [proved]
- u₂' = 1.4920 is the original u₁, covered by the joint-optimality
  theorem as proved in Checkpoint 4 §2.5. [proved]

The only new point was the middle point ū'.

### 1.2 The re-run (method unchanged, inputs adapted)

Driver: `tools/branchB_joint_enclosure_cleaner.py` (new file, written
for this re-run; it imports `bisect_r_point`, `enclose_S`,
`check_tail_bounds` from `tools/branchB_joint_enclosure.py`
unchanged and only changes the input u). The v r-grid was loaded
from the existing `results/cycle4/branchB_rgrids.json` (N=52).
Command: `python3 tools/branchB_joint_enclosure_cleaner.py` (~12 s
for both points). I ran it twice (first via throwaway drivers in
`/tmp/cleaner_rerun.py`, `/tmp/cleaner_rerun2.py`, then via the
durable tree script); both runs agree to full precision.

Two forms of ū' were run, because the paper prints ū' rounded while
its f_sym value was computed at the exact value (see §1.4):

| point | cells | max S_hi (rigorous) | margin 1−S | worst cell (i,j) |
|---|---|---|---|---|
| ū' = 1.5198887502 (rounded, as printed) | 1378 | **0.7296234911520342** | 0.2703765088479658 | (40,11), S ∈ [0.6400615965813806, 0.7296234911520342] |
| ū' = 1.519888750216347 (exact = 0.3·log₂3 + 0.7·1.4920) | 1378 | **0.7296234911334509** | 0.27037650886654907 | (40,11), S ∈ [0.6400615965715967, 0.7296234911334509] |

Certificates written: `results/cycle4/branchB_joint_enclosure_ubar2.json`
(rounded) and `results/cycle4/branchB_joint_enclosure_ubar2x.json`
(exact), same format as `branchB_joint_enclosure.json`.
r-grids at the new point: r(0) = 0.218224015597 (rounded) /
0.218224015569 (exact); r(π/3) = 0.203031328431 / 0.203031328407
(intervals of width <1e-9, from `bisect_r_point`, mpmath dps=80).

Since S = r̃_P + r̃_Q < 1 on the whole closed triangle at ū',
there is **no interior critical point of J at ū'** [proved,
computer-assisted, by the same logic chain as C4-B: §8.1's necessary
condition r̃_P+r̃_Q ≥ 1 + the enclosure].

### 1.3 Why the enclosure is the only new input

The other three links of the Checkpoint 4 §2.5 assembly are proved
in u-general form in C4-A (`results/cycle4/branchA_joint_analytic.md`),
with no corner-specific step — I read the proofs and checked this:

- **Prop 3 (boundary)** [proved]: no stationary point on any edge
  interior; (0,0) unique boundary minimiser. The proof uses only
  μ < 0 (Lemma 1, general), μ strictly decreasing in r (C3-B §1,
  general), periodicity/oddness, and r decreasing in θ. Nothing in
  it depends on the specific u values (the numerical corner
  orderings in the remark are corroboration only).
- **Prop 4 (triangle)** [proved]: every interior critical point has
  θ_P+θ_Q < π/3 — uses only μ(R,Φ) = μ_P < 0 and the sign of μ.
- **§8.1 necessary condition** [proved]: interior critical point in
  the triangle ⟹ r̃_P+r̃_Q ≥ 1 — exact sin-sum algebra, u-general.

(I did not re-verify the cited general lemmas μ<0 and μ-decreasing-in-r
themselves; those are C4-A/C3-B results, already [proved] and audited
by the parent in Cycles 3–4. The new claim here is only the
enclosure at ū'.)

Hence, by the §2.5 assembly, **(0,0) is the unique global minimiser
of J at ū' — the joint form holds at the cleaner middle point**
[proved], so f₃(ū',v) = f_sym(ū',v) there.

### 1.4 KKT corner numbers and value verification at ū' (mpmath, dps=50)

Computed by direct bisection on φ(t) = −(1−2t)log₂(1−2t) − 2t·log₂t
and the Hessian closed forms of Checkpoint 4 §2.3
(ψ(r) = r/((1−r)[ln(1+2r) − ln(1−r)]),
det/K² = 9[ψ(r_P)−ψ(R)][ψ(r_Q)−ψ(R)] − [1−3ψ(R)]², R = r_Pr_Q):

| quantity | value at exact ū' | value at rounded ū' |
|---|---|---|
| t(ū') | 0.26059199480099807769 | — |
| r_P(0) = 1−3t(ū') | 0.218224015569 | 0.218224015597 |
| r_P(0)+r_Q(0) (r_Q(0)=0.569768655) | **0.787992670734 < 1** | 0.787992670762 < 1 |
| det/K² | **0.184615** | — |
| f_sym(ū',v) | **1.5634288818784588** | 1.563428881873026 |
| chord 0.3·log₂3 + 0.7·f_sym(1.4920,v) | **1.5634004771043319** | 1.5634004771043319 |
| cleaner gap | **+2.8404774127e-05** | +2.8404769e-05 |

- The paper's printed f_sym(ū',v) = 1.5634288818784588, chord
  1.5634004771043319, and gap +2.8404774127e-05 are **reproduced
  exactly at the exact ū'** (my f_sym differs by −2.71e-17, i.e.
  agreement at 50 digits; chord identical to all printed digits).
  [proved]
- At the literally-rounded ū' = 1.5198887502, f_sym is
  1.563428881873026 and the gap is +2.8404769e-05 — a **5.43e-12**
  difference from the printed values. Cause: the printed
  ū = 1.5198887502 is the exact value 1.5198887502163469… rounded
  to 10 dp, and df/du ≈ 0.332 there, so 1.63e-11 in u becomes
  5.4e-12 in f. The difference is negligible against the gap
  (2.8e-05) and the ±3e-08 cross-method spread, and it does not
  affect the verdict — but the paper should state ū' exactly (see
  recommendation below).
- r_P(0)+r_Q(0) = 0.788 < 1 [proved — arithmetic from the r-grid
  intervals]: the leading-order (κ≡1) model has no solution at ū'
  either, as at the three original corners (0.8315/0.7120/0.5804).
- det/K² = 0.184615 [heuristic — evaluation of exact formulas,
  corroboration only, per Checkpoint 4 §2.3; not load-bearing].

### 1.5 Exact numbers for the paper

The reviewer's claim (a) is **resolved — the cleaner form may stay**,
with two small fixes:

1. **State ū' exactly in §4.2.** Replace `$\bar u = 1.5198887502$`
   with the exact definition, e.g.:
   `$\bar u = 0.3\,\log_2 3 + 0.7\cdot 1.4920 = 1.5198887502163469\ldots$`
   (printed rounded as $1.5198887502$). This makes the printed
   f₃(ū,v) = 1.5634288818784588 and gap +2.8404774127e-05 exactly
   reproducible; as printed now, a reader recomputing at the rounded
   ū gets values differing in the 12th decimal.
2. **Add ū' to the enclosure table** in §6.5 / Appendix C
   (the κ-bound enclosure): 1378 cells, max S_hi **0.729623**,
   margin **0.2704**, worst cell (40,11); certificate
   `results/cycle4/branchB_joint_enclosure_ubar2x.json`. The
   joint-optimality theorem (Theorem `thm:joint`) should then list
   four points, or a sentence should be added: "the same enclosure
   run at the cleaner middle point ū' = 1.5198887502163469… gives
   max S_hi = 0.729623 < 1, so the joint form holds there as well."

If the parent prefers not to touch §4.2's numbers, the alternative
is to use the rounded-point values (f_sym = 1.563428881873026,
gap = +2.8404769e-05) — the cleaner form is established either way.

## 2. Reproducibility note for the enclosure appendix

The reviewer's claim (b) is **valid as stated**: Appendix C
("The κ-bound enclosure", §app:kappa) describes the method and the
maxima but gives no file paths, no inputs, and no re-run command.
The material below is written to be pasted (adapted) into the
appendix. Everything it cites exists and I checked it.

### 2.1 Code (all under `~/workspace/info-theory-work/`)

| file | role |
|---|---|
| `tools/branchB_joint_enclosure.py` | The enclosure. `bisect_r_point` (r-grids), `kappa_series` / `kappa_logmean` (the two κ routes), `enclose_S` (cell loop). Method unchanged since Cycle 4. |
| `tools/branchB_joint_verify.py` | Independent check (different code path): direct-μ point values of S at off-centre points in sampled cells, κ routes vs direct μ at worst cells, Prop 2 gradient vs finite differences. |
| `tools/branchB_joint_explore.py` | Exploration/scratch (pre-enclosure point-S grid). Not needed to reproduce the certificate. |
| `tools/branchC_validated.py` | Dependencies: the `I` float64 interval class (outward ≥1 ulp/op), `Atilde_I`/`Btilde_I` (C3-C series with rigorous tails), `check_tail_bounds`, `h_mp`. |
| `tools/joint_common.py` | Dependencies: `r_of_u`, `h_scalar`, `CORNERS`, `V_CORNER` (used by the verify script). |
| `tools/branchB_joint_enclosure_cleaner.py` | **New, this re-run.** Same enclosure at the cleaner middle point (rounded + exact); see §1.2. |

### 2.2 Inputs

- Corner points: u ∈ {1.4920, 1.55690432, 1.5848}, v = 1.1514;
  cleaner middle point ū' = 1.5198887502 (rounded) /
  1.519888750216347 (exact).
- Grid: N = 52 cells per side, δ = (π/3)/52 ≈ 0.0201384; kept
  cells i+j < 52, i.e. 1378 cells per point, covering the closed
  triangle.
- Series: N_SERIES = 60 (C3-C rigorous tails; κ(R,Φ) with R ≤ 0.15,
  κ(r_P,θ_P) with r_P ≤ 0.262, where 2r < 1).
- r-grids: mpmath bisection at dps = 80, 100 iterations, straddle
  verified with 1e-60 slack; bracket [1e-9, r_max(θ)].
- Interval arithmetic: `mpmath.iv` for trig/log intervals, converted
  outward 2 ulp; C3-C `I` class, outward ≥1 ulp per op; float64
  log widened 2 ulp. The log-mean is enclosed by intersecting three
  valid bounds (direct formula when separated; [min,max] of the
  arguments; [geometric, arithmetic] bounds). Full error accounting
  is Table §3 of `results/cycle4/branchB_joint_enclosure.md`.

### 2.3 Outputs (certificates — checked, they exist and match the paper)

| file | contents | key numbers |
|---|---|---|
| `results/cycle4/branchB_joint_enclosure.json` (1,323,193 bytes) | per-cell S intervals for all three corners | max S_hi **0.7575582622271049 / 0.6759554493930986 / 0.5789771554629365**, margins 0.24244173777289513 / 0.3240445506069014 / 0.4210228445370635, worst (40,11) / (40,11) / (49,2) — match the paper's 0.757558 / 0.675955 / 0.578977 |
| `results/cycle4/branchB_rgrids.json` (13,729 bytes) | r(θ) grids, N=52, 53 points × 4 (u₁, ū, u₂, v) | r(0): 0.26173508679326435 / 0.14222083894667245 / 0.010631611513002948 / 0.5697686551649969 |
| `results/cycle4/branchB_joint_enclosure_u1.json` (440,969 bytes) | partial run, u₁ only | same u₁ numbers as the full file |
| `results/cycle4/branchB_joint_enclosure_ubar2.json` (**new**) | cleaner middle point, rounded | max S_hi 0.7296234911520342, margin 0.2703765088479658 |
| `results/cycle4/branchB_joint_enclosure_ubar2x.json` (**new**) | cleaner middle point, exact | max S_hi 0.7296234911334509, margin 0.27037650886654907 |

Method report: `results/cycle4/branchB_joint_enclosure.md`
(§1 verdict table, §2 method, §3 complete error accounting, §5
cross-checks, §6 dead ends).

### 2.4 Exact re-run commands (from `~/workspace/info-theory-work/`)

```sh
# Full enclosure, all three corners (~12 s once r-grids exist; ~20 s from scratch)
python3 tools/branchB_joint_enclosure.py all
# Single corner (u1 | ubar | u2)
python3 tools/branchB_joint_enclosure.py u1
# Independent verification (~1 s, deterministic; must print ALL INSIDE)
python3 tools/branchB_joint_verify.py
# Cleaner middle point, rounded + exact (~12 s)
python3 tools/branchB_joint_enclosure_cleaner.py
```

I re-ran the verify script during this investigation (2026-11-28):
**ALL INSIDE** — 61/61 sampled cells per corner inside their
enclosure intervals (183/183 total), κ routes vs direct μ agreeing
to 6 decimals at the worst cells, Prop 2 gradient signs agreeing at
all 12 sampled points. [proved]

### 2.5 What is missing

Nothing needed to reproduce the enclosure itself is missing: the
code, inputs, outputs, and commands above are all present and I
exercised them. What is missing is **only in the paper**: Appendix C
does not cite any of it. Suggested appendix addition (one paragraph
plus the command block above): name the two code files, the
certificate JSONs, N=52 / 1378 cells, `mpmath.iv` with outward
rounding, and the verify script with its `ALL INSIDE` result. The
Lemma M appendix (§app:lemmaM) has the same shape of gap (no code
paths or commands for its 105-cell-per-point enclosure); that is
outside this task's scope, but the parent may want the same
treatment there.

## 3. Witsenhausen — replacement text

The reviewer asks for more caution: Witsenhausen's
lower-convex-envelope result concerns **fixed** channels, while our
f_q varies both input entropies, so the convex-envelope conclusion
for f_q needs its own justification. The current passage (§8,
lines 1032–1052) overclaims in two places: "Our result is an
instance of exactly this phenomenon" and "the operationally
meaningful bound is its lower convex envelope" — both assert a
transfer from the fixed-channel setting to f₃ that is not
established. The passage's second paragraph (the scope stress on
the QSC(3,α) claim) is already correctly cautious and is kept
unchanged.

**Replace lines 1034–1044** (the paragraph beginning "The correct
general statement…", ending "…its lower convex envelope.") with:

```latex
The correct general statement in this area is older than the
conjecture. Witsenhausen \cite{witsenhausen1974} determined the sharp
lower bound on per-symbol output entropy for a given input entropy for
stationary discrete memoryless channels, and showed that it is the
convex envelope of the single-use bound $g(x)$; he further showed
that ``for nonbinary channels, $g$ is not generally convex, so that
the bounds differ. Such is the case for the Hamming channels that
generalize the binary symmetric channels.'' The non-convexity we find
is in the spirit of that phenomenon, but the settings differ:
Witsenhausen's result concerns a \emph{fixed} channel, while our
$f_3$ varies both input entropies, so no convex-envelope conclusion
for $f_3$ follows from his theorem. The qualitative lesson that
carries over is only that a single-letter curve need not be convex;
whether the operationally meaningful bound for $f_3$ is its lower
convex envelope is a separate question, which we do not settle here.
```

Notes on what the replacement does and does not do:

- It keeps everything verified: the Witsenhausen facts as cited
  (fixed-channel convex envelope; non-convexity of g for nonbinary /
  Hamming channels). [proved — as cited in the paper]
- It cuts both overclaims ("instance of exactly this phenomenon",
  "the operationally meaningful bound is its lower convex
  envelope") and replaces them with an explicit non-transfer
  statement. The non-transfer follows from the definitions
  themselves (a fixed channel vs. f_q defined over distributions
  with entropy floors), not from a new citation. [proved]
- It does **not** assert the reviewer's further point that
  "Jog and Anantharam explicitly distinguish their f_q from that
  fixed-channel problem." I have not verified that from the
  Jog–Anantharam text, and the paper's §3 discusses
  Jog–Anantharam only for tensorization (forward-only) and the
  equality-vs-inequality definition — not for the fixed-channel
  distinction. If the parent wants that attribution in the paper,
  it needs a verified read of Jog–Anantharam §1 first. [conjectural
  as stated by the reviewer; unverified by me]
- The subsection title, "The lower convex envelope is the safe
  bound", now overstates the hedged paragraph slightly; consider
  retitling it, e.g. "The lower convex envelope, and its limits".
  (Optional; the title is the only remaining overclaim in the
  subsection.)

## 4. Terminology — "midpoint violation"

**The paper does not use the phrase "midpoint violation" anywhere.**
I searched both files (`grep -i midpoint`):

- `paper/mrs-gerber-q3-disproof.tex`: 6 occurrences of "midpoint",
  all in verification-artifact contexts — "midpoint containment was
  confirmed at off-centre [points]" (lines 921, 1250, 1301) and "a
  worst-cell midpoint" / "the midpoint sits exactly on Φ = π/3"
  (lines 923, 1302–1303), i.e. cell midpoints in the enclosure
  cross-checks, not the violation. No occurrence of "midpoint
  violation".
- `paper/mrs-gerber-q3-note.tex`: 2 occurrences, both the same
  "midpoint containment" cross-check (lines 541, 543). No
  occurrence of "midpoint violation".
- "weighted" occurs in neither file (0 occurrences).

The violation is consistently named "convexity violation",
"Jensen gap", or "violation", and every gap statement carries its λ
explicitly (λ = 0.3006 in §4, λ = 0.3 in the cleaner form), so no
reader could mistake it for a λ = 1/2 (midpoint) violation.
**No replacement is needed.** Optional (not required): add the word
"weighted" once in §4 where the gap is introduced, e.g. "the
weighted Jensen gap … with λ = 0.3006", for extra clarity. The
reviewer's underlying point — the witness uses λ ≠ 1/2, which is
completely valid since convexity must hold for every λ — is already
respected by the text.

## 5. Summary of findings

| Reviewer claim | Verdict |
|---|---|
| (a) Cleaner middle point not covered by the joint-optimality theorem | **Resolved [proved].** Enclosure re-run at ū' (rounded and exact): max S_hi 0.729623 < 1, 1378 cells, margin 0.2704. Joint form holds at ū'; f₃(ū',v) = f_sym(ū',v) = 1.5634288818784588; gap +2.8404774127e-05 stands. Two small paper fixes (§1.5): state ū' exactly; add ū' to the enclosure table. |
| (b) Enclosure appendix needs reproducible code/certificates | **Valid; now supplied (§2).** Code paths, inputs, outputs, exact commands, and the verify-script re-run (ALL INSIDE) are all assembled above; nothing needed to reproduce is missing from the tree — only the paper's appendix lacks the citations. |
| Witsenhausen caution | **Replacement text drafted (§3).** Cuts both overclaims; keeps the verified facts and the existing QSC scope stress. The Jog–Anantharam distinction is NOT asserted (unverified by me). Consider retitling the subsection. |
| "Midpoint violation" terminology | **No action needed.** The phrase occurs nowhere in either .tex file; the violation is always named with λ explicit. |

Files created by this investigation (all under
`~/workspace/info-theory-work/`):
- `tools/branchB_joint_enclosure_cleaner.py` (durable re-run driver)
- `results/cycle4/branchB_joint_enclosure_ubar2.json` (rounded ū')
- `results/cycle4/branchB_joint_enclosure_ubar2x.json` (exact ū')
- This report: `paper/review-response/agentC_cleaner_and_repro.md`

No `.tex` file was edited, no Lean was built, and no new citation
was added.
