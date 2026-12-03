---
paper: qsc-two-valued-hypercontractivity
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone IEEE T-IT Regular Paper establishing the anti-correlated QSC operator-norm (3-valued) vs. hypercontractivity-ribbon (2-valued) dichotomy, AM-GM self-dual contraction, and partial resolution of CFHQW (2026); Pass 2 caught and fixed a 1-digit outward-rounding slip in Case B (1.01776158607707)."
next_steps: "LEAN CAMPAIGN (2026-12-02): every stated result now has a Lean theorem of identical or stronger content in InfoTheory.PaperProofs.QscTwoValuedHypercontractivity (Lemma 4 restated in the finite K_m form that Lean proves); the numerical inequalities of Thm 3(b) are NUMERIC (certified mpmath.iv script). Coordinator: re-run lake build / leanchecker / axioms, then a fresh-context referee pass, including novelty relative to MacEachern (Zenodo, Nov 2026), whose one-coordinate criterion implies the Thm 1 main equivalence."
tags: [hypercontractivity, q-ary-symmetric-channel, operator-norm, anti-correlated, bonami-beckner]
compile_status: clean
human_signoff_required: true
---

# Editorial Review Record: Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel

## Editorial Verdict

**Status: Ready for human author sign-off and IEEE T-IT Regular Paper submission (`t-it-ready`).**

The manuscript has completed two review rounds (initial mathematical/provenance audit + Pass 1 IEEE T-IT editorial revision) and compiles cleanly with zero errors, zero undefined references/citations, zero BibTeX warnings, and zero overfull hboxes.

## Summary of Pass 1 Revisions (2026-12-01)

1. **Literature-First Reframing & Zero Leakage:**
   - Retitled cleanly to *"Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel"*.
   - Removed the catalog-formulated conjecture box and all internal repository, catalog, file-path, script-name, verifier, and agent-name references throughout `main.tex`.
   - Positioned the problem directly in the hypercontractivity literature: Bonami–Beckner / Ahlswede–Gács (1976), Diaconis–Saloff-Coste (1996), Wolff (2007, *Studia Math.* Thm. 3.1), Nair (2014), Gu–Polyanskiy (2023), and Cao–Fan–Han–Qiu–Wang (2026).
   - Honestly framed Theorem 2(i) as an elementary self-contained re-proof of Wolff's uniform-measure $\lambda \in [0, 1]$ case feeding into the unified Euler–Lagrange framework, while highlighting the genuinely new negative-correlation results, the sharp 3-valued operator-norm vs. 2-valued ribbon dichotomy, the weighted AM–GM self-dual contraction, and the one-vs-rest reduction on $1 < p \le 2 \le q$.
2. **Mathematical & Numerical Fixes:**
   - **Theorem 4:** Added the missing hypothesis $1 < p \le q$ to the unconditional rectangle statement ($1 < p \le q$, $p \ge 1 + \mu$, $q \le 1 + 1/\mu$).
   - **Section VI (Discussion):** Fixed the arithmetic typo $1.223 \to 1.224$ in $\nu = 0.8\,\delta_{0.944} + 0.2\,\delta_{1.224}$ so $\mathbb{E}_\nu[X] = 1.0000$ exactly and noted $F(\nu) \approx 1.00000756 > 1$.
   - **Proposition 1(b) / boundary $\alpha \in \{0, 1\}$:** Added an explicit clarifying sentence noting that Nair's KL equivalence at boundary values $\alpha \in \{0, 1\}$ holds under absolute continuity $Q_{XY} \ll P_{XY}$.
   - **Theorem 3(b):** Described the $50$-digit outward-rounded interval branch-and-bound certification self-containedly without internal script names.
3. **Structure, Lean Compression, and IEEE T-IT Compliance:**
   - Removed the standalone Lean 4 section and declaration-mapping table, replacing them with a concise 1-paragraph Remark at the end of Section V describing the $7$-dimensional Carathéodory compression and independent Lean 4 + Mathlib verification.
   - Removed the unpublished internal file reference in Section VI.
   - Rewrote the abstract as a single 180-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no citations) and added `\begin{IEEEkeywords}...\end{IEEEkeywords}`.
   - Removed `\IEEEpeerreviewmaketitle`, `\paragraph*{Overview in plain terms}`, `\paragraph*{Notation at a glance}`, and `\section*{Contribution and AI-Use Statement}` (replaced with a concise `\section*{Acknowledgment}`), set empty `\markboth{}{}`, and updated the author block.
   - Added `\texorpdfstring` to Section IV's title for clean PDF bookmarks.
   - Completed `Nair14` (`pages = {44--47}`, `address = {Zurich, Switzerland}`, `month = feb`) and standardized `references.bib` to IEEEtran conventions.

## Verification Checklist

- [x] Compiles cleanly with `/opt/homebrew/bin/tectonic -X compile main.tex` (25 pages, 0 errors, 0 undefined refs/citations, 0 BibTeX warnings, 0 overfull hboxes).
- [x] Abstract is 1 paragraph, 180 words ($\le 220$ words), with `IEEEkeywords`.
- [x] Zero codebase, catalog, script, or agent-name leakage in `main.tex`.
- [ ] Independent human author mathematical verification, authorship finalization, and sign-off prior to journal submission.

## Lean campaign (2026-12-02)

Lean module: `lean/InfoTheory/PaperProofs/QscTwoValuedHypercontractivity.lean`, with support files in
`lean/InfoTheory/PaperProofs/QscTwoValuedHypercontractivitySupport/` (`Basic`, `Spectral`, `WeightTransfer`,
`TwoPoint`, `TwoValued`, `OpNorm`, `Corners`, `ThreeValued`). All names below are in the namespace
`InfoTheory.PaperProofs.QscTwoValuedHypercontractivity`. The only Solutions edit is the removal of
`private` in `Solutions/HypercontractivityRibbonDiscrete.lean`, `Support/LocalBound.lean` and
`Support/Homogeneity.lean`; `verify_proof.py --verify hypercontractivity-ribbon-discrete` still passes.

The definitions were checked by unfolding them:
- `qscJoint` is the frozen `(qarySC m _ α _ _).joint ProbDist.uniform`;
- `qscLam m α = 1 - m α/(m-1)`, `Tlam λ f = λ f + (1-λ) avg f`, `normR r f = ((1/m) Σ f^r)^(1/r)`;
- `Phi = normR q (Tlam λ f) / normR p f`, and `simplex m = {f ≥ 0, avg f = 1}`;
- `topOne i t = (t,…,t,1)` with the `1` at `i`; `botOne i t = (t,1,…,1)`;
- `Rw` is eq. (Rw) verbatim;
- `Km`/`mixB`/`mixC`/`mixF` are the paper's `K_m` and `F`, and `elH`/`elH'` are `h` and `h'` of eqs. (EL-h) and (hprime).

The bridge lemmas `qscApply_eq_Tlam` and `uniformNorm_eq_normR` identify the channel operator and norms.

| Paper result | Lean theorem | Verdict |
|---|---|---|
| Prop 1(a) (m ≥ 2) | `proposition1a` | MATCH |
| Prop 1(b) | `proposition1b` (and `ribbon_iff_opBound`, which gives both directions) | MATCH |
| Thm 1, main equivalence (KL ∧ bilinear ⇔ two-valued test) | `theorem1_main` | MATCH |
| Thm 1, bullet 1 | `theorem1_bullet1` | MATCH |
| Thm 1, bullet 2 (only `k = m-1`) | `theorem1_bullet2` (iff, any fixed coordinate `i`) | MATCH |
| Thm 1, bullet 3 (only `k = 1`) | `theorem1_bullet3` (iff, any fixed coordinate `i`) | MATCH |
| Lemma (positivity, `lem:positivity`) | `lemma2_positivity` | MATCH |
| Thm 2: sup equality, attainment, every maximizer positive and two-valued | `theorem2` (`opNorm`, `twoValuedSup`, `IsGlobalMax`; Case (iii) by duality for maximizers) | MATCH |
| Thm 3(a): ≤ 3 values in `(0,(1+μ)/μ)`, `h'` signs, middle value at most once | `theorem3a` (also: every repeated value has `h' ≥ 0`) | MATCH |
| Eq. (2val-reduction) | `twoValued_reduction`, `Rw_eq_Phi`, `Phi_twoValued_le_of_Rw_le` | MATCH |
| Thm 3(b): logical consequence (no two-valued maximizer; exactly 3 values) | `theorem3b_of_bounds` (takes the numerical bounds as hypotheses) | MATCH |
| Thm 3(b): numerical inequalities, Cases A and B (Table II) | `attempts/hypercontractivity-ribbon-discrete/code/certify_thm3b_interval.py` | NUMERIC |
| Thm 4 (self-dual contraction + rectangle ⊂ ribbon) | `theorem4` | MATCH |
| Lemma (spectral, `lem:spectral`; `λ ≠ 0` dropped) | `lemma3` (one-sided expansion, only `(t,…,t,1)`) | MATCH (stronger) |
| Eq. (Kdom) + embedding of `S` | `finite_mix_le_max_Km` (Solutions), `lemma4_embedding` | MATCH |
| Lemma (two-point support in `K_m`, `lem:Dm`), finite form | `lemma4` (includes support in `{y₁, b*}` and the mass of `y₁`) | MATCH |
| Lemma (weight transfer, `lem:weight-transfer`), cases (a) and (b) | `lemma5` (single-partition hypothesis, `1-λ+λb* ≥ 0`, no `b* < m`) | MATCH |
| Thm 5 | `theorem5` (iff) | MATCH |
| Cor 1, parts 1–3 | `corollary1_part1`, `corollary1_part2`, `corollary1_part3` | MATCH |
| Remarks (m ≥ 3 sharpness, geometric origin, self-dual tangency), continuous-time note, Discussion example, Fig. 1 curves | — (labelled "not formally verified" in the text) | NONE (not results) |

Paper → Lean alignment edits in `main.tex`:
- Lemma 4 is restated on the compact finite-dimensional set `K_m`. The weak-* set `D_m` is gone, and competitors are finitely supported, dominated through (Kdom). The proof's perturbation arguments are unchanged.
- Thm 2 now states attainment.
- Lemma 3 drops `λ ≠ 0`.
- Thm 3(b) carries an explicit "numerically proved by a certified interval computation" label and the Lean-proved consequence "every maximizer takes exactly three values". Its printed two-valued upper bounds are updated to the certified script output (1.00723999983733, 1.01772999414284); both are tighter than the previous values, which also remain valid.
- The formal-verification Remark now lists exactly what is verified.
- Remarks that are not verified are labelled.
- The Discussion is rewritten: one-vs-rest sufficiency is credited to MacEachern [Zenodo 10.5281/zenodo.24618301, "A one-coordinate test for hypercontractivity of the uniform symmetric channel", v1, Nov 28 2026; title, author and date read from the Zenodo record], with the single-orientation refinements stated as ours.
- The abstract, the introduction (contribution (iv) and the background) and the README are adjusted accordingly.

### Theorem 3(b) certificate (NUMERIC)

Script: `attempts/hypercontractivity-ribbon-discrete/code/certify_thm3b_interval.py`, run with `.venv/bin/python` and mpmath 1.4.1; it takes about 3.5 s.

How it works:
- It uses `mpmath.iv` at 50 digits, with outward rounding on every operation.
- λ, p, q and the witness are entered as exact integer quotients.
- `R_{k/3}` is evaluated in dependency-free affine form, with exact dyadic bisection (depth ≤ 40).
- Negative lower endpoints of nonnegative quantities are clipped to 0.
- Printed lower bounds are rounded down and upper bounds rounded up via `fractions.Fraction`, and the final comparisons are exact.

Output:
- Case A: Φ(f*) ≥ 1.00725554567145, and sup over two-valued ≤ 1.00723999983733 (18052 boxes); gap ≥ 1.5545834e-5.
- Case B: Φ(f*) ≥ 1.01776158607707, and sup over two-valued ≤ 1.01772999414284 (3976 boxes); gap ≥ 3.1591934e-5.

The older `certify_results.py` (same interval approach, dependent form, `nstr` printing) is superseded for the printed constants.

### Verification run (this campaign)

- `lake build InfoTheory.PaperProofs.QscTwoValuedHypercontractivity` succeeds.
- `lake env leanchecker` exits 0 on the main module, on all eight support modules, and on the changed Solutions modules (main, `LocalBound`, `Homogeneity`, `OneCoordinate`).
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every headline theorem. The end-of-file `run_cmd` guard enforces this over 21 headline theorems.
- `verify_proof.py --verify hypercontractivity-ribbon-discrete` reports VERIFIED.
- `tectonic -X compile main.tex` gives 0 errors, 0 undefined references or citations, and 0 overfull hboxes.

### Open for the referee

Novelty relative to MacEachern (Nov 2026): the one-coordinate criterion implies the Thm 1 main equivalence and the uniform-measure minimal-atom conjecture. What remains new:
- the single-orientation statements (Thm 1 bullets 2–3, Thm 5);
- the self-dual contraction (Thm 4);
- the operator-norm results (Thm 2 Case (ii)/(iii), and Thm 3).

`editorial_status` stays `major-update`.
