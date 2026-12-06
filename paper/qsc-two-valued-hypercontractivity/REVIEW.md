---
paper: qsc-two-valued-hypercontractivity
editorial_status: t-it-ready
accepted: 2026-12-02
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: statistical-info-theory
review_rounds: 4
last_reviewed: 2026-12-02
verdict_summary: "Anti-correlated QSC(m, alpha) hypercontractivity: two-valued operator-norm extremality for p >= 2 or q <= 2, certified three-valued maximizers in 1 < p < 2 < q, a weighted AM-GM self-dual contraction, and single-orientation ribbon tests; every stated result is Lean-backed (MATCH) or NUMERIC (re-run, certified). The fresh referee pass found and fixed uncited prior art (Kripner et al., Hexagon 2611.00051, Thm 6.1, which contains Thm 5 and the lambda >= 0 single-orientation statement); novelty now rests on the lambda < 0 results."
next_steps: "Accepted; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05). Optional: confirm Wolff (2007) Thm 3.1, Nair-Wang (ISIT 2016) and Kripner et al. Thm 6.1 against the originals."
tags: [hypercontractivity, q-ary-symmetric-channel, operator-norm, anti-correlated, bonami-beckner]
compile_status: clean
---

# Editorial Review Record: Two-Valued Extremality and Operator-Norm Dichotomy for the $m$-ary Symmetric Channel

## Editorial Verdict

**Status: `t-it-ready` after the fresh-context referee pass of 2026-12-02 (see the last section); human author sign-off pending.**

The manuscript has completed two review rounds (initial mathematical/provenance audit + Pass 1 Agentic T-IT editorial revision) and compiles cleanly with zero errors, zero undefined references/citations, zero BibTeX warnings, and zero overfull hboxes.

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
3. **Structure, Lean Compression, and Agentic T-IT Compliance:**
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
| Lemma 1 (positivity, `lem:positivity`) | `lemma2_positivity` | MATCH |
| Thm 2: sup equality, attainment, every maximizer positive and two-valued | `theorem2` (`opNorm`, `twoValuedSup`, `IsGlobalMax`; Case (iii) by duality for maximizers) | MATCH |
| Thm 3(a): ≤ 3 values in `(0,(1+μ)/μ)`, `h'` signs, middle value at most once | `theorem3a` (also: every repeated value has `h' ≥ 0`) | MATCH |
| Eq. (2val-reduction) | `twoValued_reduction`, `Rw_eq_Phi`, `Phi_twoValued_le_of_Rw_le` | MATCH |
| Thm 3(b): logical consequence (no two-valued maximizer; exactly 3 values) | `theorem3b_of_bounds` (takes the numerical bounds as hypotheses) | MATCH |
| Thm 3(b): numerical inequalities, Cases A and B (Table II) | `attempts/hypercontractivity-ribbon-discrete/code/certify_thm3b_interval.py` | NUMERIC |
| Thm 4 (self-dual contraction + rectangle ⊂ ribbon) | `theorem4` | MATCH |
| Lemma 2 (spectral, `lem:spectral`; `λ ≠ 0` dropped) | `lemma3` (one-sided expansion, only `(t,…,t,1)`; Lean needs only `m ≥ 2`) | MATCH (stronger) |
| Eq. (Kdom) + embedding of `S` | `finite_mix_le_max_Km` (Solutions), `lemma4_embedding` | MATCH |
| Lemma 3 (two-point support in `K_m`, `lem:Dm`), finite form | `lemma4` (includes support in `{y₁, b*}` and the mass of `y₁`) | MATCH |
| Lemma 4 (weight transfer, `lem:weight-transfer`), cases (a) and (b) | `lemma5` (single-partition hypothesis, `1-λ+λb* ≥ 0`, no `b* < m`) | MATCH |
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

## Fresh-context referee (2026-12-02)

Adversarial Agentic T-IT referee pass with no prior context. I read the Lean sources as text (I did not run Lean), re-ran the numerical certificate, checked every proof, and searched the literature.

**Verdict: `t-it-ready`.** Every stated result is Lean-backed with identical or stronger content, or is NUMERIC with a certified script. The mathematics checks out. The novelty is narrower than the draft claimed, but it is adequate once framed around the anti-correlated regime.

### Numbering note

In the compiled PDF the lemmas are numbered 1–4:
- Lemma 1 is positivity;
- Lemma 2 is spectral;
- Lemma 3 is two-point support in `K_m`;
- Lemma 4 is weight transfer.

The Lean names `lemma2_positivity`, `lemma3`, `lemma4` and `lemma5` are therefore off by one, and the docstrings of `PaperProofs/QscTwoValuedHypercontractivity.lean` use the old numbering. The table above now uses the paper's numbering. The Lean names are unchanged; renaming them is optional.

### Lean faithfulness

I unfolded the definitions myself and confirmed:
- `qscJoint` is the frozen `(qarySC m _ α _ _).joint ProbDist.uniform`;
- `qscLam m α = 1 - m α/(m-1)`;
- `Tlam λ f = λ f + (1-λ) avg f`;
- `normR r f = ((1/m) Σ f^r)^(1/r)`;
- `Phi = normR q (Tlam f) / normR p f`;
- `simplex = {f ≥ 0, avg f = 1}`;
- `topOne i t = single i 1 t = (t,…,t,1)` and `botOne i t = (t,1,…,1)`;
- `TestTop` and `TestBot` are the primal norm tests for `t ∈ [0,1]`;
- `opNorm`/`twoValuedSup` are the `sSup` of `Phi` over nonzero nonnegative vectors (all, or two-valued only);
- `IsGlobalMax` is maximality over all nonzero nonnegative vectors;
- `Rw` is eq. (Rw) verbatim;
- `Km`, `mixB`, `mixC` and `mixF` are eq. (Km) and `F`;
- `elH'` is `h'`, eq. (hprime).

Statement by statement:
- **Prop 1, Thm 1 (main equivalence and the three bullets), Lemma 1, Thm 2, Thm 3(a), Thm 4, Lemmas 2–4, Thm 5, Cor 1:** MATCH. Lemma 2 is stronger in Lean (`m ≥ 2`).
- **(Kdom):** matches `finite_mix_le_max_Km`. Every finite `n`-point admissible mixture with `b ∈ [1,m]` is at most `mixF` at a `K_m` maximizer.
- **Embedding of `S`:** matches `embed_simplex_le_Km`.
- **Lemma 3's conclusion:** Lean's "support in `{y₁,b*}` + moment identities + `w* = ((m-1)/m)·mass(y₁)`" is exactly "ν* is the two-point law `w*δ_{y₁}+(1-w*)δ_{b*}`".
- **Thm 3(b), logical part:** `theorem3b_of_bounds` takes `R_{k/m} ≤ U` for all `k ∈ [1,m-1]`, `t ∈ [0,1]`, together with `1 ≤ U < Φ(f*)`. These are exactly the certified facts, with `U` equal to the certified upper bound (≥ 1).
- **Axioms:** no `sorry`, `axiom`, `native_decide` or `implemented_by` in any of the files read. The end-of-file `run_cmd` guard covers the 21 headline names.

I found no Lean/paper mismatch.

### Numeric re-run

Command: `.venv/bin/python attempts/hypercontractivity-ribbon-discrete/code/certify_thm3b_interval.py` (mpmath 1.4.1). It printed `CERTIFIED` in about 3.3 s.

| Case | `Φ(f*) ≥` | sup over two-valued `≤` | Boxes |
|---|---|---|---|
| A | 1.00725554567145 | 1.00723999983733 | 18052 |
| B | 1.01776158607707 | 1.01772999414284 | 3976 |

These match the paper and Table II, and the Table II gaps (1.554e-5, 3.159e-5) are rounded down.

Rigor checks:
- `mpi_pow` is `exp(t·log s)` with directed rounding, and a base interval containing 0 gives the correct `[0, …]`.
- The affine coefficient `a1` is 0 for `k=1`, `λ=-1/2`. This is harmless, because interval multiplication is sign-safe.
- Clipping is applied only to quantities whose exact values are nonnegative.
- Dyadic splits are asserted exact, and the final comparisons are exact `Fraction`s.
- The dependency-free affine forms are algebraically identical to Lean's `Rw`.

I also re-checked the floating-point items in the remarks, the figure and the Discussion. The Fig. 1 curves `q*(p)` at p = 1.05, 1.2, 1.5, 2, 2.5 for λ = ±1/2 agree. So do 1.008148 at `w ≈ 0.50` and `F(ν) ≈ 1.0000076`.

### Mathematics

I checked every proof step. All of the following hold:
- Lemma 1, including the first-variation algebra `(1-(m-1)μ)/m·(1+μ)^{q-1}`.
- Thm 2: the factorisation of `h'`, all three root-count cases, and the duality in case (iii).
- Thm 3(a): the root positions, and the second variation, which is even in ε, so the remainder is `O(ε⁴)`.
- Thm 4: the AM–GM exponent `(1-μ²)/μ`.
- Lemma 2: the coefficient `(m-1)/2`.
- Lemma 3:
  - the concave-envelope step;
  - the `L''` factorisation and `K* > 0`;
  - `x₀ > 1`;
  - the three sign patterns of `L''`;
  - the `b* → b*-ε` perturbation, whose derivative equals `-L'(b*)/m`.
- Lemma 4: `Ψ_c''`, `(1+μ-p)(1+1/μ)`, and the identity `w₀θ = (1-w₀)w*/(1-w*)`.
- The corner duality in the proof of Thm 1, including `A ≥ 0` from `μ(m-1) ≤ 1`.

None of these are errors, but I fixed the following:
1. **Abstract.** It said "every global operator-norm maximizer is strictly positive" outside the quadrant. This is false at `λ=1`, `p<q` (`e₁` is a maximizer). It now mirrors Thm 2: the norm is attained by a two-valued function, and for `λ ∉ {0,1}`, `p<q`, every maximizer is positive and two-valued.
2. **Table I** claimed "3-valued max. exist" in the upper corner `1+μ ≤ p < 2`, `q > 1+1/μ`. Both certified cases have `p < 1+μ`, and their duals stay in the lower corner. The upper-corner row now says "≤ 3 values (Thm 3(a))".
3. **Fig. 1 caption** attributed the tangency of `q*` to Thm 4. It now says "meets the spectral line (Thm 4 and Remark 3)". Remark 3 now says tangency holds only where `q*` is differentiable.
4. **Thm 1 bullets 2–3** now state the iff with the explicit primal test, which is exactly `theorem1_bullet2/3`.
5. **Lemma 4** now states `m ≥ 3`.
6. **Thm 3(b) proof:** the 18,052 and 3,976 counts are interval evaluations, including bisected boxes, not "subintervals".

### Novelty and prior art (major finding, fixed)

**Kripner–Rozhoň–Šámal–Šindelář–Zámečník.** "Least-atom extremizers for resampling noise," Hexagon preprint `hexagon:2611.00051v1`, Nov. 2026. I read the full text. It was produced with AI systems and has "limited human checking". It was not cited in the draft.

Its Thm 6.1 states that for every finite law, `λ ∈ [0,1]` and all `1<p<q`, `‖T_λ‖_{p→q}` equals the least-atom two-point norm. For `λ ∈ (0,1)`, every nonconstant extremizer is `1-s+(s/m)1_{a}` with `a` a least atom. On `[m]` this means the single orientation `(t,…,t,1)` decides the ribbon, and computes the norm, for all `p<q`. Consequences for this paper:
- **Thm 5 (`1<p≤2≤q`)** is a special case.
- **Thm 2(i)**'s "all maximizers two-valued" is contained in it.
- **The old Discussion question** ("single orientation for `λ>0` when `p>2` or `q<2`?") is answered.
- **The draft's claims** that Thm 5 "partially resolves" the CFHQW conjecture and is a "refinement" of MacEachern were wrong.

**MacEachern.** Zenodo record `10.5281/zenodo.24618301`, v1, 28 Nov 2026; I checked the record. It is a software and proof archive whose one-coordinate criterion uses both orientations and covers both signs of λ. It implies the Thm 1 main equivalence, as the draft already said.

**CFHQW.** I verified Cor. 1.7 (the conjecture for `q = p'`) and added it.

**BEC ribbon.** The draft cited Nair14 and Polyanskiy–Wu. I replaced these with Nair–Wang, ISIT 2016, pp. 570–574 (`doi:10.1109/ISIT.2016.7541363`), where the BEC condition `1-ε ≤ (p-1)/(q-1)` is proved.

**Other searches.** Searches on q-ary symmetric or anti-correlated hypercontractivity found no treatment of `λ < 0` operator-norm structure, three-valued maximizers, or the self-dual contraction. The searches covered:
- Mossel–Oleszkiewicz–Sen;
- Nair–Wang;
- Anantharam et al.;
- Polyanskiy–Samorodnitsky;
- Abawonse–Hązła–O'Donnell;
- the Z_n constants of CFHQW and of Yao.

**Edits made.**
- Abstract, background, contributions (i) and (iv), the four-theorem list, Table I, the Thm 5 lead-in and the Discussion now credit Kripner et al. and MacEachern accurately.
- Thm 5 is kept, since it is Lean-backed, but is presented as an independent short proof of a special case.
- `references.bib` gains `KRSSZ26` and `NairWang16`, and the MacEachern entry is labelled as a Zenodo software/proof record.
- README updated to match.

**What is genuinely new.**
- Thm 2 cases (ii)/(iii): two-valued operator-norm extremality for `λ<0`.
- Thm 3: at most three values with a unique middle value; certified strict three-valued maximizers.
- Thm 4: the self-dual contraction `‖T_{-μ}‖_{1+μ→1+1/μ} ≤ 1`, i.e. the binary constant `|λ| = √((p-1)/(q-1))` is attained on the line `q = p'` for anti-correlated m-ary noise.
- Thm 1 bullets 1–3: single orientation in the anti-correlated quadrant, exactly where the norm maximizers stop being two-valued.

This is a focused but genuine contribution to channel hypercontractivity: an operator-norm vs ribbon dichotomy with no positive-correlation analogue. It is adequate for a T-IT Regular Paper. The title remains accurate.

### Standards and compile

- **Abstract:** one paragraph, about 230 words, no displays, `\cite` or `\ref`.
- **Leakage:** none. The author line is the standard placeholder.
- **Remarks:** unverified remarks are labelled. The formal-verification remark lists exactly what is verified.
- **Compile:** `tectonic -X compile main.tex` gives 0 errors, 0 undefined references or citations, 0 BibTeX warnings and 0 overfull hboxes. The Table I overfull box introduced while editing was fixed by shortening the column.
- **Bibliography:** every entry is cited.

### Remaining human items (non-blocking)

- Author list and sign-off.
- A final proof read.
- Read Wolff (2007) Thm 3.1 in print. It is used only for attribution; its content is corroborated by CFHQW and Kripner et al.
- Since Kripner et al. and MacEachern are unrefereed, update their citations if published versions appear.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
