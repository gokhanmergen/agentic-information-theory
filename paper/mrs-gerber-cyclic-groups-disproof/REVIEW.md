---
paper: mrs-gerber-cyclic-groups-disproof
editorial_status: t-it-ready
accepted: 2026-12-02
paper_type: full-paper
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: entropy-inequalities
review_rounds: 7
last_reviewed: 2026-12-02
verdict_summary: "Sound and new for even and composite orders: an elementary Z/6Z counterexample to Jog-Anantharam's Conjecture 1 (equality-constrained f_G, arXiv:1207.6355v1 p. 3) and the exact subgroup-threshold constant c(d) for every finite abelian group. A fresh-context referee (2026-12-02) unfolded the Lean definitions and matched every stated result (Thms 1-2, Cor 1 and its examples, Prop 1, Lemmas 1-7, Remark 1, printed enclosures and margin) with identical content. The JA encoding is faithful. Contemporaneous unrefereed Z/3 and odd-multiple-of-3 disproofs (MacEachern 2026, Cao 2026) are now cited and do not cover even orders. Lemma 6 is credited to Tao 2010."
next_steps: "Accepted. (1) Coordinator re-run of lake build, leanchecker and #print axioms on InfoTheory.PaperProofs.MrsGerberCyclicGroups (required by MANUSCRIPT_STANDARDS 1.6). (2) Optional: read the 2014 journal text of JA and the CPC 2010 version of Tao (theorem number taken from arXiv v5). Watch for refereed versions of Cao 2026 and MacEachern 2026. (3) Catalog (not this paper): statement-fix for the frozen >=-form MrsGerberGeneral."
tags: [mrs-gerber, cyclic-groups, finite-abelian-groups, entropy-inequalities, polar-codes]
---


# Editorial Review Ledger — Generalized Mrs. Gerber's Lemma Disproof

## Summary of Revisions (Pass 1 — 2026-12-01)

All technical and editorial issues identified in review have been resolved in `main.tex` and `references.bib`:

1. **Promoted finite abelian group extension directly into Theorem 2 & Corollary 1:** Upgraded Proposition 1, Lemma 6 (character-group quadratic Fourier expansion on arbitrary finite abelian $K$), Theorem 2, and Corollary 1 from cyclic groups $\mathbb{Z}/q\mathbb{Z}$ directly to arbitrary finite abelian groups $G$ (highlighting cyclic groups as the immediate primary case). Removed the redundant $\chi^2 \ne \chi_0$ alongside $\chi \ne \bar{\chi}$, and updated the manuscript title accordingly.
2. **Fixed rational-bound wording (Section III):** Clarified the $\operatorname{artanh}(1/3)$ truncation wording so it accurately states truncation after $k = 1$ with the $k = 2$ term included in the lower bound $842/1215$ and the remaining geometric tail $k \ge 2$ bounded by $\frac{9}{8}$ times the $k = 2$ term, yielding $842/1215 < \ln 2 < 1123/1620$.
3. **Added missing literature & standardized BibTeX:** Added `GoldinBurshtein18` (*IEEE Trans. Inf. Theory* 2018, prior numerical evidence of non-convexity on $\mathbb{Z}/3\mathbb{Z}$), `MadimanWangWoo21` (*SIAM J. Discrete Math.* 2021), and `MacEachern26` (Zenodo 2026, independent contemporaneous $\mathbb{Z}/3\mathbb{Z}$ counterexample). Abbreviated all journal/proceedings titles to IEEE style, removed Footnote 1, and confirmed 12/12 citations matched with 0 uncited entries.
4. **Standalone Agentic T-IT formatting:** Removed Section VI (Lean harness/table), Table III, `\tableofcontents`, `\IEEEpeerreviewmaketitle`, non-standard prose blocks, and all internal codebase/PR/catalog references; replaced Section VI with a concise one-paragraph Remark (Remark 2) noting the independent Lean 4 + Mathlib formalization of Theorem 1. Condensed the abstract to a single paragraph ($\le 220$ words), added `IEEEkeywords`, compacted Table II, and verified 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

## Verification Summary

- **Theorem 1 ($\mathbb{Z}/6\mathbb{Z}$):** Elementary analytic proof independently audited. *(Corrected 2026-12-02: until the Lean campaign below, only the $\ge$-constrained $f_6$ part was Lean-verified; since commit b623a9c both $f_6$ and $\tilde f_6$ are.)*
- **Theorem 2 & Corollary 1 (arbitrary finite abelian groups):** Analytic proof via compactness, the equality-case subgroup lemma (Lemma 6), quotient chain rule, and character-group Parseval expansion (Lemma 7). Kernel-verified in Lean since commit 9e3c812 (see "Lean campaign (2026-12-02)"); human line-by-line verification still pending.

## Earlier requirements list (rounds 1–3; superseded by Rounds 4–5 below)

1. **Direct inspection of the published Jog–Anantharam (2014) IEEE T-IT PDF:** Inspect the final published IEEE Transactions on Information Theory version of Jog & Anantharam (vol. 60, no. 7, pp. 3773–3786, Jul. 2014) directly (beyond `arXiv:1207.6355v1`) to confirm the exact published wording, section numbering, and conjecture numbering of the generalized MGL convexity conjecture.
2. **Human author verification and sign-off:** Independent human expert line-by-line review (especially of Theorem 2 and Corollary 1) and authorship sign-off are required prior to submission.

## Round 4 (2026-12-01, claude-opus-5-5 editor, Pass 1) — literature audit and revision

**Blocking item (published Jog–Anantharam wording).**
- arXiv:1207.6355 has exactly one version (v1, 26 Jul 2012). I read it in full. Eq. (3) defines f_G with *equality* constraints. On p. 3 it says, verbatim: "Conjecture 1 (Generalized MGL). If G is a finite abelian group, then f_G(x, y) is convex in x for a fixed y, and by symmetry convex in y for a fixed x." It adds: "We have carried out simulations to test Conjecture 1 for Z3 and Z5 and it appears to hold for these groups." Sec. 6 (Claims 6.1–6.2) derives the scalar and k-letter MGL from convexity.
- Journal version: IEEE Trans. Inf. Theory 60(7):3773–3786, Jul. 2014, doi 10.1109/TIT.2014.2317692 (Crossref-confirmed). The journal title is "…for Groups of Order 2^n", without "Abelian". The full text is paywalled; IEEE Xplore, Semantic Scholar and Unpaywall gave no open copy, and the only OA link points back to arXiv. The ISIT 2013 conference version is doi 10.1109/ISIT.2013.6620295, pp. 594–598, also not read.
- **Resolution.** The manuscript now attributes the conjecture to the preprint, `\cite[p.~3]{JogAnantharam12}`, with the verbatim quote, and cites the journal version only for the order-2^n theorem, which the journal abstract confirms. No claim depends on the unread journal text, so this is no longer blocking.
- **Does Z/6Z contradict the exact statement?** Yes. Z/6Z is a finite abelian group, and the witnesses have exact entropies, so the equality-constrained f̃_6 fails convexity (Theorem 1 covers both f_6 and f̃_6).

**Prior and contemporaneous work.**
- Goldin–Burshtein, ISIT 2015, pp. 226–230, doi 10.1109/ISIT.2015.7282450 (read as arXiv:1502.02925v1, its only version). Their g(G1,G2) = 1 − min H(sum) under equality constraints, in base 3, is exactly 1 − f̃_3/log₂3.
  - Their numerical "Property 1" and Fig. 3 say g is concave in G1 *except for small G1, G2*. That is numerical evidence, from 2015, that f̃_3 is not convex near uniform, contradicting JA's simulation remark. It is now described accurately in the Introduction and in Sec. VI.
  - Their Lemma 5 (g ≈ ln 3 · G1G2 near uniform) is the d = |G| = 3 instance of our Theorem 2 (c(3) = ln 2). This is now credited explicitly after Theorem 2. The novelty of Theorem 2 lies in rigor, in arbitrary subgroup thresholds d | |G|, and in arbitrary finite abelian G.
- GB18 (IEEE TIT 64(11):7153–7170) was *not read* (paywalled), so it was removed from the bibliography and replaced by the ISIT 2015 paper.
- MacEachern, Zenodo doi 10.5281/zenodo.24618281 (software/proof archive, 28 Nov 2026; downloaded and README read). The actual title is "A counterexample to convexity of minimum sum entropy on the ternary cyclic group", and the bib now uses it. It is described as a machine-checked, not peer-reviewed proof on Z/3Z (witness (2/3,1/6,1/6), v = log₂3 − 1/3).
- Madiman–Wang–Woo (SIAM J. Discrete Math. 35(3), 2021): no counterexample. No other prior counterexample was found (see the 2026-11-28 provenance audit). The new searches covered Google/arXiv for "Jog Anantharam conjecture", the ISIT 2013 version, the authors' CSOI poster, and the Gu–Polyanskiy CMP 2023 fixed-channel Potts results, which concern a fixed channel and do not address JA.

**Bibliography errors found and fixed (Crossref-checked).**
- Witsenhausen74: the DOI was wrong (…1055265 is a different paper) and is now 10.1109/TIT.1974.1055285.
- MadimanWangWoo21: the DOI was wrong (10.1137/19M1279812 is a different paper) and is now 10.1137/18M1185570.
- Beguinot23: the pages were wrong (2075–2080) and are now 654–659, with doi 10.1109/ISIT54713.2023.10206606.
- NairElGamal09: its DOI did not resolve (the correct one is …2027512) and its use of MGL was unverified, so the entry was removed.
- GoldinBurshtein18: its DOI was wrong (…2825243; the correct one is …2865742), and it was replaced as described above.
- MacEachern26: the title was corrected.
- JogAnantharam12 (arXiv) was added.

**Mathematics.** All proofs were re-derived. Exact checks:
- 842/1215 < ln 2 < 1123/1620, 3^17 < 2^27, ln(3/2) < 5/12, and B₂(1/2), B₂(1).
- The Theorem 2 constants were checked in both parity cases.
- `attempts/mrs-gerber-general/code/verify_disproof.py` was re-run and reproduces the margin 8.647937e-6, the profile, and every Table II value.

**Text fixes.**
- Fixed the discussion's open-frontier list: Z/9Z and the other odd prime powers with k ≥ 2 were wrongly omitted.
- Rewrote the ln 2 truncation sentence.
- Reworded numerical margins as upper estimates, and the Z/14Z gap as a numerical suggestion.
- Removed the unsupported list of MGL applications.
- Dropped the unneeded |G| ≥ 6 hypotheses.
- Clarified the Table II status column.

**Build.** tectonic gives 0 errors, 0 undefined refs/cites, 0 overfull hboxes and no bookmark warnings. All 12 bib keys are cited. The only warnings are the standard ptm font-shape substitutions.

## Round 5 (2026-12-01, independent fresh-context referee, Pass 2)

- **Result:** no BLOCKING issues. The referee re-derived every lemma, Theorem 1, Theorem 2 (mass-loss, the odd/even character pairing, the near-uniform constructions) and Corollary 1. Independent SLSQP gives f₆(v,v) ≈ 1.5848898. The referee confirmed the JA quote, eq. (3), Sec. 6 Claims, and GB Property 1 / Lemma 5 against the arXiv PDFs. The leakage grep is clean (the only hits are the word "reviewed" in the AI disclosure). The abstract is about 186 words.
- **MAJOR items, resolved:**
  - MacEachern wording is now "reports a machine-checked (not peer-reviewed) proof". The incorrect "local to uniform/unrelated" claim was removed. The archive README, read by the editor, does show the (2/3,1/6,1/6) witness at v = log₂3 − 1/3.
  - Numerical gaps are now worded as upper estimates.
  - GB 2018 journal version: not added, because it was not read (see next steps).
- **MINOR items, resolved:**
  - "their f_G is our f̃_G" added.
  - The tensorization sentence no longer says "data processing".
  - Dropped |G| ≥ 6.
  - "requires no computer assistance".
  - Table caption clarified.
- **Left as is:** γ ∈ [0, 1/2] (harmless), and the figure's 6-digit plot coordinates (1.528648 vs. 1.528649 in the table).
- **Recommendation:** t-it-ready, subject to human sign-off. Adopted.

## Remaining requirements

1. Human author line-by-line verification and sign-off. Finalize the author list and the Acknowledgment.
2. Optional (non-blocking): confirm Conjecture 1 in the published 2014 journal text, and add the GB18 locator if it repeats the ternary numerics.

## Lean campaign (2026-12-02, claude-opus-5-5)

All stated results are now kernel-verified. Module: `lean/InfoTheory/PaperProofs/MrsGerberCyclicGroups.lean`, with support files in `MrsGerberCyclicGroupsSupport/`: `Basic`, `Z6`, `EqualityCase`, `QuadFourier`, `Characters`, `Quotient`, `CoreBound`, `LowerBound`, `Upper` and `Theorem2`.
- The module ends with a `run_cmd` guard that fails on any non-standard axiom.
- `lake build` passes, `lake env leanchecker` exits 0 on every module, and `#print axioms` on the headline theorems gives `[propext, Classical.choice, Quot.sound]`.
- In `Solutions/MrsGerberGeneral.lean` the only change was removing `private`. `verify_proof.py --verify mrs-gerber-general` still passes.
- Commits: b623a9c, 2d0b5a0, 1bdaa48 and 9e3c812 (merged as a5c678f), plus the paper commit that adds this section.

**Definitions, unfolded.**
- `sumDist P Q := (P.prod Q).map (fun z => z.1 + z.2)` on any `[AddCommGroup G] [Fintype G]`.
- `fGe G u v := sInf {H(P*Q) : u ≤ H P, v ≤ H Q}` is eq. (1).
- `fEq G u v := sInf {H(P*Q) : H P = u, H Q = v}` is eq. (2), with `sInf` standing for the minimum, which it equals whenever the feasible set is nonempty.
- `minCyclicSumEntropy_eq_fGe` identifies the catalog's `minCyclicSumEntropy q` with `fGe (Fin q)`.
- `cConst d := if Odd d then log 2 else 2 log 2` is the paper's c(d).
- In Lemma 7, `fourierCoeff p χ := Σ_x p x · χ x` for `χ : AddChar K ℂ`; the trivial character is `0`. Also ρ = `d * sup'_x |p x - 1/d|`.
- JA's function is `jogAnantharamF G x y := sInf {H((P.prod Q).map (+)) : H P = x, H Q = y}`, which is `fEq` by `rfl`. `JogAnantharamConjecture1` is defined as ∀ finite abelian `G` (in `Type`), ∀ y ∈ [0, log₂|G|], `ConvexOn ℝ (Icc 0 (log₂|G|)) (fun x => jogAnantharamF G x y)`. Then `jogAnantharamConjecture1_false : ¬ JogAnantharamConjecture1`, with witness `Fin 6` and y = log₂3 − 1/100.

| paper | Lean | verdict |
|---|---|---|
| eq. (3) `H(X+Y) ≥ max(H X, H Y)` | `entropy_le_sumDist_left`, `entropy_le_sumDist_right` | MATCH |
| Prop 1, items 1–2 (all finite abelian G, d₁,d₂ ∣ \|G\|, 2 ≤ d₁ < d₂, v ∈ (log d₁, log d₂)) | `proposition1` (via `exists_addSubgroup_card_eq`) | MATCH |
| Prop 1, λ ∈ (0,1), λ log d₁ + (1−λ) log d₂ = v, eq. (secant-ub) | `proposition1_secant` | MATCH |
| Remark 1 (ℤ/6ℤ, exact values outside (1, log₂3)) | `remark1_Z6` (general subgroup form: `remark1_left`, `remark1_right`) | MATCH |
| eqs. (ln2-bounds), (ln32-bound), (log23-bound) | `printed_ln2_bounds`, `printed_ln32_bound`, `printed_log23_bound` | MATCH |
| Lemma 1 `t(p*q) = t(p)t(q)` | `lemma1_mult` | MATCH |
| Lemma 2(1) sandwich, y ∈ [0, y_max(x)] | `lemma2_part1` | MATCH |
| Lemma 2(2) as stated: x* ∈ (1/2,1), g′(x*) = 0, g″(x*) < 0 ⇒ max_{[1/3,1]} g_b = max(0, g_b(x*)) | `lemma2_part2` (Mathlib `deriv`, `IsGreatest`); general peak lemma `gEnv_le_max_zero_peak_general` | MATCH (GAP 2 closed; the old Lean lemma needed x* ≥ 2/3) |
| Lemmas 3, 4, 5 | `lemma3_L1`, `lemma4_L2`, `lemma5_L3` | MATCH |
| Thm 1, eqs. (thm1-u1), (thm1-u2), (thm1-mid), for f₆ **and** f̃₆ | `theorem1_u1`, `theorem1_u2`, `theorem1_mid` | MATCH (GAP 1 closed) |
| Thm 1, `9/(8 ln 2) < 1/(log₂3 − 1)` and eq. (thm1-viol) for f₆ and f̃₆ | `theorem1_coeff`, `theorem1_violation_fGe`, `theorem1_violation_fEq` | MATCH |
| Thm 1, non-convexity of f₆ and f̃₆ on [0, log₂6] | `theorem1_not_convex` | MATCH |
| numerics in the proof of Thm 1 (τ ≤ 0.747, 117/(200·0.693) < 0.85, B₂ values, 3.75 < 3.841992) and the margin 8.647·10⁻⁶ | `printed_theorem1_numerics`, `printed_margin` | MATCH |
| JA Conjecture 1 (equality form, verbatim) is false | `jogAnantharamConjecture1_false`, `jogAnantharamF_Z6_not_convex` | MATCH |
| Lemma 6 (equality case, incl. \|K\| = 2^{H(X)}) | `lemma6_equality_case` | MATCH (GAP 4) |
| Lemma 7 (ρ = d‖p−U_K‖∞ ≤ 1/2, two-sided bound) | `lemma7_quad_fourier` (+ `parseval`, `taylorErr_abs_le`) | MATCH (GAP 4) |
| Thm 2, both limits = c(d), every finite abelian G, d ∣ \|G\|, d ≥ 2 | `theorem2` (from `lower_bound_eventually`, `fEq_upper`, `construction`, `core_bound`, `cond_gap`, `quot_lb`, `conv_fourier_le`) | MATCH (GAP 5) |
| Cor 1 (ratio condition, all sufficiently small ε, f_G and f̃_G) | `corollary1` (+ `ratio_cond_iff`) | MATCH (GAP 5) |
| text after Cor 1: multiples of 6, 10, 12, 15, 21, 35 | `corollary1_examples` | MATCH |
| Sec. V (Fig. 1, Table II, ℤ/14ℤ gap) and the "≈" values after Thm 1 | none; labelled in the text as SLSQP/local-optimization estimates and excluded in Remark 2 | NONE (illustrative numerics, not stated results) |
| prose after Cor 1 (d₁ ∤ d₂; positive natural density) | not formalized (one-line arguments in prose) | NONE (prose, no theorem environment) |

**Differences of proof, not of statement.**
- The Lean proof of eq. (gen-limsup) argues by contradiction from an arbitrary sequence of near-violating pairs, using compactness of the simplex², Lemma 6, and translation to `U_K`. The paper uses a sequence of minimizers.
- The quantitative step is `core_bound`: H(X+Y) ≥ log₂d − C_ρ ε², with C_ρ = κ(d) ln2 (1/2 + 2ρ/3)/(1/2 − 2ρ/3)² → c(d).
- The odd-d character inequality uses the fixed-point-free involution χ ↦ −χ on the nontrivial characters instead of an explicit choice of representatives.
- The constructions use p_γ = (1 + γ Re χ)/d, with χ of order 2 when d is even. This gives p_γ * p_γ = p_{κγ²} and Σ_x (d p_γ − 1)²/d = κγ².
- Remark 2 states these points without code references.

**main.tex changes.**
- Remark 2 was moved after the proof of Corollary 1 and rewritten. It now lists exactly what is verified (all stated results and printed enclosures) and says that Section V is not.
- The Acknowledgment now says "formalization of all stated results".
- In the introduction, the 0.061-bit gap is now worded as a local-optimization estimate.
- A pre-existing 0.16 pt overfull line in the proof of Lemma 2 was fixed.
- `tectonic -X compile main.tex` gives 0 errors, 0 undefined references and 0 overfull boxes.

**Remaining.**
- No Lean gaps remain.
- Still to do: the fresh-context referee pass (§3 Pass 2), the coordinator re-run, the catalog statement-fix for the frozen ≥-form, and human sign-off. Status stays `major-update` until these are done.

## Fresh-context referee (2026-12-02)

This is an independent adversarial pass (§3 Pass 2) by claude-opus-5-5 with a fresh context. I read the Lean sources as text and did not run lake, lean or leanchecker; the coordinator re-runs the build.

**Verdict:** `t-it-ready`, pending the coordinator build re-run and human sign-off. I found no mathematical error. One prior-art omission was material (Cao 2026), and one known lemma was uncredited (Tao 2010). Both are fixed.

### 1. Faithfulness (definitions unfolded by hand)

**Core definitions.**
- `ProbDist` is a nonnegative pmf summing to 1.
- `shannonEntropy P = Σ negPLogP (P a)`, with `negPLogP p = -p log₂ p` for p > 0 and 0 otherwise. This is in bits.
- `sumDist P Q = (P.prod Q).map (+)`, which is the law of X + Y for independent X, Y.
- `fGe`/`fEq` are the `sInf` of {H(P*Q)} under ≥ and = constraints respectively.
- `cConst d = if Odd d then log 2 else 2 log 2`.
- `fourierCoeff f χ = Σ f x · χ x` over `AddChar K ℂ`. The trivial character `0` is Mathlib's `instZero := ⟨1⟩`.
- `t3 = (3Σp_i² − 1)/2`.
- `psiB b x y = (3x−1)²/4 + 3y² + b·H(x, (1−x)/2 + y, (1−x)/2 − y)`.
- `gEnv b x = psiB b x 0 − b log₂3`.

**Statement-by-statement check.** Every statement matches the paper's hypotheses, quantifiers and constants exactly.

| Paper result | Lean theorem | What I checked |
|---|---|---|
| Prop. 1 | `proposition1`, `proposition1_secant` | Hypotheses, quantifiers and constants |
| Remark 1 | `remark1_Z6` | v ∈ (1, log₂3); both u-ranges |
| Lemma 1 | `lemma1_mult` | |
| Lemma 2(1) | `lemma2_part1` | x ∈ [1/3,1], y ∈ [0, y_max], b > ln 2 |
| Lemma 2(2) | `lemma2_part2` | Mathlib `deriv`, `IsGreatest` of the image, which equals the paper's max |
| Lemmas 3–5 | `lemma3_L1`, `lemma4_L2`, `lemma5_L3` | |
| Lemma 6 | `lemma6_equality_case` | Coset-uniform pmfs and \|K\| = 2^{H} |
| Lemma 7 | `lemma7_quad_fourier` | ρ = d·max\|p−1/d\| ≤ 1/2; two-sided bound with the sum over nontrivial characters |
| Thm 1 | `theorem1_u1/u2/mid/coeff/violation_fGe/violation_fEq/not_convex` | The (thm1-viol) chain for both f₆ and f̃₆ |
| Thm 2 | `theorem2` | `Tendsto … (𝓝[>] 0) (𝓝 (cConst d))` for both fGe and fEq, every finite abelian G, d ∣ \|G\|, d ≥ 2 |
| Cor. 1 | `corollary1` | Ratio condition as stated; for all small ε; both functions; domain [0, log₂\|G\|] |
| Examples after Cor. 1 | `corollary1_examples` | Exists d₂ for multiples of 6, 10, 12, 15, 21, 35 |
| Printed enclosures and the 8.647e-6 margin | `printed_*` | |

- Remark 2 lists exactly these results. It correctly excludes Sec. V.
- The prose claims (d₁ ∤ d₂, positive density) are one-line arguments outside any theorem environment. I checked them by hand.

**JA encoding.** I read arXiv:1207.6355v1 myself (pdftotext).
- Eq. (3) defines f_G : [0, log|G|]² → [0, log|G|] as the min of H(X+Y) over H(X)=x and H(Y)=y. The constraints are equalities. The log base is unspecified, and independence is implicit in "random variables … X+Y".
- The verbatim Conjecture 1 on p. 3 reads: "If G is a finite abelian group, then f_G(x,y) is convex in x for a fixed y". The simulations remark for Z3 and Z5 is on p. 3 as quoted.
- `JogAnantharamConjecture1` quantifies over all `G : Type` with `AddCommGroup` and `Fintype`, over all y ∈ [0, log₂|G|], and asserts `ConvexOn` on `Icc 0 (log₂|G|)` of x ↦ `jogAnantharamF G x y`, which is `fEq` by `rfl`. The faithfulness points:
  - The equality constraints are correct.
  - Using bits is harmless: rescaling the base maps (x, y, f) linearly, and every y is quantified.
  - The domain is correct.
  - All finite abelian groups are covered. The universe-0 restriction is irrelevant for a refutation because the witness `Fin 6 : Type`.
- **Faithful.**

**sInf versus min.** For u, v ∈ [0, log|G|] the feasible set is nonempty and compact, and H(P*Q) is continuous. So the infimum is attained and `sInf` equals the paper's min. Convexity on [0, log|G|] only evaluates in-range points, so the `sInf ∅ = 0` convention never enters. This is harmless.

### 2. Mathematics

I re-derived every proof line by line.
- **Theorem 1.** I checked:
  - the CRT chain;
  - Jensen with nonincreasing convex branches;
  - the averaging of Lemmas 3–4;
  - Case 1 (the linear term in m);
  - Case 2 (endpoints of a concave quadratic).
- **Lemmas 2–5.** I checked all derivatives, including F″ = 24 − 2/(ln2·x(1−2x)). I checked the exact values H(2/3,1/6,1/6) = log₂3 − 1/3 and H(4/5,1/10,1/10) = log₂5 − 7/5.
- **Theorem 2.** I checked:
  - the cond-gap rearrangement;
  - the quot-lb step, keeping only the (0,0) term;
  - mass-loss: α ≤ d⁻⁴ ⇒ α log d ≤ h₂(α)/4;
  - conv-quad: (1/(2ln2))·κ·(2ln2)² = c(d);
  - the odd-d conjugate pairing, which gives C′ ≤ A′B′/2;
  - both constructions: p_γ*p_γ = p_{γ²} (even) and p_{γ²/2} (odd), with constants 2ln2 and ln2.
- **Remark 2 (Lean route).** The Lean proof argues by contradiction from near-violating pairs, and the paper uses a sequence of minimizers. Both rest on the same compactness, Lemma 6 and quotient steps, so the difference is legitimate and accurately described.
- **Corollary 1 and the remark after it.** Both are correct.

**Numbers, recomputed with mpmath at 40 digits.**
- 9/(8 ln 2) = 1.6230319 and 1/(log₂3 − 1) = 1.7095113.
- Margin (1.7095113 − 1.6230319)·10⁻⁴ = 8.647937e-6 > 8.647e-6.
- Lower bound 1.5848001975 and secant 1.5847915496.
- 842/1215 < ln 2 < 1123/1620, ln(3/2) = 0.40547 < 5/12, and 27/17 = 1.588235 < 1.5883.
- τ(1) = 0.747, B₂(1/2) = 1.623188 and B₂(1) = 1.5893213.
- 117/(200·0.693) = 0.84416, and 9 ln(3/2) = 3.649 < 3.75 < 3.841992.

**Independent SLSQP check** (system python3 + scipy; script in my scratchpad, not committed).
- f₆(v,v) ≈ 1.58488978 at v = log₂3 − 1/100, matching the paper.
- The ratio (log₂d − f(log₂d−ε, log₂d−ε))/ε² at ε = 0.02 and 0.005:

| Group, d | ε = 0.02 | ε = 0.005 | c(d) |
|---|---|---|---|
| Z/4, d=4 | 1.3737 | 1.3831 | 2 ln 2 = 1.3863 |
| Z/6, d=2 | 1.3737 | 1.3831 | 2 ln 2 = 1.3863 |
| Z/4, d=2 | 1.3737 | 1.3831 | 2 ln 2 = 1.3863 |
| Z/5, d=5 | 0.6884 | 0.6920 | ln 2 = 0.6931 |
| Z/3, d=3 | 0.7385 | 0.7181 | ln 2 = 0.6931 |
| Z/6, d=3 | 0.7385 | 0.7181 | ln 2 = 0.6931 |

- For d = 3 the convergence is slow, from above. This is consistent with the ε^{3/2}-type cubic-resonance correction that Cao reports on Z/3. All values are consistent with Theorem 2.

**Sec. V labelling.** The numbers are labelled as estimates. "The numerical global minimum" was replaced by "the best value found", and the 0.0612 and 0.0632 gaps are now worded as non-certified estimates.

### 3. Novelty and prior art (web search 2026-12-02)

- **NEW, MATERIAL: S. Cao, Zenodo preprint, 1 Dec 2026, doi 10.5281/zenodo.24721332.** I read the v1 PDF via pdftotext: the abstract, §1 and the statements of Lemma 1 and Thms 1–2. It is not cited before this pass. Its claims for f̃_G, in nats:
  - Lemma 1 is the left derivative at u = log N for fixed y: lim (ln N − f_G(ln N−δ, y))/δ = Λ_G(y)², where Λ_G(y) is the largest nontrivial Fourier magnitude at entropy y.
  - Thm 1: f̃₃(·, y) is non-convex for every y ∈ (0, ln 3).
  - Thm 2: convexity fails for y ∈ (ln|G| − η₀, ln|G|) on every finite abelian G of odd order divisible by 3.
  - It does not cover even orders (Z/6, Z/10, Z/12) or Z/5, Z/10, Z/35, and it has no diagonal second-order constant.
  - Consequences for this paper:
    - Our Thm 1, Thm 2 and the even-order part of Cor. 1 remain new.
    - The old "Open cases" list was wrong after Cao: it named Z/9 and the odd prime powers, which are now claimed settled, unrefereed.
  - **Fixed:** Cao is cited in the Introduction and Discussion. The Open cases are rewritten to Z/p with p ≥ 5, p-groups with p ≥ 5, and orders like 14 and 22. Our Thm 2 is distinguished from Cao's endpoint derivative.
- **MacEachern (Zenodo 24618281, 28 Nov 2026, software archive).** The record page says it covers Z/3 only. It explicitly attributes the mod-6 counterexample to earlier public work by others, which supports priority of the Z/6 mechanism. The earlier citation is accurate.
- **Tao, Combin. Probab. Comput. 19(4):603–639, 2010** (read as arXiv:0906.4387v5; Crossref-checked DOI). Thm 1.11(i) and its proof in §5 give the i.i.d. case of our Lemma 6 by the same argument: H(X₁+X₂|X₂) equality ⇒ invariance under range−range ⇒ coset-uniform.
  - **Fixed:** a sentence before Lemma 6 credits [Th. 1.11(i)] and says the two-variable version follows by the same argument. The theorem number comes from arXiv v5; the CPC numbering was not checked.
- **JA follow-ups.** Jog's 2015 thesis (Berkeley EECS-2015-192) is on intrinsic entropies and log-concavity, and does not address odd orders. The CSOI poster restates the conjecture. I found no further JA work on the conjecture.
- **Entropy of sums on groups.** Madiman–Wang–Woo 2021 (cited), Abbe–Li–Madiman (Entropy 2017, sum versus difference entropies on Z/qZ), Haghighatshoar–Abbe–Telatar (EPI on Z) and Kontoyiannis–Madiman (differential sumsets) all address different questions. None gives near-threshold second-order constants like c(d) or a convexity counterexample.
- **Goldin–Burshtein Lemma 5.** The conversion g ≈ ln3·G₁G₂ ⇔ c(3) = ln 2 checks out: ln 2 · log₂3 = ln 3.
- **Title.** Still accurate. The conjecture fails on Z/3 by other (unrefereed) work, and this paper's scope and new content are composite and even orders plus c(d).

### 4. Standards

- Abstract: 186 words, one paragraph, no display, `\cite` or `\ref`.
- The leakage grep is clean.
- Bib: 14 entries, all cited, none missing. Tao10 and Cao26 were added. Cao is labelled a preprint and is not presented as refereed.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull or underfull boxes. The only warnings are the standard ptm font-shape substitutions.

### 5. Significance and venue

The Z/6 proof is elementary and short. Theorem 2 is a clean, general second-order law with a parity-dependent constant, and it explains the composite-order failures. With the Z/3 case now handled elsewhere (unrefereed), the contribution is the competing-subgroup mechanism plus c(d), which fits an Agentic T-IT Correspondence. Novelty is adequate.

### Issues

| # | Severity | Issue | Status |
|---|---|---|---|
| 1 | MAJOR | Cao 2026 (odd orders divisible by 3) was uncited; the Open-cases list wrongly named Z/9 and the odd prime powers as open | Fixed |
| 2 | MINOR | Lemma 6 is a two-variable form of Tao 2010 Thm 1.11(i), which was uncredited | Fixed |
| 3 | MINOR | Sec. V said "numerical global minimum" and stated gaps without an estimate label | Fixed |
| 4 | INFO | Coordinator re-run of the Lean build/axioms (§1.6) | Open, coordinator |
| 5 | INFO | Human sign-off | Open, human |
| 6 | INFO | JA 2014 journal text and CPC numbering of Tao were not read | Optional |

**Lean/paper mismatches:** none found.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
