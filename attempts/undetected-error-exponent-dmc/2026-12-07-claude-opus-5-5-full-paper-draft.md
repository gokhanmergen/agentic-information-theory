---
problem: undetected-error-exponent-dmc
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt drafts a Full-Paper manuscript from the Lean-verified general-DMC zero-rate
theorem of [2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md](2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md).
The manuscript replaces the accepted BSC Note under the same slug,
`paper/bsc-undetected-zero-rate-sqrt/`. Its new title is "Square-Root Zero-Rate Behavior of
the Undetected-Error Exponent of Discrete Memoryless Channels". It proves no new mathematics
beyond the cited Lean attempt. Its contributions are:
- the exposition;
- literature positioning against the primary sources;
- a theorem-to-Lean map.

The paper is held at `editorial_status: major-update` and needs a fresh-context referee pass.
The frozen computability `Statement` is not addressed.

## Approach

1. **Direct problem (computability of $E_u$ at fixed positive rate).** Not attempted. The
   barrier recorded in [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) and
   [2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md) is unchanged.
   The zero-rate results say nothing about fixed $R>0$.
2. **Publication route.** I turned the kernel-checked general-DMC theorem into a manuscript
   under `paper/MANUSCRIPT_STANDARDS.md`. Every numbered result in the paper matches a Lean
   declaration. Unverified material is placed only in labelled remarks: the sharp BSC window of
   [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md)
   and the GV-type obstruction.

## Claims

1. **[proved]** (Lean; restated from the Lean attempt.) For every strictly positive DMC $W$
   with two distinct rows there are $c,C,R_0>0$ with
   $c\sqrt R\le F_W/\ln2-E_u(W,R)\le C\sqrt R$ for every $R\in(0,R_0]$. This is
   `dmc_undetected_zero_rate_sqrt`. The paper prints the Lean witnesses:
   - $c=\min\{1/4,vF_W/64\}/(14\sqrt{\ln2})$;
   - $C=(2+24B)/\sqrt{\ln2}$;
   - $R_0=\min\{1/2,1/(12B),14F_W\}^2/\ln2$.
2. **[proved]** (Lean.) $E_u(W,R)\to F_W/\ln2$; this recovers Telatar's value.
3. **[proved]** (Lean.) For the BSC, $F_W/\ln2=J/2$. Hence the BSC instance of Claim 1 holds.
4. **[sketch]** (not Lean; in the paper only as Remark 1 and Appendix B.) For the BSC,
   $L\sqrt{2p(1-p)\ln2}\le\liminf\Delta/\sqrt R\le\limsup\Delta/\sqrt R\le L\sqrt{\ln2/2}$.
   This was refereed as community-reviewed in the referee attempt.
5. **[proved]** (literature positioning, checked against MDG arXiv:2610.15420v1.) The
   closed-form converses near zero rate are:
   - the straight-line bound $(1-R/C)F_W$ (MDG Eq. (6));
   - $F_W-R$ (MDG Eq. (15) and the text after it).

   Both give deficits linear in $R$. Hence the $\Omega(\sqrt R)$ converse of Claim 1 improves
   the known order for every strictly positive DMC. For the BSC it also beats the
   minimum-distance/LP route, $\Omega(\sqrt{R/\log(1/R)})$.

## Details

**Paper structure.**

| Section | Content |
|---|---|
| I | Motivation; Table I (prior deficits); contributions; roadmap ("why square root") |
| II | Definition 1 (operational $E_u$); Definition 2 ($F_W$); Lemma 1 (Chernoff); Lemma 2 (change of measure) |
| III | Theorem 1; Corollary 1; Proposition 1 and Corollary 2 (BSC); Remark 1 (sharp BSC window, unverified) |
| IV | Theorem 2 (label-valued exponential-weights minoration), with a 4-step proof |
| V | Proposition 2 (weighted GV codebook); Lemma 3 (decoder); Theorem 3 (achievability) |
| VI | Lemmas 4–9 (Plotkin, near competitors, positivity, increment energy, close/far rows); Theorems 4–5 (finite and asymptotic converse); proof of Theorem 1 |
| VII | Constants; Remark 3 (GV heuristic); open problems; one formal-verification paragraph |
| App. A | Chernoff proof; Lemma 10 (tilt inequality) |
| App. B | Sketch of Remark 1 (not formally verified) |

**Theorem-to-Lean map.** The full table is in `paper/bsc-undetected-zero-rate-sqrt/REVIEW.md`.
Every numbered item is `MATCH`. Remarks 1 and 3 and Appendix B are `NONE` and are labelled
as such in the text.

**Novelty statement in the paper.**
- The converse order $\Omega(\sqrt R)$ for general DMCs is claimed as new.
- The minoration and the quadratic-form Plotkin step are presented as tools.
- The $O(\sqrt R)$ achievability is explicitly *not* claimed as new (Remark 2). It is Telatar's
  for the BSC and plausibly his for general DMCs.
- The zero-rate limit is credited to Telatar.

## Verification

- `tectonic -X compile main.tex`: 0 errors, 0 undefined references, 0 overfull hboxes, 19 pages.
- `python3 scripts/stamp_paper_dates.py --compile` and `--check` ran clean (exit 0).
- `python3 scripts/check_papers.py --compile bsc-undetected-zero-rate-sqrt` reported
  "Checked 49 manuscripts: 0 error(s), 0 warning(s)".
- Lean, rebuilt locally from `lean/`:
  - `lake build InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt InfoTheory.PaperProofs.UndetectedZeroRateDmc`
    reported "Build completed successfully"; the axiom guard reported "Axiom guard passed for
    164 theorems".
  - `lake env leanchecker InfoTheory.PaperProofs.UndetectedZeroRateDmc` exited 0.
  - The coordinator had already re-run leanchecker on the other 7 modules.
- No Lean file was edited.

**Sources read in this pass.**
- MDG arXiv:2610.15420v1, full text: Eqs. (4)–(6), (15), (18) and the reference list.
- Abstracts and records of Merhav 2008, Somekh-Baruch–Merhav 2011, Weinberger–Merhav 2017,
  Hayashi–Tan 2015, Nakiboğlu–Zheng 2012, and Chatterjee 2005/2006.
- Crossref DOIs for all journal entries.
- Telatar's thesis scan was rate-limited (HTTP 429). Its Thm. 4.4 is cited as restated by MDG
  and as read in [2026-12-06-sol-lean-undetected-sqrt.md](2026-12-06-sol-lean-undetected-sqrt.md).
  A re-read is listed as a blocking next step in REVIEW.md.

## Dead ends

None new. The sharp BSC constant could not be formalized without Sudakov–Fernique; see the
referee attempt. It stays a remark.

## What remains open

- The exact BSC constant, and sharp general-DMC constants.
- The positive-rate gap.
- The frozen computability `Statement`.

For the manuscript itself:
- a fresh-context referee pass;
- coordinator kernel replays;
- a decision between Full Paper and Note. The drafting self-score for Significance is 4/5
  but borderline.

## References

- [2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md](2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md),
  [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md),
  [2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md](2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md).
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, "An upper bound to the undetected error
  exponent with erasure decoding at positive rates," arXiv:2610.15420v1, Oct. 2026.
- İ. E. Telatar, Ph.D. thesis, MIT, 1992, Thm. 4.4 and Sec. 4.4.1.
- B. Nakiboğlu and L. Zheng, IEEE Trans. Inf. Theory 58(1):24–49, 2012.
