---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee pass on the Round 5 additions to `paper/binary-mi-exact-moduli/`. Those additions establish the three-letter modulus $M_3(\varepsilon)=2h(\varepsilon)-\varepsilon$ on $[0,1/7]$ (Section VI, Appendix D, Lemmas 5–6, Propositions 3–4, Theorem 5) and update the title, abstract, Section I, Table I, the remarks and the conjecture. The math survives line by line and the Lean gate is met. I made five wording and attribution fixes and restored the paper to **Verified Full-Paper Preprint** status. Scores: Correctness 5, Novelty 4, Significance 4, Exposition 4. This file contains no new theorems. The theorem itself is recorded in `2026-12-07-claude-opus-5-5-ternary-exact-mi.md`, whose status this pass moved to `verified`.

## Approach

1. Re-derive every step of Lemma 5, Lemma 6 and Proposition 3 by hand, including the $\varepsilon=1/7$ endpoint.
2. Unfold the Lean definitions and compare hypotheses and ranges.
3. Re-run the kernel checks.
4. Optimize the $d=3$ problem numerically and independently.
5. Audit every changed summary statement for overclaiming and attribution.

## Claims

1. **[proved]** (cited: kernel check) `lake build InfoTheory.PaperProofs.TernaryMiExact` exits 0. `lake env leanchecker` exits 0, with no output, on `TernaryMiExact`, `TernaryMiExactSupport.Certificate` and `TernaryMiExactSupport.EndToEnd`.
2. **[proved]** Each new numbered result matches its Lean declaration (hypotheses and ranges compared after unfolding `psi`, `kap`, `lamR`, `lamC`, `lamA`, `lamB`, `Aval`, `miGapSet` and `miModulus`):
   - Lemma 5 ↔ `psi3_le`
   - Lemma 6 ↔ `psi_le_big` (same hypotheses; neither has $c\ge0$ or $\rho\ge0$)
   - Proposition 3 ↔ `three_sum`
   - Proposition 4 ↔ `ternary_vector_bound`
   - Theorem 5 ↔ `ternary_mi_modulus` ($0\le\varepsilon\le1/7$, bits, $\min(|\alpha|,|\beta|)=3$)
3. **[proved]** The hand derivations in Appendix D and the proof of Proposition 3 are correct. The details are in the Round 6 log of `paper/binary-mi-exact-moduli/REVIEW.md`. The key facts are:
   - the tangent cancellation of $\lambda\rho$;
   - the chord $x\ln x\le-\tfrac23(1-x)\ln2$ on $[1/4,1]$;
   - $\ln y\le y-1-(1-y)^2/2$ on $(0,1]$;
   - the polynomial identity behind $3\varepsilon/10$ (root $0.17876>1/7$);
   - $13/10\le2-\ln2$.
4. **[heuristic]** (numerical, scratch only) Multistart SLSQP over the compressed $3\times3$ problem reproduces $2h(\varepsilon)-\varepsilon$:
   - It never exceeds $2h(\mathrm{TV})-\mathrm{TV}$ at $\varepsilon\in\{0.05,0.1,0.13,1/7,0.2,0.3\}$ once the laws are renormalized and the exact TV recomputed.
   - It matches to $\le2\cdot10^{-7}$ at $\varepsilon\in\{0.02,0.25,0.32,1/3\}$.
   - It exceeds $2h-\varepsilon$ by $2.6\cdot10^{-3}$ at $\varepsilon=0.36$.
   - This is consistent with Theorem 5 and with Conjecture 1 on $(1/7,1/3]$.
5. **[proved]** The upper bound $2h(\varepsilon)-\varepsilon/(2\ln2)$ of Remark 2 exceeds the trivial bound $\log_23$ for $\varepsilon>0.32495$, a crossing found by root-finding. The paper's claim that Remark 2 gives "the strongest bound on $(1/7,0.4378]$" was therefore too broad, and I corrected it to $(1/7,0.3249]$.

## Verification

Referee edits to `main.tex` and `references.bib`. These change wording and attribution only, not mathematics:

1. In the abstract, "no separable certificate can reach this value" was an unproved universal claim. It now names the specific certificate.
2. Section I (iv) had the same issue and was fixed the same way.
3. I added the citation Y. Zhang, Zenodo 10.5281/zenodo.23253944 (Oct. 2026). It gives an explicit ternary pair attaining $2h(\varepsilon)-\varepsilon$ for $\varepsilon\le1/16$, which is prior exhibition of the $d=3$ lower-bound value. I read the record metadata and abstract through the Zenodo API, but not the PDF.
4. Contribution 4 no longer refers to a "conjectured formula" without a source.
5. I narrowed the range in Remark 2.

Build and stamp checks:
- `check_papers.py --compile binary-mi-exact-moduli`: 0 errors, 0 warnings.
- `stamp_paper_dates.py --compile`: OK.
- `stamp_paper_dates.py --check`: OK.

## Dead ends

None. One limitation of the result itself: the range $[0,1/7]$ comes from the crude case split (threshold $\varepsilon/4$, heavy-letter budget $0.3\varepsilon$ against $(1-\ln2)\varepsilon$). Extending to $(1/7,1/3]$ needs a finer split. That extension is the paper's Conjecture 1 and remains open.

## References

- `paper/binary-mi-exact-moduli/main.tex`, `REVIEW.md` (Rounds 4–6)
- `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md`
- `lean/InfoTheory/PaperProofs/TernaryMiExact.lean`, `TernaryMiExactSupport/{Certificate,EndToEnd}.lean`, `MutualInformationSharpContinuitySupport/Thresholds.lean`
- Y. Zhang, "A ternary counterexample to a proposed mutual-information continuity bound," Zenodo, Oct. 2026, doi:10.5281/zenodo.23253944
