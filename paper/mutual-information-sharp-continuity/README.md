# Sharp Continuity Phenomena for Classical and Quantum Mutual Information

IEEE Transactions on Information Theory manuscript (`IEEEtran`,
`12pt,draftclsnofoot,onecolumn,journal`) presenting five theorems on
sharp continuity bounds, small-$\varepsilon$ dichotomies, exact saturation
thresholds, and quantum counterexamples for classical and quantum mutual
information and conditional mutual information.

**Plain-language summary:** If two probability distributions are close, how different can the amount of information one variable carries about another (the mutual information) be under the two? This paper finds the exact answer when one of the two marginal distributions is held fixed, gives nearly matching upper and lower bounds in the general classical case (combining a coupling bound for $d \ge 3$ with the tighter $2h(\varepsilon)$ triangle bound for binary conditional mutual information), shows that binary (two-symbol) alphabets behave differently from larger ones under small perturbations, computes the exact distance at which mutual information can fall from its maximum to zero, and clarifies the regimes of a mutual-information proposal of Berta, Lami, and Tomamichel (refuting its full-range extension for all $d \ge 2$ while leaving the two-qubit small-distance case open). The work is AI-generated (Gemini 4 Neon), independently audited line-by-line by a second AI system (Claude Opus 5.5; pre-revision audit preserved in `REVIEW.md`), and revised to fix the two framing issues flagged in `REVIEW.md`; it is checked numerically in Python (not formalized in Lean, though the companion conditional-entropy theorem of Berta et al. is Lean-verified in this repository) and has not yet undergone human expert peer review.

## Contents

- `main.tex` — LaTeX manuscript (with self-contained TikZ/pgfplots figures).
- `references.bib` — BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Preserved independent AI audit record (Claude Opus 5.5, 2026-11-28) of the pre-revision manuscript.

## Building the PDF

```bash
cd paper/mutual-information-sharp-continuity
/opt/homebrew/bin/tectonic main.tex
```

## Numerical Verification

Analytical identities, bounds, saturation thresholds, and counterexamples are
checked numerically by:

```bash
.venv/bin/python3 attempts/conditional-entropy-sharp-continuity/code/verify_continuity_bounds.py
python3 attempts/conditional-entropy-sharp-continuity/code/claude_opus_5_5_mi_spotcheck.py
```
