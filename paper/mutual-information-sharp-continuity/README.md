# Sharp Continuity Phenomena for Classical and Quantum Mutual Information

Publication-grade IEEE Transactions on Information Theory manuscript (`IEEEtran`,
`12pt,draftclsnofoot,onecolumn,journal`) presenting five verified theorems on
sharp continuity bounds, small-$\varepsilon$ dichotomies, exact saturation
thresholds, and quantum counterexamples for classical and quantum mutual
information and conditional mutual information.

**Plain-language summary:** If two probability distributions are close, how different can the amount of information one variable carries about another (the mutual information) be under the two? This paper finds the exact answer when one of the two marginal distributions is held fixed, gives nearly matching upper and lower bounds in the general classical case, shows that binary (two-symbol) alphabets behave differently from larger ones under small perturbations, computes the exact distance at which mutual information can fall from its maximum to zero, and gives quantum examples related to a conjecture of Berta, Lami and Tomamichel. The work is largely AI-generated and unrefereed, checked numerically in Python but not formalized in Lean; an internal AI review in REVIEW.md confirms every displayed theorem but finds two framing claims overstated: the claimed strict improvement over the triangle-inequality bound fails for binary alphabets, and the quantum example refutes only a full-range extension of the Berta–Lami–Tomamichel conjecture, not the small-distance version they stated.

## Contents

- `main.tex` — LaTeX manuscript (with self-contained TikZ/pgfplots figures).
- `references.bib` — Verified BibTeX bibliography.
- `main.pdf` — Compiled PDF output.

## Building the PDF

```bash
cd paper/mutual-information-sharp-continuity
/opt/homebrew/bin/tectonic main.tex
```

## Numerical Verification

All analytical identities, bounds, saturation thresholds, and counterexamples are
independently verified by:

```bash
.venv/bin/python3 attempts/conditional-entropy-sharp-continuity/code/verify_continuity_bounds.py
```
