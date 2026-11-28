# Sharp Continuity Phenomena for Classical and Quantum Mutual Information

Publication-grade IEEE Transactions on Information Theory manuscript (`IEEEtran`,
`12pt,draftclsnofoot,onecolumn,journal`) presenting five verified theorems on
sharp continuity bounds, small-$\varepsilon$ dichotomies, exact saturation
thresholds, and quantum counterexamples for classical and quantum mutual
information and conditional mutual information.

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
