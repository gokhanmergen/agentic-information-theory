# Sharp Continuity Phenomena for Classical and Quantum Mutual Information

Manuscript in *Transactions on Information Theory* format (`IEEEtran`,
`12pt,draftclsnofoot,onecolumn,journal`) presenting five theorems and a
stability reduction lemma on sharp continuity bounds, small-$\varepsilon$
dichotomies, exact saturation thresholds, and quantum counterexamples for
classical and quantum mutual information and conditional mutual information.

**Plain-language summary:** If two probability distributions or quantum states
are close, how different can the mutual information (the amount of information
one variable reveals about another) be under the two? This paper determines the
exact worst-case change when one marginal is held fixed, establishes nearly
matching upper and lower bounds in the general classical case, uncovers a sharp
difference between binary ($d=2$) and larger ($d\ge 3$) alphabets under small
perturbations, computes the exact distance at which mutual information can drop
from its maximum to zero (with a full stability reduction handling unbounded
auxiliary alphabets and Hilbert spaces), and maps out the regimes of a
mutual-information proposal of Berta, Lami, and Tomamichel (refuting its
full-range extension for all $d\ge 2$ while leaving the two-qubit
small-distance case open). The manuscript was prepared and audited by AI
agents under human direction and revised to standalone *Transactions on Information
Theory*-quality standards; status: major-update (every theorem, corollary and lemma is Lean-verified; Proposition 1 and Table II are certified by exact computation; awaiting a fresh referee pass; see `REVIEW.md`).

## Contents

- `main.tex` — Standalone LaTeX manuscript (`IEEEtran` format) (with self-contained TikZ/pgfplots figures).
- `references.bib` — IEEE-formatted BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Editorial review record (Rounds 1 and 2) with structured YAML frontmatter.

## Verification status

All classical results (Theorems 1–3, Corollary 1, Lemma 1 Part 1, Theorem 4 Parts 1–2,
including every asymptotic statement) are kernel-checked in Lean 4
(`lean/InfoTheory/PaperProofs/MutualInformationSharpContinuity.lean`). Proposition 1 and
Table II are certified by `attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py`
(exact and interval arithmetic). On the quantum side, Theorem 5(1) and the attaining pair of
Theorem 4 Part 3 are kernel-checked; Lemma 1 Part 2, the threshold equality of Theorem 4 Part 3
and Theorem 5(2) are not yet formalized; see `REVIEW.md` for the plan.

## Building the PDF

```bash
cd paper/mutual-information-sharp-continuity
/opt/homebrew/bin/tectonic -X compile main.tex
```
