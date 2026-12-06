# Sharp Continuity Phenomena for Classical and Quantum Mutual Information

Manuscript in *Transactions on Information Theory* format (`IEEEtran`,
`12pt,draftclsnofoot,onecolumn,journal`) presenting five theorems, a proposition, a
corollary, and a stability reduction lemma on sharp continuity bounds, small-$\varepsilon$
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
Theory*-quality standards; status: t-it-ready (every theorem, corollary and lemma is Lean-verified; Proposition 1 and Table II are certified by exact/interval computation; fresh-context referee pass completed 2026-12-03; see `REVIEW.md`).

## Contents

- `main.tex` — Standalone LaTeX manuscript (`IEEEtran` format) (with self-contained TikZ/pgfplots figures).
- `references.bib` — IEEE-formatted BibTeX bibliography.
- `main.pdf` — Compiled PDF output.
- `REVIEW.md` — Editorial review record (all rounds, including the paper-to-Lean table and the fresh-context referee pass) with structured YAML frontmatter.

## Verification status

Every theorem, corollary and lemma is kernel-checked in Lean 4
(`lean/InfoTheory/PaperProofs/MutualInformationSharpContinuity.lean` and its support modules):
Theorems 1–3, Corollary 1, Lemma 1 (both parts), Theorem 4 (all three parts, including the
quantum threshold (eps-qmi) with the modulus defined over all finite dimensions) and Theorem 5
(both parts). Proposition 1 and Table II are certified by
`attempts/conditional-entropy-sharp-continuity/code/certify_prop1_qcmi.py` (exact arithmetic in
Q(sqrt 5) plus mpmath interval arithmetic). Remarks, figures and the Section VI numerics are
labelled as not formally verified.

## Building the PDF

```bash
cd paper/mutual-information-sharp-continuity
/opt/homebrew/bin/tectonic -X compile main.tex
```
