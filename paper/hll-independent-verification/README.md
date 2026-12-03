# An Independent Certificate for the One-Letter Bound in the Huang–Liu–Liu Counterexample to Marton's Inner Bound

**Plain-language summary:** Huang, Liu and Liu recently claimed (in a preprint not yet peer reviewed) that Marton's inner bound, the best known general coding scheme for sending information from one transmitter to two receivers, does not achieve the capacity of every broadcast channel. Their counterexample depends on a delicate computer-assisted bound on a non-concave optimization problem, where the claimed gain is only a few millionths of a nat. This note re-does that computation independently with rigorous interval arithmetic and code that shares nothing with the original, sharpens the bound, and re-checks the remaining steps of their argument, finding no error. It is an AI-generated technical note produced under human direction: the checks are computer-assisted rather than formally proved in Lean, and the code has not yet been independently audited.

Code and outputs live under `attempts/marton-inner-bound-tightness/` (directories `code/independent-cert` and `code/lifting`).

## Building the PDF

```bash
cd paper/hll-independent-verification
tectonic -X compile main.tex
```
