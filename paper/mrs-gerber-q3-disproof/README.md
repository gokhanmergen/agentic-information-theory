# A Counterexample to Convexity in a Cyclic-Group Generalization of Mrs. Gerber's Lemma (q = 3)

This directory contains the full paper and a short note disproving the
cyclic-group generalization of Mrs. Gerber's Lemma at q = 3, the smallest
case. The conjecture (Jog-Anantharam's Conjecture 1, cyclic case) claims
u |-> f_q(u, v) is convex for every q >= 2; here f_3 is shown non-convex
at v = 1.1514, with a Jensen gap of +5.0098470007e-05 bits (cleaner form
+2.8404774127e-05 bits).

## Relation to the q = 6 disproof

The problem was already resolved in the catalog by an independent disproof
at q = 6 (`attempts/mrs-gerber-general/2026-11-27-gemini-4-neon.md`:
elementary, computer-free, kernel-verified in Lean). This paper is not
that resolution and does not claim to be. Its contribution is the q = 3
case, which the q = 6 proof does not cover: Z/3Z has no nontrivial
subgroups, so the subgroup mechanism cannot operate there, and q = 3 is
the first odd prime-power case, which the q = 6 paper leaves open. The
q = 3 case also refutes the natural surviving refinement, convexity for
prime-power q. A note to this effect was added to the Introduction of both
documents on 29 November 2026.

## Main results

1. **Theorem (q = 3 disproof, on paper).** At v = 1.1514, with
   u1 = 1.4920, u-bar = 1.55690432, u2 = 1.5848, lambda = 0.3006,
   f3(u-bar, v) exceeds the chord by +5.0098470007e-05 bits. The proof is
   analytic except for one validated-enclosure step (Appendix C): a KKT
   classification of the two-angle Fourier problem plus a validated
   enclosure (1378 cells per point) ruling out interior critical points.
   The displayed decimals are 50-digit evaluations of explicit entropy
   expressions.
2. **Lean formalisation (partial).** The upper-bound half of the disproof
   and the full KKT classification are proved in Lean 4.36.0 / Mathlib
   v4.36.0, sorry-free with standard axioms only. The kappa-bound
   assembly is not finished (three pieces open: the uniform tail bound,
   the exact-kappa ratio transfer, and the Q curve); there is no Lean
   `disproof : ~ Statement` for q = 3, and none is claimed. See Section 7
   of the full paper and the attempt file for the exact status.

## Files

- `main.tex`: full paper (22 pages when compiled).
- `note.tex`: short note (10 pages when compiled).
- `main.pdf`, `note.pdf`: compiled PDFs (compile with pdflatex or
  tectonic; the .tex files are the source of truth).
- `review-response/`: the external review of the paper draft (2026-11-28)
  and the integration log recording every fix it prompted, including two
  load-bearing gaps that were closed with new proved lemmas (the entropy
  floors and the phase-domain reduction).

## Build

```bash
cd paper/mrs-gerber-q3-disproof
pdflatex main.tex && pdflatex main.tex
pdflatex note.tex && pdflatex note.tex
```

## Reproducing the enclosure

The enclosure code and certificates live with the attempt file under
`attempts/mrs-gerber-general/code/`: scripts in `tools/`, certificate
JSONs in `results/cycle4/`. From that directory:

```bash
python3 tools/branchB_joint_verify.py          # sampled-cell check
python3 tools/branchB_joint_enclosure.py all   # full enclosure (~20 s)
python3 tools/branchB_joint_enclosure_cleaner.py
```

The verify script should print `ALL INSIDE` (183/183). The exact inputs
and the reported bounds are in Appendix C of the full paper.
