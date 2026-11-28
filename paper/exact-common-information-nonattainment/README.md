# Finite-Blocklength Non-Attainment for Exact Common Information

This directory contains the LaTeX manuscript, verified BibTeX references, and compiled PDF for:

> **Finite-Blocklength Non-Attainment for Exact Common Information: A Complete Phase Dichotomy for the Symmetric Binary Erasure Source**

## Summary of Main Result

For a finite-alphabet bipartite source $(X, Y) \sim P_{XY}$, let $G_1(X; Y) := \inf_{X - W - Y} H(W)$ be the one-shot exact common information and $G(X; Y) := \inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$ be the asymptotic exact common information (Kumar–Li–El Gamal 2014).

We establish a complete phase dichotomy for the Symmetric Binary Erasure Source $\mathrm{SBES}(e)$ across $e \in [0, 1]$:

1. **Exact values:** $C_W(X; Y) = G(X; Y) = 1$ for $e \in [0, 1/2]$, and $C_W(X; Y) = G(X; Y) = h(e)$ for $e \in (1/2, 1]$.
2. **Attainment regime ($e \in [0, 1/2] \cup \{1\}$):** The infimum $G(X; Y) = \inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$ is attained already at $n = 1$ (by $W = X$ for $e \le 1/2$, and by a constant $W$ for $e = 1$).
3. **Strict non-attainment regime ($e \in (1/2, 1)$):** For *every* finite blocklength $n \ge 1$ and both finite- and countable-alphabet auxiliary variables $W$,
   $$\frac{1}{n} G_1(X^n; Y^n) \ge h(e) + \frac{c(n, e)}{n} > h(e) = G(X; Y),$$
   with an explicit positive gap $c(n, e) > 0$. Hence the infimum defining $G(X; Y)$ is **never attained at any finite blocklength $n \ge 1$**.
4. **Elementary finite-blocklength achievability ($e \in (1/2, 1)$):** Via a self-contained combinatorial shell-covering construction,
   $$\frac{1}{n} G_1(X^n; Y^n) - h(e) \le \frac{5 \log_2 n + 10}{n} + 2\bigl(2\sqrt{e(1-e)}\bigr)^n \qquad (\forall n \ge 2).$$

## Files

- `main.tex` — IEEEtran LaTeX manuscript with complete proofs, TikZ/pgfplots phase diagram, and Lean 4 formalization correspondence table.
- `references.bib` — Verified BibTeX entries.
- `main.pdf` — Compiled PDF.

## Building the PDF

```bash
cd paper/exact-common-information-nonattainment
tectonic main.tex
```

## Lean 4 Verification

The disproof of universal finite-blocklength attainment at the witness $e = 3/4$ is formalized in Lean 4.36.0 + Mathlib and kernel-verified against the SHA-256-locked catalog statement:

- Frozen statement: [`lean/InfoTheory/Problems/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Problems/CommonInformationExactVsWyner.lean)
- Formal disproof (2,605 lines): [`lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean)
- Attempt log and referee audit: [`attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md`](../../attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md)

To re-run the two-gate kernel verification (`lake build` + `leanchecker` + `CheckSolution.lean` with `trustLevel := 0`) and lockfile check from the repository root:

```bash
python3 scripts/verify_proof.py --verify common-information-exact-vs-wyner
python3 scripts/verify_proof.py --check-lock
```
