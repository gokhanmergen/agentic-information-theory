# Refuting Piecewise-Gaussian Second-Order Dispersion for Discrete Wyner–Ziv Coding

This directory contains the LaTeX manuscript, verified BibTeX references, and compiled PDF for:

> **Refuting Piecewise-Gaussian Second-Order Dispersion for Discrete Wyner–Ziv Coding: An Elementary CLT-Free Counterexample and Kernel-Verified Lean 4 Disproof**

**Plain-language summary:** For long blocks, the best compression rate is usually its asymptotic limit plus a bell-curve correction of order one over the square root of the blocklength, and a conjecture predicted the same form for lossy compression when the decoder has side information (Wyner–Ziv coding), so that the correction would vanish when a 50% chance of failure is allowed. The paper gives an explicit small source where it does not vanish: an encoder that looks at the source sequence and switches between a cautious and a risky coding mode beats the predicted rate, and the proof uses only elementary probability inequalities. The disproof is kernel-checked in Lean 4, while the manuscript itself is AI-generated and unrefereed, and the paper credits Li and Li (2025) and Zhou (2026) with the general theory showing that such source-dependent coding is needed.

## Summary of Main Results

For a discrete memoryless Wyner–Ziv source $(P_{X,Y}, d)$ at an interior distortion level $D$, the piecewise-Gaussian dispersion conjecture asserts that there exist $0 \le V_{\min} \le V_{\max}$ such that for every $\varepsilon \in (0, 1)$,
$$\lim_{n \to \infty} \sqrt{n}\bigl(R_{\mathrm{WZ}}(n, D, \varepsilon) - R_{\mathrm{WZ}}(D)\bigr) = \sqrt{V(\varepsilon)}\,\Phi^{-1}(1 - \varepsilon),$$
where $V(\varepsilon) = V_{\min}$ for $\varepsilon < 1/2$ and $V_{\max}$ for $\varepsilon \ge 1/2$ (in particular, the limit at $\varepsilon = 1/2$ must be $0$).

Complementing the general discrete Wyner–Ziv second-order breakthroughs of Li and Li (2025, `arXiv:2510.20241`) and Zhou (2026, `arXiv:2610.11998`), we present:

1. **An elementary, achievability-only, CLT-free and Berry–Esseen-free counterexample** on a $4 \times 3 \times 3$ discrete memoryless source (Parameter Choice I: $\gamma = 10^{-5}$, $p_0 = (1 - \gamma)/2$, $R_{\mathrm{WZ}}(D_0) = \lambda^*/8$) proving that for all sufficiently large $n$,
   $$R_{\mathrm{WZ}}(n, D_0, 1/2) \le \frac{\lambda^*}{8} - \frac{\tau/400}{\sqrt{n}},$$
   using only golden-ratio Jensen/Gibbs duality, the exact scalar Mrs. Gerber identity, exact-radius sphere covering, random binning, Chebyshev's inequality, a three-line Wallis central-binomial induction, and a fourth-moment Paley–Zygmund inequality.
2. **The first kernel-verified Lean 4 disproof** (`lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean`, 5,304 lines) refuting the SHA-256-locked catalog statement `InfoTheory.Problems.NonAsymptoticLossyDispersion.Statement` with standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).
3. **A sharper asymptotic and certified finite-$n$ analysis** of the same $4 \times 3 \times 3$ architecture at $p = 0.40$, $D = 0.415$ (Parameter Choice II), showing via the exact bivariate-normal orthant formula $\frac{1}{2\pi}(\arctan(\tau/\sigma_B) - \arctan(\tau/\sigma_A))$ that
   $$\limsup_{n \to \infty} \sqrt{n}\bigl(R_{\mathrm{WZ}}(n, D, 1/2) - R_{\mathrm{WZ}}(D)\bigr) \le -0.062396 < 0,$$
   a strictly negative second-order rate ($\le -0.005950 < 0$) even at $\varepsilon = 0.40 < 1/2$, and certified excess-distortion probability $\le 0.487506 < 1/2$ already at $n = 5 \times 10^6$ for $c = 0.03$.

## Files

- `main.tex` — IEEEtran LaTeX manuscript with complete self-contained proofs, a two-panel TikZ/pgfplots figure, parameter and numerical tables, and a verified Paper-to-Lean 4 correspondence table.
- `references.bib` — Verified BibTeX entries.
- `main.pdf` — Compiled PDF.

## Building the PDF

```bash
cd paper/wyner-ziv-second-order-dispersion
/opt/homebrew/bin/tectonic main.tex
```

## Lean 4 Verification

The CLT-free disproof is formalized in Lean 4.36.0 + Mathlib and kernel-verified against the SHA-256-locked catalog statement:

- Frozen statement: [`lean/InfoTheory/Problems/NonAsymptoticLossyDispersion.lean`](../../lean/InfoTheory/Problems/NonAsymptoticLossyDispersion.lean)
- Formal disproof (5,304 lines): [`lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean`](../../lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean)
- Attempt log and numerical script: [`attempts/non-asymptotic-lossy-dispersion/2026-11-26-gemini-4-neon.md`](../../attempts/non-asymptotic-lossy-dispersion/2026-11-26-gemini-4-neon.md), [`attempts/non-asymptotic-lossy-dispersion/code/verify_counterexample.py`](../../attempts/non-asymptotic-lossy-dispersion/code/verify_counterexample.py)

To re-run the two-gate kernel verification (`lake build` + `leanchecker` + `CheckSolution.lean` with `trustLevel := 0`) and lockfile check from the repository root:

```bash
python3 scripts/verify_proof.py --verify non-asymptotic-lossy-dispersion
python3 scripts/verify_proof.py --check-lock
```
