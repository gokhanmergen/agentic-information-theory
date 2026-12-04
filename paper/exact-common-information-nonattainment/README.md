# Finite-Blocklength Non-Attainment of Exact Common Information

This directory contains the LaTeX manuscript, BibTeX references, and compiled PDF for:

> **Exact Common Information Is Not Attained at Any Finite Blocklength: An Erasure-Source Counterexample**

**Plain-language summary:** Two parties who cannot communicate but share random bits want to produce pairs of correlated outcomes with an exactly prescribed joint distribution. The paper asks whether the minimum amount of shared randomness per pair is achieved by working on blocks of some fixed finite length, or is only approached as blocks grow longer. For the symmetric binary erasure source with erasure probability 3/4, every finite block length is strictly worse than the limit. The excess per pair is at most of order log(n)/n for blocks of length n. These results are proved in Lean 4. Remarks that are not formally verified extend the result to every erasure probability strictly between 1/2 and 1. They also show, by a short argument from known values, that the total excess at every block length is at least a fixed positive number of bits. The work was carried out by AI agents under human direction and cross-checked by independent AI referees.

## Main results (all for SBES(3/4), Lean-verified)

Let $G_1(X;Y)=\min_{X-W-Y}H(W)$ and $G(X;Y)=\inf_{n\ge1}\frac1n G_1(X^n;Y^n)$ (Kumar–Li–El Gamal 2014).

1. **Theorem 1:** $\frac1n G_1(X^n;Y^n) > h(3/4)$ for every $n \ge 1$ (Pinsker-stability argument).
2. **Theorem 2:** for $n\ge1$, $\delta\in(0,1/2]$: $\frac1n G_1(X^n;Y^n) \le h(3/4) + 2\delta + \frac{\log_2(n+1)+1+\log_2(12(2n+1)(n+1)/\delta^2)}{n} + 2(7/8)^n$ (elementary shell covering).
3. **Corollary 1:** $G \le h(3/4) < \frac1n G_1(X^n;Y^n)$ for all $n\ge1$, so the infimum defining $G$ is attained at no finite blocklength.

The remarks are not formally verified. They cover general $e\in(1/2,1)$, the chain inequality $G_1(X^n;Y^n)\ge G_1(X;Y)+(n-1)C_W(X;Y)$, which gives total excess at least $\min\{1-h(e),1-e\}$, and the $(5\log_2 n+10)/n$ rate form.

## Files

- `main.tex`: IEEEtran manuscript (note length, about 10 pages).
- `references.bib`: BibTeX references.
- `main.pdf`: compiled PDF.
- `REVIEW.md`: review log, including the paper-to-Lean gate map.

## Building the PDF

```bash
cd paper/exact-common-information-nonattainment
tectonic -X compile main.tex
```

## Lean 4 Verification

- Frozen statement: [`lean/InfoTheory/Problems/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Problems/CommonInformationExactVsWyner.lean)
- Formal disproof and all paper lemmas at $e=3/4$: [`lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean)
- Attempt log: [`attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md`](../../attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md)

```bash
python3 scripts/verify_proof.py --verify common-information-exact-vs-wyner
```
