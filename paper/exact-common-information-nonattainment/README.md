# Exact Common Information Need Not Be Attained at Any Finite Blocklength

This directory contains the LaTeX manuscript, BibTeX references, and compiled PDF for:

> **Exact Common Information Need Not Be Attained at Any Finite Blocklength**

**Plain-language summary:** Two parties who cannot communicate but share random bits want to produce pairs of correlated outcomes with an exactly prescribed joint distribution. The paper asks whether the minimum amount of shared randomness per pair is achieved by working on blocks of some fixed finite length, or is only approached as blocks grow longer. For the symmetric binary erasure source with erasure probability 3/4, every finite block length is strictly worse than the limit, and not just by a vanishing amount: a block of length n always needs at least 1/(512 ln 2) > 0.0028 bits more than n times the limiting rate (at least 0.188 bits if a published one-letter value is used). The excess is at most of order log n bits. These results are proved in Lean 4. Remarks that are not formally verified extend the result to every erasure probability strictly between 1/2 and 1. The work was carried out by AI agents under human direction and cross-checked by independent AI referees.

## Main results (all for SBES(3/4), Lean-verified)

Let $G_1(X;Y)=\min_{X-W-Y}H(W)$ and $G(X;Y)=\inf_{n\ge1}\frac1n G_1(X^n;Y^n)$ (Kumar–Li–El Gamal 2014).

1. **Theorem 1 (chain bound):** $G_1(X^n;Y^n) \ge G_1(X;Y) + (n-1)\,h(3/4)$ for every $n \ge 1$.
2. **Lemma 4 (one-letter gap):** $G_1(X;Y) \ge h(3/4) + 1/(512\ln 2)$, and $1/(512\ln2) > 0.0028$ (Pinsker-stability argument).
3. **Corollary 1 (uniform excess):** $G_1(X^n;Y^n) - n\,h(3/4) \ge 1/(512\ln 2)$ for every $n\ge1$.
4. **Theorem 2:** for $n\ge1$, $\delta\in(0,1/2]$: $\frac1n G_1(X^n;Y^n) \le h(3/4) + 2\delta + \frac{\log_2(n+1)+1+\log_2(12(2n+1)(n+1)/\delta^2)}{n} + 2(7/8)^n$ (elementary shell covering).
5. **Corollary 2:** $G = h(3/4) < \frac1n G_1(X^n;Y^n)$ for all $n\ge1$, so the infimum defining $G$ is attained at no finite blocklength.

The remarks are not formally verified. They cover the sharper constant $1-h(3/4)$ from the published value $G_1=1$, general $e\in(1/2,1)$ (total excess at least $\min\{1-h(e),1-e\}$), and the $5\log_2 n+10$ total-excess upper bound. Whether the excess stays bounded or grows like $\log n$ is open.

## Files

- `main.tex`: IEEEtran manuscript (note length, 11 pages).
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
- Formal disproof, Lemmas 2–3 and 5–7, the Pinsker bound and Theorem 2 at $e=3/4$: [`lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean)
- Lemma 1, Theorem 1, Lemma 4, Corollaries 1–2: [`lean/InfoTheory/PaperProofs/ExactCommonInformationNonattainment.lean`](../../lean/InfoTheory/PaperProofs/ExactCommonInformationNonattainment.lean)
- Attempt log: [`attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md`](../../attempts/common-information-exact-vs-wyner/2026-11-26-gemini-4-neon.md)

```bash
python3 scripts/verify_proof.py --verify common-information-exact-vs-wyner
```
