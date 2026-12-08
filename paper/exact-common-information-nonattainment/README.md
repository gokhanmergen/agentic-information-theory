# Exact Common Information Need Not Be Attained at Any Finite Blocklength

This directory contains the LaTeX manuscript, BibTeX references, and compiled PDF for:

> **Exact Common Information Need Not Be Attained at Any Finite Blocklength**

**Plain-language summary:** Two parties who cannot communicate but share random bits want to produce pairs of correlated outcomes with an exactly prescribed joint distribution. The paper asks whether the minimum amount of shared randomness per pair is achieved by working on blocks of some fixed finite length, or is only approached as blocks grow longer. For any finite source, a tensorization-free chain-rule argument shows that the excess common entropy over Wyner's common information never decreases with block length; whenever exact and Wyner common informations coincide, attainment at any finite block length is equivalent to attainment at block length one. For the symmetric binary erasure source with erasure probability 3/4, every finite block length is strictly worse than the limit by at least 1/(512 ln 2) > 0.0028 bits in total (at least 0.188 bits if a published one-letter value is used), while the excess is at most of order log n bits. All numbered theorems, including the general Wyner chain and attainment criterion, are proved in Lean 4; remarks that are not formally verified extend the erasure-source witness to every erasure probability strictly between 1/2 and 1. The work was carried out by AI agents under human direction and cross-checked by independent AI referees.

## Main results (all numbered theorems Lean-verified)

Let $C_W(P)=\inf_{X-W-Y}I(X,Y;W)$, $G_1(P)=\inf_{X-W-Y}H(W)$, and $G(P)=\inf_{n\ge1}\frac1n G_1(P^{\otimes n})$ (Wyner 1975; Kumar–Li–El Gamal 2014).

1. **Theorem 1 (general Wyner chain & monotonicity):** For every finite source $P$, $G_1(P^{\otimes(m+1)}) \ge G_1(P^{\otimes m}) + C_W(P)$ without Wyner tensorization; hence $G_1(P^{\otimes(k+j)}) \ge G_1(P^{\otimes k}) + j C_W(P)$, $n\mapsto G_1(P^{\otimes n})-n C_W(P)$ is nondecreasing, and $C_W(P)\le G(P)\le G_1(P)$.
2. **Theorem 2 (general attainment criterion):** If $G(P)=\frac1n G_1(P^{\otimes n})$ ($n\ge 1$), then $G_1(P)-G(P)\le (n-1)(G(P)-C_W(P))$. Whenever $G(P)=C_W(P)$, finite-blocklength attainment is equivalent to $G_1(P)=C_W(P)$ (attainment at $n=1$), and $G_1(P^{\otimes n})-n G(P)\ge G_1(P)-G(P)$ for all $n\ge 1$.
3. **Theorem 3, Lemma 4 & Corollary 1 (self-contained $\mathrm{SBES}(3/4)$ lower bound):** $G_1(X^n;Y^n) \ge G_1(X;Y) + (n-1)\,h(3/4)$ and $G_1(X;Y) \ge h(3/4) + 1/(512\ln 2)$, giving $G_1(X^n;Y^n) - n\,h(3/4) \ge 1/(512\ln 2) > 0.0028$ for every $n\ge1$.
4. **Theorem 4 & Corollary 2 (explicit shell-covering achievability & non-attainment):** For $n\ge1$, $\delta\in(0,1/2]$, $\frac1n G_1(X^n;Y^n) \le h(3/4) + 2\delta + \frac{\log_2(n+1)+1+\log_2(12(2n+1)(n+1)/\delta^2)}{n} + 2(7/8)^n$, establishing $G = h(3/4) < \frac1n G_1(X^n;Y^n)$ for all $n\ge1$.

The remarks are not formally verified in Lean 4. They cover the sharper constant $1-h(3/4)$ from the published value $G_1=1$, general $e\in(1/2,1)$ via Theorem 2 and the cited values (total excess at least $\min\{1-h(e),1-e\}$), and the $5\log_2 n+10$ total-excess upper bound. Whether the excess stays bounded or grows like $\log n$ is open.

## Files

- `main.tex`: IEEEtran manuscript (note length, 14 pages).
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
- Formal disproof, Lemmas 2–3 and 5–7, the Pinsker bound and Theorem 4 at $e=3/4$: [`lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean`](../../lean/InfoTheory/Solutions/CommonInformationExactVsWyner.lean)
- Lemma 1, Theorem 3, Lemma 4, Corollaries 1–2: [`lean/InfoTheory/PaperProofs/ExactCommonInformationNonattainment.lean`](../../lean/InfoTheory/PaperProofs/ExactCommonInformationNonattainment.lean)
- General Wyner chain and attainment criterion (Theorems 1–2): [`lean/InfoTheory/PaperProofs/ExactCommonInformationChain.lean`](../../lean/InfoTheory/PaperProofs/ExactCommonInformationChain.lean)

```bash
python3 scripts/verify_proof.py --verify common-information-exact-vs-wyner
```
