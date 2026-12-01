---
paper: sdpi-hypercontractivity-separation
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Correspondence)"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-01
verdict_summary: "Sound standalone Correspondence separating two-sided SDPI equality from Bonami-Beckner hypercontractivity via a 4x4 continuous-time-embeddable circulant channel plus 3rd/4th-order spectral laws (Theorem 3 algebra repaired and verified in Pass 2); requires 4th-order LSI literature check."
next_steps: "Perform a dedicated check of continuous-time LSI quartic-stability literature (Rothaus, Bobkov-Tetali) for Theorem 3's kurtosis bound and quadratic ribbon law, decide whether to include the 3-state non-uniform example, and complete human author verification."
tags: [strong-data-processing, hypercontractivity, bonami-beckner, circulant-channels, spectral-analysis]
---

# Editorial Review Ledger — Two-Sided SDPI Equality vs. Bonami–Beckner Hypercontractivity

## Summary of Revisions (Pass 1 — 2026-12-01)

All mathematical, framing, and bibliographic issues identified in review have been resolved in `main.tex` and `references.bib`:

1. **Fixed algebraic error in Theorem 3, Part 3 proof (Section IV):** Corrected the $-\frac{1}{2}X^2/r$ contribution from $-\frac{q(q-1)\rho^4 - \rho^2 p(p-1)}{8s}$ to the exact $-\frac{q(q-1)^2\rho^4 - p(p-1)^2}{8s}$ and corrected the corresponding polynomial identity to $q(q-1)^2\rho^4 - p(p-1)^2 = \rho^4 s^2(q - p) = \rho^4(1 - \rho^2)s^3$, which divides by $8s$ to yield the exact $-\frac{\rho^4(1 - \rho^2)s^2}{8}$ term used in the simplification.
2. **Closed minor perturbation gap in Theorem 3, Part 2 proof (Section IV):** Added explicit justification showing why the cubic reparameterization correction $\tilde\epsilon^3 z$ with $z = -2a(w_0 + w_\perp)$ drops out of all $\tilde\epsilon^4$ coefficients: $\mathbb{E}_Q[uz] = 0$ (since $w_0 + w_\perp \in \{u\}^\perp$) and $\mathbb{E}_Q[(Wu)(Wz)] = \rho^2 \mathbb{E}_Q[uz] = 0$ by self-adjointness of $W$ on the $\rho$-eigenspace.
3. **Standalone IEEE T-IT Correspondence reframing:** Removed all internal catalog, repository, CI/slot-swap, and unpublished three-state note references. Motivated the problem cleanly from the published SDPI and hypercontractivity literature (Ahlswede–Gács 1976, Anantharam–Gohari–Kamath–Nair 2013, Nair 2014, Nair–Wang 2016, Raginsky 2016, Polyanskiy–Wu 2017). Condensed the abstract to a single paragraph ($\le 200$ words), removed Section VII and Table II (replacing them with a concise 3-sentence Remark noting the independent Lean 4 + Mathlib formalization of Theorem 1), removed non-standard prose blocks, and replaced the AI-use section with a standard `Acknowledgment`.
4. **Bibliography cleanup (`references.bib`):** Fixed `Mathlib2020` pages to `367--381`, removed uncited `MakurPolyanskiy2018`, converted `AnantharamGohariKamathNair2013` from `@article` to `@misc` (`arXiv:1304.6133`), added pages `44--47` and address `Zurich, Switzerland` to `Nair2014`, abbreviated all journal/conference titles to IEEE style, and verified 19/19 citations matched with 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

## Verification Summary

- **Theorem 1 ($4\times 4$ circulant counterexample):** Independently audited mathematically and numerically (eigenvalues $(1, 1/4, 1/4, 1/7)$, exact integer witness, $s_{\mathrm{KL}} = 1/16$, $\eta_{\chi^2} = 7/64$, continuous-time generator $-L$ with positive rates), and independently machine-verified in Lean 4 + Mathlib (standard axioms only).
- **Theorem 2 & Corollary 1 (third-order necessary condition & $q$-ary symmetric channels):** Independently re-derived; discrete-time SDPI counterpart of Rothaus's third-moment remark (cited via Chen–Liu–Saloff-Coste 2008 and Rothaus 1981).
- **Theorem 3 (fourth-order kurtosis bound & exact quadratic ribbon law):** Independently re-derived and numerically cross-checked across $s \in \{0.5, 1, 4, 10\}$; algebraic typo in Part 3 and cubic-term justification in Part 2 both fixed in Pass 1.

## Remaining `major-update` Requirements Prior to Journal Submission

1. **Dedicated literature audit of continuous-time LSI quartic-stability results:** Perform a focused check of the continuous-time logarithmic Sobolev inequality quartic-stability literature (in particular Rothaus 1980/1981, Diaconis–Saloff-Coste 1996, Bobkov–Tetali 2006, and related Markov-semigroup perturbation papers) to establish exact novelty boundaries for Theorem 3's universal kurtosis bound $\kappa \le 3$ and exact quadratic ribbon law $C_{\mathrm{HC}}^*(s)$.
2. **Editorial scope decision on minimal alphabet size:** Decide prior to submission whether to keep the Correspondence focused solely on the symmetric, uniform-stationary, continuous-time-embeddable $4\times 4$ circulant construction, or whether to coordinate/include an explicit three-state non-uniform reversible example to close the non-uniform $|\mathcal{X}| = 3$ question in Section VI.
3. **Human author verification and sign-off:** Independent human expert line-by-line review of all proofs and authorship sign-off are required prior to submission.
