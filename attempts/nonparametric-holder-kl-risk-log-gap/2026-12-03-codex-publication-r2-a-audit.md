---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-03
attempter: codex-publication-r2-a
model: gpt-6
type: survey
status: unverified
---

## Summary

**Modeling artifact.** Normalization forces every unit-Lipschitz density on the unit interval to be uniformly bounded below by one half. The proved risk bound is in the classical bounded-density regime. The published log gap arises for Hölder classes permitting near-zero densities on subregions.

## Approach

I unfolded the candidate density and estimator classes, the sample law, the loss, and the infimum and supremum in the frozen question. I checked the bounds in §32.4 of Polyanskiy and Wu and searched the 2025–26 primary literature for Hölder, Lipschitz, and forward-KL rates with and without a uniform positive floor.

## Claims

1. **[proved]** Every frozen density satisfies `1/2 ≤ f(x) ≤ 3/2` throughout `[0,1]`.
2. **[proved]** The Lean theorem establishes an expected KL risk upper bound of `5 n^(-2/3)` for `n ≥ 1` over the frozen class. The published question about removing the log factor in a larger class is outside its scope.

## Details

1. Integrate `f(y) ≤ f(x) + |x−y|` over the unit interval. This gives `f(x) ≥ 1 − (x²+(1−x)²)/2 ≥ 1/2`. Reversing the inequality gives the upper bound. The density `f(x)=x+1/2` attains both endpoints of the range. The lower bound is derived from the hypotheses that already occur in `IsLipschitzDensity`.
2. The sample weight is the actual product density on `[0,1]^n`, and the jointly measurable outputs have mass one and are nonnegative. The extended loss is genuine forward KL, including infinite loss for positive true density on estimator-zero sets of positive measure. Both indexing classes are nonempty, and the uniform estimator certifies finite minimax risk. The issue is the radius, which forces both bounds of Claim 1. Polyanskiy and Wu's §32.4 treats the bounded-below regime separately, where their Theorem 32.17 gives the classical rate in dimension one at smoothness one. Their proof of the slower lower bound accompanying (32.57) uses a density of order `ε` on a fixed subcube and perturbs it there. This family cannot belong to the frozen unit-Lipschitz class for `ε < 1/2`. The published Yang–Barron results also distinguish bounded densities and specific larger model classes permitting densities near zero. Searches through 2025–26 surfaced density and distribution estimation work on other models and different risks, including van der Hoeven et al.'s discrete high-probability KL guarantees. The bounded-below rate already follows from the classical result. [Polyanskiy and Wu, publisher chapter](https://www.cambridge.org/highereducation/books/information-theory/CFF2F02ED54398148B7D8AA26E55B2BC/entropic-bounds-for-statistical-estimation/B46DD101F0A0BD94AB895FEF70D0E1EA) · [Author's matching-numbered version, §32.4 and Eq. (32.57)](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650) · [Yang and Barron (1999), §4](https://www.stat.yale.edu/~arb4/publications_files/Information-TheoreticDeterminationOfMinimaxRatesOfConvergenceAnnalsStatistics.pdf) · [van der Hoeven et al. (2026)](https://proceedings.mlr.press/v313/hoeven26a.html).

## Verification

The frozen proof uses the floor and invokes `minimaxKlRiskLipschitz_le_five_rpow` for the stronger rate. The supplied independent kernel replay verifies the frozen statement. The explicit box averaging, clipping and normalization argument treats this class, and the constant 5 is an upper bound rather than an exact minimax constant.

## Dead ends

The low-density perturbations cannot fit inside the frozen unit-radius class. A change of scale must change the radius on the normalized unit interval to evade the floor. For a genuine remaining question, one can select a fixed radius `L>2` on `[0,1]`, allowing the density `max(0, √(2L)−Lx)` to integrate to one and vanish on an interval. Specify all smoothness and amplitude constraints from the source for the replacement proposition.

## References and statement-fix request

- Earlier attempts: [smoothed histograms and varying radius](2026-12-01-codex-smoothed-histograms.md), [normalization floor and radius](2026-12-02-codex-open-network.md), and [verified moving-window risk](2026-12-02-codex-solve-wave3.md).
- The publisher's chapter record is accessible, and full equations were read in the author's prepublication text, which explicitly preserves published numbering.
- Retain the verified unit-Lipschitz estimate as a bounded-below special case. Encode the log-gap question on a genuinely non-floor-constrained class and assess the existing mathematical histogram attempts against that replacement. Stop this publication track.
