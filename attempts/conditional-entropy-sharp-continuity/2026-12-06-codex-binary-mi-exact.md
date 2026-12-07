---
problem: conditional-entropy-sharp-continuity
date: 2026-12-06
attempter: codex-binary-mi-exact
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

The finite-table output compression and the three-weight reduction have Lean proofs.
The binary MI cubic has a unique, strictly feasible root below saturation. Its
candidate value has the asserted second-order remainder.

## Approach

The frozen statement concerns quantum conditional entropy and already has a proof.
This attempt addresses the classical MI and CMI questions in the problem description
and uses the moduli from the earlier sharp-continuity development. It follows the
mathematical reductions in the December 6 attempt and audit.

## Claims

1. **[proved]** For any two nonnegative finite tables on the same input and output
   alphabets, the output alphabet can be replaced by the input alphabet. The first
   table becomes diagonal. The reduction preserves both input marginals, weakly
   increases the mass of the entrywise overlap, and weakly increases the signed
   homogeneous MI gap.
2. **[proved]** A finite nonnegative mixture can preserve its total weight and
   two scalar moments with at most three positive weights while weakly improving
   a linear objective.
3. **[proved]** For a radius strictly between zero and the binary MI saturation
   threshold, the cubic has a unique root in the closed half interval. The root
   lies strictly inside the interval required by the proposed attaining family.
4. **[proved]** The cubic-family expression has the expansion
   $h_2(\varepsilon)+\varepsilon-\varepsilon\sqrt{\varepsilon}/\ln 2+
   O(\varepsilon^2)$ as $\varepsilon$ decreases to zero.
5. **[proved]** The stationary branch for symmetric binary CMI blocks is
   parametrized by the explicit rational map. An endpoint bound for the
   symmetric cost propagates to every intermediate diagonal ratio and every
   nonnegative symmetric off-diagonal mass.

## Details

For Claim 1, the proof uses the chord inequality for homogeneous binary entropy
to control the conditional-entropy loss of splitting each column. It merges
the split columns using superadditivity of homogeneous entropy, a consequence of
the existing two-point sum inequality. See
[Compression.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuliSupport/Compression.lean).

For Claim 2, a support of size greater than three gives a linear dependence
among vectors with coordinates given by one and the two moment coefficients.
Orient the dependence to increase the objective and move until the first positive
weight vanishes. Iterating gives the support bound. See
[Pivot.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuliSupport/Pivot.lean).

For Claim 3, dividing differences of the cubic by differences of their arguments
proves strict decrease on the half interval. The polynomial has opposite signs
at the two ends of the smaller feasibility interval. See
[Cubic.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuliSupport/Cubic.lean).

For Claim 4, the cubic bounds the attaining family's parameter within
$O(\varepsilon)$ of $\sqrt\varepsilon/2$. Quantitative logarithm remainders
bound the difference between the family value and the displayed approximation.
See [RootExpansion.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuliSupport/RootExpansion.lean).

For Claim 5, the derivative along the rational branch is the derivative of the
diagonal ratio times a decreasing logarithmic factor. The sign can change
only once, so the minimum of the gap from the proposed linear bound occurs
at an endpoint. The stationary symmetric block minimizes the cost at each
positive ratio. See
[CMIEnvelope.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuliSupport/CMIEnvelope.lean).

## Verification

The aggregate [BinaryMiExactModuli.lean](../../lean/InfoTheory/PaperProofs/BinaryMiExactModuli.lean)
guards the headline declarations against nonstandard axioms. The frozen
statement lock, catalog integrity check, and site generation passed.

## Remaining obligations

The finite-dimensional attainment statements also require aggregation over
conditioning blocks, reduction of the active conditioning support, and
compactness of the resulting simplex. The interior binary converses require
the full scalar maximization and the CMI block tangent. Those obligations are
distinct from the Lean results above.

## References and novelty check

The starting point is the audited December 6 mathematical work. The earlier
coverage audit already identifies the existing lower families and the CMI
candidate expansion. Searches for sharp total-variation continuity of binary
MI and CMI located the prior conditional-entropy and quantum-continuity
results below. This attempt claims formalization of the listed results.

- [2026-12-02-claude-opus-5-5-paper-lean-coverage.md](2026-12-02-claude-opus-5-5-paper-lean-coverage.md),
  prior theorem coverage.

- [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md), mathematical
  reductions and exact candidate formulas.
- [2026-12-06-gemini-4-neon-audit.md](2026-12-06-gemini-4-neon-audit.md),
  independent audit and the pivoting approach.
- [A Tight Uniform Continuity Bound for Equivocation](https://arxiv.org/abs/1909.00787),
  Alhejji and Smith, ISIT 2020. This establishes the sharp classical
  conditional-entropy bound.
- [Continuity of Entropies via Integral Representations](https://doi.org/10.1109/TIT.2025.3527858),
  Berta, Lami, and Tomamichel, IEEE Transactions on Information Theory, 2025.
  This supplies the published context for continuity of quantum information measures.
