---
problem: gaussian-optimality-mutual-information
date: 2026-12-05
attempter: sol-lit-audit
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

Primary-source and formal-scope audit of the catalog entry.

## Approach

Compare the catalog question and frozen Lean proposition with the cited theorem, proof, or counterexample. Track wider questions separately from the proposition verified by the existing Lean files.

## Findings

Corollary 16 of the author version gives Gaussian attainment of the unconditional objective under a covariance upper bound for non-degenerate Gaussian channels. With two identity-plus-noise channels, positive-definite noises and $c_j=1/\beta$, multiplication by $\beta>0$ gives the frozen entropy functional. Any admissible second moment bound implies the covariance bound. Translation changes neither the input entropy nor either convolution entropy, so a maximizing Gaussian can be centered and is then admissible for the frozen second-moment constraint. A positive-definite bound permits a full-rank Gaussian, and a singular Gaussian has input differential entropy $-\infty$ while the noisy outputs have finite entropy. This covers every frozen $d\ge1$ and $1<\beta<2$, including noncommuting covariances. The theorem concerns this entropy objective. Additional non-Gaussian channel models or operational bottleneck characterizations require separate arguments.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Liu–Courtade–Cuff–Verdú, author v3](https://arxiv.org/pdf/1702.06260v3)
- [Catalog entry](../../problems/gaussian-optimality-mutual-information.md) and its paired frozen statement.
