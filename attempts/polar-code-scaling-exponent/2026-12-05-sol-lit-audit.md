---
problem: polar-code-scaling-exponent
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

One fixed invertible binary kernel must work for all sufficiently large tensor depths after the channel and tolerances are fixed. The in-repo mathematical proof claims this regime with plain successive cancellation and a fixed positive target error. Allowing the kernel to vary with depth, using randomized mixed kernels, or retaining only finite likelihood translation identities would leave the asymptotic frozen claim unresolved. The external scaling literature cited above supplies context and earlier general bounds.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Wang–Guruswami](https://arxiv.org/abs/2405.16360)
- Earlier audit or proof: [`2026-12-03-codex-wave-polar.md`](2026-12-03-codex-wave-polar.md).
- Earlier audit or proof: [`2026-12-03-codex-attack-polar-scaling.md`](2026-12-03-codex-attack-polar-scaling.md).
- Earlier audit or proof: [`2026-12-03-codex-scheduled.md`](2026-12-03-codex-scheduled.md).
- [Catalog entry](../../problems/polar-code-scaling-exponent.md) and its paired frozen statement.
