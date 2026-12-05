---
problem: quantum-reverse-shannon-non-catalytic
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

The frozen objects are the infimum of block-normalized entanglement of formation and its one-use channel counterpart for every $2\to2$ channel. Dong et al. claim the all-qubit-channel parallel formula via strong superadditivity across a cut with a distinguished qubit pair. Fang claims both parallel and adaptive sequential cost, with the same normalized-Choi formula. The parallel formula suffices here. Higher-dimensional channel costs and the adaptive claim are outside the frozen proposition. The local checked bridge assumes the external Choi inequalities.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Dong et al.](https://arxiv.org/abs/2611.40180)
- [Fang](https://arxiv.org/abs/2612.03467)
- Earlier audit or proof: [`2026-12-03-codex-attack-entanglement-cost.md`](2026-12-03-codex-attack-entanglement-cost.md).
- [Catalog entry](../../problems/quantum-reverse-shannon-non-catalytic.md) and its paired frozen statement.
