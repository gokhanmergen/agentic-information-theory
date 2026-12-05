---
problem: npt-bound-entanglement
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

The frozen existential conjecture needs one bipartite NPT state whose partial transpose is nonnegative on Schmidt-rank-at-most-two vectors at every positive tensor power. The external eight-dimensional Werner witness is enough. The local Lean bridge uses the external witness theorem as a premise and accounts for the party-major indexing. Replaying exact certificates in particular dimensions and checking the bridge distinguish the evidence from an unconditional local proof. The source does not determine the general Werner distillability threshold.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Faisal v2](https://arxiv.org/abs/2611.34921v2)
- [External NPTEnt proof](https://sirui-lu.com/NPTEnt/)
- Earlier audit or proof: [`2026-12-03-codex-attack-npt.md`](2026-12-03-codex-attack-npt.md).
- [Catalog entry](../../problems/npt-bound-entanglement.md) and its paired frozen statement.
