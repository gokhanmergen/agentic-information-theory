---
problem: quantum-squashed-entanglement-faithfulness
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

The frozen proposition asks for a universal positive constant and the existence of a separable comparison state for each finite bipartite state. The local proof provides the inverse minimum-dimension lower bound, and the published antisymmetric example supplies the obstruction to a smaller exponent. Qualitative faithfulness and the weaker dimension dependence in older bounds are prior results. The proof determines the exponent, leaving the optimal multiplicative constant outside the statement.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Li–Winter, author version](https://arxiv.org/abs/1210.3181)
- Earlier audit or proof: [`2026-12-01-claude-opus-5-5-audit.md`](2026-12-01-claude-opus-5-5-audit.md).
- [Catalog entry](../../problems/quantum-squashed-entanglement-faithfulness.md) and its paired frozen statement.
