---
problem: graph-entropy-subadditivity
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

Both the Markdown question and Lean compare complementary graph entropies of two graphs and their union on the same probability space. The counterexample uses a uniform law on the product of three pentagons and compares complementary graph entropies in the convention fixed on the page. The theorem addresses subadditivity for the union. The broader classification of equality and other product operations are separate problems.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- Earlier audit or proof: [`2026-12-03-codex-scheduled.md`](2026-12-03-codex-scheduled.md).
- [Catalog entry](../../problems/graph-entropy-subadditivity.md) and its paired frozen statement.
