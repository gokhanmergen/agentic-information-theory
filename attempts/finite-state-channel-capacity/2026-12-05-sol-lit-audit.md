---
problem: finite-state-channel-capacity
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

The catalog and frozen statement concern equality to the asymptotic block capacity for some finite order chosen separately for each indecomposable channel. The in-repo counterexample rules out all finite orders for one channel. Earlier Markov approximation results and feedback formulas for individual channels answer different questions. Keep the verified negative answer to the universal question and the open status of the named instance problems.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- Earlier audit or proof: [`2026-12-01-claude-opus-5-5-audit.md`](2026-12-01-claude-opus-5-5-audit.md).
- [Catalog entry](../../problems/finite-state-channel-capacity.md) and its paired frozen statement.
