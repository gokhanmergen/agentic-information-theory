---
problem: deletion-channel-high-d-limit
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

The frozen proposition is an upper benchmark on $L$, the limiting ratio of deletion capacity to retention probability. Soysal’s Theorem 1.1 gives a uniform small-retention bound and Corollary 1.2 records the implication for $L$. This covers the full frozen inequality, a subproblem of the broader Markdown question. It does not identify $L$. The separately reported sharper upper anchor is also an external preprint claim.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Soysal v2](https://arxiv.org/html/2609.13351v2)
- [Catalog entry](../../problems/deletion-channel-high-d-limit.md) and its paired frozen statement.
