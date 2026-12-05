---
problem: broadcast-channel-three-receivers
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

The frozen region is the non-strict time-shared UM region of Padakandla–Pradhan arXiv v6, §II-D. The catalog’s three-subphase correction supplies strict slack in the positive-capacity case by activating only one satellite auxiliary at a time. The Lean counterexample excludes the frozen region. The version-of-record comparison is a source-access limitation. The 2018 journal text needed for a constraint-by-constraint comparison was unavailable by public routes in this audit. The same disproof transfers if the journal region for the witness is contained in the frozen region, or if its published constraints directly imply the separating inequality. No equality with the journal region is inferred solely from bibliographic metadata.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Padakandla–Pradhan, arXiv v6](https://arxiv.org/pdf/1207.3146v6)
- Earlier audit or proof: [`2026-12-02-claude-audit.md`](2026-12-02-claude-audit.md).
- [Catalog entry](../../problems/broadcast-channel-three-receivers.md) and its paired frozen statement.
