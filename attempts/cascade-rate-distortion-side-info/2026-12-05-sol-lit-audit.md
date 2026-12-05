---
problem: cascade-rate-distortion-side-info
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

The frozen implication asserts that all points in the stated single-letter outer bound are operationally achievable. The repository claim rules out one point using binary erasure side information, and a later in-repo construction identifies the exact corner for its erasure family. A conditional Lean reduction is evidence for the model match. The unconditional disproof and general region are separate outstanding results.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- Earlier audit or proof: [`2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`](2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md).
- Earlier audit or proof: [`2026-12-03-codex-attack-cascade.md`](2026-12-03-codex-attack-cascade.md).
- [Catalog entry](../../problems/cascade-rate-distortion-side-info.md) and its paired frozen statement.
