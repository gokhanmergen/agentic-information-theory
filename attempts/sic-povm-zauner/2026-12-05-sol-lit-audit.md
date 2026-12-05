---
problem: sic-povm-zauner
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

For $d\ge4$, the public argument combines the authors' Stark reciprocity manuscript, their modular-dilogarithm rank-one identity, and the ghost-to-live construction of Appleby–Flammia–Kopp. The cases $d=2,3$ are explicit. The stronger Weyl–Heisenberg construction implies the plain existence question on the page and in Lean. The frozen proposition does not require a distinguished order-three eigenspace. Yang's reported external target asks for the same normalized vectors and squared overlaps, allowing the extra trivial dimension $d=1$. The prior in-repo audit records the target bridge and the limits of local replay. No refereed publication of the decisive reciprocity argument was identified. The catalog uses the same `attempted` plus `claimed-resolved` policy as Courtade–Kumar.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Stark reciprocity manuscript](https://www.danrad.net/papers/stark-reciprocity.pdf)
- [Radchenko–Wheeler v2](https://arxiv.org/abs/2609.21892v2)
- [Appleby–Flammia–Kopp v2](https://arxiv.org/abs/2501.03970v2)
- [Ozols Lean source](https://github.com/marozols/SIC-existence/blob/main/MainResults.lean)
- Earlier audit or proof: [`2026-12-03-codex-scheduled.md`](2026-12-03-codex-scheduled.md).
- [Catalog entry](../../problems/sic-povm-zauner.md) and its paired frozen statement.
