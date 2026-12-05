---
problem: dna-storage-unordered-channel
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

The frozen model shuffles exactly one independently corrupted trace of each input strand and asks for the formula without the positive-part operator for all sufficiently large $\beta$ at each fixed $0<d<1$. The local argument claims the positive-part expression for every $\beta>1$, so positivity of binary deletion capacity at each fixed $d<1$ yields the required large-$\beta$ specialization. Liu–Raviv’s external symmetric-substitution result concerns a different strand channel. Multiple reads, erasures of whole strands, or joint read noise require separate statements.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Liu–Raviv external preprint](https://arxiv.org/abs/2610.19300)
- Earlier audit or proof: [`2026-12-03-codex-attack-unordered-deletion.md`](2026-12-03-codex-attack-unordered-deletion.md).
- [Catalog entry](../../problems/dna-storage-unordered-channel.md) and its paired frozen statement.
