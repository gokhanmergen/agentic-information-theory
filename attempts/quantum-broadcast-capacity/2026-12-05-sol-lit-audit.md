---
problem: quantum-broadcast-capacity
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

For diagonal outputs, a quantum measurement is a stochastic post-processing of the corresponding classical basis measurement. The embedding preserves both operational private-message decoding and the entropy information quantities on the one-letter Marton side. Thus a valid external classical separation is enough for the full universal c-q disproof. The local perturbation extends the claimed example to noncommuting marginals, and the prior audit checks the finite-block diagonal bridge. A full local disproof awaits the remaining operational and Marton steps.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869)
- Earlier audit or proof: [`2026-12-03-codex-attack-quantum-broadcast.md`](2026-12-03-codex-attack-quantum-broadcast.md).
- [Catalog entry](../../problems/quantum-broadcast-capacity.md) and its paired frozen statement.
