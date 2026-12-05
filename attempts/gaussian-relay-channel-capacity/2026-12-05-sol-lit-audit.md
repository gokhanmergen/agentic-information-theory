---
problem: gaussian-relay-channel-capacity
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

The frozen proposition compares operational energy-per-bit infima at the single unit-gain triple, allowing only strictly causal linear relay mappings on one side. The December 3 in-repo argument combines an all-linear converse with an explicit nonlinear low-duty-cycle scheme. The exact tail estimates can at most certify the indicated strict inequality, and the proof awaits full kernel checking. The El Gamal–Gohari–Nair converse is published prior art, distinct from this claim.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [El Gamal–Gohari–Nair](https://arxiv.org/abs/2101.11139)
- Earlier audit or proof: [`2026-12-03-codex-attack-gaussian-relay.md`](2026-12-03-codex-attack-gaussian-relay.md).
- [Catalog entry](../../problems/gaussian-relay-channel-capacity.md) and its paired frozen statement.
