---
problem: pir-coded-collusion-capacity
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

The verified asymptotic limit uses nonadaptive queries, a finite uniform private seed, zero error, fixed answer alphabets and linear MDS storage. Server answer maps can be nonlinear and asymmetric. The exact Shannon LP independently reproduces the published $8/13$ upper bound for $(N,K,T,M)=(4,2,2,2)$ from Sun–Jafar, Theorem 4. Their $3/5$ construction is the lower bound. Expected-length, vanishing-error, or interactive model extensions require their own argument. The December 3 in-repo attempt gives a vanishing-error and expected-download extension under its stated nonadaptive secure-storage model and adversary assumptions.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Sun–Jafar, author-hosted version](https://escholarship.org/uc/item/39b4z1qn)
- Earlier audit or proof: [`2026-12-01-claude-audit.md`](2026-12-01-claude-audit.md).
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-c-audit.md`](2026-12-03-codex-publication-r2-c-audit.md).
- [Catalog entry](../../problems/pir-coded-collusion-capacity.md) and its paired frozen statement.
