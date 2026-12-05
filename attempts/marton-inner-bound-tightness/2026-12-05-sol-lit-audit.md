---
problem: marton-inner-bound-tightness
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

The frozen statement includes a common message as well as two private ones. Its Marton region retains the common auxiliary even when $R_0=0$. Restricting the common-and-private region to that face gives the private-only Marton region used in the external counterexample, and a private-message code extends by using a one-element common message. The transfer needs the full-auxiliary sum-rate separation from the lifted channel. A counterexample only to a restricted private inner bound would be insufficient.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869)
- [Catalog entry](../../problems/marton-inner-bound-tightness.md) and its paired frozen statement.
