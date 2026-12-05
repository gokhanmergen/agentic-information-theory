---
problem: cognitive-interference-channel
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

For a singleton noncognitive input alphabet, the cognitive encoder knows both independent messages and is the only active transmitter. The operational private-message problem reduces to broadcast. The frozen RTD specialization lies within full-auxiliary Marton, as checked in the earlier audit of the local reduction. This combined claim would refute the universal equality. The external paper addresses broadcast, and the RTD comparison is an in-repo transfer.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869)
- [Catalog entry](../../problems/cognitive-interference-channel.md) and its paired frozen statement.
