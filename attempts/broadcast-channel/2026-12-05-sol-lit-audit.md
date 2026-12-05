---
problem: broadcast-channel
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

The two independent private messages and full auxiliary $W$ in the preprint match the frozen private-rate region. The witness takes a ternary base channel and lifts it. A tensorization gap on the base channel alone does not establish the operational disproof. The prior in-repo audit independently checked the lifting and one-letter bound numerically and analytically where specified. A full local kernel disproof is pending.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Huang–Liu–Liu preprint](https://arxiv.org/abs/2608.19869)
- [Catalog entry](../../problems/broadcast-channel.md) and its paired frozen statement.
