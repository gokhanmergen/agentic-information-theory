---
problem: two-way-channel-capacity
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

The frozen quantifier permits the finite horizon to depend on the channel. For the local counterexample one fixed channel achieves a capacity point by pipelining, following the mechanism of Weng–Alajaji–Linder’s Example 4, and excludes that point at every finite horizon. This resolves the finite exact-attainment question. It is consistent with approximation by a sequence of horizons, and does not give the capacity region of the binary multiplier channel.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Weng–Alajaji–Linder](https://arxiv.org/abs/2004.03954)
- Earlier audit or proof: [`2026-11-27-leonard-maceachern.md`](2026-11-27-leonard-maceachern.md).
- [Catalog entry](../../problems/two-way-channel-capacity.md) and its paired frozen statement.
