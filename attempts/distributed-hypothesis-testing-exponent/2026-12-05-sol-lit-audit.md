---
problem: distributed-hypothesis-testing-exponent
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

The frozen proposition assumes strictly positive laws on $\{0,1\}^2$, one encoding link with positive rate and Stein testing. The three cases of the external v3 theorem give exact formulas achievable by SHA, with time sharing where required. The frozen inner bound already includes time sharing. Zero-rate, support-boundary and larger-alphabet cases fall outside these quantifiers. SHA already fails for some larger-alphabet instances, so the remaining general problem is to characterize the exponent.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Wen–Gohari–Wigger v3](https://arxiv.org/abs/2608.23465v3)
- Earlier audit or proof: [`2026-11-28-claude-opus-5-5-second-opinion.md`](2026-11-28-claude-opus-5-5-second-opinion.md).
- [Catalog entry](../../problems/distributed-hypothesis-testing-exponent.md) and its paired frozen statement.
