---
problem: trace-reconstruction-worst-case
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

On two equiprobable hypotheses the optimum success is $(1+\mathrm{TV})/2$. The frozen Core predicate requires a sum of correct-decision probabilities of at least $4/3$, so its threshold is TV at least $1/3$. The obsolete Core docstring says $2/3$ TV. The published-source comparison distinguishes the full reconstruction result in the September 24 OpenAI preprint from the pairwise predicate in the frozen statement. The repository ports the upstream one-trace theorem and proves the mask-to-embedding and testing transfer. The underlying hard pair and stronger complete-trace bound are upstream. A docstring-only lock update is specified on the Agent Board.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [OpenAI, upstream statement and source](https://github.com/openai/math/blob/main/lean/docs/122.md)
- Earlier audit or proof: [`2026-12-03-codex-publication-a-audit.md`](2026-12-03-codex-publication-a-audit.md).
- [Catalog entry](../../problems/trace-reconstruction-worst-case.md) and its paired frozen statement.
