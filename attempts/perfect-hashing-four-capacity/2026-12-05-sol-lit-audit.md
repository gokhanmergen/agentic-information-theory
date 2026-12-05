---
problem: perfect-hashing-four-capacity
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

The frozen benchmark is $R_4<6/19$. The Lean solution proves it with $R_4\le0.314$. The sharper $0.309838$ and $0.309011$ bounds are manuscript arguments, the latter using the first quaternary linear-programming bound and a numerical certificate. The December 3 upper bound $0.292365$ and December 5 lower bound above $0.0511110527$ are repository proof claims awaiting independent review. The December 5 upper bound $0.12077$ concerns binary-additive codes only. Dalai–Guruswami–Radhakrishnan’s accepted journal manuscript and its institutional record report $0.31477$ in the abstract. Their 2017 conference version gives $6/19$. [Accepted journal manuscript](https://iris.unibs.it/handle/11379/527862)

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Della Fiore–Costa–Dalai, author version](https://arxiv.org/abs/2012.00620)
- Earlier audit or proof: [`2026-12-01-claude-audit.md`](2026-12-01-claude-audit.md).
- Earlier audit or proof: [`2026-12-05-codex-scheduled.md`](2026-12-05-codex-scheduled.md).
- [Catalog entry](../../problems/perfect-hashing-four-capacity.md) and its paired frozen statement.
