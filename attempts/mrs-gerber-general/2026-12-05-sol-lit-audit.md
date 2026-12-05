---
problem: mrs-gerber-general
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

There are two different value functions. The frozen minimum ranges over independent cyclic inputs with $H(X)\ge u$ and $H(Y)\ge v$. Conjecture 1 in Jog–Anantharam's arXiv v1 ranges over all finite abelian groups and takes equalities. Failure of convexity for a general lower-constraint envelope does not by itself transfer to the equality envelope. Here the paper module proves both violations directly. In particular `theorem1_violation_fEq` and `theorem1_not_convex` certify the equality-envelope counterexample on $\mathbb Z/6\mathbb Z$, which suffices for the universal conjecture. The 2014 journal text was not accessible for this comparison. The attribution to Conjecture 1 refers to arXiv v1.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Jog–Anantharam, arXiv v1](https://arxiv.org/pdf/1207.6355v1)
- [Lean paper proof](../../lean/InfoTheory/PaperProofs/MrsGerberCyclicGroups.lean)
- Earlier audit or proof: [`2026-12-01-claude-opus-5-5-audit.md`](2026-12-01-claude-opus-5-5-audit.md).
- [Catalog entry](../../problems/mrs-gerber-general.md) and its paired frozen statement.
