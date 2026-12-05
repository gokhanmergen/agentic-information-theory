---
problem: entropy-region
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

The frozen proposition is real-coefficient semialgebraicity of the four-variable almost-entropic cone. Its disproof invokes the upstream theorem from Yohsuke Takahashi and the Left to Solve team, merged November 28, and transfers it across the coordinate and semialgebraicity conventions. It rules out finite semialgebraic descriptions, while a general characterization of the cone remains open. Mejía–Montoya’s withdrawn preprint is historical context. The later Gómez–Mejía–Montoya paper is a separate published contribution. Its detailed theorem numbering was not independently checked in this audit.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Upstream PR #34235](https://github.com/lefttosolve2/open-math-agents/pull/34235)
- [Gómez–Mejía–Montoya, published record](https://www.inderscience.com/info/inarticle.php?artid=81456)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-d-audit.md`](2026-12-03-codex-publication-r2-d-audit.md).
- [Catalog entry](../../problems/entropy-region.md) and its paired frozen statement.
