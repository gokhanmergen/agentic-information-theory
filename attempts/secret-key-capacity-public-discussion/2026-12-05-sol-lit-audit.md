---
problem: secret-key-capacity-public-discussion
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

The frozen entropy-penalty bound flattens to $\inf_{P_{J|XYZ}}[I(X;Y|J)+I(J;XY|Z)]$. The flattening follows by conditional data processing and, in the reverse direction, taking the outer auxiliary equal to $J$. Ribeiro's Theorem 4.19 identifies its zero set with that of intrinsic information. Pauwels–Gisin–Renner, v2 Theorem 1, give the external source with zero two-way secret-key capacity and positive intrinsic information. Their result plus Ribeiro already gives the qualitative strict gap. The Lean contribution is the explicit bound in the badge for that source and its checked disproof of the frozen equality. Gohari–Anantharam's 2010 Theorem 5 instead uses a one-way key-rate penalty, a stronger bound. The entropy-penalty comparison and the general two-way capacity question have different scopes.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Pauwels–Gisin–Renner v2](https://arxiv.org/html/2607.25838v2)
- [Ribeiro, Theorem 4.19](https://jmlribeiro.github.io/msc-thesis-eth.pdf#page=83)
- [Gohari–Anantharam, journal record](https://doi.org/10.1109/TIT.2010.2050832)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-c-audit.md`](2026-12-03-codex-publication-r2-c-audit.md).
- [Catalog entry](../../problems/secret-key-capacity-public-discussion.md) and its paired frozen statement.
