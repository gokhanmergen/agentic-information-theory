---
problem: minimax-kl-large-alphabet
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

The frozen family has raw weight $\beta_0$ at count zero and $r+\beta_1$ at every positive count $r$. The published binary Braess–Sauer rule has count-dependent corrections, so the Lean disproof concerns a particular two-offset extrapolation. It neither rules out a richer count-dependent family nor determines the cap-free proportional-alphabet minimax limit. The restriction to full-support estimate distributions causes no change in the finite minimax value, since a zero estimate on any history gives infinite worst-case forward KL risk. The full Braess–Sauer journal text was unavailable. The earlier audit consulted the authors’ Oberwolfach report and the published COLT exposition.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Braess–Sauer, journal record](https://doi.org/10.1016/j.jat.2004.04.010)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-a-audit.md`](2026-12-03-codex-publication-r2-a-audit.md).
- [Catalog entry](../../problems/minimax-kl-large-alphabet.md) and its paired frozen statement.
