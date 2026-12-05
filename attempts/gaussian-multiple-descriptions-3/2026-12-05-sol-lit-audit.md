---
problem: gaussian-multiple-descriptions-3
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

Tian–Mohajer–Diggavi derive a converse for Gaussian descriptions and study approximation gaps. The frozen three-description equality is the catalog’s tightness question about their optimized converse. The change of variables to the compact triangle is a reparameterization, with boundary values interpreted by continuity at the frozen positive distortions. The Lean witness addresses strictness of that converse while leaving the full symmetric rate function to be determined.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Tian–Mohajer–Diggavi, author version](https://arxiv.org/abs/0810.3631)
- [Catalog entry](../../problems/gaussian-multiple-descriptions-3.md) and its paired frozen statement.
