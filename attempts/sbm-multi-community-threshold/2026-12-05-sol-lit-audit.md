---
problem: sbm-multi-community-threshold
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

The frozen statement quantifies only over four balanced communities, with $a>b>0$ and strict inequality $(a-b)^2<4(a+3b)$. The external computer-assisted Potts theorem supplies nonreconstruction on the corresponding Poisson tree, and the cited tree-to-graph implication supplies the frozen nonrecovery claim. The source may cover the threshold endpoint separately. The catalog’s general multiple-community question, particularly the information-theoretic threshold for $q\ge5$, is wider.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Mossel–Sly–Sohn](https://arxiv.org/abs/2406.15957)
- [OpenAI four-state Potts preprint](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026)
- [Catalog entry](../../problems/sbm-multi-community-threshold.md) and its paired frozen statement.
