---
problem: degraded-message-sets-bc-three-receivers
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

The frozen inner bound uses Nair–El Gamal arXiv v2, (14). The version of record, Proposition 5 and (18), uses a different rate transfer. In the notation of the checked journal formalization, it retains the $R_0+R_1$ upper bound given by the minimum of $I(X;Y_1)$ and $I(V_j;Y_j)+I(X;Y_1|V_j)$ for $j=2,3$. It omits both private-only bounds and adds the coupled $2R_0+2R_1$ bound with $I(X;Y_1|U)+I(X;Y_1|V_2,V_3)$ and the two cloud mutual informations minus $I(V_2;V_3|U)$. The two shared inequalities suffice for the separating converse. The Lean paper module proves the preprint region is contained in its version-of-record formalization and proves `capacity_ne_published` for the same witness. General capacity remains open.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Nair–El Gamal, published Proposition 5](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf)
- [arXiv v2](https://arxiv.org/pdf/0712.3327v2)
- [Lean paper proof](../../lean/InfoTheory/PaperProofs/Dms3PublishedRegion.lean)
- [Catalog entry](../../problems/degraded-message-sets-bc-three-receivers.md) and its paired frozen statement.
