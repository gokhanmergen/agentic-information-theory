---
problem: mmse-dimension-single-crossing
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

The matrix result follows from Loewner monotonicity of $E_X(S)^{-1}-S$ in Reeves–Pfister–Dytso, Lemma 5 and Theorem 2. The printed direction in the sentence of Lemma 5 appears reversed. Equation (21), its lower and upper bounds, and the posterior-covariance derivative give the nondecreasing direction used here. The frozen proposition has $d\ge2$, finite support, and positive-definite $J$. It includes support on a proper affine subspace. For that case add arbitrarily small mixture mass at a fixed affinely spanning set and first decrease $J$ to $J-\epsilon I\succ0$. The smaller precision gives a strictly larger reference covariance at $S_0$, so the approximating input satisfies the hypothesis for sufficiently small mixture mass. The finite-input Gaussian posterior integral is continuous in the weights by dominated convergence on the fixed support. Pass to the limit in the weights and then in $\epsilon$.

Wu–Verdú's scalar periodic-profile theorem and numerical evidence predate the repository work. The repository's Cantor manuscript provides rigorous nonexistence of the MMSE dimension for the middle-thirds law and the larger-base binary Cantor family, and refutes the midpoint comparison. Those results use the audited published premises and numerical certificates recorded in the manuscript review. They answer the universal existence implication negatively. Characterizing which singular laws have an MMSE dimension, and when it equals information dimension, remains open.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Reeves–Pfister–Dytso, ISIT paper](https://par.nsf.gov/servlets/purl/10064522)
- [Cantor manuscript review](../../paper/cantor-mmse-midpoint-disproof/REVIEW.md)
- [Catalog entry](../../problems/mmse-dimension-single-crossing.md) and its paired frozen statement.
