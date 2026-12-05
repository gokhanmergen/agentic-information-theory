---
problem: discrete-entropy-power-inequality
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

The frozen threshold may depend on the fixed order and tolerance but is uniform over the law, including countable integer support with the specified finite entropies. Liu’s Theorem 1.2 gives the fixed-order result for finite support on torsion-free abelian groups. The in-repo truncation argument uses convergence of the input and fixed-order convolution entropies under conditioning to handle the extra countable-support quantifier. It does not establish a simultaneous rate uniform over all convolution orders.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Liu v1](https://arxiv.org/abs/2609.00399v1)
- [Catalog entry](../../problems/discrete-entropy-power-inequality.md) and its paired frozen statement.
