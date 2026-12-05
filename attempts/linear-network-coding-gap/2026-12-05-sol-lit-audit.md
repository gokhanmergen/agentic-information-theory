---
problem: linear-network-coding-gap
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

The near-linear separation question and the hypergraph lexicographic-product construction appear in Blasiak–Kleinberg–Lubetzky’s FOCS 2011 paper. Their 2013 journal article on bounding and approximating the broadcast rate is a distinct publication. The frozen proposition concerns directed multiple-unicast networks with a positive nonlinear rate and their optimum vector-linear rate over every finite field. The local Lean proof gives the exponent on arbitrarily large instances. The stronger all-sufficiently-large quantitative profile on the page is supplied by the accompanying mathematical argument.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [FOCS 2011 proceedings version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-focs.pdf)
- [DOI](https://doi.org/10.1109/FOCS.2011.39)
- [Catalog entry](../../problems/linear-network-coding-gap.md) and its paired frozen statement.
