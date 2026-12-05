---
problem: undirected-network-coding-li-li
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

Li and Li's Allerton 2004 Proposition 3.1 asks whether every coding-feasible rate vector is fractionally routable. Lean compares two suprema of common rates, using a narrower assertion on the diagonal of the full region. The external Braverman–He construction gives a rational diagonal witness. The local formalization establishes its coding and routing inequalities. The witness also applies to the ordinary per-slot model in the original question. The witness fixes one transmitting endpoint per edge. Pipelining independent batches gives each edge disjoint transmission slots and amortizes the bounded startup latency. This preserves the certified diagonal separation in the limiting rates, as detailed in the earlier source audit. The witness comes from the external preprint. The local contribution is the formalization and verification.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Li–Li, Allerton version of record](https://iqua.ece.utoronto.ca/papers/allerton04.pdf)
- [Braverman–He](https://arxiv.org/abs/2610.10108)
- Earlier audit or proof: [`2026-12-03-codex-publication-a-audit.md`](2026-12-03-codex-publication-a-audit.md).
- [Catalog entry](../../problems/undirected-network-coding-li-li.md) and its paired frozen statement.
