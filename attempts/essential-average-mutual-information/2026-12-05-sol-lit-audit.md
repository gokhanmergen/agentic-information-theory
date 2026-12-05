---
problem: essential-average-mutual-information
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

The 1987 problem asks for estimates of the smallest proportion of mutual information retained by the best deterministic $M$-cell quantizer. The universal formula $(M-1)/(N-1)$ is a repository extrapolation. The verified $4\times3$ witness bounds $a(4,3)$ strictly below $2/3$, so it separates the proposed formula from the real optimum without determining the general constant. The earlier anchor $a(3,2)=1/2$ is separately certified. The public publisher record and prior source audit were available. The publisher's full chapter was not available through the public listing.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Abu-Mostafa, publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-d-audit.md`](2026-12-03-codex-publication-r2-d-audit.md).
- [Catalog entry](../../problems/essential-average-mutual-information.md) and its paired frozen statement.
