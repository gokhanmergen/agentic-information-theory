---
problem: zero-error-feedback-variable-length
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

The frozen problem requires a deterministic causal feedback code, decoder stopping determined by ordinary channel outputs, and zero error on reachable stopping histories. A zero transition enables confirmation. Polyanskiy–Poor–Verdú's zero-error-with-termination bounds use a distinct termination mechanism. Their Eq. (133) quotes a weaker bound for ordinary zero-error VLF, and their BEC example has constant overhead directly. Combining a sequential likelihood threshold with a two-slot confirmation test gives the repository's verified channel-dependent $B/C+4/p$ overhead. The tests use classical Wald, Ville and Yamamoto–Itoh ingredients. The source search found first-order zero-error VLF and constant-overhead termination results, but no primary source stating the same general deterministic, ordinary-feedback bound. The result may be folklore.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Polyanskiy–Poor–Verdú, author copy, §IV-A](https://people.lids.mit.edu/yp/homepage/data/vbf_journal.pdf)
- Earlier audit or proof: [`2026-12-01-claude-opus-5-5-audit.md`](2026-12-01-claude-opus-5-5-audit.md).
- [Catalog entry](../../problems/zero-error-feedback-variable-length.md) and its paired frozen statement.
