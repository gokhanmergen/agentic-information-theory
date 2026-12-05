---
problem: bayes-predictive-kl-consistency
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

Barron’s question concerns the expectation of forward KL from the truth to the one-step Bayesian predictive density. The frozen proposition asks for convergence of exactly this expected risk, with a countable truth and a countable KL-supporting prior. A counterexample in this subclass suffices for a negative answer to the general existence question. The certified spikes along deterministic sample sizes coexist with Barron’s vanishing Cesàro mean. This scope check does not change the solved status.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Barron, author-hosted chapter](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-a-audit.md`](2026-12-03-codex-publication-r2-a-audit.md).
- [Catalog entry](../../problems/bayes-predictive-kl-consistency.md) and its paired frozen statement.
