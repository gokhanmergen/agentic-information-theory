---
problem: li-medard-conjecture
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

The frozen proposition quantifies over balanced Boolean maps, every interior BSC crossover and $1<q\le2$. Write the correlation as $1-2\alpha$. Yu’s theorem covers the open order interval conditional on its Proposition 2. The $q=2$ endpoint is the degree-one Fourier bound by Parseval. The independently checked computer-assisted Hellinger input is itself an external manuscript. This claim does not cover arbitrary output bias or wider ranges of the order.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Yu v1](https://arxiv.org/abs/2611.00868v1)
- [OpenAI Hellinger preprint](https://github.com/openai/math/tree/main/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026)
- [Catalog entry](../../problems/li-medard-conjecture.md) and its paired frozen statement.
