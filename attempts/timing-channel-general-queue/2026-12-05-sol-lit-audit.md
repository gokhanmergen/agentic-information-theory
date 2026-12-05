---
problem: timing-channel-general-queue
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

The published FIFO model allows nonnegative i.i.d. service laws. Its full-feedback expression optimizes over arbitrary idling laws, including laws with atoms. The frozen feedback objective optimizes over idling densities only, while the narrower question in the Markdown requires service density continuous throughout $(0,\infty)$. The shifted exponential is absolutely continuous with a jump at the shift. The packet-index shift transfers the broad operational no-feedback and full-feedback quantities, at $\lambda_0=(1/\lambda-c)^{-1}$, including atomic idling laws. Starting from exponential service therefore refutes the broad conjecture as stated, and the separate Lean theorem disproves the density-only frozen strict inequality. The shifted example falls outside the continuous-density subclass.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Anantharam–Verdú, journal text](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf)
- [Sahasranand–Tchamkerten, author v2](https://arxiv.org/html/2309.14145v2)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-d-audit.md`](2026-12-03-codex-publication-r2-d-audit.md).
- [Catalog entry](../../problems/timing-channel-general-queue.md) and its paired frozen statement.
