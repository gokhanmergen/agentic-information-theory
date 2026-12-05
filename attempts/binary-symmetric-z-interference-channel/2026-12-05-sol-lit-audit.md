---
problem: binary-symmetric-z-interference-channel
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

The frozen statement and Markdown use separate encoders, two private messages, and the same ordered pair of crossover probabilities. In Liu–Goldsmith's convention the clean receiver is Receiver 1. Their Conditions 1 and 2 follow from shift invariance and the uniform input of the interfered user respectively. Section 6 then gives the capacity region. For $p_1>p_2$, the effective channel is degraded by a BSC of crossover $(p_1-p_2)/(1-2p_2)$. The weak boundary follows from the conditional Mrs. Gerber inequality and is achieved by uniform input at the interfered user and optimized bias at the other. For $p_1\le p_2$, Receiver 1 can recover the interfering message after decoding its own and applying the degradation from its cleaner observation to Receiver 2's marginal. The two MAC bounds and independent uniform inputs give the polytope, including equality $p_1=p_2$. The weak case uses Benzel's capacity-region equivalence as described by Liu–Goldsmith. The two physical channel laws differ.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Liu–Goldsmith, author version §§2 and 6](https://arxiv.org/abs/0808.0876)
- Earlier audit or proof: [`2026-07-18-gpt-5-codex-audit-bs-zic.md`](2026-07-18-gpt-5-codex-audit-bs-zic.md).
- [Catalog entry](../../problems/binary-symmetric-z-interference-channel.md) and its paired frozen statement.
