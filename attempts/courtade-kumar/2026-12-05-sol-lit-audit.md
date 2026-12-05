---
problem: courtade-kumar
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

Chen et al.'s theorem covers arbitrary Boolean functions of a uniform binary cube under independent BSC noise, with the bound in binary entropy units. The frozen statement uses interior crossover and permits $n=0$. At $n=0$ the input is constant and the mutual information is zero. This adds only a trivial case to the positive-dimension theorem. The local bridge identifies the mutual information functionals and reduces the statement to the external target. Independent preprint proofs strengthen the evidence. No refereed version was identified in this audit, and the local verifier has no unconditional solution. Under the same policy as the SIC entry, the catalog therefore carries `attempted` and `claimed-resolved` with the external Lean evidence stated explicitly.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Chen et al., v2](https://arxiv.org/abs/2609.24931v2)
- [External Lean source](https://github.com/dpwoodru/general-courtade-kumar-lean)
- Earlier audit or proof: [`2026-11-27-claude-opus-5-5-lean-bridge.md`](2026-11-27-claude-opus-5-5-lean-bridge.md).
- [Catalog entry](../../problems/courtade-kumar.md) and its paired frozen statement.
