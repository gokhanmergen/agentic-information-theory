---
problem: variable-length-rd-infinite-dmax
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

The frozen question gives the deterministic encoder a countable output alphabet and constrains expected squared error and output entropy. Li–El Gamal's published Theorem 2 applies to arbitrary-alphabet sources and to a nonnegative distortion allowed to take infinite values. Its proof gives two deterministic encoders whose weighted average has the desired distortion and a one-shot entropy bound. Apply it to an $m$-sample source at distortion $D'<D$. Time share the two encoders deterministically on long sequences of independent $m$-blocks. Scalar quantization handles leftover samples. Continuity of the finite convex information rate-distortion function at $D>0$ permits $D'\uparrow D$. The one-shot logarithmic overhead vanishes per sample as $m$ grows. The existing Lean proof gives a different direct construction with pointwise distortion control. Li–El Gamal's theorem concerns the expected-distortion, positive-rate-slack statement. It does not give an exact finite-block entropy budget $nR^{(I)}(D)$ or pointwise distortion control.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Li–El Gamal, Theorem 2](https://doi.org/10.1109/TIT.2018.2865570)
- [Polyanskiy–Wu, §25.1](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=516)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-b-audit.md`](2026-12-03-codex-publication-r2-b-audit.md).
- [Catalog entry](../../problems/variable-length-rd-infinite-dmax.md) and its paired frozen statement.
