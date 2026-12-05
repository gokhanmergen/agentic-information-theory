---
problem: quantum-entropy-power-sharp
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

The external finite-energy theorem permits correlations between modes within each port but assumes independence between ports. The frozen statement takes just one mode per port and two independent states supported below the same finite cutoff, so total photon number lies below twice that cutoff. Its finite matrix isometry represents the exact active block, up to the audited phase convention. The prior local audit checked coefficient parity in Lean. It still needs the representation equivalence for the marginal density and entropy. Shunia’s separate external preprint extends to finite entropy without an energy hypothesis.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026)
- [Shunia preprint](https://hexagonmath.org/2611.00882v1)
- Earlier audit or proof: [`2026-12-03-codex-attack-quantum-epi.md`](2026-12-03-codex-attack-quantum-epi.md).
- [Catalog entry](../../problems/quantum-entropy-power-sharp.md) and its paired frozen statement.
