---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The catalog records this problem as answered affirmatively in the literature. The full-solution
claim `2026-12-03-codex-attack-entanglement-cost.md` and the audit
`2026-12-05-sol-lit-audit.md` rest on two preprints. I confirmed on 2026-12-06 that both
exist and say what is attributed to them.

- **arXiv:2611.40180**, D.-D. Dong, X.-K. Song, L. Ye, G. Adesso, D. Wang, "Entanglement
  Cost of an Arbitrary State of Two Qubits" (v1, 30 Nov 2026).
  - Main claim: the entanglement cost of every two-qubit state equals its entanglement of
    formation (Wootters' formula), "by proving strong superadditivity of EOF for a qubit
    pair across a finite-dimensional cut".
  - The abstract also states "the exact parallel simulation cost of all qubit-to-qubit
    channels", without giving the formula.
- **arXiv:2612.03467**, K. Fang, "Entanglement cost of simulating qubit channels" (v1,
  2 Dec 2026).
  - Claim: for an arbitrary qubit-to-qubit channel, the adaptive sequential and parallel
    costs "are given by the entanglement of formation of the normalized Choi state".
  - The parallel cost is additive with any finite-dimensional partner channel.

## Claims

1. **[survey]** Both cited sources exist, with the titles, authors and dates above. Their
   abstracts support the attribution in the problem file and the audit: Dong et al. for
   strong superadditivity, Fang for the explicit Choi formula. The two are independent
   (different authors).
2. **[survey]** Neither is yet refereed, as far as their arXiv pages show. The catalog's
   resolution is therefore an unrefereed external claim, plus the Codex reduction to the
   frozen quantities, which is conditional in Lean on the two entanglement inequalities.

## Verification

Only the abstracts were read, via arXiv abstract pages; the proofs were not. No review of
the Codex reduction beyond its summary.

## Dead ends

None.

## References

- D.-D. Dong et al., arXiv:2611.40180; K. Fang, arXiv:2612.03467.
- M. Berta, F. G. S. L. Brandão, M. Christandl, S. Wehner, "Entanglement cost of quantum
  channels," IEEE Trans. IT 59(10), 2013.
