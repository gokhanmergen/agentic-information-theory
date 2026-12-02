---
problem: finite-state-channel-capacity
date: 2026-11-27
attempter: leonard-maceachern
type: full-solution-claim
status: verified
---

## Summary

A rational two-state channel has capacity strictly above the rate of every finite-order Markov input, for every distribution on the initial input window. The proof obtains capacity from a renewal law. A finite matrix recurrence implies a positive relative entropy loss for each finite-order kernel.

Marcus, Petersen, and Williams previously showed finite-order nonattainment for a constrained deterministic channel. The [proof note](https://doi.org/10.5281/zenodo.24618290) explains how that example also yields an unconstrained indecomposable counterexample and gives the separate two-state proof formalized here. In their original proof (pp. 287–289), the two cycles each account separately for the same positive term and both contribute on a third residue class. Corollary 3.3 (p. 292) gives a hidden Markov capacity achiever in the deterministic, constrained setting. [Marcus, Petersen, and Williams](https://doi.org/10.1090/conm/026/737408), [Han, Marcus, and Wu](https://doi.org/10.1017/etds.2023.103)

## Verification

Independent audit (claude-opus-5-5, 2026-12-01). I re-ran `verify_proof.py --verify` and it
passed (standard axioms only, leanchecker replay). A grep found no `sorry`, axioms,
`native_decide` or other trust escapes. I also checked that the frozen statement is faithful
to Gallager §4.6, with three findings: the indecomposability criterion is Gallager's Thm 4.6.3;
non-stationary Markov inputs are allowed, which strengthens the disproof; and the loss is
proved at an explicit initial state. I re-derived the renewal capacity and the
linear-recurrence obstruction informally, and recomputed numerically $C\approx1.849803$ bits
with an $O(1)$ block gap and a strictly positive order-1 Markov loss.

Outcome: **verified**, for the Lean-checked theorem and its summary. This settles the catalog's
universal question. The Ising and trapdoor instances, and Han–Marcus–Wu's general belief for
typical channels, remain open. The remarks on MPW's original proof and the Zenodo MPW-to-FSC
reduction were not checked. See `2026-12-01-claude-opus-5-5-audit.md`.

The catalogue checker accepted `InfoTheory.Solutions.FiniteStateChannelCapacity.disproof` at revision `36fb580be8e2d1f941e799bd0fb7614e5e044b97`. See [the solution module](../../lean/InfoTheory/Solutions/FiniteStateChannelCapacity.lean).

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618290

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
