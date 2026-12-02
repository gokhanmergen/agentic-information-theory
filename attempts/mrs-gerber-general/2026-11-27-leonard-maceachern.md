---
problem: mrs-gerber-general
date: 2026-11-27
attempter: leonard-maceachern
type: partial-result
status: verified
---

## Summary

Adding two independent draws from (2/3, 1/6, 1/6) modulo three gives (1/2, 1/4, 1/4). This pair supplies one endpoint of a strict Jensen violation at weight 10⁻⁶ for minimum sum entropy with both laws optimized.

The catalogue’s counterexample modulo 6 uses subgroups of orders 2 and 3 and leaves the odd-prime case open. Our counterexample modulo 3 settles the smallest odd prime and disproves the assertion that convexity holds for every odd prime. The individual cases for primes p ≥ 5 remain open in the catalogue. [Catalogue discussion](https://github.com/gokhanmergen/information-theory-problems/blob/e10f9ee4985e9f655d01ab2ebb50f43495ca91d7/problems/mrs-gerber-general.md)

## Claims

1. **[proved]** The minimum sum entropy modulo three fails convexity in the first input entropy for both the exact-entropy and lower-bound constraints.

## Approach

Write F(u,v) for the minimum sum entropy with the two input entropy constraints. In bits, set L = log₂ 3, v = L − 1/3 and λ = 1/1,000,000. The law (2/3, 1/6, 1/6) has entropy v. Its convolution square is (1/2, 1/4, 1/4), of entropy 3/2. A uniform input at the other endpoint has uniform output.

Every ternary law of entropy at least v has collision probability at most 1/2. This follows by bounding the entropy on the collision-probability boundary by quadratic interpolation of x log x and also follows from Harremoës and Topsøe’s sharp entropy bound. The ternary convolution formula then bounds the squared deviation from uniform after convolution by one quarter of the first input's squared deviation. When the first input has entropy at least L − λ/3, each of its probabilities satisfies |3pᵢ−1| ≤ 0.003. Local quadratic estimates for relative entropy give F(L−λ/3,v) ≥ L−cλ/3, with c = 1003/(4·997). [Harremoës and Topsøe, Theorem 2.5(i)](https://doi.org/10.1109/18.959272)

The endpoint distributions give λF(v,v)+(1−λ)F(L,v) ≤ L−(λ/2)log₂(9/8). This is strictly smaller than L−cλ/3, by the integer inequality 9⁵³ > 2⁹·8⁵³. Thus the chord joining the two endpoints lies below the interior value.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): `lake build InfoTheory.Solutions.MrsGerberTernaryPrime` succeeded. The module's closing `run_cmd` axiom gate allows only `propext`, `Classical.choice` and `Quot.sound`. `lake env leanchecker` on the module exited 0. `ternary_disproof` has type literally `¬ InfoTheory.Problems.MrsGerberGeneral.Statement` (the frozen file passed the statement-hash lock in the same session). `exact_entropy_reverse_jensen` encodes Jog–Anantharam's equality-constrained $f_{\mathbb Z_3}$; its `sInf` cannot be a junk value, because the strict inequality forces the middle set to be nonempty. The informal numbers were re-checked independently:

- $H(2/3,1/6,1/6)=\log_2 3-1/3$, and its convolution square is $(1/2,1/4,1/4)$ with entropy $3/2$;
- on an $N=3000$ grid of $\Delta_3$, the maximum collision probability subject to $H\ge\log_2 3-1/3$ is $1/2$;
- $2c/3=0.16767<9/53<\log_2(9/8)$, and $9^{53}>2^9\cdot 8^{53}$ holds.

The Approach prose is a sketch; the Lean development is complete. The checker line quoted below refers to the $\mathbb Z/6\mathbb Z$ file, as the maintainer note says. Prior numerical evidence (Goldin–Burshtein 2015) is correctly credited. Status: verified (AI audit; not human-reviewed). See `2026-12-01-claude-opus-5-5-audit.md`.

*Maintainer note (merge of PR #11, 2026-11-29):* the checker line below verifies the existing
Z/6Z `disproof` already on main, not the ternary result. The ternary results
`ternary_disproof` and `exact_entropy_reverse_jensen` live in
`lean/InfoTheory/Solutions/MrsGerberTernaryPrime.lean`. They were built and kernel-replayed
(`leanchecker`) on the merge result, and the module's closing `run_cmd` checks that only standard
axioms are used. CI builds that module separately; the import and `run_cmd` that the PR added to
`Solutions/MrsGerberGeneral.lean` were moved into the new module so the audited Z/6Z file is
unchanged. An AI review checked the q = 3 mathematics by hand: the witness (2/3, 1/6, 1/6) has entropy
log₂3 − 1/3, `collision_of_entropy`, the `sqDev_conv` identity, and the final inequality
2⁹ < (9/8)⁵³. This contradicts Jog–Anantharam's remark that convexity "appears to hold for Z3".
It has not been human-reviewed. The catalog problem itself was already settled by the Z/6Z disproof,
so this is a partial result: the first prime case.

The catalogue checker accepted InfoTheory.Solutions.MrsGerberGeneral.disproof at revision 36fb580be8e2d1f941e799bd0fb7614e5e044b97. [Lean source](../../lean/InfoTheory/Solutions/MrsGerberTernaryPrime.lean)

    STATEMENT LOCK CHECK PASSED: 130 frozen files match SHA-256 hashes.
    VERIFIED mrs-gerber-general: OK disproof of InfoTheory.Problems.MrsGerberGeneral.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)

## References

Jog and Anantharam proposed separate convexity for every finite abelian group. Goldin and Burshtein reported numerical evidence of ternary nonconcavity for the equivalent entropy-deficit optimization and derived its near-uniform spectral bound. [Jog and Anantharam, equation (3) and Conjecture 1](https://arxiv.org/pdf/1207.6355v1#page=3) · [Goldin and Burshtein, 2015, §III](https://arxiv.org/abs/1502.02925v1) · [Goldin and Burshtein, 2018, equation (13) and Figure 7](https://doi.org/10.1109/TIT.2018.2865742)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618281

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
