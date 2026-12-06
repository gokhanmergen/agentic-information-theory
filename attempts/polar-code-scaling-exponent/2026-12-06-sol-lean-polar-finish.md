---
problem: polar-code-scaling-exponent
date: 2026-12-06
attempter: sol-lean-polar-finish
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

Lean proves the frozen fixed-kernel scaling statement for the binary symmetric channel under Arıkan successive cancellation. The kernel selection theorem gives one invertible binary kernel per target exponent, with a uniform entropy-potential bound over finite-output binary-input memoryless symmetric channels.

## Approach

The formalization follows the field-multiplication construction from the December 3 attempts and the December 5 mathematical audit. An invertible multiplication matrix specifies the encoder and its inverse supplies a family of prefix hashes. A finite test budget controls all monotone quantile brackets and both endpoint distance events for the same scalar.

## Claims

1. **[proved]** For every $\varepsilon>0$, one fixed invertible binary kernel contracts the entropy potential uniformly over finite-output BMS channels. [Uniform contraction](../../lean/InfoTheory/Solutions/PolarCodeScalingExponentSupport/UniformContraction.lean)
2. **[proved]** The entropy of the frozen tensor bit-channel agrees at every depth with the entropy obtained by following the corresponding sequence of transforms on the BMS channel state. [Tensor entropy](../../lean/InfoTheory/Solutions/PolarCodeScalingExponentSupport/TensorEntropy.lean)
3. **[proved]** The exact frozen decoder on $\mathrm{BSC}(p)$ achieves block error at most $\eta$ and rate gap at most $c(\ell^m)^{-1/(2+\varepsilon)}$ for every sufficiently large depth $m$. [Frozen statement proof](../../lean/InfoTheory/Solutions/PolarCodeScalingExponent.lean)

## Details

1. The center estimate uses finite reliability labels, physical degradation, and monotone quantile brackets of entropy width at most $3/n$. The bracket coupling remains a physical degradation after the child transform. For each bracket and qualifying prefix length, the left test truncates individually heavy words and bounds the prefix entropy deficit. The right test truncates individually light words and bounds the residual entropy by list decoding. Near entropy zero, the suffix-coset distance controls a Bhattacharyya overlap sum. Near entropy one, the inverse-prefix column distance controls the Walsh squared-bias sum. Summing the finite test probabilities permits choosing a single multiplier. The power estimates close all three regimes.
2. The recursive factorization applies to an arbitrary finite-output BMS state. The observation reindexing preserves both the physical outputs and the lexicographic raw prefix at each step. The induction starts at the BSC and identifies the adapted entropy exactly with the quantity used by the frozen decoder analysis.
3. The operational criterion applies the uniform contraction to this recursion and then uses the exact SC first-error bound to select the information sets. Its conclusion refers to the fixed kernel, tensor lengths and error functional in the frozen statement.

## Verification

Lean 4.36.0 built the solution target in 6,561 jobs. The root theorem's explicit axiom check reports `[propext, Classical.choice, Quot.sound]`.

```text
VERIFIED polar-code-scaling-exponent: OK proof of InfoTheory.Problems.PolarCodeScalingExponent.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
CATALOG CHECK PASSED: 153 total problems (127 open/attempted/partially-solved), all Lean Core & Problem statements clean.
```

Individual `lake env leanchecker` replays passed for all 42 new or modified Lean modules. `python3 build.py` rendered the site with 143 active problems, including 16 solved here.

## References

- [Scheduled mathematical proof](2026-12-03-codex-scheduled.md)
- [Adversarial proof review](2026-12-03-codex-wave-polar.md)
- [Field-multiplier ensemble and finite certificate](2026-12-03-codex-attack-polar-scaling.md)
- [Mathematical and Lean scope audit](2026-12-05-sol-lean-polar-audit.md)
- [Primary-source scope audit](2026-12-05-sol-lit-audit.md)
