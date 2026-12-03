---
problem: marton-inner-bound-tightness
date: 2026-12-03
attempter: codex-attack-bc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The two-letter lower-bound half of the Huang–Liu–Liu verification compiles in Lean against the exact Core broadcast-channel definitions. The lifted Appendix A witness has Marton objective at least $0.60168623$ nats. The conjectured equality for the frozen statement now reduces to verifying the one-letter upper bound.

## Approach

I resumed the attempt-side sources left at the November 28 checkpoint and compiled the chain with the pinned toolchain. LiftBound and HLL42 compiled without changes to the saved proof. I exposed the stronger rational inequality already available from its entropy estimates, then used it to prove the witness threshold needed by the earlier reduction.

## Claims

1. **[proved]** `InfoTheory.HLL.hll42_witness` verifies that the lifted Appendix A law has two-letter Marton objective at least $0.60168623$ nats for HLL's explicit channel.
2. **[proved]** `InfoTheory.HLL.not_statements_of_hll40` gives
   `HLL40 → ¬ BroadcastChannel.Statement ∧ ¬ MartonInnerBoundTightness.Statement`.
   The antecedent is the one-letter bound at $0.3008427$ nats for that same channel.

## Details

The source of the proof is the earlier Claude Opus 5.5 checkpoint. Its lifting theorem averages the independent revealed selectors and charges the expected number of active labels. The lower bound uses the actual $I(U;V\mid W)$ of the Appendix A law. Ten entropy enclosures are obtained by exact rational certificates, log bounds, and finite evaluation with `decide +kernel`. The witness theorem combines these estimates, the exact rational label credit, and $\ln N=2{,}000{,}000\ln 2$. Its strict slack over the $0.6016855$-nat threshold proves `hll42`. Applying the existing reduction eliminates that premise.

The parallel [broadcast attempt](../broadcast-channel/2026-12-03-codex-attack-bc.md) evaluates the shaped selector outcomes and uses a smaller label alphabet. Its arithmetic uses Arb and the earlier interval certificate. The Lean result in this file concerns HLL's original explicit instance.

## Verification

The twelve modules in [the build script](lean/build.sh) compiled from an empty auxiliary output directory with Lean 4.36.0. The dependency cache provided the unchanged Core, Mathlib, and textbook Marton achievability modules. `#print axioms` on both headline theorems and `hll42` gives only `propext`, `Classical.choice`, and `Quot.sound`. A separate `leanchecker` replay passed for all twelve modules. The build script runs those replays sequentially to limit memory use.

## Dead ends

The smaller instance still needs a one-letter global bound of the same kind as the original. The interval certificate covers the finite list of reduced auxiliary optimizations. Proving `HLL40` in Lean also needs the cardinality reduction and the analytic link from that certificate to the full one-letter region, as detailed in the previous plan. No solution file for either frozen statement follows from the two-letter witness alone.

## References

- [Huang–Liu–Liu](https://arxiv.org/html/2608.19869v1), arXiv:2608.19869v1, §III-D, equations (40), (42), (51) and (52), and Appendix A.
- Earlier attempts: [counterexample audit](2026-11-26-claude-opus-5-5-hll-counterexample-audit.md), [one-letter certificate](2026-11-27-claude-opus-5-5-independent-certificate.md), [lifting verification](2026-11-27-claude-opus-5-5-lifting-verification.md), [one-letter kernel plan](2026-11-28-claude-opus-5-5-hll40-kernel-plan.md), [conditional Lean reduction](2026-11-28-claude-opus-5-5-lean-disproof-plan.md), [weighted binary dual](2026-12-01-claude-opus-5-5-binary-weighted-dual.md), and [common/private support directions](2026-12-02-codex-open-network.md).

This is a verification and strengthening of the saved Lean argument for the published preprint's witness. The stronger rational lower bound makes the available slack explicit. The underlying lifting bound and the counterexample construction are credited to the cited sources.
