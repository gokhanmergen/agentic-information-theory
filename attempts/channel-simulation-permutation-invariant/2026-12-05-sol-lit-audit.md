---
problem: channel-simulation-permutation-invariant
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

The frozen proposition asks for all sufficiently large blocklengths at every strict rate $R>I(A;B)$, with no shared seed and only events invariant under the same permutation on both sequences. Such events are exactly unions of joint types. Apply Cuff's Theorem II.1 with auxiliary $B$ at an intermediate rate and sufficient shared randomness. The joint-type law is a mixture of the seed-conditioned laws. By Carathéodory it needs at most the number of joint types, which is polynomial in blocklength. The sender privately samples this smaller seed and includes it with the original message at $o(n)$ additional bits. This proves the strict-rate claim as a consequence of published prior art. The local formalization uses a direct type-covering argument.

At the exact budget $\lfloor 2^{n I(A;B)}\rfloor$, take $B=A$ with a nonuniform Bernoulli input. The invariant equality test requires essentially lossless recovery. For any stochastic encoder and decoder the sum of success probabilities conditional on each input is at most the message count. Thus success is at most the mass of the most probable strings of that cardinality. The nonzero variance of the single-letter surprisal and the central limit theorem prevent this mass from tending to one at the exact budget. The infimum achievable rate is still $I(A;B)$. The published book's public listing identifies §25.2*. The problem wording was compared to the 2024 author version.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Cuff, Theorem II.1](https://arxiv.org/pdf/1208.4415)
- [Polyanskiy–Wu, §25.2*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=527)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-b-audit.md`](2026-12-03-codex-publication-r2-b-audit.md).
- [Catalog entry](../../problems/channel-simulation-permutation-invariant.md) and its paired frozen statement.
