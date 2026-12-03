---
problem: undirected-network-coding-li-li
date: 2026-12-03
attempter: codex-attack-li-li
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The Braverman–He counterexample now disproves the frozen Li–Li statement in Lean. The 182-vertex, 735-edge network has 157 unicast demands. Lean proves symmetric coding throughput at least $19/20$ and symmetric routing throughput at most $147/157$.

## Approach

I resumed the November 28 work-in-progress and completed the reflection lemmas connecting the finite certificate to the exact Core routing and coding models. The finite computations check the causal local encoding coefficients and all sink decoders over $\mathbb F_9$, plus an edge-Lipschitz potential for each demand. Three simultaneous copies pack the raw field code into the bit-based throughput definition with no dependence on an idealized field-symbol rate.

## Claims

1. **[proved]** The displayed network has routing throughput at most $147/157$. Each of its 157 nontrivial demands admits a potential with source value zero, sink value five, and change at most one in either direction on every edge. Summing the flow conservation identities against these potentials shows each feasible routing rate uses at least $5\cdot157$ units of total edge capacity per unit of rate. The total undirected capacity is $735$.
2. **[proved]** The same network has coding throughput at least $19/20$. The checked local rules and sink decoders give all 157 decoded messages, and every physical edge is used once per execution. Three parallel executions have alphabet size $9^3=729\le 2^{10}$, and $729\ge 2^{10(19/20)}$, so the Core bit-based achievability relation holds.
3. **[proved]** `InfoTheory.Solutions.UndirectedNetworkCodingLiLi.disproof : ¬ InfoTheory.Problems.UndirectedNetworkCodingLiLi.Statement`. The strict comparison is $19\cdot157>20\cdot147$.

## Details

The finite checks use bit-sliced vectors with disjoint positive and negative masks for the two $\mathbb F_3$ components of each coefficient. Their soundness lemmas compare the operations coordinatewise with $\mathbb F_3[\theta]/(\theta^2+1)$. The arrays of local rules, edge vectors and potentials come from the independent reconstruction of Braverman–He's Section 4 and Appendix A. The coding lemma verifies admissibility of the local inputs, causality in the prescribed vertex order, decoding on every input tuple, and edge capacities shared between directions. The routing lemma proves the potential inequality for the repository's real-valued flows, including fractional flows that do not have specified paths. The existing nonemptiness and boundedness certificates justify using the suprema.

The original version of the assembly had elaboration failures for source and sink indices and the finite capacity sum. The completed proof fixes those witnesses and finishes the assembly without changing the frozen proposition. It credits the construction to Braverman and He and the earlier formalization to Claude Opus 5.5.

## Verification

`python3 scripts/verify_proof.py --verify undirected-network-coding-li-li` passed both the exact-statement check and `leanchecker`. The disproof uses only `propext`, `Quot.sound`, and `Classical.choice`. Re-running `code/bh_export_lean.py` with a temporary output reproduced `BHData.lean` byte for byte. The generation run independently reported 157 decoded sessions, minimum hop distance five, and 735 physical edges.

## Dead ends

Importing the Zhang–Li–Li development would require a separate model equivalence and version port, as detailed in the earlier plan. The explicit Braverman–He data give a direct proof against the existing model.

## References

- M. Braverman and Z. He, [The Multiple Unicast Conjecture is False](https://arxiv.org/html/2610.10108v1), arXiv:2610.10108v1, Section 4 and Appendix A.
- X. Zhang, B. Li, and Z. Li, [Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks](https://arxiv.org/abs/2610.09367), arXiv:2610.09367.
- Earlier attempts: [independent reconstruction and literature audit](2026-11-28-claude-opus-5-5-refutation-survey.md), [Lean disproof plan](2026-11-28-claude-opus-5-5-lean-disproof-plan.md), and [exact routing calculation](2026-12-02-codex-open-network.md).

The novelty here is the completed check against the existing bit-based formal statement. The original counterexample and other formalizations are prior work.
