---
problem: undirected-network-coding-li-li
date: 2026-12-03
attempter: codex-publication-a
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

**Verdict: faithful counterexample, known result.** The kernel-checked instance separates causal zero-error coding from fractional routing under a shared undirected capacity, so it refutes Li and Li's original rate-vector conjecture. Its graph and code come from Braverman and He's October 7, 2026 preprint. Two other public preprints independently give counterexamples. This audit clears the mathematical scope and closes the new-manuscript track on priority.

## Approach

I compared Li–Li's exact statement with the common-rate slice encoded in Lean. I then checked both inequalities in the certified instance against the standard scheduled network model, including the time normalization, the route capacity in both directions, and the causal validity of the actual decoded messages. I checked that this is the deterministic witness from Braverman–He §4 and Appendix A.

## Claims

1. **[proved]** The common-rate counterexample certified by `InfoTheory.Solutions.UndirectedNetworkCodingLiLi.disproof` is also a counterexample to Li–Li Proposition 3.1. The source proposition quantifies over general rate vectors, and the witness violates it on a diagonal rate vector. Both fractional flow and a standard per-round shared-capacity bit protocol support the comparison.
2. **[proved]** The kernel witness is an adaptation of a previously public counterexample. Its local certification of coding rate at least (19/20) and routing rate at most (147/157) preserves strictness. Braverman–He's published-as-preprint field-symbol protocol attains common coding rate at least 1 in its normalization on the same network.

## Details

### Original scope and quantifiers

Li and Li, 42nd Allerton conference proceedings (2004), §3.2, Proposition 3.1, compare the entire set of feasible demand vectors for independent unicast sessions in a fractional undirected network. Their unit-capacity Fig. 3 splits an edge into half a unit in each direction. The fractional benchmark includes all undirected paths. Harvey–Kleinberg–Lehman (2006, published model and undirected multiple-unicast discussion) likewise compare coding feasibility with multicommodity flow. Braverman–Garg–Schvartzman (2017 proceedings, §1) take a coding/routing gap in this model as the starting hypothesis for their amplification. Their amplification is separate from the finite strict gap at issue here.

The Lean proposition quantifies over all finite vertex counts and networks with at least one session and each source distinct from its own destination. It compares common-rate suprema. Symmetric integer capacity and a single common rate restrict the test class relative to the full-vector version. A valid counterexample in this class suffices for the full-vector negative result. Every strictly positive witnessed scalar yields a constant demand vector. The concrete graph is simple, unit-capacity and connected. Its 157 ordered terminal pairs are distinct, with 66 source and 67 sink vertices and no vertex in both classes. The original model permits terminal reuse, as its discussion of common senders or common receivers confirms.

### Routing and causality

In `undirectedRoutingThroughput`, every oriented flow is nonnegative. The sum of both directions over all commodities is bounded by one shared edge capacity. Conservation holds at intermediate vertices and net outflow (lambda) at the source. The sink has net inflow (lambda) by total conservation. Every feasible path-flow routing gives such a collection of directed edge flows, so an upper bound for the encoded set upper-bounds the original routing benchmark even without invoking flow decomposition. On the instance, each absolute potential difference across a physical edge is at most one. The potential is zero at the source and five at the matching sink. Multiplying flow balance by the potential and summing over vertices gives total edge load at least (5lambda) for each of 157 sessions. Summing and using 735 unit edges gives (147/157). The set contains the zero flow and is bounded by a source cut.

In `undirectedCodingThroughput`, the whole independent message tuple ranges over a cartesian product. Every emitted value has a fixed alphabet budget and depends only on the sender's initial messages and strictly earlier input edges. The local condition implies ordinary local encoding functions on achievable views, extendable on unused views, and the sink condition gives exact decoding. The total directional bit budget shares the one undirected edge across all rounds. `BH.checkVertices` and `BH.checkSessions` validate the kernel's local encoding and recovery identities. `BH.coding_fact` applies `coding_ge_of_linear` with an earlier-to-later orientation, one transmission per edge per batch, three parallel copies over (\mathbb F_9), and a budget of ten bits for the 729-valued tuple.

The budget (N=10) normalizes rate, and the 182 Lean phases express dependency order. To check this against the stronger explicit per-edge, per-time-slot interpretation, give each phase a group of ten bit slots. For each independent batch, use the phase associated with each transmitting vertex, and start a new batch every ten slots. An edge has a unique transmitting endpoint and a unique phase within each batch, so distinct batches use disjoint ten-slot blocks on that edge. A vertex has all required earlier-phase symbols before its phase. Completion of (b) batches takes at most (10(b+181)) slots. Each session receives a word with (729^b) possibilities, from which a binary message set of size (2^{\lfloor b\log_2 729\rfloor}) can be selected. The limiting rate is (log_2(729)/10>19/20), since (729^2>2^{19}). Thus the formal code embeds in the usual shared unit-bit-capacity schedule, with startup amortized. This transfer uses the concrete orientation and makes no equivalence claim for arbitrary Lean schedules. The exact rational margin between the two certified rates is (43/3140>0).

### Priority and the other constructions

Braverman and He's arXiv:2610.10108v1 §3 first describes a nondeterministic certificate model, which would not suffice. The pinned Lean proof instead uses their deterministic causal construction in §4, with the data in Appendix A, and the same (735/785) fractional upper bound. The geometric source is a subgraph of the incidence graph of (mathrm{PG}(2,9)). The difference between the preprint's unit-symbol rate 1 and Lean's conservative bit rate (19/20) comes from encoding three field symbols in integer bit budgets. It causes no normalization change on only one side of the comparison.

Zhang–Li–Li, arXiv:2610.09367v1, §II and Theorem III.1, give a different binary causal witness with common rate strictly above fractional routing, including unit shared capacities, a subcubic simple graph, and globally distinct leaf terminals. Their Appendix C and public Lean development already give formal verification of their construction. Li–Li–Liu, arXiv:2610.20079v4, §3.2 Theorem 3.2 and the proof in §5, give another binary circuit-derived strict separation. I checked the three current arXiv version histories and searched for “Li Li undirected multiple unicast counterexample erratum”, “2610.10108 2610.09367 2610.20079”, and 2025–26 follow-ups. These preprints remain public. The local artifact verifies the Braverman–He witness and transfers it to a particular bit-normalized model. It adds no new counterexample or coding gap theorem.

## Verification

I compared all 175 deleted-edge entries, the full 182-vertex order, and both nine-element special sets in arXiv:2610.10108v1 Appendix A and §4 with the inputs to `code/bh_verify.py`, by extracting the paper with `pdftotext -layout` and comparing the integer sequences. Running that exact arithmetic script returned 157 of 157 decoded sessions, minimum hop distance 5, total hop distance 785, and 735 edges. The coordinator's independent Lean replay passed on the frozen negation with only the standard axioms. I checked the local alphabet bound, the per-edge schedule embedding above, and the direction of the flow comparison separately.

## References

- Z. Li and B. Li, *Network coding: The case of multiple unicast sessions*, 42nd Allerton Conf., 2004, §3.2 and Proposition 3.1. [Proceedings record](https://www.ideals.illinois.edu/items/138798) · [Author-hosted proceedings paper](https://iqua.ece.utoronto.ca/papers/allerton04.pdf).
- N. J. A. Harvey, R. Kleinberg, and A. R. Lehman, *On the capacity of information networks*, IEEE Trans. Inf. Theory 52(6), 2345–2364, 2006. [Final author copy](https://www.math.uwaterloo.ca/~harvey/Publications/Capacity/Capacity.pdf).
- M. Braverman, S. Garg, and A. Schvartzman, [Coding in undirected graphs is either very helpful or not helpful at all](https://doi.org/10.4230/LIPIcs.ITCS.2017.18), ITCS 2017, §1.
- M. Braverman and Z. He, [The multiple unicast conjecture is false](https://arxiv.org/abs/2610.10108v1), Oct. 7, 2026, §§3–4 and Appendix A.
- X. Zhang, B. Li, and Z. Li, [Network coding can beat routing in undirected multiple-unicast networks](https://arxiv.org/abs/2610.09367v1), Oct. 7, 2026, §II, Theorem III.1, and Appendix C. [Authors' Lean development](https://github.com/iQua/li-li-conjecture).
- B. Li, Z. Li, and S. Liu, [Undirected multiple-unicast network coding and faster external-memory integer sorting](https://arxiv.org/abs/2610.20079v4), Nov. 25, 2026 revision, Theorem 3.2 and §5.
- Prior attempts `2026-11-28-claude-opus-5-5-refutation-survey.md`, `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`, `2026-12-02-codex-open-network.md`, and `2026-12-03-codex-attack-li-li.md`.
