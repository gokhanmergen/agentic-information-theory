---
id: undirected-network-coding-li-li
title: The Li–Li Conjecture for Undirected Multiple-Unicast Network Coding
summary: In undirected networks with many sender–receiver pairs, can mixing data at relay nodes (network coding) beat simple routing? The 2004 Li–Li conjecture said never. The Braverman–He counterexample gives a strict advantage for coding and has been verified in Lean.
status: solved
category: network-coding
posed_by: Zongpeng Li and Baochun Li
posed_year: 2004
tags: [network-coding, undirected-networks, multiple-unicast, li-li-conjecture]
lean_module: InfoTheory.Problems.UndirectedNetworkCodingLiLi
lean_file: lean/InfoTheory/Problems/UndirectedNetworkCodingLiLi.lean
formal_status: disproved
formal_status_note: "Lean checks the external Braverman–He witness in the frozen common-rate model: 19/20 coding versus at most 147/157 routing. The diagonal witness also refutes Li–Li’s published all-rate-vectors conjecture."
---

## Statement

Let $G = (V, E, c)$ be a finite **undirected** graph with symmetric nonnegative integer edge capacities $c(u, v) = c(v, u)$, together with $k \ge 1$ source–destination pairs $(s_1, t_1), \dots, (s_k, t_k)$ with $s_i \neq t_i$. In an undirected network, each edge $\{u, v\}$ of capacity $c(u, v)$ may be split arbitrarily between traffic flowing from $u$ to $v$ and from $v$ to $u$ (subject to total rate $\le c(u, v)$).

Let $\lambda_{\mathrm{route}}(G)$ denote the maximum symmetric fractional **multicommodity routing throughput** (the supremum $\lambda \ge 0$ such that $k$ concurrent flows of rate $\lambda$ from $s_i$ to $t_i$ can be routed simultaneously without exceeding edge capacities), and let $\lambda_{\mathrm{code}}(G)$ denote the maximum symmetric **network coding throughput** (allowing arbitrary coding at internal nodes). Clearly $\lambda_{\mathrm{code}}(G) \ge \lambda_{\mathrm{route}}(G)$.

**Li–Li Conjecture (2004):** For **every** undirected multiple-unicast network, network coding provides **zero** throughput advantage over fractional multicommodity routing:
$$\lambda_{\mathrm{code}}(G) = \lambda_{\mathrm{route}}(G).$$

## Background

In **directed** networks, network coding can dramatically outperform routing even for two unicast sessions (as demonstrated by the famous butterfly network, where coding achieves throughput $1$ vs. routing throughput $1/2$, and more generally the coding advantage can grow as $\Omega(|V|)$). In **undirected** networks, however, Li and Li (2004) observed that every undirected multiple-unicast example they examined had coding throughput equal to multicommodity flow throughput—unlike undirected *multicast* networks, where coding can achieve a constant-factor advantage up to $2$ (Agarwal–Charikar 2004).

The Li–Li conjecture (also known as the **undirected multiple-unicast conjecture**; Harvey, Kleinberg and Lehman posed it independently in 2004) was for two decades a central open problem in network coding. It was used as a *hypothesis* in complexity theory: lower bounds for oblivious and external-memory computation (Adler–Harvey–Jain–Kleinberg–Lehman 2006; Farhadi–Hajiaghayi–Larsen–Shi 2019) and an $\Omega(n\log n)$ bound for constant-degree Boolean circuits for integer multiplication (Afshani–Freksen–Kamma–Larsen 2019) were proved assuming it. Braverman, Garg, and Schvartzman (2017) showed that any strict coding advantage on one undirected instance can be amplified, by a tensor-product construction, to a polylogarithmic one. In October 2026 the conjecture was refuted (see below).

## What is known

- **Refuted (Oct 2026; three independent preprints, unrefereed).**
  - Braverman and He, "The Multiple Unicast Conjecture is False", arXiv:2610.10108v1
    (7 Oct 2026).
    - **Instance.** A 182-vertex, 735-edge bipartite subgraph of the point–line incidence
      graph of PG(2,9), with unit capacities and 157 sessions.
    - **Coding.** A causal scalar linear code over $\mathbb F_9$ uses every edge once and
      delivers all sessions, so $\lambda_{\mathrm{code}}\ge1$.
    - **Routing.** Every session has hop distance $\ge5$, so
      $\lambda_{\mathrm{route}}\le 735/(157\cdot5)=147/157$.
    - All data (edge set, vertex order, terminal pairs) is printed in its Appendix A.
  - X. Zhang, B. Li and Z. Li, "Network Coding Can Beat Routing in Undirected
    Multiple-Unicast Networks", arXiv:2610.09367v1 (7 Oct 2026).
    - A subcubic network with distinct leaf terminals, on which a binary linear block code
      beats fractional routing at a finite block length.
    - The authors formalized it in Lean 4 (github.com/iQua/li-li-conjecture; standard axioms
      per its README; not replayed here).
  - B. Li, Z. Li and S. Liu, arXiv:2610.20079 (v1 14 Oct 2026). A third counterexample,
    derived from the finite linear circuit in OpenAI's integer-multiplication preprint
    (Sep 2026) and applied to external-memory integer sorting.
  - By Braverman–Garg–Schvartzman amplification, the coding/routing gap on $n$-vertex
    undirected instances is $\Omega((\log n)^{c})$ for some $c>0$ (Braverman–He Cor. 1.2;
    Zhang–Li–Li Thm VI.2). The flow-cut gap keeps it $O(\log n)$.
  - **Catalog check (2026-11-28).** The Braverman–He certificate was recomputed independently
    from the printed data in exact $\mathbb F_9$ arithmetic: 157/157 sessions decode, every
    hop distance is 5, and $|E|=735$. The instance fits the catalog's Core models:
    routing $\le147/157$ by a potential argument, coding $\ge19/20$ with three parallel
    copies of the code. So the frozen `Statement` is false on paper, with the embedding of
    the code into the Lean code model at the level of a routine sketch. See
    `attempts/undirected-network-coding-li-li/2026-11-28-claude-opus-5-5-refutation-survey.md`,
    which also has a Lean plan.
- **Positive results (the conjecture holds on these classes).** The list follows the surveys
  in Zhang–Li–Li §I and Liu–Li–Li (arXiv:2610.33655) §II; the older sources were not re-read
  here.
  - $k = 1$ (max-flow/min-cut).
  - $k = 2$: Hu's two-commodity theorem (1963) makes the cut condition sufficient for
    routing, and coding rates satisfy the cut condition.
  - More generally, every class on which the cut condition guarantees fractional routing,
    e.g. Seymour's four-terminal theorem and Okamura–Seymour planar networks.
  - The Okamura–Seymour example, settled concurrently by Jain–Vazirani–Yuval, by
    Harvey–Kleinberg–Lehman and by Kramer–Savari (2006). Harvey–Kleinberg–Lehman also cover
    bipartite families generalizing it (informational dominance).
  - Classes on which the Qureshi–Thakor partition bound is tight.
  - Networks with at most six coding nodes (Yin–Li–Liu–Wang 2018).
  - Liu–Que–Li–Li (arXiv:2608.06070, 2026): at most five terminal locations, and two further
    structured classes.
  - Liu–Li–Li (arXiv:2610.33655v2, Oct 2026): coding feasibility, fractional-routing
    feasibility and single-sink routability coincide whenever the max-flow between every
    pair of destinations is at least the total demand. A corollary proves the
    Langberg–Médard (2009) conjecture. Cai, Han, Yang and Zang, "Proof of the Langberg–Médard
    Multiple Unicast Conjecture" (arXiv:2610.33497v1, same day), give an independent proof of
    the unit-capacity form of that conjecture.
- **Upper bound on the coding advantage.** Coding rates are bounded by the sparsity (the cut
  bound), and for $k \ge 2$ sessions the maximum concurrent flow is within $O(\log k)$ of
  the sparsity (Leighton–Rao; Linial–London–Rabinovich; Aumann–Rabani). So
  $\lambda_{\mathrm{code}}/\lambda_{\mathrm{route}} = O(\log k)$.
- **Undirected multicast contrast.** For undirected single-source multicast, coding can beat
  fractional Steiner-tree packing by at most a factor 2 (Li–Li 2004; Agarwal–Charikar 2004).
  For multi-source multicast an $\Omega(\log k)$ advantage was shown by Braverman–He (FOCS 2025).

## Formal statement and certificate

- The Lean statement (`Problems/UndirectedNetworkCodingLiLi.lean`, Core
  `undirectedRoutingThroughput` / `undirectedCodingThroughput`) was checked on 2026-11-27 and
  left unchanged. Both models match the text: undirected capacity shared across the two
  directions and across rounds, causal local encoding, and zero-error decoding at each sink.
- **Certificate** (`lean/InfoTheory/Known/Certificates/UndirectedNetworkCodingLiLi.lean`): no
  junk. Both sets contain `0` and are bounded by elementary cuts: `routing_le_srcCut`
  (`λ_route ≤ Σ_u cap(s₁,u)`) and `coding_le_dstCut` (`λ_code ≤ Σ_w cap(w,t₁)`, a counting
  argument on the exact code model). Regression ($k = 1$): on a single unit edge,
  `λ_route = λ_code = 1` (`liLi_singleEdge`). The inequality `λ_route ≤ λ_code` is not
  certified in general.
- **Lean disproof (2026-12-03).** `InfoTheory.Solutions.UndirectedNetworkCodingLiLi.disproof`
  proves `¬ Statement`. Coding throughput is at least $19/20$ using three parallel copies
  of the $\mathbb F_9$ code. The routing upper bound is $147/157$. The kernel verifier
  passed with standard axioms only. See the
  [verification attempt](../attempts/undirected-network-coding-li-li/2026-12-03-codex-attack-li-li.md).

## Literature and scope audit

Li and Li's Allerton 2004 Proposition 3.1 asks whether every coding-feasible rate vector is fractionally routable. Lean compares two suprema of common rates, using a narrower assertion on the diagonal of the full region. The external Braverman–He construction gives a rational diagonal witness. The local formalization establishes its coding and routing inequalities. The witness also applies to the ordinary per-slot model in the original question. The witness fixes one transmitting endpoint per edge. Pipelining independent batches gives each edge disjoint transmission slots and amortizes the bounded startup latency. This preserves the certified diagonal separation in the limiting rates, as detailed in the earlier source audit. The witness comes from the external preprint. The local contribution is the formalization and verification.

[Li–Li, Allerton version of record](https://iqua.ece.utoronto.ca/papers/allerton04.pdf) · [Braverman–He](https://arxiv.org/abs/2610.10108)

[Audit record](../attempts/undirected-network-coding-li-li/2026-12-05-sol-lit-audit.md)

## References

- Z. Li and B. Li, "Network coding: The case of multiple unicast sessions," *Proc. 42nd Allerton Conf. on Communication, Control, and Computing*, 2004.
- M. Adler, N. J. A. Harvey, K. Jain, R. Kleinberg, and A. R. Lehman, "On the capacity of information networks," *Proc. 17th ACM–SIAM SODA*, pp. 241–250, 2006.
- N. J. A. Harvey, R. Kleinberg, and A. R. Lehman, "On the capacity of information networks," *IEEE Trans. Inf. Theory*, 52(6):2345–2364, 2006.
- A. Agarwal and M. Charikar, "On the advantage of network coding for improving network throughput," *Proc. IEEE Information Theory Workshop (ITW)*, pp. 247–249, 2004.
- S. Jalali, M. Effros, and T. Ho, "On the impact of a single edge on the network coding capacity," *Proc. Information Theory and Applications Workshop (ITA)*, 2011.
- M. Braverman, S. Garg, and A. Schvartzman, "Coding in undirected graphs is either very helpful or not helpful at all," *Proc. 8th ITCS*, pp. 18:1–18:18, 2017.
- M. Braverman and Z. He, "The multiple unicast conjecture is false," arXiv:2610.10108v1, Oct. 2026.
- X. Zhang, B. Li, and Z. Li, "Network coding can beat routing in undirected multiple-unicast networks," arXiv:2610.09367v1, Oct. 2026 (Lean: github.com/iQua/li-li-conjecture).
- B. Li, Z. Li, and S. Liu, "Undirected multiple-unicast network coding and faster external-memory integer sorting," arXiv:2610.20079v4, 2026.
- S. Liu, Z. Li, and B. Li, "When multiple-unicast feasibility is equivalent to single-sink routability," arXiv:2610.33655v2, Oct. 2026.
- S. Liu, L. Que, Z. Li, and B. Li, "On the multiple-unicast conjecture: Beyond cut metrics," arXiv:2608.06070v1, Aug. 2026.
- M. Braverman and Z. He, "Undirected multicast network coding gaps via locally decodable codes," *Proc. 66th IEEE FOCS*, pp. 2796–2812, 2025.
- K. Cai, G. Han, M. Yang, and W. Zang, "Proof of the Langberg–Médard multiple unicast conjecture," arXiv:2610.33497v1, Oct. 2026.
