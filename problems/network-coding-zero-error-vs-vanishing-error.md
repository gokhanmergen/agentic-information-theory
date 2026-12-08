---
id: network-coding-zero-error-vs-vanishing-error
title: Zero-Error versus Vanishing-Error Capacity of Network Coding (the Edge-Removal Problem)
summary: When relay nodes may mix data from several independent sources, is every rate reachable with vanishing error probability also reachable with no decoding errors at all? This is known for single-source multicast, co-located sources and undirected networks, and open for directed acyclic networks. It is tied to the edge-removal problem.
status: attempted
category: network-coding
posed_by: Michael Langberg and Michelle Effros
posed_year: 2011
tags: [network-coding, zero-error, edge-removal, capacity-region, multi-source]
lean_module: InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
lean_file: lean/InfoTheory/Problems/NetworkCodingZeroErrorVsVanishingError.lean
---

## Statement

A **network** $\mathcal N$ is a finite directed acyclic graph $G = (V, E)$ with unit-capacity
edges, $K$ independent sources located at vertices $s_1, \dots, s_K$ (several sources may share
a vertex), and a demand set $D(v) \subseteq [K]$ for each vertex $v$.

A **block code** of length $t$ with $M$ messages per source works as follows.
- The messages $W = (W_1, \dots, W_K)$ are uniform on $[M]^K$.
- Every edge carries one of $2^t$ symbols.
- The symbol on an edge $u \to v$ is a function of the symbols on the edges into $u$ and of the
  messages of the sources located at $u$.
- Each vertex $v$ outputs, for each $i \in D(v)$, an estimate $\hat W_{v,i}$ that depends only on
  the symbols on the edges into $v$ and on the messages of the sources at $v$.

Fix $R \ge 0$ and put $M_t = \max(1, \lfloor 2^{tR} \rfloor)$.
- $R$ is **vanishing-error achievable** if for every $\varepsilon > 0$ and all sufficiently
  large $t$ there is a length-$t$ code with $M_t$ messages and
  $\Pr[\exists v,\ \exists i \in D(v) : \hat W_{v,i} \ne W_i] \le \varepsilon$.
- $R$ is **zero-error achievable** if for all sufficiently large $t$ there is a length-$t$ code
  with $M_t$ messages and $\hat W_{v,i} = W_i$ for every message tuple, every $v$ and every
  $i \in D(v)$.

Let $C_\varepsilon(\mathcal N)$ and $C_0(\mathcal N)$ be the suprema of these rates (the
symmetric vanishing-error and zero-error capacities). Clearly $C_0(\mathcal N) \le
C_\varepsilon(\mathcal N)$.

**Question (Langberg–Effros 2011).** Does
$$C_0(\mathcal N) = C_\varepsilon(\mathcal N)$$
hold for every directed acyclic network $\mathcal N$? Equivalently (see below), do the zero-error
and vanishing-error capacity regions of every acyclic network coding instance coincide?

The **edge-removal problem** (Ho–Effros–Jalali 2010) asks the companion question. Let
$\mathcal N^{\lambda, e}$ be $\mathcal N$ with one extra edge $e$ of capacity $\lambda$. Does
removing $e$ lower the achievable rates by at most $O(\lambda)$ (the strong form), or at least
by an amount that vanishes as $\lambda \to 0$? The asymptotic form asks whether
$\mathcal R(\mathcal N) = \lim_{\lambda \to 0} \mathcal R(\mathcal N^{\lambda, e})$ for
every instance and every $e$. Langberg and Effros showed that the two
questions are, in their words, "loosely speaking" equivalent (details below).

## Background

For single-source multicast, Yeung (2008, Ch. 18, Remark 2 after Thm 18.3, p. 431) notes that
the max-flow bound still binds "even if we allow an arbitrarily small probability of decoding
error in the usual Shannon sense". Linear codes meet that bound with zero error. So in this case
zero error costs nothing. For multi-source networks Yeung (2008, Ch. 21, Def. 21.2, p. 512)
defines achievability with vanishing error. Song, Yeung and Cai (2003) had developed the
zero-error multi-source framework, with inner and outer bounds in terms of the entropy region
$\Gamma^*_n$ (cited as [330] in the Ch. 21 Historical Notes, p. 540). Whether the two notions
give the same capacity is not settled in either source.

For dependent sources, allowing error does help, as Langberg and Effros (2011) note for the
Slepian–Wolf setting (Witsenhausen 1976). In network coding the sources are independent, and Langberg and Effros (2011) asked whether a rate
advantage from $\varepsilon$-error then still exists. They proved the question is tied to the
edge-removal problem of Ho, Effros and Jalali (2010): how much capacity can be lost when a
single edge is removed. Later work tied edge removal to index coding, to the reduction of
$k$-unicast to 2-unicast and to strong converses. The undirected case was settled in 2021; the
directed acyclic case is still open.

## What is known

- **Single-source multicast.** Zero-error and vanishing-error capacities both equal the min
  over sinks of the max-flow (Ahlswede–Cai–Li–Yeung 2000; Li–Yeung–Cai 2003; Yeung 2008,
  Ch. 18–19).
- **Co-located sources.** If all sources sit at one node, $\varepsilon$-error gives no rate
  advantage.
  - Chan and Grant (ISIT 2010; journal version IEEE Trans. Inf. Theory 2014, Thm III.1)
    proved this via entropy functions. They also covered a "super-node" setting: a node that
    knows all source messages and has low-capacity edges to every source node (as described
    by Langberg–Effros 2011).
  - Langberg and Effros (2011, Thm 1) gave a constructive proof: an $\varepsilon$-error code of
    rate $R$ and length $n$ becomes a zero-error code of the same length and rate
    $R(1 + \log(1-\varepsilon)/(Rn) - 2\log(Rn)/(Rn))$, by random binning at the source.
- **Index coding.** The same holds for index coding (Langberg–Effros 2011, Thm 2).
- **Linear codes.** For codes restricted to be $q$-linear, zero-error and $\varepsilon$-error
  achievability coincide, because a linear code that errs at all errs with probability at
  least $1 - 1/q$ (Chan–Grant 2014, §IV). This does not touch the general problem.
- **Undirected networks: settled.** Langberg and Effros (ISIT 2021, arXiv:2005.10315) proved
  that removing a capacity-$\lambda$ edge from an undirected network lowers each rate by at
  most $c\lambda$, with $c$ depending only on the edge capacities (Thm 1, arXiv numbering).
  With Thm 3.1(a) of Langberg–Effros (2020), this gives
  $\mathcal R(\mathcal I) = \mathcal R_0(\mathcal I)$ for every undirected instance
  (Cor. 2). They state: "Whether it is possible to prove similar results for directed
  networks remains an open question."
- **The equivalence with edge removal.**
  - Langberg–Effros (2011, §V, Thms 3–4) show that an "error-reduction" statement at a fixed
    blocklength (an $(\varepsilon' + (1-\varepsilon')\varepsilon, R, n)$-feasible instance is
    $(\varepsilon', R - c_1\alpha, n)$-feasible) holds if and only if an edge-removal
    statement with linear loss holds (removing a capacity-$\alpha$ edge costs at most
    $c_2\alpha$).
  - Corollary 5.1 there: if removing an edge whose capacity vanishes with the blocklength has
    vanishing effect on capacity, then every vanishing-error achievable rate is zero-error
    achievable. "We stress that the former assumption is currently open."
  - The journal version (IEEE Trans. Inf. Theory 2020) also ties edge removal to the
    $\delta$-dependence problem: how much capacity slightly dependent sources can gain. Its
    Thm 3.1(a), as used by Langberg–Effros 2021: for every instance $\mathcal I$ and
    $R \in \mathcal R(\mathcal I)$ there are an instance $\mathcal I_1$ with
    $\mathcal R_0(\mathcal I_1) = \mathcal R_0(\mathcal I)$ and an edge $e$ such that
    $R \in \mathcal R_0(\mathcal I_1^{\lambda, e})$ for every $\lambda > 0$. So the zero-error
    vanishing-edge-removal statement for all instances implies $\mathcal R = \mathcal R_0$ for
    all instances.
- **Edge removal holds on special classes** (Ho–Effros–Jalali 2010; Jalali–Effros–Ho 2011,
  as summarized by Langberg–Effros 2021): co-located sources, codes restricted to linear
  encoding, removal of an edge that enters a terminal with no outgoing edges, "as well as
  other families". Wei, Langberg and Effros (arXiv:1907.01133, 2019) give sufficient
  conditions on the function carried by the removed edge.
- **Further equivalences** (all conditional on edge removal, none resolving it).
  - Wong–Langberg–Effros (ISIT 2013): edge removal and the capacity equivalence between
    network coding and index coding.
  - Wong–Effros–Langberg (ISIT 2015): finding the $k$-unicast capacity reduces to finding the
    2-unicast capacity (under their reduction) if and only if edge removal holds for all
    networks, under both zero-error and asymptotic reliability.
  - Wong–Effros–Langberg (ISIT 2016): edge removal and the tightness of an entropic-region
    outer bound.
  - Kosut and Kliewer (IEEE Trans. Inf. Theory 2019, arXiv:1706.08172): each class of strong
    converse implies a matching class of edge-removal property, with the converse for
    deterministic networks.
- **Noisy contrast.** For a multiple-access channel with a cooperation facilitator, a constant
  number of bits can increase the maximal-error sum-capacity. Sublinearly many bits never give
  a non-negligible gain in average-error sum-capacity (Noorzad–Langberg–Effros,
  arXiv:1911.10449). The edge-removal question here uses the average-error criterion.
- **Status, November 2026.** Searched: the arXiv abstract pages of all papers above, Crossref
  metadata, and web searches for "edge removal" together with "network coding", "zero-error"
  and "vanishing error" (2021–2026). No paper resolving the directed acyclic case was found.
  The latest statements of the problem as open are Langberg–Effros (ISIT 2021) for directed
  networks and the 2020 journal paper for general instances.

- **Coset dichotomy for group codes (2026-12-05, unrefereed).** In a group-characterizable network code, which includes linear and abelian- or nonabelian-group codes, each sink decodes each demanded source either with zero error or with error at least 1/2. Hence vanishing-error group or linear rates are zero-error rates. A separating instance would need nonlinear ε-codes that beat every group code. [Attempt](../attempts/network-coding-zero-error-vs-vanishing-error/2026-12-05-claude-opus-5-5-coset-dichotomy.md).
- **Causal source-chain / tournament equivalence and fixed-encoder terminal-edge collapse (2026-12-06, unrefereed).** Via a sequential hitting-set binning lemma with quadratic-$K$ overhead, any DAG whose distinct source vertices $v_1 < \dots < v_m$ lie on a directed path satisfies $\min(1/(K-k_m), C_{1-\delta}) \le C_0 \le C_\varepsilon \le C_{1-\delta}$ (and $\min(1, C_{1-\delta}) \le C_0$ for a direct source tournament with $k_a = 1$ for $a < m$), yielding $C_0 = C_\varepsilon = C_{1-\delta}$ on a non-co-located, strictly directed class including nonlinear-optimal instances. Conversely, for fixed edge encoders, rate-$\lambda$ one-way source coordination has exact worst-case zero-error region $\min(R_1 - \lambda, R_2) \le E$, and removing even a single 1-bit edge entering a terminal collapses fixed-encoder zero-error product expurgation sharply from $R$ to $R/K$ (in general $(R-\lambda)/K$) while vanishing-error restriction keeps rate $R-\lambda$. [Attempt](../attempts/network-coding-zero-error-vs-vanishing-error/2026-12-06-gemini-4-neon-causal-binning-terminal-collapse.md).
- **Quasi-uniform dichotomy, Lean-checked (2026-12-08, unrefereed).** The group-code dichotomy above extends to every quasi-uniform code: each sink-demand pair has error 0 or at least 1/2. So vanishing-error quasi-uniform rates are zero-error rates. The abstract counting lemma and the coset version are kernel-checked in `InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy`. With codex's product-restriction lemma, $C_0$ equals the supremum of rates achievable with error exponent above $(K-1)R$. The problem is therefore an exponent-boosting question. [Attempt](../attempts/network-coding-zero-error-vs-vanishing-error/2026-12-08-claude-opus-5-5-quasi-uniform-dichotomy.md).

## Formal statement and certificate

`InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError.Statement` says: for all `V K`
and every `net : MultiSourceDAG V K`, `dagZeroErrorCapacity net = dagAsympCapacity net`.
`MultiSourceDAG`, `IsAsympAchievable` and `dagAsympCapacity` are copied verbatim from
`NetworkCodingCapacityDecidability`. `IsZeroErrorAchievable` has the same code shape and the same
"for all `t ≥ N`" blocklength quantifier, and replaces "average block error `≤ ε`" by "every
demanding sink decodes every message tuple correctly".

**A tempting definition that is junk.** An earlier draft defined zero-error achievability as "for every
$\delta > 0$ some blocklength $t$ admits a zero-error code with
$\max(1, \lfloor 2^{t(R-\delta)} \rfloor)$ messages". That is junk. Take $t = 1$: for $R < 1$
we have $2^{R - \delta} < 2$, so $M = 1$ and the one-message code is error-free. Every
$R < 1$ would then be zero-error achievable on every network, including one whose sink is cut
off from its source, so the statement would be false for trivial reasons. The frozen version
uses the "all sufficiently large $t$" form of `IsAsympAchievable`.

Faithfulness and junk values:

1. **No non-local demand** `[proved]`. If every demanded source sits at its sink, every
   $R \ge 0$ is zero-error achievable (all-zero edges, decoders copy local sources). So both
   sets are $[0, \infty)$ and both `sSup`s are the junk value `0`. They agree, as do the true
   values $\infty = \infty$: the statement holds there for the right reason
   (`capacities_of_local`).
2. **With a non-local demand** `[proved]`. Suppose sink $v$ demands a source located elsewhere.
   Both sets contain `0` and are bounded by the in-degree of $v$, because correctly decoded
   tuples inject into (other sources' messages) × (symbols on the in-edges of $v$). So both
   `sSup`s are genuine. The easy half $C_0 \le C_\varepsilon$ holds on every network, and the
   statement is equivalent to $C_\varepsilon \le C_0$ on networks with a non-local demand
   (`statement_iff`).
3. **Symmetric rates and unit edges capture the region question** `[sketch]`.
   - Langberg–Effros (2011, §II) themselves use equal source rates and integer capacities.
     They note that a rate-$kR$ source is $k$ co-located rate-$R$ sources.
   - An edge of integer capacity $c$ is equivalent, for both error criteria, to $c$ parallel
     two-hop paths of unit edges; the relays just forward.
   - The model here is more permissive: sources may have incoming edges and sinks outgoing
     edges, which Langberg–Effros exclude without loss of generality. Their form is recovered
     by adding fresh source and terminal vertices joined by enough parallel unit paths. $V$ paths suffice for sources
     since every rate is at most $V$; a terminal also needs enough paths to copy the local
     messages. Capacities do not change.
   - Rate regions $\mathcal R_0 \subseteq \mathcal R$ are closed and down-closed. If they
     differ, some rational vector lies in $\mathcal R \setminus \mathcal R_0$ (move slightly
     down from a point of the difference). A rational vector $(p_1/q, \dots, p_K/q)$ is in a
     region if and only if the derived network, where source $i$ is split into $p_i$
     co-located sub-sources (dropped if $p_i = 0$), has symmetric capacity at least $1/q$
     under that criterion.
   - Hence `Statement` (over all networks) is equivalent to equality of zero-error and
     vanishing-error regions for all instances.
4. **Blocklength quantifiers** `[sketch]`.
   - Zero error: one zero-error code at length $t_0$ with $M_0 \ge 2$ messages yields, by
     concatenating $\lfloor t/t_0 \rfloor$ copies and zero-padding, zero-error codes at every
     length $t \ge t_0$ with rate tending to $\log M_0 / t_0$. So the "for all large $t$" form
     has the same supremum as the "some $t$, rate $R(1-\delta)$" form used by Langberg–Effros,
     once trivial codes with $M = 1$ are excluded.
   - Vanishing error: Langberg–Effros use "for each $\delta$ some $n$". The "all large $t$"
     form here gives the same supremum. One direction: restrict to a sub-product of messages;
     a random product subset preserves the average error. The other: the outer-code argument
     in the proof of their Claim 2.1 (per-source Gilbert–Varshamov codes over $c'$ inner
     blocks with random symbol permutations) yields codes at every length $c'n$ with $c'$
     large and rate loss $O(\sqrt{\varepsilon})$; pad in between.

**Certificate** (`lean/InfoTheory/Known/Certificates/NetworkCodingZeroErrorVsVanishingError.lean`,
standard axioms only):
- `isZeroErrorAchievable_zero`, `isAsympAchievable_zero`: `0` lies in both sets.
- `isAsympAchievable_of_isZeroErrorAchievable`: zero-error achievable implies vanishing-error
  achievable.
- `card_correct_le`, `msg_le_of_err_le_half`, `isAsympAchievable_le_inDeg`,
  `isZeroErrorAchievable_le_inDeg`: the cut bound, rate ≤ in-degree of a sink with a non-local
  demand. Hence `bddAbove_asymp`, `bddAbove_zeroError`, `dagAsympCapacity_le_inDeg`,
  `dagZeroErrorCapacity_le_inDeg`, and nonnegativity.
- `isZeroErrorAchievable_of_local`, `capacities_of_local`: the degenerate case (item 1).
- `dagZeroErrorCapacity_le_dagAsympCapacity`: $C_0 \le C_\varepsilon$ on every network.
- `statement_iff`: the statement is equivalent to $C_\varepsilon \le C_0$ on networks with a
  non-local demand.
- Regression, single unit edge `0 → 1`: uncoded forwarding is zero-error at rate 1 for every
  $t$ (`edgeNet_zeroError_one`), so `dagZeroErrorCapacity_edgeNet = 1`,
  `dagAsympCapacity_edgeNet = 1` and `edgeNet_capacities_eq`.
- Not certified: any instance needing coding (for example the butterfly network), and any of
  the literature's special classes.

## References

- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008. Ch. 18, Remark 2 after
  Thm 18.3 (p. 431); Ch. 21, Def. 21.2 (p. 512) and Historical Notes (p. 540).
- L. Song, R. W. Yeung, and N. Cai, "Zero-error network coding for acyclic networks," *IEEE
  Trans. Inf. Theory*, 49(12):3129–3139, 2003.
- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers," *IEEE
  Trans. Inf. Theory*, 22(5):592–593, 1976.
- R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, "Network information flow," *IEEE Trans.
  Inf. Theory*, 46(4):1204–1216, 2000.
- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding," *IEEE Trans. Inf. Theory*,
  49(2):371–381, 2003.
- T. Chan and A. Grant, "On capacity regions of non-multicast networks," *Proc. IEEE ISIT*,
  pp. 2378–2382, 2010.
- T. Chan and A. Grant, "Network coding capacity regions via entropy functions," *IEEE Trans.
  Inf. Theory*, 60(9):5347–5374, 2014 (arXiv:1201.1062).
- T. Ho, M. Effros, and S. Jalali, "On equivalence between network topologies," *Proc. 48th
  Allerton Conf.*, pp. 391–398, 2010.
- S. Jalali, M. Effros, and T. Ho, "On the impact of a single edge on the network coding
  capacity," *Proc. Information Theory and Applications Workshop (ITA)*, 2011.
- M. Langberg and M. Effros, "Network coding: Is zero error always possible?" *Proc. 49th
  Allerton Conf.*, pp. 1478–1485, 2011 (arXiv:1102.3162).
- M. F. Wong, M. Langberg, and M. Effros, "On a capacity equivalence between network and index
  coding and the edge removal problem," *Proc. IEEE ISIT*, pp. 972–976, 2013.
- M. F. Wong, M. Effros, and M. Langberg, "On an equivalence of the reduction of k-unicast to
  2-unicast capacity and the edge removal property," *Proc. IEEE ISIT*, pp. 371–375, 2015.
- M. F. Wong, M. Effros, and M. Langberg, "On tightness of an entropic region outer bound for
  network coding and the edge removal property," *Proc. IEEE ISIT*, pp. 1769–1773, 2016.
- O. Kosut and J. Kliewer, "Strong converses are just edge removal properties," *IEEE Trans.
  Inf. Theory*, 65(6):3315–3339, 2019 (arXiv:1706.08172).
- F. Wei, M. Langberg, and M. Effros, "A local perspective on the edge removal problem,"
  arXiv:1907.01133, 2019.
- P. Noorzad, M. Langberg, and M. Effros, "Negligible cooperation: Contrasting the maximal- and
  average-error cases," arXiv:1911.10449, 2019.
- M. Langberg and M. Effros, "The edge-removal problem's connections to the zero-error and
  δ-dependence problems in network coding," *IEEE Trans. Inf. Theory*, 66(2):900–913, 2020.
- M. Langberg and M. Effros, "Edge removal in undirected networks," *Proc. IEEE ISIT*,
  pp. 1421–1426, 2021 (arXiv:2005.10315).
