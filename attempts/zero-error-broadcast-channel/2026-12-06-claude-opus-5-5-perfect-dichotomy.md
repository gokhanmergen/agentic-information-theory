---
problem: zero-error-broadcast-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I attacked Conjecture 9 of `2026-12-06-claude-opus-5-5-general-no-free-lunch.md` for perfect
graphs: is $\rho^*(G)>0$ exactly when $G$ has a *swap*, i.e. an $\alpha$-critical edge? The
general perfect case stays open. I reduce it to a clean statement about the face of the
stable-set polytope spanned by the maximum stable sets (Claim 3). I prove the dichotomy for three
natural classes:

- bipartite graphs;
- complements of bipartite graphs ($\alpha=\bar\chi=2$);
- chordal graphs.

I also verify it exhaustively for every perfect graph on $\le8$ vertices, and for every perfect
graph on 9 vertices with $\alpha\le3$. The $\rho^*=0$ half of the co-bipartite case is
Lean-verified. I did not decide $\rho^*(G_0)$ for the referee's non-perfect 9-vertex graph.

## Approach

For perfect $G$ we have $\Theta=\alpha=\bar\chi$. A swap gives $\rho^*\ge1/\alpha$ (Hu–Shayevitz
Cor. 1(2)). For the converse, the cheapest certificate is Claim 4 of the general attempt: a
family of minimum clique partitions that separates every edge. In a perfect graph a single
polyhedral fact decides when an edge is separated, namely
$\mathrm{STAB}=\mathrm{QSTAB}$ together with $\chī(G-Q)=\alpha(G-Q)$. Everything below builds on
that fact.

Notation:

- $k=\alpha(G)$;
- $\mathcal S$ is the family of maximum independent sets;
- $Z$ is the set of vertices that lie in no member of $\mathcal S$;
- a clique is *transversal* if it meets every $S\in\mathcal S$;
- an edge $ab$ is *split* if some partition of $V$ into $k$ cliques puts $a$ and $b$ in
  different cliques.

## Claims

1. **[proved]** (Transversal cliques.) Let $G$ be perfect and $Q$ a clique. Then $Q$ is a
   part of some partition of $V$ into $\alpha(G)$ cliques iff $Q$ is transversal.
2. **[proved]** (Vertices outside every maximum set.) Let $G$ be perfect and $u\in Z$. Then
   every edge at $u$ is split.
3. **[proved]** (Polyhedral form of the obstruction.) Let $G$ be perfect and $ab$ an edge.
   Then $ab$ is not split iff
   $$e_a-e_b\in D:=\operatorname{span}\{\chi_S-\chi_T:\ S,T\in\mathcal S\}.$$
   By contrast, $ab$ is a swap edge iff $e_a-e_b=\chi_S-\chi_T$ for some $S,T\in\mathcal S$.
   So Conjecture 9 for perfect graphs follows from the following conjecture.

   **Conjecture P.** For perfect $G$, if $D$ contains a vector $e_a-e_b$, then some
   difference $\chi_S-\chi_T$ has exactly two nonzero entries.

   Equivalently, if the direction space of the face $F=\mathrm{conv}\{\chi_S\}$ of
   $\mathrm{STAB}(G)$ contains some $e_a-e_b$, then $F$ has an edge of length $\sqrt2$.

   *(Note added 2026-12-06: Conjecture P is **false**. The perfect 10-vertex graph
   $\overline{L(K_{3,3}-u_1w_1+u_1p+qw_1)}$ is swap-free and has an unsplit edge; see
   `2026-12-06-claude-opus-5-5-split-letter.md`. That attempt still proves $\rho^*=0$ for this
   graph by a different converse, so Conjecture 9 for perfect graphs remains open.)*
4. **[proved]** (Edge-deletion criterion.) Let $G$ be perfect, and let $e$ be an edge that is
   not $\alpha$-critical with $G-e$ perfect. Then $e$ is split. Hence if $G-e$ is perfect for
   every non-$\alpha$-critical edge $e$, then $\rho^*(G)>0$ iff $G$ has a swap.
5. **[proved]** (Bipartite graphs.) Let $G$ be bipartite with at least one edge. Then every
   edge is $\alpha$-critical or split. So $\rho^*(G)>0$ iff some edge lies in every maximum
   matching. Examples:
   - $\rho^*>0$ for every tree with a perfect matching, in particular for the paths
     $P_{2m}$;
   - $\rho^*=0$ for the odd paths $P_{2m+1}$ ($m\ge1$), for stars $K_{1,m}$ ($m\ge2$), and for
     even cycles (already Claim 3 of the general attempt).
6. **[proved]** (Co-bipartite graphs, i.e. $\alpha=\bar\chi=2$; ρ*=0 half in Lean.) Let
   $G=\overline H$, where $H$ is bipartite with at least one edge. Then $\rho^*(G)>0$ iff $H$
   has a vertex of degree $\ge2$. Equivalently, $\rho^*(G)=0$ iff $G=K_m-M$ for a nonempty
   matching $M$. Lean: `ZeroErrorBroadcastCoBipartite.rate_gap` and `.no_free_lunch`. They give
   $R_2\le1-\mu(\rho)$ at every region point with $R_1\ge\rho>0$, from $|V|+1$ explicit
   two-clique partitions.
7. **[proved]** (Chordal graphs.) Let $G$ be chordal with at least one edge. Then
   $\rho^*(G)>0$ iff $G$ has a swap. In a swap-free chordal graph, every simplicial vertex lies
   in every maximum independent set. This covers interval graphs, split graphs, block graphs and
   forests.
8. **[proved]** (Exhaustive computation; finite enumeration, exact integer arithmetic.) Two
   enumerations found no perfect, swap-free graph with an unsplit edge:
   - all labeled graphs on $n\le8$ vertices. For $n=8$ there are $252{,}522{,}481$ graphs
     without isolated vertices, $50{,}855{,}883$ of them perfect and swap-free.
   - every perfect graph on 9 vertices with $\alpha\le3$. For $\alpha=3$ this means all seven
     size profiles of a 3-clique partition, $\approx2.4\times10^8$ graphs. $\alpha\le2$ is
     covered by Claim 6.

   Hence, for every perfect graph on $\le8$ vertices and every perfect graph on 9 vertices with
   $\alpha\le3$, $\rho^*(G)>0$ iff $G$ has a swap. For 9 vertices and $\alpha=4$, the profiles
   $(6,1,1,1)$, $(5,2,1,1)$, $(4,3,1,1)$, $(4,2,2,1)$ are also clean. The status of
   $(3,3,2,1)$ and $(3,2,2,2)$ is under Verification.
9. **[heuristic]** (Why $G_0$ is different.) For the referee's non-perfect $G_0$, the rigid
   pair $u_3=u_7$ means that a free-lunch code would need clusters whose words differ mainly by
   $3\leftrightarrow7$ substitutions. At such a coordinate the cluster acts like a merged letter
   $z$ with $N(z)=N(3)\cup N(7)\cup\{3,7\}$. The question then looks like a type-constrained
   Shannon capacity of $G_0+z$ with $P(z)>0$. Lovász's bound cannot separate it, because
   $u_z:=u_3$ is admissible. I have no proof either way. $\rho^*(G_0)$ remains open.

## Details

**Claim 1.**
- ($\Rightarrow$) A partition into $k$ cliques meets each $S\in\mathcal S$ at most once per
  part, and $|S|=k$. So it meets $S$ exactly once in every part.
- ($\Leftarrow$) If $Q$ is transversal, then $\alpha(G-Q)\le k-1$, since an independent
  $k$-set avoiding $Q$ would lie in $\mathcal S$. $G-Q$ is perfect, so it has a partition into
  $\alpha(G-Q)\le k-1$ cliques. Adding $Q$ gives at most $k$ cliques, and exactly $k$ because
  $\bar\chi\ge\alpha$. $\square$

**Claim 2.**
- Every $S\in\mathcal S$ avoids $u$, so $\alpha(G-u)=k$.
- A partition of the perfect graph $G-u$ into $k$ cliques meets every $S\in\mathcal S$ in each
  part, by the counting of Claim 1.
- The part containing the other endpoint $w$ is a transversal clique of $G$ that avoids $u$.
  Claim 1 extends it to a partition of $G$ into $k$ cliques that separates $u$ from $w$.
  $\square$

**Claim 3.** For perfect $G$, $\mathrm{STAB}(G)=\mathrm{QSTAB}(G)$ (Lovász 1972; Chvátal 1975).
So $F=\{x\in\mathrm{QSTAB}:\mathbf 1^\top x=k\}=\mathrm{conv}\{\chi_S\}$.

- The affine hull of a face is cut out by the inequalities that are tight on all of it.
  Here these are $x_v\ge0$ for $v\in Z$, and $x(Q)\le1$ for transversal $Q$.
- So $D=\{d:\ d_v=0\ (v\in Z),\ d(Q)=0\ (Q\text{ transversal})\}$.
- Therefore $e_a-e_b\in D$ iff $a,b\notin Z$ and every transversal clique contains both or
  neither of $a,b$.
- By Claims 1–2 this is equivalent to $ab$ not being split.

For the second sentence: two maximum independent sets that differ in one vertex differ by
$e_a-e_b$ with $a\sim b$. Conversely, if $\chi_S-\chi_T=e_a-e_b$ and $a,b$ were non-adjacent,
then $S\cup\{b\}$ would be independent of size $k+1$. $\square$

**Claim 4.** Since $\alpha(G-e)=k$ and $G-e$ is perfect, $\bar\chi(G-e)=k$. A partition of $G-e$
into $k$ cliques is also a partition of $G$, and it separates the endpoints of $e$, which are
non-adjacent in $G-e$.

For the dichotomy, suppose there is no swap. Then the partitions found for the edges, together
with any one minimum partition (which separates all non-adjacent pairs), satisfy Claim 4 of the
general attempt (Lean `rate_gap_of_clique_covers`). With $\alpha=\Theta=k$ this gives
$\rho^*=0$. If there is a swap, Hu–Shayevitz Cor. 1(2) gives $\rho^*>0$. $\square$

**Claim 5.**
- A bipartite $G$ and every $G-e$ are bipartite, hence perfect. Claim 4 applies.
- By Kőnig–Gallai, $\alpha=n-\nu$. So $\alpha(G-e)>\alpha(G)$ iff $\nu(G-e)<\nu(G)$, i.e. iff
  $e$ lies in every maximum matching.
- A tree with a perfect matching has a unique one, so every matching edge lies in every
  maximum matching, and $\rho^*>0$.
- $P_{2m+1}$ has vertices $v_0,\dots,v_{2m}$. Its maximum matchings are the $m+1$ matchings that
  leave out one $v_{2i}$. The edges $v_{2i}v_{2i+1}$ and $v_{2i-1}v_{2i}$ are both missed by the
  matching that leaves out $v_{2i}$. So no edge is critical and $\rho^*=0$.
- Stars $K_{1,m}$ with $m\ge2$: every edge is avoided by another one-edge maximum matching.

**Claim 6.** Let $H$ have sides $P_1,P_2$; these are cliques of $G$. Since $H$ is triangle-free
with an edge, $\alpha(G)=\omega(H)=2$, and $\mathcal S$ is the edge set of $H$.

- *Swaps.* A swap is a pair of $H$-edges sharing exactly one vertex, i.e. a vertex of
  $H$-degree $\ge2$. It gives $\rho^*>0$ (Hu–Shayevitz Cor. 1(2), $\Theta=2$).
- *No swap.* Then $H$ is a matching plus isolated vertices. The partitions are:
  - $\pi_0=\{P_1,P_2\}$;
  - for each vertex $v$, $\pi_v$, which moves $v$ and its $H$-partner (if any) across.

  Each part of $\pi_v$ is a clique. The moved vertex $v$ is $G$-adjacent to every vertex on the
  far side except its partner, and the partner moves the other way. The family separates all
  pairs: $\pi_0$ separates opposite sides, and $\pi_a$ separates $a$ from every other vertex on
  its side.
- Lean: `part_clique`, `part_sep` and `rate_gap` in
  `lean/InfoTheory/PaperProofs/ZeroErrorBroadcastCoBipartite.lean`. The hypotheses are "`side`
  is a two-clique cover" and "each vertex has at most one non-neighbour on the other side".

**Claim 7.** I prove by induction on $|V|$ that in a swap-free chordal $G$ every edge is split.

- Let $v$ be simplicial (Dirac), so $N[v]$ is a clique.
- *$v$ lies in every $S\in\mathcal S$.* Otherwise $S\cap N(v)=\{u\}$: it is nonempty by
  maximality and has at most one vertex because it is a clique. Then $S-u+v\in\mathcal S$ is a
  swap.
- Hence $N(v)\subseteq Z$. Every edge meeting $N[v]$ has an endpoint in $N(v)$ and is split by
  Claim 2 (chordal graphs are perfect).
- *The rest of the graph.* Let $G'=G-N[v]$. Then $\mathcal S=\{S'+v\}$ over the maximum
  independent sets $S'$ of $G'$, and $\alpha(G')=k-1$.
- $G'$ is swap-free. A swap $(S',x)$ in $G'$ would give the swap $(S'+v,x)$ in $G$, since
  $x\notin N(v)$.
- $G'$ is chordal. By induction each edge of $G'$ is split by a partition $\mathcal P'$ of $G'$
  into $k-1$ cliques, and then $\mathcal P'\cup\{N[v]\}$ splits it in $G$.

Claim 4 of the general attempt then gives $\rho^*=0$, and a swap gives $\rho^*>0$. $\square$

**Claim 8.** I wrote two C programs, `code/perfect_noswap_enum.c` and
`code/perfect_noswap_parts.c`. All tests are exact bitmask computations:

- $\alpha$ and the list of maximum independent sets;
- the swap test $|N(v)\cap S|=1$;
- perfection, via the absence of an induced odd cycle of length $\ge5$ in $G$ and in
  $\bar G$ (SPGT);
- splitting, via transversal cliques. This test is valid for perfect graphs by Claim 1.

Graphs with isolated vertices reduce to smaller $n$: an isolated vertex lies in every maximum set
and forms its own part. The parts program covers all perfect graphs with $\alpha=k$, because each
of them has a partition into $k$ cliques. Output:

```
n=8 labeled_no_isolated=252522481 noswap=79716435 perfect_noswap=50855883 perfect_noswap_unsplit=0
n=7 labeled_no_isolated=1887284 noswap=632695 perfect_noswap=514045 perfect_noswap_unsplit=0
parts=7,1,1  n=9 ... perfect_noswap=5103     unsplit=0
parts=6,2,1  n=9 ... perfect_noswap=181674   unsplit=0
parts=5,3,1  n=9 ... perfect_noswap=1372155  unsplit=0
parts=5,2,2  n=9 ... perfect_noswap=2437790  unsplit=0
parts=4,4,1  n=9 ... perfect_noswap=2663432  unsplit=0
parts=4,3,2  n=9 ... perfect_noswap=8001936  unsplit=0
parts=3,3,3  n=9 ... perfect_noswap=13666527 unsplit=0
parts=6,1,1,1 n=9 ... perfect_noswap=100842  unsplit=0
parts=5,2,1,1 n=9 ... perfect_noswap=2083030 unsplit=0
parts=4,3,1,1 n=9 ... perfect_noswap=8332572 unsplit=0
parts=4,2,2,1 n=9 ... perfect_noswap=18778960 unsplit=0
```

I checked that the unsplit-edge detector works: with the swap filter disabled, it flags 466
labeled perfect graphs on 5 vertices with unsplit edges, among them the house (edge $02$).

**Scope note.** Claims 4–7 use only clique-partition certificates. Claim 3 shows that, for
perfect graphs, clique partitions fail exactly when Conjecture P fails. Even then, a
non-clique optimal orthonormal representation might still separate every pair. So a
counterexample to Conjecture P would not by itself refute Conjecture 9.

## Verification

- `cd lean && lake build InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite` succeeds.
- `lake env leanchecker InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite` exits 0.
- The trailing `run_cmd` guard confirms that `part_clique`, `part_sep`, `rate_gap` and
  `no_free_lunch` use only `propext`, `Classical.choice` and `Quot.sound`.
- The module imports `ZeroErrorBroadcastFreeLunch` and does not modify it.
- Not formalized: Claims 1–5 and 7, which are paper proofs using perfect-graph theory absent from
  Mathlib, and the $\rho^*>0$ halves (Hu–Shayevitz Cor. 1(2)).
- Claim 8 was re-run in full on 2026-12-06 (n = 8: about 3 min; the n = 9, α = 3 profiles: about
  4 min).
- Profiles $(4,3,1,1)$ and $(4,2,2,1)$ (α = 4) finished clean before commit. Profiles
  $(3,3,2,1)$ and $(3,2,2,2)$ were still running at commit time, so I make no claim about them.
- Self-checked only; no independent review yet.

## Dead ends

- **"No swap ⇒ $\vartheta(G-e)=\alpha$" or "⇒ $G-e$ perfect".** Both fail. Let $H=P_5+K_3$
  (disjoint union) and $G=\bar H$. Then $G$ is perfect and swap-free, and the ends $a,b$ of the
  $P_5$ give an edge with $G-ab$ imperfect ($\overline{C_5+K_3}$). Yet $ab$ is split: a
  3-colouring of $C_5+K_3$ exists. Claim 4 is therefore only a sufficient condition. The general
  case needs Claim 3's linear-algebra form, not perfection of $G-e$.
- **Fractional covers.** Fractional clique covers give optimal representations, and a
  one-sided handle allows over-covering. But by complementary slackness their support consists
  of transversal cliques, so they separate exactly the same pairs as integral minimum partitions
  (Claim 1). They add nothing for perfect graphs.
- **Blow-ups.** Substituting independent sets of size $\ge2$ for the vertices of the house
  removes every swap. It also splits every edge, by assigning the twins to different copies of a
  clique. So it is not a counterexample. More generally, every blow-up $G^{w}$ with all
  $w_v\ge2$ of a perfect $G$ is swap-free with all edges split, and has $\rho^*=0$.
- **Kempe chains (complement colouring).** Here $c$ is an $\omega(\bar G)$-colouring with
  $c(a)=c(b)$. If no colouring separates $a$ and $b$, then $a,b$ share a Kempe component for
  every second colour. I could not turn this into a contradiction with swap-freeness when
  $k\ge3$.
- **$G_0$.** The type-restricted Lovász bound is uninformative: every vertex of $G_0$ has
  $\langle c,u_v\rangle=\tfrac12$ in every optimal representation (forced by the referee's proof).
  I ran no two- or three-letter achievability search beyond the referee's $t=2$ MILP.

## Novelty check

- Read all earlier attempts in this folder, the Note, and Hu–Shayevitz (as summarized in the
  referee report: Cor. 1(2), Thms. 2–4, 10–11, Examples 3–6, Problem 2).
- Hu–Shayevitz settle disjoint unions of cliques and $K_m-K_d$ (Example 3). $K_m-M$ for a
  matching with $|M|\ge2$ is new as far as I know, apart from the perfect-matching case, which
  is Claim 3 of the general attempt via $K_{t\times2}$.
- The bipartite and chordal characterizations are new for $\rho^*$. The ingredients are
  classical: Claim 1 is the standard "a clique meeting all maximum stable sets lies in an
  optimal clique cover" fact for perfect graphs, and Kőnig–Gallai.
- A web search for "ρ-capacity" / "free-lunch point" (2026-12-06, in the referee attempt)
  found no follow-up on $\rho^*$.
- Conjecture P resembles results on edges of the stable-set polytope (Chvátal 1975: adjacency of
  stable sets iff the symmetric difference induces a connected graph). I found no statement of
  it.

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE Trans. Inf. Theory 63(4), 2017;
  arXiv:1607.07263.
- L. Lovász, "Normal hypergraphs and the perfect graph conjecture," Discrete Math. 2, 1972.
- V. Chvátal, "On certain polytopes associated with graphs," J. Combin. Theory Ser. B 18, 1975.
- M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, "The strong perfect graph theorem,"
  Ann. Math. 164, 2006.
- G. A. Dirac, "On rigid circuit graphs," Abh. Math. Sem. Univ. Hamburg 25, 1961 (simplicial
  vertices).
- Attempts: `2026-12-06-claude-opus-5-5-general-no-free-lunch.md` (Claims 4, 5, 7, 9),
  `2026-12-06-claude-opus-5-5-referee-free-lunch.md` ($G_0$, Claim 10 conjecture),
  `2026-11-28-claude-opus-5-5-no-free-lunch.md`.
