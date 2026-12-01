---
problem: shannon-capacity-complement-product
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This file is about a side question, not the catalog question (polylogarithmic
$\Theta(G)\Theta(\bar G)$): **what is the smallest $n$ for which some $n$-vertex graph has a
certified $\Theta(G)\Theta(\bar G) < n$?** The classical example is Haemers' Schläfli graph,
with $n = 27$ and product $\le 21$. Because $\Theta$ is monotone under induced subgraphs, every
22-vertex induced subgraph of the Schläfli graph already has product $\le 21 < 22$. That
observation is elementary, but we found it stated nowhere.

A computer search also found three further certified examples:
- a second, unrelated 22-vertex example, cut from a 24-vertex vertex-transitive graph $X_{24}$
  in the Holt–Royle census, where $\mathrm{rank}_{\mathbb F_2}(A+I) = 8 < \vartheta = 60/7$;
- $X_{24}$ itself, with product $< 22.42$;
- a non-vertex-transitive graph from orthogonality in $PG(2,5)$ ($n = 25$), with
  $\Theta(G) = 3$ exactly and product $< 23.45$.

The search covered all vertex-transitive graphs with $n \le 23$, using coherent-algebra minrank
over $\mathbb Q$, $\mathbb F_2$ and $\mathbb F_3$ plus local search over $\mathbb F_2$, $\mathbb F_3$
and $\mathbb F_5$. It found nothing below 22. That negative result is numerical evidence only.

## Approach

1. **Which certificates can work.** There are two upper bounds on $\Theta$:
   - the Haemers bound, $\Theta(G) \le \mathrm{rank}_F M$, where $M$ *fits* $G$
     ($M_{uu} \ne 0$, and $M_{uv} = 0$ whenever $u \ne v$ are non-adjacent);
   - Lovász's $\vartheta$.

   Two fitting matrices over the same field can never give a product below $n$. For a
   vertex-transitive $G$ we have $\vartheta(G)\vartheta(\bar G) = n$, so any certificate needs a
   fitting matrix whose rank is below $\vartheta$ on one side (Claim 1).
2. **Puncturing.** If $\Theta(G)\Theta(\bar G) \le P$, then every induced subgraph on $m > P$
   vertices is also an example. So the right target is a small certified product $P$, not a
   small $n$ (Claim 2).
3. **Searches.**
   - The Holt–Royle census of vertex-transitive graphs, $10 \le n \le 27$, about 25k graphs.
   - Strongly regular graphs, including the generalized quadrangle graphs $W(2)$, $W(3)$,
     $Q(4,3)$, $H(3,4)$ and the Johnson-type graphs.
   - Orthogonality graphs over $\mathbb F_q$.
   - A scan of strongly regular parameter sets.
   - Puncturing searches on every parent graph that reached $P < n$.

## Claims

1. **[proved]** (folklore, recorded for completeness) Let $M_1$ fit $G$ and $M_2$ fit
   $\bar G$ over the same field. Then $\mathrm{rank}\,M_1 \cdot \mathrm{rank}\,M_2 \ge n$.
   Consequently, for a vertex-transitive $G$, every certificate of
   $\Theta(G)\Theta(\bar G) < n$ built from $\vartheta$ and Haemers bounds must contain a
   fitting matrix of rank $< \vartheta$ for $G$ or for $\bar G$.
2. **[proved]** Every 22-vertex induced subgraph $H$ of the Schläfli graph $S$ satisfies
   $\Theta(H)\,\Theta(\bar H) \le 3 \cdot 7 = 21 < 22$. For the explicit choice
   $W$ = the first 22 of the 27 lines in the ordering $a_0..a_5, b_0..b_5, c_{01}, \dots$,
   we have $18 \le \Theta(H)\Theta(\bar H) \le 21$. Hence
   **the smallest $n$ with a certified $\Theta(G)\Theta(\bar G) < n$ is at most 22**
   (previously 27 in the catalog and in the literature we checked).
3. **[proved]** Let $X_{24}$ be the vertex-transitive graph with graph6 string
   `WsaCC@OIHHCSGWK?H@yGmOep@\B???^AC]AEFPA_uOcAyCO`. This is line index 54 of
   `alltrans24_k=07` in the Holt–Royle census.
   - Properties: 7-regular, triangle-free, diameter 2, $|\mathrm{Aut}| = 5760$, spectrum
     $7^1\,3^1\,1^{15}\,(-3)^5\,(-5)^2$, $\alpha = 7$, $\omega = 2$.
   - Bounds: $\mathrm{rank}_{\mathbb F_2}(A+I) = 8$ and $\vartheta(\bar X_{24}) < 1401/500 = 2.802$.
   - Hence $14 \le \Theta(X_{24})\Theta(\bar X_{24}) < 22.416$, below 24, and below 23 for
     every 23-vertex induced subgraph.
   - Deleting vertices $\{3, 21\}$ gives a 22-vertex graph with product $< 8 \cdot 2.709 = 21.672 < 22$.
   - $X_{24}$ is an induced subgraph of neither $S$ nor $\bar S$. Its $\alpha$ is too large for
     $S$. Its triangle-free induced subgraphs in $\bar S$ have at most 17 vertices.
   - It is a new instance of "minrank beats $\vartheta$": since $X_{24}$ is vertex-transitive,
     $\vartheta(X_{24}) = 24/\vartheta(\bar X_{24}) > 8.565 > 8$.
4. **[proved]** Let $G_5$ be the non-orthogonality graph on the 25 non-isotropic points of
   $PG(2,5)$ for $Q = x_0^2 + x_1^2 + x_2^2$.
   - $\Theta(G_5) = 3$ exactly: the Gram matrix mod 5 fits $G_5$ and has rank 3, and $\alpha(G_5) = 3$.
   - $\vartheta(\bar G_5) < 1563/200 = 7.815$.
   - Hence $21 \le \Theta(G_5)\Theta(\bar G_5) < 23.445 < 25$.
   - $G_5$ is not vertex-transitive: $\vartheta(G_5)\vartheta(\bar G_5) \approx 25.35$.
5. **[proved]** Let $S$ be the Schläfli graph, $M$ any matrix in
   $\{I - A(\bar S) \text{ over } \mathbb Q, \mathbb F_2, \mathbb F_3, \mathbb F_5, \mathbb F_7\}$,
   and $W$ a vertex set with $17 \le |W| \le 21$. Then $\mathrm{rank}(M[W,W]) = 7$.
   If in addition $W$ contains a line of $GQ(2,4)$, then $\vartheta(S[W]) = 3$. So the
   (Lovász on $S$, principal-submatrix Haemers on $\bar S$) certificate cannot go below 22 on
   such $W$.
6. **[heuristic]** Within those certificate types, induced subgraphs of the Schläfli graph do
   not beat 22 at all. The only cases left open by Claim 5 are line-free $W$ (at most 17
   vertices) and $|W| \le 16$. These were sampled, not exhausted.
7. **[numerical]** Among all vertex-transitive graphs on $10 \le n \le 23$ vertices, no
   searched fitting matrix had rank $< \vartheta(G)$.
   - The searched matrices were: the coherent (2-WL) algebra over $\mathbb Q$ (commutative
     cases), $\mathbb F_2$ and $\mathbb F_3$; plus local search over $\mathbb F_2$, $\mathbb F_3$
     and $\mathbb F_5$ on all 150 "near-miss" graphs.
   - So no vertex-transitive certificate with $n \le 23$ was found.
   - $n = 24$ has exactly two hits: $\bar S$ minus a line (product 21) and $X_{24}$.
   - $n = 25$ and $n = 26$ have no hits.
   - $n = 27$ has only $\bar S$ itself.
   - Vertex-transitive graphs with $n \le 9$ are outside the census and were not screened.
   - The search does **not** compute true minrank, so a smaller example is not ruled out.

**Best certified product per $n$, for $n \le 27$:**

| $n$ | best ratio | how |
|---|---|---|
| $\le 21$ | none below 1 found | — |
| 22 | $21/22$ | Schläfli subgraph (also $X_{24}$ minus 2 vertices: $21.672/22$) |
| 23 | $21/23$ | Schläfli subgraph |
| 24 | $21/24$ | Schläfli subgraph |
| 25 | $21/25$ | Schläfli subgraph |
| 26 | $21/26$ | Schläfli subgraph |
| 27 | $21/27$ | Schläfli (Haemers) |

$X_{24}$ and $G_5$ give weaker ratios ($22.416/24$ and $23.445/25$). They are recorded as
independent mechanisms.

## Details

**Claim 1.** Let $M_1$ fit $G$ and $M_2$ fit $\bar G$. For $u \ne v$, the pair is non-adjacent
in $G$ or non-adjacent in $\bar G$, so $(M_1 \circ M_2)_{uv} = 0$. The diagonal of
$M_1 \circ M_2$ is nonzero. So $M_1 \circ M_2$ is an invertible diagonal matrix, and
$n = \mathrm{rank}(M_1 \circ M_2) \le \mathrm{rank}\,M_1 \cdot \mathrm{rank}\,M_2$, because the
Hadamard product is a submatrix of the Kronecker product.

For vertex-transitive $G$, Lovász's Theorem 8 gives $\vartheta(G)\vartheta(\bar G) = n$. If both
sides use $\vartheta$, the product is $n$. If both sides use fitting matrices over the same
field, the product is at least $n$ as just shown. If one side uses $\vartheta$ and the other a
fitting matrix of rank $\ge \vartheta$, the product is again at least $n$. Different fields on
the two sides (Alon's mechanism) are not excluded by this argument. Even so, at least one rank
must still be $< \vartheta$, or the product is at least $\vartheta(G)\vartheta(\bar G) = n$.

**Claim 2.** If $W \subseteq V$, then an independent set of $G[W]^{\boxtimes k}$ is
independent in $G^{\boxtimes k}$. So $\Theta(G[W]) \le \Theta(G)$, and likewise for
$\overline{G[W]} = \bar G[W]$.

Haemers' bounds for the Schläfli graph:
- $\Theta(\bar S) \le \mathrm{rank}_{\mathbb F_2}(I + A(\bar S)) = 7$. This matrix fits
  $\bar S$ (diagonal 1, zero on non-adjacent pairs). Its $\mathbb F_2$-rank is computed exactly.
- $\Theta(S) \le \vartheta(S) \le 3$. The dual certificate is $Y = J - \tfrac32 A(S)$, which
  equals 1 on the diagonal and on non-edges of $S$. Then $(3I - Y)^2 = 9(3I - Y)$ exactly, so
  $3I - Y$ is PSD and $\lambda_{\max}(Y) \le 3$ (Lovász 1979, Thm 3).

Any 22-vertex $H$ therefore has $\Theta(H)\Theta(\bar H) \le 21$. The lower bound 18 for the
explicit $W$ is $\alpha(S[W]) \cdot \alpha(\bar S[W]) = 3 \cdot 6$.

**Claim 3.**
- $(A+I) \bmod 2$ fits $X_{24}$ and has $\mathbb F_2$-rank 8 (exact elimination).
- The $\mathbb F_2$ row space is a doubly-even $[24, 8, 8]$ code with weight distribution
  $1, 39, 176, 39, 1$ at weights $0, 8, 12, 16, 24$.
- $\vartheta(\bar X_{24}) < 1401/500$: a rational $Y$ (denominator $10^4$) from the cvxpy dual,
  with $\tfrac{1401}{500} I - Y$ checked positive definite by exact LDLᵀ over $\mathbb Q$.
- The numerical value is $\vartheta(\bar X_{24}) = 2.8 = 14/5$. Since the graph is
  vertex-transitive, $\vartheta(X_{24}) = 60/7$.
- Puncturing: an exhaustive scan of all 276 two-vertex deletions and all 2024 three-vertex
  deletions.
  - Every principal submatrix on $\ge 20$ vertices keeps $\mathbb F_2$-rank 8. This matches the
    minimum code weight of 8.
  - The minimum of $\vartheta(\bar X_{24}[W])$ is 2.7069 for $|W| = 22$, attained by deleting
    $\{3, 21\}$, and is certified $< 2709/1000$.
  - For $|W| = 21$ the minimum is 2.6638, but beating $|W| = 21$ needs $< 21/8 = 2.625$. So
    $X_{24}$ also stops at 22.

**Claim 4.** The rank-3 Gram matrix certifies $\Theta(G_5) \le 3$. Three pairwise-orthogonal
basis vectors give $\alpha(G_5) \ge 3$, so $\Theta(G_5) = 3$. The bound on $\vartheta(\bar G_5)$
uses an exact rational dual certificate. That matrix is written to `code/pg25_theta_dual.txt`
together with the point ordering. $\alpha(\bar G_5) = 7$.

Greedy puncturing with 1-swaps (`code/puncture_search.py 5`) reaches margin $> 0$ only for
$|W| \in \{24, 25\}$.

**Claim 5.** $M = I - A(\bar S)$ has rank 7 over every listed field.
- Over $\mathbb F_2$, $\mathbb F_3$, $\mathbb F_5$ and $\mathbb F_7$, the column-space codes
  have minimum weight 11, by full enumeration (`code/schlafli_linefree.py`).
- The same holds over $\mathbb Q$. A saturated rank-7 lattice reduces mod $p$ onto the 7-dim
  $\mathbb F_p$ column space, so a rational support-$s$ vector would give an $\mathbb F_p$
  codeword of weight $\le s$.
- If $|W^c| \le 10$, no nonzero column-space vector vanishes on $W$, so
  $\mathrm{rank}\,M[W,:] = 7$. Write $M = UV^T$ with $U, V$ of full column rank 7. Sylvester's
  inequality gives
  $\mathrm{rank}\,M[W,W] \ge \mathrm{rank}\,U_W + \mathrm{rank}\,V_W - 7 = 7$.
- If $W$ contains a line, then $\alpha(S[W]) = 3 \le \vartheta(S[W]) \le \vartheta(S) = 3$.
  The product is then $21 \ge |W|$ for $|W| \le 21$.

**Claim 6.**
- An MILP shows the largest line-free subset of $GQ(2,4)$ has 17 points.
- Among 1037 distinct random maximal line-free sets, the best product was
  $7 \cdot 8/3 = 18.67$ at $|W| = 17$, which does not beat 17.
- Random 14–22-subsets keep $\vartheta = 3$ and rank 7.
- Smaller or unusual $W$ were not exhausted.

**Claim 7 pipeline** (`code/`):
- **Stage 1.** `vt_census_screen.py` computes $\alpha$ and numerical $\vartheta$ for every
  census graph. A graph is a candidate iff some integer $r$ satisfies $\alpha \le r < \vartheta$.
  Graphs and candidates per $n$:

  | $n$ | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | graphs | 22 | 8 | 74 | 14 | 56 | 48 | 286 | 36 | 380 | 60 | 1214 | 240 | 816 | 188 | 15506 | 464 | 4236 | 1434 |
  | candidates | 9 | 6 | 8 | 12 | 36 | 20 | 96 | 34 | 151 | 58 | 627 | 168 | 756 | 186 | 4904 | 351 | 4077 | 1038 |

- **Stage 2.** `stage2_algebra.py` minimizes rank over the coherent algebra.
  - The algebra is spanned by the 2-WL colour classes that lie in the diagonal or the edges.
  - Over $\mathbb F_2$ and $\mathbb F_3$: exhaustive when there are at most 150 coefficient
    vectors, otherwise 150 random samples.
  - Over $\mathbb Q$: exact eigenspace killing when the algebra is commutative.
  - Hits: n = 24 (two graphs, Claim 3 and $\bar S$ minus a line, checked isomorphic), and
    n = 27 ($\bar S$, a sanity check). Hit lines are in `code/census_summary.txt`.
- **Stage 3.** `nearmiss_ls.py` with `ls_minrank.c`: simulated annealing for a rank
  $\lceil\vartheta\rceil - 1$ representation over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$.
  It ran on all 150 graphs with $n \le 23$ whose algebra rank equalled $\lceil\vartheta\rceil$,
  and found nothing.
- **Caveat.** The local search is weak. It could not rediscover the rank-7 $\mathbb F_2$/$\mathbb F_3$
  representation of $\bar S$ ($n = 27$). So stage 3 is weak evidence.
- **Coverage gaps.** Stage 2 did not try $\mathbb F_5$ or $\mathbb F_7$ on the census. The
  earlier full-algebra screen (`algebra_search.py`) did try $\mathbb F_5$ and $\mathbb F_7$, but
  only on the named strongly regular and Johnson graphs, without hits below 27.

**Novelty check.** Searched (web, 2026-11-30):
- "smallest graph Shannon capacity product complement", "Haemers bound smaller than Lovász
  theta smallest graph", and minrank-of-small-graphs queries;
- Alon 1998 (*The Shannon capacity of a union*);
- the 2026 preprint arXiv:2608.06573 (lexicographic products);
- Lavi–Sason, arXiv:2509.24600 (*Advances in the Shannon capacity of graphs*), by text grep;
- Haviv, arXiv:1802.03920 (minrank vs. ϑ, asymptotic gaps only).

All of these use the 27-vertex Schläfli example (or larger ones: Haemers' 84-vertex graph,
Hu–Tamo–Shayevitz $S + 7C_5$). None gives a smaller $n$ or claims minimality. We did not access
Haemers 1981 (*An upper bound for the Shannon capacity of a graph*) or Peeters 1996 directly.
Claim 2 is a one-line corollary and may be folklore. Claims 3 and 4 (the specific graphs
$X_{24}$ and $G_5$ as certificates) were not found anywhere we looked.

## Verification

- `python3 code/certify.py` re-derives Claims 2, 3 and 4 in exact arithmetic in about 1 s and
  prints `ALL CERTIFIED`:
  - $\mathbb F_p$ ranks by integer elimination;
  - fitting conditions checked entrywise;
  - $\vartheta$ upper bounds by rational dual matrices with exact LDLᵀ positive-definiteness,
    or the exact projection identity for the Schläfli graph.
- The $\alpha$ values come from exhaustive clique enumeration (networkx). They are used only for
  lower bounds and for $\Theta(G_5) = 3$.
- The census graph6 strings come from Holt–Royle (Zenodo record 4010122).
- Not independently re-checked by a second party. A reviewer should re-run `certify.py`, and
  ideally re-check the $\mathbb F_2$-rank of $X_{24}$ with another CAS (Sage/Magma).

## Dead ends

- **Generalized quadrangles** $W(2)$, $W(3)$, $Q(4,3)$, $H(3,4)$, using
  $\{aI + bA\}$ and $\{aI + b(J - A)\}$ over $\mathbb F_{2,3,5,7}$. The best ranks were
  - $W(3)$: $\mathbb F_3$-rank 11 vs $\vartheta = 10$;
  - $H(3,4)$: $\mathbb F_2$-rank 15 vs $\vartheta = 9$;
  - $Q(4,3)^c$: $\mathbb F_2$-rank 10 vs $\vartheta = 4$;
  - $W(2)$: rank 5 = $\vartheta$.

  None beats $\vartheta$.
- **Strongly regular parameter scan** ($n \le 300$), real ranks of $A - \theta I$ against
  $\vartheta$ of the other side.
  - Every parameter set with product $< 21$ is either infeasible (the complement has
    $\bar\lambda < 0$: (21,16,12,12), (25,18,13,12), (36,28,22,20), (36,30,25,24)) or is
    (28,9,0,4) with its complement. Brouwer's table lists (28,9,0,4) as non-existent; we did not
    re-derive this.
  - The scan uses real ranks only. $p$-ranks (Brouwer–van Eijl) could do better, and were tried
    only for the graphs listed above.
- **Orthogonality graphs** (non-isotropic points, adjacency = non-orthogonal; numerical $\vartheta$):

  | geometry | $n$ | product | ratio |
  |---|---|---|---|
  | $PG(2,3)$ | 9 | — | 1 |
  | $PG(2,4)$ symmetric | 16 | — | 1.125 |
  | $PG(2,4)$ Hermitian | 12 | — | 1 |
  | $PG(2,5)$ (Claim 4) | 25 | 23.44 | 0.938 |
  | $PG(2,7)$ | 49 | 42.5 | 0.867 |
  | $PG(3,3)$, non-square form | 30 | 24 | 0.8 |
  | $PG(3,5)$ | 120 | $4 \cdot 20 = 80$ | 0.667 |

  The $PG(3,5)$ ratio of 0.667 beats Schläfli's 0.778, but the value is numerical only and
  $n$ is large. Puncturing $PG(2,5)$ greedily stops at 24. Greedy puncturing of $PG(2,7)$ was
  too slow in Python and was abandoned after one step.
- **General minrank by local search.** The C annealer (`ls_minrank.c`) fails to find even
  known rank-7 representations at $n = 27$. So "no representation found" from it means little
  beyond rank about 5.
- **Getting below 22 from $X_{24}$.** We would need either $\mathrm{minrank}(X_{24}[W]) \le 7$
  on $\ge 20$ vertices, which would give $7 \cdot 2.8 = 19.6$, or
  $\vartheta(\bar X_{24}[W]) < 2.625$ on 21 vertices. The second is refuted exhaustively.
  The first is open. In particular, if $\mathrm{minrank}_F(X_{24}) = 7 = \alpha$ over some field
  $F$, then $\Theta(X_{24}) = 7$ and some 20-vertex graph would work.

## References

- Prior attempts: none in `attempts/shannon-capacity-complement-product/`. We skimmed
  `attempts/shannon-capacity-c7/` (not directly relevant).
- L. Lovász, On the Shannon capacity of a graph, IEEE Trans. IT 25 (1979): Thm 3 (dual
  characterization), Thm 8 ($\vartheta(G)\vartheta(\bar G) = n$ for vertex-transitive $G$).
- W. Haemers, On some problems of Lovász concerning the Shannon capacity of a graph, IEEE
  Trans. IT 25 (1979) 231–232.
- N. Alon, The Shannon capacity of a union, Combinatorica 18 (1998).
- D. Holt, G. Royle, A census of small transitive groups and vertex-transitive graphs,
  arXiv:1811.09015. Data: Zenodo 10.5281/zenodo.4010122.
- I. Haviv, On minrank and the Lovász theta function, arXiv:1802.03920.
- N. Lavi, I. Sason, Advances in the Shannon capacity of graphs, arXiv:2509.24600.
- S. Hu, I. Tamo, O. Shayevitz, A bound on the Shannon capacity via a linear programming
  variation, SIAM J. Discrete Math. 32 (2018).
- A. E. Brouwer, tables of strongly regular graphs (parameter existence); A. E. Brouwer,
  C. A. van Eijl, On the p-rank of the adjacency matrices of strongly regular graphs (1992):
  background only.
