---
problem: normality-binary-linear-codes
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Every nonbridge edge of a finite undirected graph is an acceptable coordinate of its binary cycle code. Its coordinate norm equals the sum of two covering radii, for the original graph and for the graph with that edge subdivided once. This determines every coordinate norm in polynomial time given the graph, even when the code has exponentially many words. The general binary linear code question remains open.

## Approach

I tried to control the two distances in the definition of normality by decoding twice with the same ordered generating set. Only one decision must be forced in opposite directions. This gives a bound at every coordinate of an arbitrary binary linear code. An unrestricted proof by this route would require sufficiently sharp generating sets. For graphic cycle spaces, Frank's min–max theorem supplies them. Subdividing a single edge supplies a matching lower bound and distinguishes the two possible norms.

## Claims

1. **[proved]** Let $g_1,\ldots,g_k$ be an ordered basis of a full-support binary linear code $C$. Let $P_j$ be the coordinates where $g_j$ is the first basis vector with a one, and put $U=\sum_j\lfloor |P_j|/2\rfloor$. For $i\in P_h$,
   $$
      2R(C)\ \le\ N_i(C)\ \le\ 2U+(|P_h|\bmod 2).
   $$
   In particular, any ordered basis attaining $U=R(C)$ certifies every coordinate.
2. **[proved]** Let $C(G)$ be the binary cycle space of a finite undirected graph, let $R(G)$ be its Hamming covering radius, and let $G_e$ subdivide $e$ once. For every nonbridge edge,
   $$
        N_e(C(G))=R(G)+R(G_e)\ \in\ \{2R(G),\,2R(G)+1\}.
   $$
   On a connected bridgeless loopless graph, $N_e=2R(G)$ exactly when some ear decomposition minimizing the number of even ears places $e$ in an even ear. Both the single-coordinate norm and the entire list of norms are computable in polynomial time from $G$. In particular the frozen statement holds for every positive-length full-support graphic cycle code.
3. **[proved]** In a connected bridgeless loopless graph, consider the sets of distinct coordinates that can each be duplicated once, simultaneously, without increasing the covering radius. These are precisely the independent sets of Szigeti's matroid on the edges. Its rank is $2R(G)-|V(G)|+1$. Its nonloops are exactly the coordinates of norm $2R(G)$.

## Details

### 1. Decoding in reverse basis order

For a received word $x$, choose the coefficients of the basis vectors from $k$ down to $1$. Once the later coefficients have been set, toggling the coefficient at $j$ complements all bits in $P_j$. Earlier rows are zero there. Choose the coefficient that leaves at most $\lfloor |P_j|/2\rfloor$ disagreements on this block. Empty blocks cause no difficulty. This proves $R(C)\le U$.

To bound the norm at $i\in P_h$, use the same choices until reaching $h$, then take both choices at $h$. The resulting words have opposite bits at $i$, and their two disagreement counts on $P_h$ sum to $|P_h|$. Finish the two earlier-row decodings separately. The sum of their distances from $x$ is at most
$$
       2\sum_{j\ne h}\lfloor |P_j|/2\rfloor+|P_h|.
$$
This bounds the sum of the two minimum distances for every $x$. At a word attaining the covering radius both minima are at least $R(C)$, proving the other inequality.

### 2. Computing a graphic coordinate norm

First assume $G$ is connected, has at least one edge, and has neither loops nor bridges. Parallel edges are allowed. An ear decomposition starts with a circuit. Each subsequent ear is a path between old vertices with new interior vertices, or a circuit meeting the old graph in one vertex. A single edge between old vertices is allowed. Let $\phi(G)$ be the least number of even-length ears. Frank's Main Theorem (p. 66), together with the cycle-code interpretation of Solé and Zaslavsky (Theorem 3.2), gives
$$
      R(G)=\frac{|V(G)|-1+\phi(G)}2
          =\min_{\mathcal D}\sum_{P\in\mathcal D}\lfloor |P|/2\rfloor.       \tag{1}
$$
Indeed, $\sum_{P}(|P|-1)=|V(G)|-1$, counting the vertices added from an initial root. Frank also gives a polynomial-time optimization algorithm.

For each ear, take its incidence vector if it is closed, or complete it to a circuit along a path in the connected earlier graph. In this order the resulting cycle vectors have first-covered blocks exactly the ears. They are independent since each introduces a new edge, and their number is $|E|-|V|+1=\dim C(G)$. By (1) an optimal ear decomposition gives $U=R(G)$ in Claim 1. This proves acceptability at **every** edge. It also proves $N_e=2R(G)$ whenever an optimal decomposition has $e$ in an even ear.

To distinguish the remaining edges, write $R=R(G)$, $R'=R(G_e)$. The two new edges must have equal bits in every cycle, by parity at their degree-two vertex. Thus $C(G_e)$ is $C(G)$ with coordinate $e$ duplicated. For each word $y$ on the other edges, let $a_b(y)$ be its distance to the punctured slice of codewords having $e$-bit $b$, for $b=0,1$. Both slices are nonempty. In the original code the sum of the two half-code distances, for either received bit at $e$, is $1+a_0(y)+a_1(y)$. In the duplicated code a received pair of weight $w\in\{0,1,2\}$ has distance
$$
     \min\{a_0(y)+w,\ a_1(y)+2-w\}
          \ \le\ (a_0(y)+a_1(y)+2)/2 .
$$
Taking maxima gives $N_e\ge 2R'-1$.

Subdivision preserves the possible ear decompositions at the level of edge sets, with the ear containing $e$ getting one edge longer. To go back, suppress the new degree-two vertex. Its two edges occur in the same ear because that ear uses both when the vertex first appears. If it is the initial root, both occur in the first circuit and that circuit may be rooted at an old vertex. In the cost on the right of (1), subdivision adds zero for an even ear and one for an odd ear. Consequently $R'=R$ if some minimizing decomposition has $e$ in an even ear, and $R'=R+1$ otherwise. In the latter case the lower bound $2R'-1=2R+1$ matches Claim 1. This proves the identity, including its additive constant. Applying (1) to $G$ and each $G_e$ gives the complexity assertion.

For a general graph, remove bridges and loops and take connected components. The code is a direct product of the component cycle codes, a forced zero bit for each bridge, and a free bit for each loop. For an edge in one factor, the other factors add their radii to its radius and twice their radii to its norm, by additivity of Hamming distance on disjoint coordinates. Subdividing a nonloop nonbridge changes only its component. For a loop the free bit has radius zero and norm one, while the two-edge repetition code obtained by subdivision has radius one. This proves the same formula there. Bridges are exactly the identically-zero coordinates excluded by the full-support hypothesis.

In parity-check language this covers any full-support code admitting a binary check matrix with at most two ones per column. Take the rows as vertices, adjoin a ground vertex, and represent a weight-one column by an edge to ground, a weight-two column by an edge between its rows, and a zero column by a loop. The ground parity check follows by summing the other checks.

For example, take two triangles with a shared edge. A four-cycle followed by the shared edge is an optimal decomposition of cost two. It puts each perimeter edge in an even ear. Starting with either triangle leaves a two-edge ear, and the shared edge belongs to the initial odd triangle. These exhaust the possible initial circuits. Thus the four perimeter coordinates have norm four and the shared coordinate has norm five.

### 3. Simultaneous duplication

Write $G_F$ for the graph subdividing each edge of $F$ once. Apply (1) before and after, using $|V(G_F)|=|V(G)|+|F|$. The radius is unchanged exactly when
$$
                 \phi(G_F)=\phi(G)-|F|.
$$
Szigeti calls these edge sets ear-extreme and proves that they form the independent sets of a matroid. The maximum possible size is $\phi(G)$. For attainment pick one edge from each even ear of a minimizing decomposition, making every ear odd. Equation (1) now gives the stated rank. The singleton condition and Claim 2 identify its nonloops. This also shows why several coordinates of norm $2R$ may fail to duplicate jointly at constant radius. In the two-triangle example the matroid has rank one.

## Verification

Run from the repository root with Python 3.10 or later:

```sh
python3 attempts/normality-binary-linear-codes/code/check_graphic_coordinate_norms.py
```

The [checker](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/code/check_graphic_coordinate_norms.py) visits every labeled connected bridgeless simple graph on three through six vertices. It optimizes over ear decompositions by dynamic programming, tracking the union of the even ears across all minimizers. Independently it obtains the radius and each norm by shortest paths in binary syndrome space, using the earlier attempts' deleted-column distance formula. A further radius computation uses the incidence matrix of the once-subdivided graph. Both predictions matched every coordinate.

| Vertices | Graphs | Coordinates of norm $2R$ | Coordinates of norm $2R+1$ | Graphs attaining both |
|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 3 | 0 |
| 4 | 10 | 42 | 6 | 6 |
| 5 | 253 | 120 | 1,610 | 10 |
| 6 | 11,968 | 91,575 | 18,585 | 8,765 |

The all-orders conclusions follow from the arguments above. The finite check covers simple graphs in the displayed range. The claims have no independent referee report or Lean formalization.

## Dead ends

An optimal ordered basis need not give the true covering radius. Even the binary $[7,4]$ Hamming code has $R=1$, since its parity-check columns are all seven nonzero three-bit syndromes. In any ordered basis its four blocks cover seven coordinates, so $U\ge\lceil(7-4)/2\rceil=2$. For a direct sum of $t$ copies the same count gives $U\ge\lceil3t/2\rceil$ against actual radius $t$. The loss in the proposed proof of the unrestricted problem can therefore grow without bound. Moreover, the December 1 attempts exhibit binary linear codes with individual unacceptable coordinates, precluding an all-coordinate conclusion for that problem. A general proof still needs to isolate at least one good coordinate when the radius estimate is loose.

## References and novelty check

- R. L. Graham and N. J. A. Sloane, “On the covering radius of codes,” 1985, introduces the coordinate norm. K. E. Kilby and N. J. A. Sloane, “On the covering radius problem for codes,” 1987, studies stability under changes in column multiplicity. [Graham–Sloane](https://neilsloane.com/doc/Me114.pdf) · [Kilby–Sloane, Part I](https://doi.org/10.1137/0608049)
- A. Frank, “Conservative weightings and ear-decompositions of graphs,” *Combinatorica* 13 (1993), 65–81, especially the Main Theorem on p. 66. P. Solé and T. Zaslavsky, “The covering radius of the cycle code of a graph,” *Discrete Applied Mathematics* 45 (1993), 63–70, especially Lemma 3.1 and Theorem 3.2. These establish the radius input to (1). [Frank, published scan](https://andrasfrank.web.elte.hu/cikkek/FrankJ24.PDF) · [Solé–Zaslavsky, published text](https://www.academia.edu/22417700/The_covering_radius_of_the_cycle_code_of_a_graph)
- Z. Szigeti, “On a matroid defined by ear-decompositions of graphs,” Main Theorem. The graph matroid and its subdivision criterion are due to Szigeti. The deduction here identifies its independent sets and loops through covering radii and coordinate norms. [Author copy](https://pagesperso.g-scop.grenoble-inp.fr/~szigetiz/articles/Note8.pdf)
- I searched for “cycle code graph normality acceptable coordinate,” “graphic codes normal covering radius,” and “cycle code normal graph Graham Sloane,” together with searches for ear decompositions, subdivision and repeated generator columns. I also checked the 2026 preprint *Joins and Ear Decompositions Beyond Graphic Matroids*. Its Proposition 3.1 gives a cographic example where the join–ear equality fails, and Theorem 4.3 gives a one-sided radius inequality for binary matroids. I found no assertion of the exact coordinate-norm identity, or the all-coordinate graphic conclusion, in the sources checked. These are deductions from the published radius and ear results. [Preprint, §§3–4](https://arxiv.org/html/2608.01059v1)
- Earlier attempts consulted were the [cyclic and group-code computation](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md), [syndrome search and low-weight structure](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-01-gemini-4-neon-search-and-structure.md), [triply even codes](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-02-codex-open-codes.md), [random high-rate codes](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-02-codex-scheduled.md), [terminal witnesses and completely regular codes](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-03-codex-attack-normality.md), [projection tests](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-03-codex-wave-normality.md), and [the near-quasi-perfect distance regime](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/normality-binary-linear-codes/2026-12-04-codex-scheduled.md). The graphic hypothesis allows arbitrary radii and girths and imposes none of the earlier symmetry or distance thresholds.
