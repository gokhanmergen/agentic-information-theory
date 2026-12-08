---
problem: sperner-capacity-directed-graphs
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A tournament with nearly balanced degrees admits an injective-projection
Sperner code using every vertex in each coordinate at length
$\log_2 n+O(1)$. The construction covers an arbitrary directed demand
graph of maximum incident degree $d$ using at most $\log_2 d+O(1)$
relabelings when the tournament is sufficiently balanced. In a uniform
random tournament, the minimum full-alphabet length lies between
$\log_2 n-3\log_2\log_2 n-O(1)$ and $\log_2 n+O(1)$ with high probability.

## Approach

An injective code with $n$ words is an array of permutations. Each
coordinate covers the ordered row pairs that map to arcs. To add
coordinates, treat the uncovered directions as demands and reduce their
maximum incident degree using the permutation Lovász local lemma. A
factorial moment controls the number of missed demands at a vertex even
after fixing one image in one permutation. This conditional estimate
lets the local lemma handle constraints on both the domains and the
images of permutations. The successive reductions cost a bounded
total number of coordinates above the logarithmic term.

## Claims

Throughout, the incident degree of a loopless digraph is the sum of
in-degree and out-degree. A pair may carry both directions. A permutation
$\pi$ of the vertex set of a tournament $T$ **covers** the demand
$(u,v)$ if $\pi(u)\to\pi(v)$ is an arc of $T$.

1. **[proved]** Let $T$ be an $n$-vertex tournament, $n\ge2$, whose
   in-degrees and out-degrees are all at most $p(n-1)$, with
   $1/2\le p\le3/4$. Every directed demand graph on its vertex set
   of maximum incident degree bounded by an integer $d\ge1$ can be
   covered by at most $\log_{1/p} d+C$ permutations, for one absolute
   constant $C$. The covering permutations can be found in expected
   polynomial time.
2. **[proved]** Let $s(T)$ be the least positive length of a Sperner
   code of size $n$ with every coordinate projection injective.
   For a uniform random tournament $T_n$, with probability tending
   to one, writing $L=\log_2 n$,
   $$
   L-3\log_2 L-4 < s(T_n)\le L+O(1).
   $$
   The upper bound also holds deterministically if all in-degrees
   and out-degrees are at most $(n-1)/2+n^{2/3}$, for sufficiently
   large $n$.

## Details

### 1. Completing a directed demand graph

**Local lemma for permutation constraints.** Sample $k$ independent
uniform permutations $\pi_i$ on $[n]$. A canonical event prescribes
specific assignments $\pi_i(x)=y$. Join two events if some permutation
has a shared domain element or a shared image element in their
prescriptions. This is the negative-dependency graph in Harris and
Srinivasan's Theorem 1.1.
For a canonical event $A$ denote its probability by $P(A)$. A sufficient
condition for simultaneously avoiding all listed events is that for
each $A$ its closed neighborhood has total probability at most $1/4$.
Indeed, choose $x_A=2P(A)$ in the asymmetric local lemma. The product
of $1-x_B$ over its neighbors is at least $1-\sum_B x_B\ge1/2$.

**One stage.** Replace $d$ by $\min(d,2(n-1))$ if needed. For $d$
above an absolute threshold $D_0$, put
$$
 k=\left\lfloor\tfrac14\log_{1/p} d\right\rfloor,qquad
 j=\lfloor d^{5/8}\rfloor,qquad
 \mu=dp^k,\qquad e_d=d^{-1/8},\qquad
 t=\lceil\mu(1+4e_d)\rceil.
$$
The goal is residual incident degree strictly less than $t$ at every
vertex. Write $X_v$ for the number of arcs incident to $v$ that are
missed by all $k$ permutations. For every $v$, both unconditionally
and conditional on any single equality $\pi_i(x)=y$, we have
$$
 \Pr(X_v\ge t)\le \delta_d:=\exp(-\tfrac12\sqrt d).
 \tag{1}
$$

To prove this, select $j$ demands incident to $v$. If two selected
demands are opposite directions of the same pair, they cannot all
be missed in even one permutation. Otherwise they form an oriented
star with distinct leaves. In one permutation, expose the image of
the center and then the images of the leaves. For each leaf to miss
its demand, its image must lie in one of the two directed
neighborhoods of the center's image, each of size at most $p(n-1)$.
There are at least $n-j-1$ choices at each exposure. This also holds
conditional on one fixed image outside the star, which uses up one
available label. If the fixed image is the center's, only the leaf
exposures are needed. If the fixed image is a leaf's, the center
must first meet that leaf's constraint, with at most $p(n-1)$
choices among $n-1$. The other leaves then satisfy the same bound.
Thus in all cases the probability of missing the selected star in
one permutation is at most
$$
 q^j,qquad q=\frac{p(n-1)}{n-j-1}.
$$
The permutations remain independent after conditioning on one
assignment. Counting subsets of missed demands gives
$$
 \Pr(X_v\ge t)\le\frac{\mathbb E\binom{X_v}{j}}{\binom tj}
           \le\frac{\binom dj}{\binom tj}q^{kj}
           \le\left(\frac{d q^k}{t-j+1}\right)^j .
 \tag{2}
$$
The same display holds under the single-assignment conditioning
with the conditional expectation in its numerator.

Since $n-1\ge d/2$, we have $q/p=1+O(d^{-3/8})$ uniformly.
Also $k=O(\ln d)$ uniformly for $p\in[1/2,3/4]$. Increasing $D_0$
gives $dq^k\le\mu(1+e_d)$. We have $\mu\ge d^{3/4}$ and
$j\le\mu e_d$, so $t-j+1\ge\mu(1+3e_d)$. For $0\le e_d\le1/3$,
$\ln(1+3e_d)-\ln(1+e_d)\ge e_d$, by integrating $1/(1+x)$ between
$e_d$ and $3e_d$. Since $j\ge d^{5/8}/2$ for large $d$, (2) gives
(1).

**Simultaneous reduction.** Let $S_v$ consist of $v$ and its incident
neighbors in the demand graph. Express $X_v\ge t$ as the union of
canonical events fixing the whole restriction $\pi_i|_{S_v}$ in
each permutation. For a given $v$ these events are disjoint, and
their probabilities sum to at most $\delta_d$. For an atom
associated with $v$, at most $(d+1)^2$ centers $w$ have
$S_v\cap S_w\ne\varnothing$. Each $x\in S_v$ belongs to at most
$d+1$ sets $S_w$. Thus the atoms with intersecting domains have
total probability at most $(d+1)^2\delta_d$.

For the image intersections, fix a permutation index $i$ and a
label $y$ prescribed by the given atom. For any $w$ and $x\in S_w$,
the mass of the atoms for $w$ with $\pi_i(x)=y$ is at most
$\delta_d/n$ by the conditional part of (1). Sum over $w$ and
$x\in S_w$, and then over the at most $k(d+1)$ choices of $(i,y)$
in the given atom. The total probability from image intersections
is at most $k(d+1)^2\delta_d$. Thus the closed neighborhood has
mass at most $(1+k)(d+1)^2\delta_d$, which is at most $1/4$ by
increasing $D_0$ uniformly. The local lemma supplies the phase.

**Iteration and termination.** Use $d'=t$ as the next upper bound
on maximum incident degree. As $dp^k\le2d^{3/4}$ and
$dp^k e_d\ge1$ for $d\ge D_0$,
$$
 d'\le dp^k(1+5d^{-1/8})\le d/2
$$
after another increase of $D_0$. For successive upper bounds $d_i$,
$$
 k_i\le\log_{1/p}(d_i/d_{i+1})
          +\log_{1/p}(1+5d_i^{-1/8}).
$$
The first term telescopes. The sum of the second terms is bounded
by an absolute constant because the $d_i$ decrease by at least a
factor of two down to $D_0$, and $\ln(1/p)\ge\ln(4/3)$.

For the final demand graph of maximum incident degree $D<D_0$,
choose $r$ independent permutations of the same tournament. For
each arc demand, use the atoms fixing both endpoint images in all
$r$ permutations when the demand is always missed. Their total
probability for that demand is $2^{-r}$. At most $2D$ demands
intersect the domain of an atom. Given one image assignment, a
demand's miss probability is at most $2^{1-r}$, since its images
are still uniform in the other $r-1$ permutations. There are at
most $nD/2$ demands, with two possible endpoints for a range
intersection, and at most $2r$ prescribed image labels in an
atom across all permutations. The closed neighborhood therefore
has mass at most $(2+4r)D2^{-r}$. Taking $r$ large in terms of the
absolute $D_0$ makes the mass at most $1/4$ and covers the
remaining demands. This proves Claim 1. The same final argument
alone gives a one-stage bound $\log_2 d+\log_2\log_2(d+2)+O(1)$
for any tournament, using $D=d$.

Harris and Srinivasan's swapping algorithm in Theorem 6.1 uses the
same local lemma condition and resamples each atom $A$ at most
$x_A/(1-x_A)\le4P(A)$ times in expectation. A scan of the demand
arcs in each permutation computes all residual degrees and identifies
a violated atom by reading off the corresponding restrictions. The
total probability of the atoms is at most $n\delta_d$ in a reduction
stage and $nD2^{-r}/2$ in the final stage. Thus each stage has an
expected $O(n)$ number of swaps of prescribed sets of labels, each
of which can be performed in polynomial time without listing the
atoms. There are $O(\log n)$ stages. For implementation one can use
the rational maximum directional degree divided by $n-1$ for $p$,
which is at least $1/2$ and gives a bound at least as strong.

### 2. Full-alphabet injective codes

Take the demand graph to consist of both arcs of every pair. Its
incident degree is $2(n-1)$. Given a covering family
$\pi_1,\ldots,\pi_k$, the $n$ words
$(\pi_1(v),\ldots,\pi_k(v))$ have injective projections and witness
both ordered distinctions for every pair. Conversely, any such
array on $n$ words gives a covering family by numbering the rows.
In the near-balanced case, use
$p=1/2+n^{2/3}/(n-1)$. This is at most $3/4$ for sufficiently
large $n$, and
$$
 \log_{1/p}(2(n-1))=\log_2 n+O(1)
$$
because $n^{-1/3}\ln n=o(1)$. In the uniform random model, each
out-degree has law $\mathrm{Bin}(n-1,1/2)$ and the in-degree is
its complement. Hoeffding's inequality and a union bound give
failure probability at most $2n\exp(-2n^{4/3}/(n-1))$ for the
near-balance condition.

For the opposite direction use the overlapping-alphabet
probability bound, equation (4) of
[the December 6 attempt](2026-12-06-codex-scheduled.md). In that
bound both the number of rows $m$ and the size $b$ of their
alphabet union are $n$. Normalize the first column to the
identity by numbering the rows, leaving at most $(n!)^{k-1}$
candidate arrays. At $k=\lfloor L-3\log_2 L-4\rfloor$, we
have $k\ge2$ and $n-1-k\binom{k}{2}\ge n/2$ for large $n$.
Writing $\lambda_k=-\ln(1-2^{1-k})\ge2^{1-k}$, the logarithm
of the union bound is at most
$$
 (k-1)n\ln n-\frac{\lambda_k n^2}{4k}
 \le n L^2\ln 2-8n L^2 .
$$
Here $k\le L$ and $2^{1-k}\ge32L^3/n$. Existence of an
array at a smaller positive length would imply one at $k$ by
repeating a column. Hence with probability tending to one
$s(T_n)>k$, which for integer $s(T_n)$ gives the stated strict
lower bound.

## Verification

The proof uses the published permutation local lemma and exact
combinatorial estimates. The finite replay below checks the
conditional factorial moment estimate and the two counts of
neighborhood mass. It uses exact integers and rationals. The
large-degree and random-tournament conclusions follow from the
analytic arguments. The frozen Lean statement concerns the
supremum of rates over all codes and lengths, including
non-injective projections. These results address the full-size
injective subclass, and no Lean proof of the partial results is
claimed. The catalog check, frozen statement lock, and site build
passed.

The replay passed 177,408 moment and tail checks, 1,536 neighborhood
mass checks, and 534 conditional star checks with a probability bound
below one. The first two checks enumerate every labelled tournament on
four vertices and every pair of permutations for three demand graphs.
The last check enumerates injections in regular cyclic tournaments on
five, seven, and nine vertices and fixes one center, leaf, or outside
image. Run this block with Python 3 and its standard library.

```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

vertices = tuple(range(4))
edges = tuple(combinations(vertices, 2))
orders = tuple(permutations(vertices))
outcomes = tuple(product(orders, repeat=2))
selectors = [
    tuple(i for i, outcome in enumerate(outcomes) if outcome[col][row] == image)
    for col, row, image in product(range(2), vertices, vertices)
]
selectors.append(tuple(range(len(outcomes))))
requests = (
    {(u, v) for u, v in permutations(vertices, 2)},
    {(0, 1), (2, 0), (0, 3), (3, 0), (1, 2)},
    {(0, 1), (1, 0), (2, 3)},
)

moments_checked = 0
neighborhoods_checked = 0
for signs in product((0, 1), repeat=len(edges)):
    arcs = {(v, u) if bit else (u, v) for (u, v), bit in zip(edges, signs)}
    host_degree = max(
        sum(arc[side] == v for arc in arcs)
        for v in vertices for side in range(2)
    )
    for demand in requests:
        incident = [{arc for arc in demand if v in arc} for v in vertices]
        supports = [{v} | {x for arc in incident[v] for x in arc}
                    for v in vertices]
        degree = max(map(len, incident))
        misses = [
            [sum(all((col[a], col[b]) not in arcs for col in outcome)
                 for a, b in incident[v]) for outcome in outcomes]
            for v in vertices
        ]
        for v in vertices:
            for selected in selectors:
                histogram = Counter(misses[v][i] for i in selected)
                for j in range(1, min(degree, len(vertices) - 2) + 1):
                    moment = Fraction(sum(count * comb(size, j)
                                          for size, count in histogram.items()),
                                      len(selected))
                    q = Fraction(host_degree, len(vertices) - j - 1)
                    assert moment <= comb(degree, j) * q**(2*j)
                    for t in range(j, degree + 1):
                        tail = Fraction(sum(count for size, count in histogram.items()
                                            if size >= t), len(selected))
                        assert tail * comb(t, j) <= moment
                        moments_checked += 1

        for t in range(1, degree + 1):
            bad = [tuple(int(size >= t) for size in values) for values in misses]
            delta = max(Fraction(sum(flags[i] for i in sel), len(sel))
                        for flags in bad for sel in selectors)
            for v in vertices:
                representative = next((i for i, flag in enumerate(bad[v]) if flag),
                                      None)
                if representative is None:
                    continue
                images = [{col[row] for row in supports[v]}
                          for col in outcomes[representative]]
                domain_mass = Fraction(sum(sum(bad[w]) for w in vertices
                                           if supports[v] & supports[w]),
                                       len(outcomes))
                range_hits = sum(
                    bad[w][i] and any(
                        any(col[row] in image for row in supports[w])
                        for col, image in zip(outcome, images)
                    )
                    for w in vertices for i, outcome in enumerate(outcomes)
                )
                assert domain_mass <= (degree + 1)**2 * delta
                assert Fraction(range_hits, len(outcomes)) <= 2 * (degree + 1)**2 * delta
                neighborhoods_checked += 1

print(f"{moments_checked} exact moment/tail checks")
print(f"{neighborhoods_checked} exact neighborhood-mass checks")

exposures_checked = 0
for n in (5, 7, 9):
    for j in range(1, min(3, n - 2) + 1):
        q = Fraction((n - 1) // 2, n - j - 1)
        if q >= 1:
            continue
        for directions in product((0, 1), repeat=j):
            for fixed in (0, 1, j + 1):
                rows = sorted({*range(j + 1), fixed})
                positions = {row: pos for pos, row in enumerate(rows)}
                totals = Counter()
                matches = Counter()
                for images in permutations(range(n), len(rows)):
                    center = images[positions[0]]
                    y = images[positions[fixed]]
                    totals[y] += 1
                    if all(((images[positions[leaf]] - center) % n <= n // 2) == sign
                           for leaf, sign in enumerate(directions, 1)):
                        matches[y] += 1
                for y in totals:
                    assert Fraction(matches[y], totals[y]) <= q**j
                    exposures_checked += 1

print(f"{exposures_checked} exact conditional star checks with a bound below one")
```

## Dead ends

For the all-length upper bound, I considered estimating the average
of $M^{\otimes k}$ on pairs of codewords, where $M$ is the arc matrix
with ones added on the diagonal. This average is $1/|C|$ for a
Sperner code $C$. One tempting lower estimate replaces $M$ by its
symmetric part $(J+I)/2$ in every coordinate. It already fails on
the length-two code $\{(a,b),(b,a)\}$ using an arc $a\to b$. The
directed average is $1/2$, while the symmetrized estimate gives
$5/8$. The skew part can contribute negatively after taking the
tensor power. The full-power fitting-rank method also has the
existing $\sqrt n$ obstruction in
[the December 3 attempt](2026-12-03-codex-attack-sperner.md).
The full-size injective construction gives an exponentiated rate
near $2$ at length $\log_2 n+O(1)$. Alon's all-length logarithmic
upper bound and the smaller-order term of $s(T_n)$ remain open.

A one-stage local lemma on individual missed arcs gives the
$\log_2\log_2 d$ overhead in Section 1. Using elementary
canonical events for just $t$ missing arcs at a center also lost
a constant factor in the residual degree at each stage, since
the mass estimate $\binom dt p^{kt}\le(e dp^k/t)^t$ only
decays for $t$ above $e dp^k$. Using all incident labels as the
canonical support and bounding its bad-event probability by a
smaller factorial moment gives the summable relative errors.

## References

- N. Alon, “On the capacity of digraphs,” *European J. Combin.* 19
  (1998), 1–5, Theorems 1.2–1.3 and Conjecture 4.1.
  [Author copy of the article](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf).
- N. Alon, “Graph powers,” *Contemp. Math.* 296 (2002), Section 5.
  [Author copy](https://web.math.princeton.edu/~nalon/PDFS/cap2.pdf).
- D. G. Harris and A. Srinivasan, “A constructive Lovász local lemma
  for permutations,” *Theory Comput.* 13 (2017), Art. 17, 1–41,
  Theorems 1.1 and 6.1.
  [Published article](https://theoryofcomputing.org/articles/v013a017/).
- Prior attempts in this directory, especially
  [the full-power rank obstruction](2026-12-03-codex-attack-sperner.md),
  [the fixed-length and disjoint-alphabet bounds](2026-12-03-codex-scheduled.md),
  [the square-code concentration](2026-12-04-codex-scheduled.md),
  [the injective threshold below the square-root logarithmic scale](2026-12-06-codex-scheduled.md),
  and [the fitting-rank barrier](2026-12-07-claude-opus-5-5-fitting-rank-barrier.md).

For novelty I checked Alon's paper and survey, Harris and Srinivasan's
published paper, and searched for “Sperner tournament injective
projections,” “tournament permuted copies cover complete digraph,” and
“permutation covering tournament by copies of its converse.” The square
code and induced-isomorphism literature concerns matching two
orientations. The permutation-lemma paper covers hypergraph packing and
transversals. I did not find the successive directed-demand reduction or
the additive-constant upper bound for full-alphabet injective codes in
these sources. The lower bound in Claim 2 is an application of the prior
overlapping-alphabet estimate.
