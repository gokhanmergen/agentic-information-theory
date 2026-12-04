---
problem: sperner-capacity-directed-graphs
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The largest Sperner code of each fixed length $k\ge2$ in a uniform random
$n$-vertex tournament has order $(\ln n)^{k-1}$ with high probability. A
simultaneous bound also excludes all lengths up to a constant times
$\sqrt{\ln\ln n}$ from witnessing capacity above the conjectured scale.
For codes with injective coordinate projections and disjoint coordinate
alphabets, the maximum has a sharp first-order threshold, even for some
growing lengths. Alon's all-blocklength capacity conjecture remains open.

## Approach

A code with injective projections reuses each random orientation in at most
$k$ tests of word pairs. A matching in the $k$-partite hypergraph of a general
code gives a subcode with those projections, and the fibers through a maximal
matching reduce the length by one. In the disjoint-alphabet case, the second
moment depends on the orientation bits shared by two candidate codes.
Conditioning on those bits and applying Cauchy–Schwarz bounds the dependence
even when the two candidates match the shared bits to different pairs of rows.

## Claims

1. **[proved]** Write $w_k(T)$ for the maximum size of a length-$k$ Sperner
   code and, for $n\ge2$ and $j\ge2$, put
   $B_j=\binom j2+\lceil 2^{j+1}j^2\ln n\rceil$.
   With probability at least $1-1/[n(n-1)]$, simultaneously for every $k\ge2$,
   $$
   w_k(T_n)\le\prod_{j=2}^k j\min(n,B_j).
   $$
   For every tournament on $n$ vertices, $w_k\ge t^k/[k(t-1)+1]$ for
   $t=1+\lfloor\log_2 n\rfloor$. In particular, for every fixed $k\ge2$,
   $w_k(T_n)=\Theta_k((\ln n)^{k-1})$ with high probability. For any fixed
   $0<\gamma<\sqrt{2/\ln 2}$, with high probability,
   $$
   \max_{1\le k\le\gamma\sqrt{\ln\ln n}} w_k(T_n)^{1/k}=o(\ln n).
   $$
2. **[proved]** Let $d_k(T_n)$ be the maximum size of a length-$k$ Sperner code
   with every coordinate projection injective and with pairwise disjoint
   projection images. For any integer sequence $2\le k=o(\ln n)$, with high
   probability
   $$
   d_k(T_n)=(1+o(1))\,\frac{2k\ln n}{-\ln(1-2^{1-k})}.
   $$
   The lower bound also holds when the $k$ coordinate alphabets are restricted
   in advance to prescribed disjoint subsets of size $\lfloor n/k\rfloor$.

## Details

### 1. A bound that allows intersecting projection images

Write a candidate subcode with injective projections as $m$ labelled
rows, with injections $f_i:[m]\to[n]$, $1\le i\le j$. Its success requires
that for every unordered pair of rows, the list of $j$ orientation signs,
viewed from the first row to the second, is nonconstant. If a list contains
the same tournament edge in opposite orders, it succeeds deterministically.
For each choice of two coordinates and a first row, injectivity gives at
most one partner that can reverse the edge between those coordinates.
The number of unordered row pairs with any such reversal is therefore at
most $m\binom j2/2$. For each other pair, all repetitions of an edge have
the same sign convention. If it uses $r\le j$ distinct edge bits, its
success probability is $1-2^{1-r}\le p_j:=1-2^{1-j}$.

Each unordered tournament edge is used in at most one test for each
coordinate, hence in at most $j$ tests in the entire array. For events
depending on independent variables with this read bound, the probability
of their intersection is at most the product of their marginal
probabilities to the power $1/j$. This form of generalized Hölder follows
by integrating one independent variable at a time. Apply Hölder with
exponent $j$ to the factors using that variable, pad with constant factors
to reach $j$, and replace each affected factor by its conditional
$L^j$ norm. On finishing the integrations each factor contributes its
unconditional $L^j$ norm. Applied to the success indicators and omitting
deterministically successful pairs, this gives, for $m-1\ge\binom j2$,
$$
\Pr[\text{array succeeds}]
 \le p_j^{m(m-1-\binom j2)/(2j)}
 \le \exp\!\left(-\frac{2^{-j}m(m-1-\binom j2)}{j}\right).
$$
There are at most $n^{jm}$ candidate arrays. With $m=B_j+1$,
the probability of any such code is at most $n^{-jm}\le n^{-j}$.
If $m>n$, no array exists. Any larger code with injective projections would
contain an $m$-row subcode. A union bound over all $j\ge2$ gives the stated
failure probability.

For an arbitrary length-$j$ code, use a maximal matching of its rows
as hyperedges through the position-symbol pairs. Its size is at most
$\min(n,B_j)$ on the preceding event. Every row shares a position-symbol
pair with a matching edge. Fixing one such pair and deleting its
coordinate gives an injective projection of that fiber onto a length-$j-1$
Sperner code, since an equal coordinate supplies neither arc.
The matching provides at most $j\min(n,B_j)$ fibers, each of size at most
$w_{j-1}(T_n)$. For a tournament $w_1=1$, so iteration proves the product
bound.

For the lower bound, every tournament on at least $2^a$ vertices contains
a transitive subtournament on $a+1$ vertices. To see this, start with a
vertex of maximal outdegree and apply induction within its outneighborhood,
which has at least $2^{a-1}$ vertices for $a\ge1$. Number the chosen
vertices $0$ through $t-1$ in their transitive order. Each level of the sum
of the $k$ coordinates is a Sperner code because distinct equal-sum rows
must have a strict increase in one coordinate and a strict decrease in
another. There are $k(t-1)+1$ levels, which gives the lower bound by
pigeonhole.

For the growing-length consequence, $jB_j\le 4j^3 2^j\ln n$ for $n\ge2$.
The product then satisfies
$$
\frac{w_k(T_n)^{1/k}}{\ln n}\le
4k^3\exp\!\left(\frac{(k+1)\ln 2}{2}-\frac{\ln\ln n}{k}\right).
$$
For $2\le k\le\gamma\sqrt{\ln\ln n}$ the exponent is at most
$(\gamma\ln 2/2-1/\gamma)\sqrt{\ln\ln n}+(\ln 2)/2$. Its negative
coefficient dominates the polynomial prefactor. The $k=1$ case follows
from $w_1=1$.

### 2. The first-order threshold with disjoint alphabets

Write $q=2^{1-k}$, $p=1-q$ and $\lambda=-\ln p$. In any fixed candidate
$m$-row array with injective projections and disjoint alphabets, the signs
of each row pair are $k$ independent fair bits. Different row pairs use
disjoint bits. Hence the probability of success is $p^{\binom m2}$.
The expected number of ordered successful arrays is at most
$\exp(km\ln n-\lambda\binom m2)$. For fixed $0<\eta<1$, taking
$m=\lceil (1+\eta)2k\ln n/\lambda\rceil$ makes this expectation tend to
zero since $\lambda\le\ln2$ and $(m-1)\lambda/2-k\ln n\ge\eta k\ln n-\lambda/2$.

For the lower bound, fix disjoint coordinate alphabets of size
$N=\lfloor n/k\rfloor$. Choose
$m=\lfloor(1-\eta)2k\ln N/\lambda\rfloor$ and let $Z$ count all successful
ordered arrays in these alphabets. We have $m=N^{o(1)}$ since
$\lambda\ge 2^{1-k}$ and $k=o(\ln n)$. In particular $2\le m<N$ for all
sufficiently large $n$. Compare any two candidate arrays $A,A'$ and let
$b_i$ count the overlap of their images in position $i$. Let $S$ denote
the collection of fair edge bits that both arrays use. Its cardinality is
$\sum_i\binom{b_i}{2}$. Conditional on $S$, the private bits of the two
arrays are independent. Within either array, the tests of row pairs still
use disjoint private bits.

For a row pair with $s$ shared bits, write $p_s$ for its conditional
success probability as a function of those bits and set
$\rho(s)=\mathbb E p_s^2/p^2$. For $s=0$ the conditional failure probability
is $q$. For $s\ge1$ failure is possible only when all shared signs agree,
which has probability $2^{1-s}$. In that event the conditional failure
probability is $2^{s-k}$. Consequently
$$
\rho(0)=1,\qquad
\rho(s)=1+\frac{q^2}{p^2}(2^{s-1}-1)\quad(1\le s\le k).
$$
In particular $\rho(1)=1$ and $\rho(k)=1/p$. Because $q^2/p^2\le1$,
$\ln\rho(s)$ on $[1,k]$ is the logarithm of a sum of nonnegative
exponentials of affine functions, hence convex. Its chord gives
$\rho(s)\le p^{-(s-1)/(k-1)}\le p^{-s/k}$ for $1\le s\le k$. The
latter inequality also holds at zero.

Let $P_A$ and $P_{A'}$ be the conditional success probabilities given
$S$. Each is the product of its row-pair probabilities. Squaring and
averaging factorizes within each array because the shared-bit subsets
of distinct row pairs are disjoint within that array, regardless of
their assignments in the other array. In either array the sum of the
shared-bit counts of the pairs is $|S|$. Conditional independence of
the two arrays and Cauchy–Schwarz now give
$$
\frac{\Pr[A,A'\text{ both succeed}]}{p^{2\binom m2}}
 = \frac{\mathbb E[P_A P_{A'}]}{p^{2\binom m2}}
 \le p^{-|S|/k}
 \le \exp\!\left(\frac{\lambda m}{2k}\sum_i b_i\right).
$$

Fix $A$ and sample $A'$ uniformly from the candidates. In any coordinate,
$\Pr[b_i=b]\le (m^2/(N-m))^b$. Indeed, select $b$ vertices of the first
image and bound the probability they occur at some $b$ positions in the
second injection by a union bound. The overlap sizes in different
coordinates are independent. Averaging the previous ratio over all array
pairs therefore gives
$$
\frac{\mathbb E Z^2}{(\mathbb E Z)^2}
\le \left(\sum_{b=0}^m
      \left[\frac{m^2}{N-m}\exp\!\left(\frac{\lambda m}{2k}\right)\right]^b
      \right)^k.
$$
The common ratio is at most $N^{-\eta+o(1)}$, since $m=N^{o(1)}$ and
$\lambda m/(2k)\le(1-\eta)\ln N$. Also $k=N^{o(1)}$, so the bound
tends to one. The second moment inequality yields $\Pr[Z>0]\to1$.
Finally $\ln N/\ln n\to1$ and $\eta$ can be arbitrarily small. At
$k=2$ this gives $4\log_2 n$ to first order, in agreement with the
unrestricted square result in the earlier attempt.

## Verification

The claims follow from the analytic arguments above. The finite replay
below checks the exact moment formula and its chord inequality, and
exhaustively checks the probability bound on intersecting projections
for three vertices and three rows. It also checks the example of
dependent tests described under Dead ends. Run this Python block with
Python 3 from any directory. It needs only the standard library.
These are finite checks of intermediate steps. The asymptotic bounds
follow from the proofs, and no Lean resolution is claimed.

```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

moment_checks = 0
for k in range(2, 11):
    outcomes = list(product((0, 1), repeat=k))
    q = Fraction(2, 2**k)
    p = 1 - q
    successes = [bits for bits in outcomes if 0 < sum(bits) < k]
    for s in range(k + 1):
        prefix_counts = Counter(bits[:s] for bits in successes)
        rho = Fraction(sum(count**2 for count in prefix_counts.values()),
                       2**(2*k-s)) / p**2
        predicted = 1 if s == 0 else 1 + (q/p)**2 * (2**(s-1)-1)
        assert rho == predicted
        assert rho**k * p**s <= 1
        if s >= 1:
            assert rho**(k-1) * p**(s-1) <= 1
        moment_checks += 1

row_pairs = list(combinations(range(3), 2))
edge_index = {edge: i for i, edge in enumerate(row_pairs)}
orientations = list(product((0, 1), repeat=len(row_pairs)))

def signed_tests(columns):
    return [
        [(edge_index[tuple(sorted((column[a], column[b])))],
          column[a] > column[b]) for column in columns]
        for a, b in row_pairs
    ]

def success_count(tests):
    return sum(all(len({bits[edge] ^ reverse for edge, reverse in test}) == 2
                   for test in tests) for bits in orientations)

array_checks = 0
for k in range(2, 5):
    p = 1 - Fraction(2, 2**k)
    for columns in product(list(permutations(range(3))), repeat=k):
        tests = signed_tests(columns)
        forced = sum(len(set(test)) > len({edge for edge, _ in test})
                     for test in tests)
        assert 2 * forced <= 3 * comb(k, 2)
        assert all(sum(any(edge == z for edge, _ in test) for test in tests)
                   <= k for z in edge_index.values())
        probability = Fraction(success_count(tests), len(orientations))
        assert probability**k <= p**(len(row_pairs) - forced)
        array_checks += 1

cycle_tests = signed_tests(((0, 1, 2), (1, 2, 0), (2, 0, 1)))
assert Fraction(success_count(cycle_tests), len(orientations)) == Fraction(3, 4)
print(f"{moment_checks} moment checks, {array_checks} array checks, cycle verified")
```

For the novelty check I searched for “Sperner capacity random tournament fixed power”,
“antichain capacity random tournaments fixed dimension”, and “multiple independent
random graphs simultaneous induced subgraphs”. I checked Alon's paper and his
later survey for previously known length bounds, and the author versions of
Chatterjee–Diaconis and Surya–Warnke–Zhu for second-moment results on random
induced subgraphs. The latter compare two random graphs by matching induced
edge bits. The disjoint-alphabet threshold here instead uses nonconstancy
among $k$ orientation bits per pair and yields a result for growing $k$. The
December 3 square-code attempt gives stronger detail for unrestricted $k=2$
and the best catalogued all-length upper bound. I did not find the fixed-length
order for general $k$ or the disjoint-alphabet threshold in those sources.

## Dead ends

Counting all coordinate-injective arrays as if their row-pair tests were
independent gives the wrong first moment when alphabets intersect. For example,
take three rows and the columns $(0,1,2)$, $(1,2,0)$, $(2,0,1)$. Each row-pair
test sees the three edges of a single cyclic ordering, up to a simultaneous
sign change. The tests succeed together with probability $3/4$. Treating
them as independent would give $(3/4)^3$.

The resulting matching-and-fiber bound does not tensorize at the scale
required by the frozen statement, which asks for one bound on the supremum
over all $k$. Its upper bound on each matching size grows exponentially
in $k$ before the trivial cap $n$ applies. Claim 2 also exhibits exponential
growth of the matching size as a function of $k$ in its growing-length regime.
A uniform logarithmic bound on the matching size alone therefore cannot
supply an all-length converse by this reduction.

## References

- N. Alon, “On the capacity of digraphs,” *Eur. J. Combin.*, 19,
  1–5, 1998, especially Conjecture 4.1. [Author copy](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf).
- N. Alon, “Graph powers,” *Contemp. Math.*, 2002, Section 5.
  [Author copy](https://web.math.princeton.edu/~nalon/PDFS/cap2.pdf).
- H. Finner, “A generalization of Hölder's inequality and some probability
  inequalities,” *Ann. Probab.*, 20, 1893–1901, 1992.
  [Published article](https://doi.org/10.1214/aop/1176989534).
- D. Gavinsky, S. Lovett, M. Saks, and S. Srinivasan, “A tail bound for
  read-$k$ families of functions,” *Random Structures Algorithms*, 47,
  99–108, 2015. [Published article](https://doi.org/10.1002/rsa.20532).
- S. Chatterjee and P. Diaconis, “Isomorphisms between random graphs,”
  *J. Combin. Theory Ser. B*, 2023. [Author version](https://arxiv.org/abs/2108.04323).
- E. Surya, L. Warnke, and E. Zhu, “Isomorphisms between dense random graphs.”
  [Revised author version](https://mathweb.ucsd.edu/~lwarnke/GraphIsomorphism_draft.pdf).
- Prior attempts: [small tournaments](2026-11-28-claude-opus-5-5-survey-small-tournaments.md),
  [Alon's degree bound](2026-11-29-m7mdd77-alon-degree-bound.md),
  [small digraphs](2026-11-30-claude-opus-5-5-kov-eight-open-digraphs.md),
  [rational fitting matrices](2026-12-02-codex-open-codes.md), and
  [sparse fitting matrices and square codes](2026-12-03-codex-attack-sperner.md).
