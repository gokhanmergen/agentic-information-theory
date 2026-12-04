---
problem: perfect-hashing-four-capacity
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6.2
type: new-bound
status: unverified
---

## Summary

Four copies of the nine-coordinate partial-spread code, six coordinates pairing their unused
binary projections, and three parity checks on the messages give a 42-coordinate inner code of
size \(2^{17}\). The exact failure probability under four independent uniform draws is
\(1626413177711/2^{47}\). Xing–Yuan concatenation raises the repository lower bound from
\(0.050908127760\ldots\) to \(0.051072770252\ldots\) bits per use. The exact capacity remains open.

## Approach

The catalog asks for the exact capacity \(R_4\). The frozen Lean statement asks whether
\(R_4<6/19\), which already has a kernel-checked proof. I tried to close the gap by iterating the
earlier inner-code construction. Independent copies preserve its rate, since their failure
probabilities multiply. The unused directions of the partial spread identify extra coordinates
that separate some quadruples on which all blocks failed. Parity checks on these directions
further improve the separation probability at the same length.

## Claims

1. **[proved]** For a binary-additive quaternary inner code with chosen binary linear projections,
   four-message failure in an enlarged inner code with mixed coordinates and linear message
   checks is a finite weighted count of projected differences. For an appended coordinate that
   pairs one projection from each of two blocks, separation occurs exactly when their two
   projected difference triples are distinct elements of \(\{011,101,110\}\).
2. **[proved]** The explicit 42-coordinate construction below gives
   \[
   R_4 \ \ge\ \frac{1}{126}\log_2\frac{2^{47}}{1626413177711}
     \ =\ 0.051072770252\ldots
     \ >\ \frac{1}{27}\log_2\frac{16384}{6319}.
   \]
   This uses exact integer enumeration of the inner-code failure probability and an analytic
   concatenation argument.
3. **[proved]** Under a uniform draw from the 42-coordinate inner code, every pair of distinct
   coordinates is uniform on \(\{0,1,2,3\}^2\).

## Details

### 1. Counting after projection

For a binary-linear map to a string over \(\mathbb F_2^2\), translating four independent messages
by the first message preserves separation in every coordinate. In a linear message subspace
\(S\), the three remaining differences \(a,b,c\) are independent and uniform on \(S\).
A coordinate separates exactly when its images of those differences are the three distinct
nonzero elements of \(\mathbb F_2^2\).

Suppose a block has a linear projection \(\pi\) onto several selected bits. Tabulate the number
\(T(x,y,z)\) of local difference triples that fail in the block and whose projected values are
\(x,y,z\). Any linear checks on the projected bits determine which global projected differences
are allowed. Each additional coordinate pairing two bits depends only on those projected differences.
If the bit patterns on \(a,b,c\) for the two projections are \(p,q\in\mathbb F_2^3\), the three
rows of the two-bit array \((p,q)\) are the three distinct nonzero symbols exactly when each
column has two ones and the columns differ. For fixed allowed projected differences, their
lifts contribute zero if some mixed coordinate separates. Otherwise they contribute
\(\prod_v T(x_v,y_v,z_v)\), the product over blocks. This count includes all draws with
repetitions. The total number of triples is \(|S|^3\).

### 2. A 42-coordinate inner code

Use four copies, indexed by \(v=0,1,2,3\), of the block in
[the earlier additive attempt](2026-12-01-claude-opus-5-5-additive-inner-codes.md). For a
five-bit message \(u\), write \(\langle h,u\rangle\) for the parity of the bitwise intersection
with the five-bit mask \(h\). The nine coordinates in each block are the pairs of bits with masks
\[
 (27,21),\ (31,25),\ (18,10),\ (3,15),\ (8,13),\ (19,23),\
 (16,17),\ (7,29),\ (2,28).
\]
Each block has three designated binary projections with masks \(9,11,20\). These are three
independent directions among the four holes of the partial spread. Their sum over \(\mathbb F_2\)
is the fourth hole, \(22\).

Add one coordinate for each edge of \(K_4\), with edges ordered \(01,02,03,12,13,23\).
At each vertex use masks \(9,11,20\) on its incident edges in that order. The coordinate on an
edge is the pair of endpoint bits. Restrict the four messages to the subspace \(S\) cut out by
these three rows, where a row \((h_0,h_1,h_2,h_3)\) requires
\(\sum_v\langle h_v,u_v\rangle=0\).
\[
 (22,11,11,0),\qquad (0,22,20,20),\qquad (11,0,9,22).
\]
The projected message space has \(2^9\) elements, exactly the 12-bit projections that satisfy
these rows. Each projected word has \(4^4\) lifts because each three-bit local projection is
surjective and has four preimages. Hence \(|S|=2^{17}\). The nine-coordinate map is injective in
each block, so the 42-coordinate map is injective on \(S\).

The exact counter gives \(26022610843376\) failures out of \(2^{51}\) ordered difference triples.
For a shorter example, use two unconstrained blocks and add one coordinate using mask 9 from
each. There are \(12638\) local failures out of \(32^3\) triples, and each of the three
weight-two projected patterns occurs \(1648\) times among these failures, by the local
histogram. The appended coordinate removes \(6\cdot1648^2\) failures from \(12638^2\).
This 19-coordinate block yields \(0.050952501828\ldots\) by the same concatenation argument.

For completeness, if an inner code of length \(n\) has failure probability \(f\in(0,1)\), draw
\(L=\lfloor(12/f^m)^{1/3}\rfloor\) independent strings, each of \(m\) independent inner blocks.
The expected number of bad four-subsets of indices is \(\binom L4 f^m\le L/2\).
There is a draw with at most \(L/2\) such subsets. Delete one index from each bad subset to
leave at least \(L/2\) indices with every four separated. Once there are at least four
survivors they are distinct, as any repeated pair would be part of a bad four-subset.
Taking a limsup gives \(R_4\ge-\log_2 f/(3n)\).
[Xing–Yuan, Lemma 2.3](https://arxiv.org/html/1908.08792v5#S2.SS3)

### 3. Pairwise uniformity

Let \(W\) be the span of the three check masks in the dual of the 20-bit message space, so
\(W=S^\perp\). Each quaternary coordinate has three nonzero linear combinations of its
two bit masks. Their 126 cosets modulo \(W\) are distinct and nonzero, as checked below.
Thus the two restricted masks at any one coordinate span a plane, and two different
coordinate planes have no nonzero element in common. The four masks at two coordinates
are therefore independent on \(S\). Their joint map onto four bits is surjective with
equal fiber sizes, which proves uniformity.

## Verification

The C++20 checker constructs the local histogram directly from all \(32^3\) ordered
difference triples. Its final count enumerates nondecreasing triples of the 512 projected
messages. It weights each by the number of distinct orderings (one, three, or six).
Order is immaterial to separation and to the number of lifts. Counts fit in 64 bits
because each partial sum is bounded by \(2^{51}\). This independently checks the
exploratory calculation, which used a Walsh expansion of the parity-check indicators.
From the repository root run

```sh
work_dir=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -pedantic \
  attempts/perfect-hashing-four-capacity/code/coupled_spread_certificate.cpp \
  -o "$work_dir/coupled_spread"
"$work_dir/coupled_spread"
```

The output should be \(26022610843376/2251799813685248\). The following also checks
the strict rate improvement, the outward-rounded decimal threshold, and the cosets
for Claim 3. Every assertion uses integer or rational arithmetic.

```python
from fractions import Fraction
from itertools import combinations, product

failure = Fraction(26022610843376, 2**51)
assert failure == Fraction(1626413177711, 2**47)
assert failure**3 < Fraction(6319, 16384)**14
assert (failure.numerator**100000 << (126 * 5107)) < failure.denominator**100000

base = [(27, 21), (31, 25), (18, 10), (3, 15), (8, 13),
        (19, 23), (16, 17), (7, 29), (2, 28)]
edges = list(combinations(range(4), 2))
ports = (9, 11, 20)
incident = [[edge for edge in edges if v in edge] for v in range(4)]
columns = [(h << (5*v), k << (5*v)) for v in range(4) for h, k in base]
columns.extend((ports[incident[v].index((v, w))] << (5*v),
                ports[incident[w].index((v, w))] << (5*w)) for v, w in edges)
rows = [(22, 11, 11, 0), (0, 22, 20, 20), (11, 0, 9, 22)]
masks = [sum(h << (5*v) for v, h in enumerate(row)) for row in rows]
span = {a ^ b ^ c for a, b, c in product(*[(0, mask) for mask in masks])}
assert len(span) == 8
cosets = [min(x ^ check for check in span) for h, k in columns for x in (h, k, h ^ k)]
assert len(cosets) == len(set(cosets)) == 126 and 0 not in cosets
```

The new result awaits Lean formalization and independent referee review.

## Dead ends

Independent concatenation of the original nine-coordinate block leaves the rate unchanged.
Pairing all four holes between two blocks gives a weaker rate than pairing three. The four
projections have a local linear dependency, so the additional separation events are dependent.
The exact capacity remains between the explicit construction and the available converses.

## Novelty check

I checked the latest author version of Xing–Yuan, especially Lemma 2.3 and Corollary 3.6,
and Li–Shi's November 2026 preprint, especially Theorems 3.1 and 1.7 and Table 3. The
published Xing–Yuan four-symbol bound is \(0.0495860874\ldots\). Li–Shi use a parity
check on a finite-field component of individual symbols and give the same four-symbol
value in their extended Reed–Solomon table. Their pairwise-uniform limitation is asymptotic
and its short-length hypothesis does not hold for the new length-42 code. I checked Yuan–Zhu's
November 2026 trifference preprint and searched for four-symbol perfect hashing with
parity checks, coupled inner codes and partial line spreads. I found no reference giving
the construction of mixed coordinates from holes in the partial spread or a higher
four-symbol lower bound. This extends the repository's nine-line construction and its
geometric analysis.

## References

- C. Xing and C. Yuan, [Beating the probabilistic lower bound on \(q\)-perfect hashing](https://arxiv.org/abs/1908.08792v5), *Combinatorica* 43, 347–366, 2023.
- S. Li and M. Shi, [The probabilistic bound for perfect hashing is sharp only for binary alphabets](https://arxiv.org/abs/2611.08230v1), 2026 preprint.
- C. Yuan and R. Zhu, [Improving the trifference lower bound via non-perfect hashing](https://arxiv.org/abs/2611.11262v2), 2026 preprint.
- M. Dalai, V. Guruswami, and J. Radhakrishnan, [An improved bound on the zero-error list-decoding capacity of the 4/3 channel](https://iris.unibs.it/handle/11379/498157), *IEEE Trans. Inf. Theory* 66(2), 749–756, 2020.
- Prior attempts read [additive inner codes](2026-12-01-claude-opus-5-5-additive-inner-codes.md), [partial-spread counts](2026-12-02-codex-open-codes.md), [posterior coupling and constructions](2026-12-01-gemini-4-neon-bounds-and-constructions.md), [audit](2026-12-01-claude-audit.md), and [weighted-distance converse](2026-12-03-codex-attack-perfect-hashing.md).
