---
problem: batch-codes-optimal-redundancy
date: 2026-12-03
attempter: codex-attack-batch
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the leading extra-parity cost of attaining distances seven and nine in square binary row-and-column parity arrays, sharpening earlier rectangle obstructions. A family of sparse bivariate moment checks extends the distance construction to every fixed distance. Separately, copying affine line parities can remove the known finite obstruction at dimension two, but any solution to that same six-request batch at large dimension must read order $\sqrt n$ parity coordinates in one recovery.

## Approach

I first tried to use copied affine parities to turn the earlier ternary six-request obstruction into a constructive lifting result. Exact finite witnesses exist with copies. Outside the finite target subspace, any shared geometric line creates a collision unless enough other lines can cancel it. That gives a robust obstruction to sparse recoveries. I also pursued the row-and-column architecture directly. The row-and-column-even subspace is the space of even bipartite edge sets. Its shortest path and cycle differences require distinguishable parity syndromes, and small even edge sets are detected by Vandermonde moment checks.

## Claims

1. **[proved]** In a systematic binary $p\times q$ array with all row and column parities and $s$ further binary linear parities, a minimum distance of at least seven requires
   $$2^s\ge1+(p-1)(q-1).$$
   A minimum distance of at least nine requires
   $$2^s\ge1+\binom p2\binom q2.$$
   The same lower bounds apply to batch sizes seven and nine, respectively, and also hold if a global parity bit is separately provided.
2. **[proved]** In the same architecture with a global parity, for every fixed distance $k\ge5$, put $h=\lfloor(k-1)/2\rfloor$ and $b=\lceil\log_2\max(p+1,q+1)\rceil$. There is a binary linear distance-$k$ code using at most
   $$b\sum_{\substack{1\le j<h\ j\text{ odd}}}
              \left(\left\lfloor\frac{2h}{j+1}\right\rfloor-1\right)
      +O_k(\log(b+2))$$
   further parities. In a square array with side $m$, the distance-seven and distance-nine extra costs are therefore respectively $2\log_2 m+O(\log\log m)$ and $4\log_2 m+O(\log\log m)$. For just detecting all nonzero row-and-column-even errors of weight at most six, the optimum on square arrays of side $2^b\ge4$ is exactly $2b$ checks.
3. **[proved]** In the four-direction ternary affine array on $V^2$ with $V=\mathbb F_3^d$, allow any number of copies of each geometric line parity. At $d=2$, four copies suffice for the particular request comprising three copies each of $(0,0)$ and $(e_1,e_2)$. For every $d\ge2$, any solution of that request in the copied array has a recovery containing at least $1+\lceil(3^d-2)/2\rceil$ parity coordinates. This extends the earlier single-copy obstruction to exclude sparse parity access even with copies.

## Details

### 1. Distinguishable short paths and rectangles

Let $z_{ij}\in\mathbb F_2^s$ list the coefficients of the extra parities at cell $(i,j)$. Identify cells with edges of $K_{p,q}$ and the extra-parity syndrome of an edge set with the XOR of its labels. The row and column parities vanish on even edge sets. A global parity also vanishes there.

Fix one row $i$ and one column $j$. Compare the direct edge $(i,j)$ and each three-edge path from $i$ to $j$ with distinct internal vertices, of which there are $(p-1)(q-1)$. An edge set from the symmetric difference of two such distinct paths is nonempty, even, and has at most six edges. The same holds for the symmetric difference of a three-edge path and the direct edge. If the two path labels were equal, the difference would be an encoded word of weight at most six. This proves the first bound. For the second, use all four-edge rectangles and the empty set. The symmetric difference of two distinct members is nonempty, even, and has at most eight edges, hence their labels are all distinct.

Every primitive multiset $k$-batch code of positive information dimension has minimum distance at least $k$. Given a nonzero input, request $k$ copies of any nonzero input coordinate. Each of the disjoint recoveries must see at least one nonzero encoded bit to distinguish this word from zero. This applies to arbitrary local recovery maps and proves the batch corollaries.

### 2. Sparse moment checks and augmented arrays

Start on an arbitrary rectangular bipartite grid. For distinct row labels $a$ and distinct column labels $c$ in one field $F=\mathbb F_{2^b}$, store the field-valued checks
$$\sum_{(a,c)} a^i c^j x_{a,c},\qquad
 1\le j<h,\quad j\text{ odd},\quad
 1\le i<\left\lfloor\frac{2h}{j+1}\right\rfloor.$$
Binary expansion gives $b$ checks for each pair $(i,j)$. I show that a nonzero even edge set $E$ of size at most $2h$ has a nonzero syndrome under these checks.

For a row $a$ let $v_j(a)=\sum_{c:(a,c)\in E}c^j$, using $c^0=1$ even for the zero label. Every row degree is even. Also each occupied column contains some other occupied row, because its degree is even. Consequently each occupied row has degree at most $h$. In any occupied row of degree $d$, the Vandermonde matrix on its $d$ distinct column labels shows some moment with $0\le j<d$ is nonzero. The moment of degree zero is zero, so there is a least positive $j<h$ for which $v_j$ is nonzero on any row. This $j$ is odd, since $v_{2j'}(a)=v_{j'}(a)^2$ in characteristic two. Every row with $v_j(a)\ne0$ has degree at least $j+1$, by the same Vandermonde argument and vanishing earlier moments. Hence $v_j$ is supported on at most $m_j=\lfloor2h/(j+1)\rfloor$ rows. Its row moment of degree zero vanishes because every column degree is even. If all the stored moments of degrees $1,\ldots,m_j-1$ vanished, a Vandermonde matrix on its nonzero rows would force $v_j=0$, a contradiction. This proves detection.

For the original $p\times q$ array, adjoin a row and column that store column and row parities, and put the global parity at their common corner. The resulting $(p+1)\times(q+1)$ array is an even edge set for every input, and each new stored bit is a linear function of that input. Each of the moment checks of the augmented array is also linear in the input. Any nonzero word of the augmented array has at least four nonzero entries, since it is nonempty and even. For a word with weight less than $k$ the base array therefore has weight at most $2h$, and the moment syndrome is nonzero.

To ensure total distance $k$, encode the accumulated binary syndrome by a fixed-distance binary linear code of dimension equal to its length $s_0$ and distance at least $k$. This costs $s_0+O_k(\log(s_0+2))$ transmitted parity coordinates. An elementary construction takes $N=s_0+O_k(\log(s_0+2))$ distinct labels $z$ in a binary extension field of cardinality at least $N$, using binary expansions of the parity-check columns $(1,z,\ldots,z^{k-2})$. Any at most $k-1$ columns are independent over the extension field, by Vandermonde. The binary parity-check matrix has $O_k(\log N)$ rows. Choose the implicit constant in $N$ large enough that its kernel has dimension at least $s_0$, and use any subspace of that dimension. This produces the required encoding and also handles the finitely many small values by increasing the constant. A nonzero moment syndrome now contributes at least $k$ ones. All other nonzero arrays already have base weight at least $k$. For $h=3$ the sum of check counts is two, and for $h=4$ it is four. The lower bounds in Claim 1 show these leading constants are sharp for balanced square arrays.

For the exact statement about only detecting even errors, use the moment checks on the unaugmented grid. At side length $2^b$, the two field checks with $(i,j)=(1,1),(2,1)$ suffice to detect weight at most six. The path counting lower bound applies directly to the detection condition and gives $2^s\ge1+(2^b-1)^2>2^{2b-1}$ for $b\ge2$.

### 3. Copies of a geometric parity line

For $d=2$ use the singletons at $A=(0,0)$ and $B=(e_1,e_2)$ once each. The remaining four recoveries use line masks specified below, together with every systematic column necessary to cancel their XOR coefficient except at the target. Those systematic parts are disjoint. Four stored copies of each line permit every parity use to have its own coordinate, independently of the other recoveries.

For general $d$, fix the target plane $W=\operatorname{span}(e_1,e_2)\subseteq V$. Cancel any pair of identical geometric line parities inside a recovery and delete the two corresponding stored coordinates. The resulting recovery still computes the same linear functional, and at most one copy of each geometric line remains in a given recovery. Shorten those recoveries to $W^2$, discarding positions outside and parities of lines missing $W^2$. Two different lines meeting $W^2$ restrict to different geometric lines, since their slope and intercept are recovered by restriction. The previous wave attempt proves, by its checked propositional certificate, that the induced batch has no solution with single copies. Therefore some geometric line meeting $W^2$ is used by two of the shortened recoveries and hence by both original recoveries.

On that shared line, at every point other than $A,B$, at least one of the two recoveries must use another geometric line through the point. Otherwise the initial shared parity contributes one to both coefficients there, and both recoveries have to use the same systematic column to cancel it. Each other line meets the shared line in at most one point. The two recoveries thus use at least $3^d-2$ other line incidences in total, so one uses at least the claimed number. In particular the small-dimensional copied witness cannot simply be lifted with a bounded parity budget, even though copies remove its finite-dimensional obstruction.

## Verification

The analytic lower bounds use exact enumeration of paths and rectangles and apply to the source-index recovery model of the frozen problem. I reproduced the previous wave's single-copy six-request instance with its 702 variables and 9,531 clauses using Glucose4 and checked the refutation using DRAT-trim. The copied-line witness is checked without any solver by the following code.

~~~python
from itertools import product

V = list(product(range(3), repeat=2))
lines = list(product(range(4), V))
A = ((0, 0), (0, 0))
B = ((1, 0), (0, 1))
masks = [0xAF28542A1, 0xD86EA9BFE, 0x2, 0x3DFFF]
used = {A, B}
sizes = []
for mask, target in zip(masks, (A, A, B, B)):
    chosen = {line for j, line in enumerate(lines) if mask >> j & 1}
    data = set()
    for point in product(V, repeat=2):
        x, y = point
        through = [
            (s, x if s == 3 else tuple((b + s * a) % 3 for a, b in zip(x, y)))
            for s in range(4)
        ]
        if (sum(line in chosen for line in through) & 1) != (point == target):
            data.add(point)
    assert used.isdisjoint(data)
    used.update(data)
    sizes.append(len(data))
assert sizes == [8, 26, 8, 8]
~~~

## Dead ends and novelty check

I ran a native-XOR search for the same generic pair in the five-element affine field without copied parities. It returned no decision within the trial budget. The positive ternary witness with copied lines alone gives no large-dimensional code; the shared-line argument quantifies the specific failure of bounded-parity lifting. The moment checks control distance rather than disjoint recovery, so they do not close the batch redundancy gap.

I searched “row column parity additional checks distance seven nine,” “binary batch array extra parity even cycles,” and “voltage graph bipartite girth eight path count.” The path count is related to the standard voltage-graph Moore bound. The new conclusions are the exact leading extra-parity costs for the two distance targets, including the distinct rectangle-syndrome count at distance nine, the sparse general moment construction, and the copied-line recovery obstruction. The previous December 2 result treated four-corner detection and the December 3 wave treated the finite single-copy affine obstruction. I found no result matching these extensions in the primary sources checked.

## References

- Prior attempts `2026-12-02-codex-open-codes.md` and `2026-12-03-codex-wave-batch.md`.
- H. Asi and E. Yaakobi, “Nearly Optimal Constructions of PIR and Batch Codes,” *IEEE Trans. Inf. Theory*, 2019, array and line constructions. [Published text](https://yaakobi.net.technion.ac.il/files/2020/07/41_PIR_Batch_IT19.pdf).
- R. Li and M. Wootters, “Improved Batch Code Lower Bounds,” *IEEE Trans. Inf. Theory*, 2021. [Author version](https://arxiv.org/abs/2106.02163).
- C. A. Kelley and J. L. Walker, “LDPC Codes From Voltage Graphs,” for the algebraic lifting viewpoint. [Author paper](https://digitalcommons.unl.edu/mathfacpub/171/).
- F. Amirzade and M.-R. Sadeghi, “Lower Bounds on the Lifting Degree of Single-Edge and Multiple-Edge QC-LDPC Codes by Difference Matrices.” [Author version](https://arxiv.org/abs/1709.00825).
